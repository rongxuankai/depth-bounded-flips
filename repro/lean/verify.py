"""Compile all proofs in a fresh folder and inspect their kernel dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,shutil,subprocess,hashlib,re
root=Path(__file__).resolve().parent
# The order is topological. Each value is the exact list of imports.
proofs = {
    'LinearHeight': 'Std',
    'Stability': 'LinearHeight',
    'Examples': 'Stability',
    'Refinements': 'Examples',
    'FlipLength': 'Refinements',
    'Forced': 'FlipLength',
    'PeakTable': 'Forced',
    'Protected': 'PeakTable',
    'Joint': 'Forced',
    'Common': 'Protected',
    'Unbounded': 'Common',
    'CellBound': 'Protected',
    'SmallCells': 'CellBound',
    'Packet': 'CellBound',
    'Spines': 'Packet',
    'Machinery': 'Spines',
    'Accounting': 'Packet',
    'Pass': 'Machinery',
    'Bridge': 'Accounting Pass',
    'Telescope': 'CellBound',
    'General': 'Bridge Telescope',
    'Fixed': 'General',
    'RealizeCells': 'CellBound',
    'ProtectedPolygon': 'Fixed RealizeCells',
    'SharpProtected': 'ProtectedPolygon',
    'ExitCaps': 'Bridge',
    'Guard': 'Fixed',
    'Channels': 'General',
    'FanFilter': 'Std',
    'FanBand': 'FanFilter',
    'FanOrder': 'Std',
    'Monitor': 'Std',
}

def main():
    rows=[]
    env=dict(os.environ)
    env.pop('LEAN_PATH',None)
    with TemporaryDirectory() as folder:
        wd=Path(folder)
        shutil.copyfile(root/'lean-toolchain',wd/'lean-toolchain')
        def lean(*args):
            proc=subprocess.run(['lean',*args],cwd=wd,capture_output=True,encoding='utf-8',env=env)
            out=(proc.stdout+proc.stderr).strip()
            if proc.returncode or 'warning:' in out or 'error:' in out or 'sorryAx' in out:
                raise SystemExit(out or 'Lean failed')
            return out
        v=lean('--version')
        if 'version 4.19.0,' not in v:raise SystemExit('Use Lean 4.19.0')
        rows.append(v)
        count=0
        expected = {n + '.lean' for n in proofs} | {'Traces.lean'}
        if {p.name for p in root.glob('*.lean')} != expected:
            raise SystemExit('Check proof module list')
        for name,imp in proofs.items():
            f=name+'.lean'
            print('Compiling',f,flush=True)
            raw=(root/f).read_bytes()
            (wd/f).write_bytes(raw)
            text=raw.decode('utf8')
            if re.findall(r'^import (.+)$',text,re.M)!=imp.split():raise SystemExit('Check imports in '+f)
            if re.search(r'\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|partial)\b',text):
                raise SystemExit('Unexpected keyword in '+f)
            deps=re.findall(r'^#print axioms (\S+)$',text,re.M)
            # Packet defines the weighted alphabet. Its operations are checked in the importing modules.
            if (not deps and name!='Packet') or len(deps)!=len(set(deps)):raise SystemExit('Check audit targets in '+f)
            out=lean('-j3','-DwarningAsError=true','-o',name+'.olean',f)
            if not (wd/(name+'.olean')).is_file():raise SystemExit('Missing module')
            for k in deps:
                prefix = name+'.' if name in ('FanFilter','FanBand','FanOrder','Monitor') else ('' if name=='Channels' else 'Paren.')
                entry=re.search(r"'"+re.escape(prefix+k)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
                if not entry:raise SystemExit('Missing '+k)
                found=set((entry.group(1) or '').replace(' ','').split(','))-{''}
                if not found <= {'propext','Classical.choice','Quot.sound'}:raise SystemExit('Unexpected dependency '+k)
            rows.extend([f+' SHA256 '+hashlib.sha256(raw).hexdigest(),out])
            count+=len(deps)
            env['LEAN_PATH']='.'
        print('Replaying Traces.lean',flush=True)
        raw=(root/'Traces.lean').read_bytes()
        (wd/'Traces.lean').write_bytes(raw)
        traces=lean('-j2','-DwarningAsError=true','Traces.lean')
        if len(traces.splitlines())!=8 or any(not s.endswith(', true)') for s in traces.splitlines()):
            raise SystemExit('Unexpected replay output: '+traces)
        rows.extend(['Traces.lean SHA256 '+hashlib.sha256(raw).hexdigest(),traces])
        rows.append('PASS: '+str(count)+' declarations inspected and 8 traces accepted.')
        data='\n'.join(rows)+'\n'
        ref=root/'audit.txt'
        if '--record' in sys.argv:
            ref.write_text(data,encoding='utf8')
        else:
            if data.splitlines()[1:]!=ref.read_text(encoding='utf8').splitlines()[1:]:
                raise SystemExit('Audit differs from audit.txt')
        print(rows[-1])
if __name__=='__main__':main()
