// Replay preplanned triangulation updates. Build with C++17 and -O3.
#ifdef NDEBUG
#error Compile with assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Clock = chrono::steady_clock;
using Tick = int64_t;
using List = vector<int>;
static_assert(sizeof(int) == 4);
static const int SLOTS=65, REPS=7;
static volatile uint64_t sink=0;
Tick elapsed(Clock::time_point t){
    return chrono::duration_cast<chrono::nanoseconds>(Clock::now()-t).count();
}
struct Op {int a,b,c,d; bool right;};
struct Work {
    string label,policy;
    int n,m;
    List start,goal,external,limit;
    vector<Op> ops;
    vector<List> oracle;
    bool read(){
        if(!(cin>>label>>policy>>n>>m)) return false;
        auto readlist=[](List& t,int count){
            t.resize(count); for(auto& x:t) cin>>x;
        };
        readlist(start,n-1); readlist(goal,n-1);
        readlist(external,n);readlist(limit,n);
        ops.resize(m);oracle.resize(m+1);
        for(int i=0;i<=m;i++){
            if(i){
                auto& g=ops[i-1];
                cin>>g.a>>g.b>>g.c>>g.d>>g.right;
            }
            readlist(oracle[i],n);
        }
        assert(cin);
        return true;
    }
};
struct Node { int left,right,parent; };
static_assert(sizeof(Node)==12);
struct Index {
    vector<Node> t;
    explicit Index(int n):t(n){}
    int make(const List& pre,int& at,int a,int b,int parent){
        if(a+1==b) return 0;
        int p=pre[at++];
        int l=make(pre,at,a,p,p);
        int r=make(pre,at,p,b,p);
        t[p]={l,r,parent};
        return p;
    }
    void build(const List& pre){
        int at=0;
        t[0]={make(pre,at,0,int(t.size()),0),0,0};
    }
    void flip(const Op& f,bool undo){
        bool right=(f.right!=undo);
        int p=right ? f.c:f.b, q=right ? f.b:f.c;
        int parent=t[p].parent;
        (t[parent].left==p?t[parent].left:t[parent].right)=q;
        t[q].parent=parent;
        t[p].parent=q;
        int& sub=right?t[p].left:t[p].right;
        int& bridge=right?t[q].right:t[q].left;
        sub=bridge;
        if(sub) t[sub].parent=p;
        bridge=p;
    }
    int walk(int exit) const {
        int d=0;
        for(int u=t[0].left; u; u=exit<u?t[u].left:t[u].right) ++d;
        return d;
    }
};
struct Plain {
    Plain(int){}
    void init(const List&,const List&){}
    bool update(const Op&,bool){return true;}
    int bytes()const{return 0;}
};
struct Direct {
    List slack;
    Direct(int n):slack(n){}
    void init(const List& d,const List& cap){
        for(size_t i=0;i<slack.size();i++) slack[i]=cap[i]-d[i];
    }
    bool update(const Op& f,bool undo){
        int a=f.a,b=f.b,c=f.c,d=f.d;
        if(f.right==undo){swap(a,c);swap(b,d);}
        // In [c,d) depths increase by one. Other depths do not increase.
        for(int i=c;i<d;i++) if(slack[i]<=0) return false;
        for(int i=a;i<b;i++) slack[i]++;
        for(int i=c;i<d;i++) slack[i]--;
        return true;
    }
    int bytes()const{return int(slack.size())*4;}
};
struct Tree {
    struct Entry {int hi,tag;};
    vector<Entry> t;
    Tree(int n):t(n*4){}
    void build(int p,int a,int b,const List& d,const List& cap){
        if(b-a==1){t[p]={d[a]-cap[a],0};return;}
        int c=(a+b)>>1;
        build(p*2,a,c,d,cap);
        build(p*2+1,c,b,d,cap);
        t[p]={max(t[p*2].hi,t[p*2+1].hi),0};
    }
    void init(const List& d,const List& cap){build(1,0,int(d.size()),d,cap);}
    void change(int p,int a,int b,int x,int y,int dz){
        if(x<=a && b<=y){ t[p].hi+=dz;t[p].tag+=dz;return; }
        int c=(a+b)>>1;
        if(x<c) change(p*2,a,c,x,y,dz);
        if(y>c) change(p*2+1,c,b,x,y,dz);
        t[p].hi=t[p].tag+max(t[p*2].hi,t[p*2+1].hi);
    }
    bool update(const Op& f,bool undo){
        int s=(f.right!=undo)?1:-1,n=int(t.size()/4);
        change(1,0,n,f.a,f.b,-s);change(1,0,n,f.c,f.d,s);
        if(t[1].hi<=0)return true;
        change(1,0,n,f.a,f.b,s);change(1,0,n,f.c,f.d,-s);
        return false;
    }
    int bytes()const{return int(t.size())*8;}
};
void verify(const Work& z){
    Index w(z.n),target(z.n);
    Direct a(z.n);Tree b(z.n);
    a.init(z.oracle[0],z.limit);b.init(z.oracle[0],z.limit);
    w.build(z.start);target.build(z.goal);
    for(int j=0;j<=z.m;j++){
        if(j){
            auto f=z.ops[j-1];
            if(f.right) assert(w.t[f.c].left==f.b);
            else assert(w.t[f.b].right==f.c);
            assert(a.update(f,false)&&b.update(f,false));
            w.flip(f,false);
        }
        int worst=-999;
        for(int i=0;i<z.n;i++){
            int d=w.walk(i);
            assert(d==z.oracle[j][i] && a.slack[i]==z.limit[i]-d);
            worst=max(worst,d-z.limit[i]);
            if(j==z.m) assert(target.walk(i)==d);
        }
        assert(worst<=0 && worst==b.t[1].hi);
    }
    for(int j=z.m-1;j>=0;j--){
        auto f=z.ops[j];
        assert(a.update(f,true)&&b.update(f,true));
        w.flip(f,true);
        for(int i=0;i<z.n;i++) assert(w.walk(i)==z.oracle[j][i]);
    }
}
// Source and target are already certified endpoints. Arrays are preallocated.
template<typename Guard,bool Shadow=false>
Tick updates(const Work& z,int pairs){
    Index mesh(z.n),scratch(Shadow?z.n:0);
    Guard guard(z.n);
    mesh.build(z.start);
    auto tic=Clock::now();
    for(int i=0;i<pairs;i++){
        for(int undo=0;undo<2;undo++){
            if constexpr(Shadow){
                scratch.build(undo?z.start:z.goal);
                mesh.t.swap(scratch.t);
            } else {
                guard.init(undo?z.oracle.back():z.oracle.front(),z.limit);
                for(int j=0;j<z.m;j++){
                    auto& op=z.ops[undo?z.m-1-j:j];
                    if(!guard.update(op,undo)) abort();
                    mesh.flip(op,undo);
                }
            }
            // Publish the current address and prevent elimination.
            asm volatile("" : : "r"(mesh.t.data()) : "memory");
        }
    }
    Tick dt=elapsed(tic);
    for(int i=0;i<z.n;i++) assert(mesh.walk(i)==z.oracle[0][i]);
    return dt;
}
int q99(List v){
    size_t k=(v.size()*99+99)/100-1;
    nth_element(v.begin(),v.begin()+k,v.end());
    return v[k];
}
struct Stats {int count,visits99,maxvisits,ns99;Tick ns;};
Stats probes(const Work& z,bool shadow,const List& order){
    Index w(z.n),other(z.n);w.build(z.start);other.build(z.goal);
    int done=0;
    List ns,visits;
    ns.reserve(order.size());visits.reserve(order.size());
    for(int slot=0;slot<SLOTS;slot++){
        int state=z.m*slot/(SLOTS-1);
        if(shadow) {
            state=slot<(SLOTS/2)?0:z.m;
            if(slot==SLOTS/2)w.t.swap(other.t);
        } else while(done<state) w.flip(z.ops[done++],false);
        for(int j=slot*z.n;j<(slot+1)*z.n;j++){
            int i=order[j];
            auto tic=Clock::now();
            int q=w.walk(i)+z.external[i];
            asm volatile("" : : "r"(q) : "memory");
            Tick dt=elapsed(tic);
            assert(q==z.oracle[state][i]+z.external[i]);
            visits.push_back(q);ns.push_back(int(dt));
        }
    }
    return {int(ns.size()),q99(visits),*max_element(visits.begin(),visits.end()),q99(ns),
            accumulate(ns.begin(),ns.end(),Tick(0))};
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    mt19937 rng(63521);
    cout<<"case,policy,n,m,rep,mode,updates,elapsed_ns,index_bytes,queries,visits99,visits_max,query99_ns,query_total_ns\n";
    Work z;
    while(z.read()){
        verify(z);
        bool joint=z.policy=="common_joint";
        vector<string> modes={"plain","direct","tree"};
        if(joint)modes.push_back("shadow");
        auto run=[&](const string& mode,int p){
            if(mode=="plain")return updates<Plain>(z,p);
            if(mode=="direct")return updates<Direct>(z,p);
            if(mode=="tree")return updates<Tree>(z,p);
            return updates<Plain,true>(z,p);
        };
        for(auto& name:modes)run(name,5);
        // Match probe permutations across methods and policies in each repetition.
        for(int rep=0;rep<REPS;rep++){
            mt19937 mix(32000+rep+z.n*100);
            List order(SLOTS*z.n);
            for(int k=0;k<SLOTS;k++){
                auto l=order.begin()+k*z.n;
                iota(l,l+z.n,0);
                shuffle(l,l+z.n,mix);
            }
            shuffle(modes.begin(),modes.end(),rng);
            for(auto& name:modes){
                bool shadow=name=="shadow";
                int pairs=shadow?max(32,10000/z.n):max(16,3000/max(z.n,z.m));
                Tick dt=run(name,pairs);
                int bytes=z.n*(shadow?24:name=="direct"?16:name=="tree"?44:12);
                Stats s{};
                if(shadow||name=="plain")s=probes(z,shadow,order);
                cout<<z.label<<','<<(shadow?"swap":z.policy)<<','<<z.n<<','<<(shadow?0:z.m)<<','
                    <<rep<<','<<name<<','<<pairs*2<<','<<dt<<','<<bytes<<','<<s.count<<','
                    <<s.visits99<<','<<s.maxvisits<<','<<s.ns99<<','<<s.ns<<'\n';
                sink=sink+dt+s.ns;
            }
        }
    }
    return 0;
}
