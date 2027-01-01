"""Stack-safe ordered tree shapes for the exact solver. One byte per node."""


def pack(tree):
    """Preorder, with 1 for a branch and 0 for a leaf. Labels stay external."""
    bits = bytearray()
    todo = [tree]
    while todo:
        t = todo.pop()
        if isinstance(t, int):
            bits.append(0)
        else:
            bits.append(1)
            todo.extend((t[1], t[0]))
    return bytes(bits)


def unpack(bits, labels):
    """Restore a valid shape in reverse preorder, retaining leaf order."""
    stack = []
    word = reversed(labels)
    for branch in reversed(bits):
        if branch:
            stack.append((stack.pop(), stack.pop()))
        else:
            stack.append(next(word))
    return stack[0]


def ends(bits):
    """Exclusive end index for each subtree in a valid preorder string."""
    after = [0] * len(bits)
    for i in range(len(bits) - 1, -1, -1):
        after[i] = after[after[i + 1]] if bits[i] else i + 1
    return after


def fits(bits, cap):
    # A full tree has at most as many levels as internal nodes.
    if cap >= len(bits) // 2:
        return True
    pending = [0]
    for branch in bits:
        d = pending.pop()
        if d > cap:
            return False
        if branch:
            pending.extend((d + 1, d + 1))
    return True


def turns(bits):
    """List root-left, root-right, then recursive turns in preorder."""
    after = ends(bits)
    for i, branch in enumerate(bits):
        if not branch:
            continue
        left = i + 1
        right = after[left]
        if bits[left]:
            # 1 1 A B C -> 1 A 1 B C
            b = after[left + 1]
            yield bits[:left] + bits[left + 1:b] + b'\x01' + bits[b:]
        if bits[right]:
            # 1 A 1 B C -> 1 1 A B C
            yield bits[:left] + b'\x01' + bits[left:right] + bits[right + 1:]
