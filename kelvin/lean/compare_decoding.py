"""Compare the mesh that Lean reads (written by Dump.lean) with the mesh that Python reads.
python -B compare_decoding.py FILE DUMP"""
import json, sys
M = json.load(open(sys.argv[1]))
def records():
    yield 'U %d' % int(M['unit'])
    for c in M['centres']: yield 'C %d %d %d' % tuple(c)
    for p in M['vertices']: yield 'V %d %d %d' % tuple(int(x) for x in p)
    for t, o, q in M['triangles']:
        yield 'T ' + ' '.join('%d %d %d %d' % (k, *s) for k, s in (*t, o, q))
n = 0
with open(sys.argv[2]) as f:
    for a in records():
        b = f.readline().rstrip('\n')
        if a != b:
            print('DIFFERENT at record', n); print(' python:', a); print(' lean:  ', b); sys.exit(1)
        n += 1
    if f.read().strip(): print('DIFFERENT: the Lean file has more records'); sys.exit(1)
print('EQUAL: Lean and Python read the same mesh,', n, 'records')
