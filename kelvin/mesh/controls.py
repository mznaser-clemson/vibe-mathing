"""Corrupted inputs must be rejected. python -B controls.py FILE TOO_LOW_TARGET"""
import json,sys,copy,importlib.util
from fractions import Fraction as F
from pathlib import Path
sp=importlib.util.spec_from_file_location('c',Path(__file__).with_name('wp-check.py'));c=importlib.util.module_from_spec(sp);sp.loader.exec_module(c)
M=json.load(open(sys.argv[1]));fails=0
j=len(M['triangles'])//3;v0=M['triangles'][j][0][0][0]
def run(name,f,want,target=None):
    global fails
    A=copy.deepcopy(M);f(A)
    try: S=c.check(A,target)[0];r='accepted S<=%.12f'%float(S);ok=not want
    except c.Bad as e: r='rejected: %s'%e;ok=want
    fails+=not ok;print('%-46s %s  %s'%(name,r,'ok' if ok else 'WRONG'),flush=True)
def mv(d):
    def f(A): p=A['vertices'][v0];p[0]=str(int(p[0])+d);p[1]=str(int(p[1])+d//2)
    return f
def lab(A): t=A['triangles'][j];t[2][0]=(t[2][0]+1)%8
def sw(A): t=A['triangles'][j];t[1],t[2]=t[2],t[1]
def mvbig(A): A['vertices'][v0][0]=str(int(A['vertices'][v0][0])+int(A['unit'])//2)
def dup(A): A['triangles'].append(A['triangles'][j])
def shift(A): A['triangles'][j][0][0][1][0]+=1
def scale(A): A['unit']=str(int(A['unit'])+2)
run('unchanged',lambda A:None,False)
run('vertex moved by one integer step',mv(2),True)
run('vertex moved by 1/2',mvbig,True)
run('triangle removed',lambda A:A['triangles'].pop(j),True)
run('triangle duplicated',dup,True)
run('cell label changed',lab,True)
run('cell labels swapped',sw,True)
run('vertex shift changed by one period',shift,True)
run('unit changed',scale,True)
run('target too low '+sys.argv[2],lambda A:None,True,F(sys.argv[2]))
print('ALL CONTROLS OK' if not fails else 'CONTROL FAILURE');sys.exit(fails)
