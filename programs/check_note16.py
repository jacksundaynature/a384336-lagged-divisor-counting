# Usage (from the top folder): python3 programs/check_note16.py notes/16_seven_disjunctions.md
# Without the path, the tables of section 5 are not compared. Results are printed; the exit status is 0 even if a
# comparison fails, so read the output ("True" everywhere, and no histories where the note claims none).
"""Check the case analyses of notes/16_seven_disjunctions.md (Python 3, standard library only).
Histories: c_1<=...<=c_J, 0<=c<=cap, outputs y_j = base + c_j + j outside the forbidden set.
full(): keeps those with k deliveries at distinct visits j_1<...<j_k, c_{j_i} >= i (greedy matching)."""
def deliver(c,k):
    need=1
    for x in c:
        if need<=k and x>=need: need+=1
    return need>k
def hist(base,cap,forb,J=14):
    out=[]
    def rec(c):
        if c: out.append(tuple(c))
        if len(c)==J: return
        for x in range(c[-1] if c else 0,cap+1):
            if base+x+len(c)+1 not in forb: rec(c+[x])
    rec([]); return out
def full(base,cap,forb,k): return [c for c in hist(base,cap,forb) if deliver(c,k)]
Y=lambda b,c: tuple(b+x+j+1 for j,x in enumerate(c))
adm=[e for e in range(11,61) if all(e%d for d in(3,4,5))]
def forb(E,extra): return {v for v in range(3,40) if all(v%e for e in E)}|set(extra)
print("admissible e<=60:",len(adm))
# Theorem A (7,10,12 finite)
print("A le9  (10,11,12,13):",max(max(Y(4,c)) for c in hist(4,4,{7,10,11,12,13})))
print("A e=11 (13,14)      :",max(max(Y(4,c)) for c in hist(4,4,{7,10,12,13,14})))
print("A e=13 visits with y>=10:",sorted({(j+1,y) for c in hist(4,4,{7,10,11,12,14}) for j,y in enumerate(Y(4,c)) if y>=10}))
# Theorem B (7,12 finite)
for c0 in(3,4): print("B 3em p0q c0=%d:"%c0,len(full(2+c0,4,forb((3,4,5),(7,12)),3)), "using only 7,11-14:",len(full(2+c0,4,{7,11,12,13,14},3)))
for e in adm:
    f=full(4,4,forb((3,4,5,e),(7,12)),4)
    if f: print("B e=%d:"%e,[(c,Y(4,c)) for c in f])
print("B e>=15 using only 7,11-14:",len(full(4,4,{7,11,12,13,14},4)),"; e=11 using 7,12,13,14,17:",len(full(4,4,{7,12,13,14,17},4)))
for e,o in((13,14),(14,13)):
    f=full(4,4,{7,11,12,o},4)
    print("B e=%d (i),(ii) using only 7,11,12,%d: lists"%(e,o),len(f),all(c[0]==0 for c in f),
      # every admissible delivery assignment has >=2 deliveries at c=4: at most 2 deliveries fit in c<=3
      all(not deliver([x for x in c if x<=3],3) for c in f))
# Corollary C (7,10,11,13 finite)
print("C 3em c0=4:",len(full(6,4,{7,10,11,13,14},3))," c0=3,cap3:",len(full(5,3,{7,10,11,13},3)))
print("C e>=17 using only 7,10,11,13,14:",len(full(4,4,{7,10,11,13,14},4)))
f=full(4,4,{7,10,11,13,17},4); print("C e=14 using 7,10,11,13,17:",[(c,Y(4,c)) for c in f])
for e in adm:
    if e in(11,13): continue
    f=full(4,4,forb((3,4,5,e),(7,10)),4)
    if f: print("C survivors e=%d:"%e,f)
# The tables of section 5, read from the note itself
import re,sys
if len(sys.argv)>1:
    sec=open(sys.argv[1],encoding="utf-8").read().split("## 5. Corollary C")[1].split("## 6.")[0]
    tabs=[]
    for line in sec.splitlines():
        m=re.match(r"\| (\d+) \| ([^|]*) \|(?: ([^|]*) \|)?$",line)
        if m:
            if m[1]=="1": tabs.append([])
            tabs[-1].append((int(m[1]),m[2],m[3]))
    P=lambda t: [int(x) for x in t.split(",")]
    ok=lambda base,cap,F,j: [c for c in range(cap+1) if base+c+j not in F]
    F=({7,10,11,13,14},6,4),({7,10,11,13},5,3),({7,10,11,13},4,4)
    for t,(f,b,cap) in zip(tabs,F): print("table",len(t),"rows:",all(P(x)==ok(b,cap,f,j) for j,x,_ in t))
    print("last column:",all(P(x if y=="same" else y)==ok(4,4,{7,10,11,13,14},j) for j,x,y in tabs[2]),"; tables:",len(tabs))
