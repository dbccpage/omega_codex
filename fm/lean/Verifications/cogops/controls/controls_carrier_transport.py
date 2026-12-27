"""Piece 8 controls: carrier/transport + 080 residue. Exact int only.
Classes: finite-exhaustive / witness / sanity. Positive detection:
checkers must fire on obstructed/misaligned/blocked fixtures."""
import itertools
if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

counts={'finite-exhaustive':0,'witness':0,'sanity':0}
def chk(cond,cls='finite-exhaustive'):
    assert cond
    counts[cls]+=1

def kerLE(f,g,n): return all(f[x]!=f[y] or g[x]==g[y] for x in range(n) for y in range(n))
def adequate(r,d,n): return kerLE(r,d,n)
def funcs(n,m): return itertools.product(range(m),repeat=n)

# 1. Aligned+surjective transport preserves adequacy (exhaustive Fin2->Fin2, Bool reports/demands)
fire=0
for e in funcs(2,2):
  surj=set(e)=={0,1}
  for rep in funcs(2,2):
   for dem in funcs(2,2):
    for rep2 in funcs(2,2):
     for dem2 in funcs(2,2):
      if all(rep2[e[x]]==rep[x] and dem2[e[x]]==dem[x] for x in range(2)) and surj and adequate(rep,dem,2):
        chk(adequate(rep2,dem2,2)); fire+=1
chk(fire>0,'witness')
# nonsurj counterexample exists (positive detection)
chk(any(all(rep2[e[x]]==rep[x] and dem2[e[x]]==dem[x] for x in range(1)) and adequate(rep,dem,1)
        and not adequate(rep2,dem2,2)
        for e in funcs(1,2) for rep in funcs(1,2) for dem in funcs(1,2)
        for rep2 in funcs(2,2) for dem2 in funcs(2,2)),'witness')
# one-square / injective refutations exist in class
chk(any(adequate(r,d,3) and not adequate(r,d2,3) for r in funcs(3,2) for d in funcs(3,2) for d2 in funcs(3,2)),'witness')
chk(any(adequate(r,d,2) and not adequate(r2,d,2) for r in funcs(2,2) for d in funcs(2,2) for r2 in funcs(2,2)),'witness')

# 2. Partition-pair counts 080 Claims C/D: ordered pairs of nonconstant set partitions
def partitions(n):
    # restricted growth strings
    def rec(i,cur,mx):
        if i==n: yield tuple(cur); return
        for v in range(mx+2):
            if v<=mx+1:
                cur.append(v); yield from rec(i+1,cur,max(mx,v)); cur.pop()
    yield from rec(0,[],-1)
def join_total(a,b,n):
    parent=list(range(n))
    def find(x):
        while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
        return x
    for f in (a,b):
        for x in range(n):
            for y in range(n):
                if f[x]==f[y]: parent[find(x)]=find(y)
    return len({find(x) for x in range(n)})==1
def meet_discrete(a,b,n):
    return len({(a[x],b[x]) for x in range(n)})==n
for n,exp_mut,exp_sharp,exp_tot,exp_pairs in [(3,6,6,6,16),(4,120,84,90,196)]:
    parts=[p for p in partitions(n) if len(set(p))>1]
    mut=sharp=tot=pairs=0
    for a in parts:
        for b in parts:
            pairs+=1
            chk(join_total(a,b,n)==(not any(
                # nonconstant common invariant exists iff join not total: brute Bool g
                kerLE(a,g,n) and kerLE(b,g,n) and len(set(g))>1 for g in funcs(n,2))))
            if join_total(a,b,n): tot+=1
            if not kerLE(a,b,n) and not kerLE(b,a,n):
                mut+=1
                if meet_discrete(a,b,n): sharp+=1
    chk((mut,sharp,tot,pairs)==(exp_mut,exp_sharp,exp_tot,exp_pairs),'witness')
# parity/half Fin4 mutual loss + joint sharp; smallest mutual loss carrier 3 (no pair n=2)
par=tuple(x%2 for x in range(4)); half=tuple(x//2 for x in range(4))
chk(not kerLE(par,half,4) and not kerLE(half,par,4) and meet_discrete(par,half,4),'witness')
chk(all(kerLE(a,b,2) or kerLE(b,a,2) for a in partitions(2) for b in partitions(2)),'witness')

# 3. Permuted channel characterization exhaustive Fin3 Bool + permutations; aligned always, some misaligned fail
fails=0
for QA in funcs(3,2):
 for QB in funcs(3,2):
  for tau in itertools.permutations(range(3)):
    chan=tuple((QB[s],QA[tau[s]]) for s in range(3))
    lhs=kerLE(chan,QA,3)
    rhs=all(QB[s]!=QB[t] or QA[tau[s]]!=QA[tau[t]] or QA[s]==QA[t] for s in range(3) for t in range(3))
    chk(lhs==rhs)
    if tau==(0,1,2): chk(lhs)
    if not lhs: fails+=1
chk(fails>0,'witness')

# 4. Lawful transport finite carriers: kernel necessity + acceptance blocking + image insufficiency
# Sem_H,Sem_A in {1,2}, E=2 inscriptions, op const-0, accept subsets; enumerate maps
blocked=lawful=0
for sh in (1,2):
 for sa in (1,2):
  for ih in funcs(2,sh):
   for ia in funcs(2,sa):
    for accH in funcs(sh,2):
     for accA in funcs(sa,2):
      exists=False
      for mp in funcs(sh,sa):
        if all(mp[ih[e]]==ia[e] for e in range(2)) and \
           all(not accH[x] or accA[mp[x]] for x in range(sh)) and \
           mp[0]==0:  # op const 0 preserved iff map 0 = 0
            exists=True
      if exists:
        lawful+=1; chk(kerLE(ih,ia,2))
      if any(accH) and not any(accA):
        chk(not exists); blocked+=1
chk(lawful>0 and blocked>0,'witness')
# Candidate-map enumeration (fourth review R4-05; replaces a weak
# kerLE sanity check): every candidate transport map is enumerated
# and the global lawful predicate (interp + op over the WHOLE
# semantic domain + acceptance) must accept exactly the lawful
# maps and reject every violator.  Positive detection: lawful maps
# are accepted, and image-level conditions holding does not rescue
# a globally unlawful map.
def lawful_map(mp,ih,ia,opH,opA,accH,accA):
    return (all(mp[ih[e]]==ia[e] for e in range(len(ih))) and
            all(mp[opH[x][y]]==opA[mp[x]][mp[y]]
                for x in range(len(opH)) for y in range(len(opH))) and
            all(not accH[x] or accA[mp[x]] for x in range(len(accH))))
def image_conditions(ih,ia,opH,opA,accH,accA):
    # kernel inclusion + acceptance on the image + operation
    # preservation on the image (Lean image_conditions_insufficient
    # antecedents, R4-03 form)
    return (kerLE(ih,ia,len(ih)) and
            all(not accH[ih[e]] or accA[ia[e]] for e in range(len(ih))) and
            all(opH[ih[e1]][ih[e2]]!=ih[e3] or
                opA[ia[e1]][ia[e2]]==ia[e3]
                for e1 in range(len(ih)) for e2 in range(len(ih))
                for e3 in range(len(ih))))
# (a) Lean image fixture: KH Bool, interp const 0, op const 0,
# accept {1}; KA Unit, accept {}.  Image conditions hold, yet the
# sole candidate map is rejected globally (acceptance at the
# undenoted element 1).
ih,ia=(0,),(0,); opH=((0,0),(0,0)); opA=((0,),); accH,accA=(0,1),(0,)
chk(image_conditions(ih,ia,opH,opA,accH,accA),'witness')
rejected=accepted=0
for mp in funcs(2,1):
    chk(not lawful_map(mp,ih,ia,opH,opA,accH,accA))
    rejected+=1
chk((accepted,rejected)==(0,1),'witness')
# (b) Exactly one lawful map among four: interp forces mp[0]=0,
# acceptance forces mp[1]=1; the other three maps each violate
# interp, op, or acceptance and are all rejected.
opA2=((0,0),(0,0)); accA2=(0,1)
accepted=rejected=0
for mp in funcs(2,2):
    chk(lawful_map(mp,ih,ia,opH,opA2,accH,accA2)==(mp==(0,1)))
    if mp==(0,1): accepted+=1
    else: rejected+=1
chk((accepted,rejected)==(1,3),'witness')
# (c) Operation-only global violator: opH=max, opA const 0, all
# accepted, interp const 0.  Map (0,1) satisfies interp, acceptance,
# and image-level op preservation, but violates op at the undenoted
# pair (1,1); only (0,0) is lawful.
opH3=((0,1),(1,1)); accH3,accA3=(1,1),(1,1)
chk(image_conditions(ih,ia,opH3,opA2,accH3,accA3) and
    not lawful_map((0,1),ih,ia,opH3,opA2,accH3,accA3),'witness')
accepted=rejected=0
for mp in funcs(2,2):
    chk(lawful_map(mp,ih,ia,opH3,opA2,accH3,accA3)==(mp==(0,0)))
    if mp==(0,0): accepted+=1
    else: rejected+=1
chk((accepted,rejected)==(1,3),'witness')

# 5. Candidate 6 fence: manuscript round protocol not pinned in fetched text;
# controls check only the refinement-chain bound it would rest on:
# strictly refining partition chains on n labelled points have length <= n
# (block count strictly increases, bounded by n), exhaustive n<=4 pairs.
for n in (2,3,4):
  parts=list(partitions(n))
  for a in parts:
   for b in parts:
    if kerLE(a,b,n) and not kerLE(b,a,n):
        chk(len(set(a))>len(set(b)))
    # meet/join block counts bracket
    chk(len({(a[x],b[x]) for x in range(n)})>=max(len(set(a)),len(set(b))))
chk(meet_discrete(par,half,4),'sanity')

# 6. Rigid bridge finite: bijections Fin3->Fin3, rigid A (only id self-bijection after relabel?) check uniqueness implication form:
# if e2^-1 e1 = id then e1=e2 (all perms)
for e1 in itertools.permutations(range(3)):
 for e2 in itertools.permutations(range(3)):
    inv2=[0]*3
    for i,v in enumerate(e2): inv2[v]=i
    if all(inv2[e1[x]]==x for x in range(3)): chk(e1==e2)

# 7. Input insufficiency finite: same QA, KerLE differs over QB; misaligned observed pair same, KerLE differs
chk(any(kerLE(qa,qb1,3)!=kerLE(qa,qb2,3) for qa in funcs(3,2) for qb1 in funcs(3,2) for qb2 in funcs(3,2)),'witness')
found=False
for qa in funcs(3,2):
 for qb1 in funcs(3,2):
  for qb2 in funcs(3,2):
   for tau in itertools.permutations(range(3)):
    if tuple(qb2[tau[s]] for s in range(3))==qb1 and kerLE(qa,qb1,3)!=kerLE(qa,qb2,3): found=True
chk(found,'witness')

total=sum(counts.values())
print(f"controls_carrier_transport: {total} checks (finite-exhaustive {counts['finite-exhaustive']}, witness {counts['witness']}, sanity {counts['sanity']}) PASS")
