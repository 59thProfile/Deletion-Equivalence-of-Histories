# Check the mixed-magnitude counterexample for the saturating-counter rule (L=0,U=2,init=1).
import itertools
L,U,init=0,2,1
def run(h,K):
    c=init
    for l in h:
        if l in K:
            v=l[1]
            c=min(c+v,U) if v>0 else max(c+v,L)
    return c
def eq(h1,h2):
    labs=set(h1)
    return all(run(h1,set(K))==run(h2,set(K)) for r in range(len(labs)+1) for K in itertools.combinations(labs,r))
P1=('p',1);P2=('p',2);M1=('m',-1)
print("[-1,+2,+1] ~ [+1,-1,+2]:",eq([M1,P2,P1],[P1,M1,P2]))
print("[+1,+2,-1] ~ [+2,+1,-1]:",eq([P1,P2,M1],[P2,P1,M1]))
print("[+1,+2,-1] ~ [+2,-1,+1]:",eq([P1,P2,M1],[P2,M1,P1]))
