import random, sys
seed=int(sys.argv[1]); T=int(sys.argv[2]); nlo=int(sys.argv[3]); nhi=int(sys.argv[4])
p=float(sys.argv[5]) if len(sys.argv)>5 else 0.5
random.seed(seed)
out=[str(T)]
for _ in range(T):
    n=random.randint(nlo,nhi)
    a=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if random.random()<p: a[i][j]=a[j][i]=1
    out.append(str(n))
    for r in a: out.append(' '.join(map(str,r)))
print('\n'.join(out))
