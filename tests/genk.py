import random, sys
seed=int(sys.argv[1]); T=int(sys.argv[2]); n=int(sys.argv[3]); q=int(sys.argv[4])
random.seed(seed)
out=[str(T)]
for _ in range(T):
    lab=[random.randrange(max(2,n//8)) for _ in range(n)]
    a=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if lab[i]==lab[j]: a[i][j]=a[j][i]=1
    P=[(i,j) for i in range(n) for j in range(i+1,n)]
    random.shuffle(P)
    for i,j in P[:q]: a[i][j]^=1; a[j][i]=a[i][j]
    out.append(str(n))
    for r in a: out.append(' '.join(map(str,r)))
print('\n'.join(out))
