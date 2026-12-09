import random,sys
mode=sys.argv[1]; seed=int(sys.argv[2]); T=int(sys.argv[3]); random.seed(seed)
out=[str(T)]
for _ in range(T):
    n=64
    a=[[0]*n for _ in range(n)]
    if mode=='cliqueminus':      # one big clique with 12 edges removed
        for i in range(n):
            for j in range(i+1,n): a[i][j]=a[j][i]=1
        P=[(i,j) for i in range(n) for j in range(i+1,n)]; random.shuffle(P)
        for i,j in P[:12]: a[i][j]=a[j][i]=0
    elif mode=='bridge':         # two cliques joined by 12 cross edges
        h=n//2
        for i in range(n):
            for j in range(i+1,n):
                if (i<h)==(j<h): a[i][j]=a[j][i]=1
        P=[(i,j) for i in range(h) for j in range(h,n)]; random.shuffle(P)
        for i,j in P[:12]: a[i][j]=a[j][i]=1
    else:                        # 12 edits all incident to one hub vertex
        cl=3; lab=[random.randrange(cl) for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                if lab[i]==lab[j]: a[i][j]=a[j][i]=1
        h=0; tgt=random.sample(range(1,n),12)
        for j in tgt: a[h][j]^=1; a[j][h]=a[h][j]
    out.append(str(n))
    for r in a: out.append(' '.join(map(str,r)))
print('\n'.join(out))
