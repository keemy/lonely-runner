import sys
sys.argv=['x','/dev/null']+sys.argv[1:4]+['0']
exec(open('R22_rcf_proto.py').read().split("lines=[l for l")[0])
for mode in (0,1,2):
    st=[0,0,0]; dfs(rem0-1,A[1],set(),st,mode)
    print(f"n={n} p={p} mode={mode} nodes={st[0]} covers(with 1)={st[1]} skips={st[2]}")
