import csv,sys,collections,statistics
def scores(path):
 d=collections.defaultdict(lambda:collections.defaultdict(list))
 for x in csv.DictReader(open(path)):
    d[(x['step'],x['order'])][x['task']].append((int(x['nodes']),int(x['ns'])))
 out={}
 for k,b in d.items():
    out[k]=([sum(statistics.mean(x[i] for x in rows) for rows in b.values()) for i in [0,1]])
 return {k:[v[i]/out['0','0'][i] for i in [0,1]] for k,v in out.items()}
if __name__=='__main__':
 tables=list(map(scores,sys.argv[1:]))
 for k in sorted(tables[0],key=lambda k:sum(x[k][1] for x in tables)):
    print('-'.join(k),*[round(y,3) for x in tables for y in x[k]])
