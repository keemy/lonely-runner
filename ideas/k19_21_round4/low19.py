"""Test what it would take to clear (5,15) on the first troublesome small-tail layer."""
from cell import *
def test(d):
    cell(19,F('535.9'),F(537),F('535.9'),F('.915'),F('.95'),5,15,d,tail=(3,F('.005')))
if __name__=='__main__':
    os.environ['DIGITS']='1'
    with ProcessPoolExecutor(max_workers=2,initializer=tune,initargs=(10,)) as ex:
        list(ex.map(test,[1199,1009,889,799]))
