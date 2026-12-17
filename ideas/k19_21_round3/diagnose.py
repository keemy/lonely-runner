"""Print the individual blocking cell when combined groups split. Override only requested caps."""
import inspect,sys
from boost_retry import e,run,F
def config(new):
    old=e.build_n2_caps
    def patched(n,r):
        caps,active=old(n,r)
        for key,val in new.items():caps[key]=val
        return caps,[(x,y,caps[x,y]) for x,y,z in active]
    e.build_n2_caps=patched
    src=inspect.getsource(e.solve_interval_n2)
    src=src.replace('if ci is None:\n                    return None','if ci is None:\n                    print("block",w_lo,w_hi,r,n-sm_i,dc_i,extended_budget,flush=True)\n                    return None').replace('        else:\n            return None\n    ov_cell','        else:\n            print("block",w_lo,w_hi,r,n-sm_m,dc_m,extended_budget,flush=True)\n            return None\n    ov_cell')
    exec(compile(src,'trace','exec'),e.__dict__)
if __name__=='__main__':
    new={(int(r),int(a)):int(d) for r,a,d in [z.split(',') for z in sys.argv[1:]]}
    config(new)
    print(new)
    run((20,(),F('624.75'),F(775),F(745),True,10,1))
