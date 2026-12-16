from boost import *
import inspect
def change(tag):
 src=inspect.getsource(e.solve_interval_n2)
 src=src.replace('if ci is None:\n                    return None','if ci is None:\n                    print("failed cell",w_lo,w_hi,r,sm_i,dc_i,flush=True)\n                    return None').replace('        else:\n            return None\n    ov_cell','        else:\n            print("failed cell",w_lo,w_hi,r,sm_m,dc_m,flush=True)\n            return None\n    ov_cell')
 if tag=='long':
  src=src.replace('range(18)','range(65)').replace('mpad=0.05','mpad=0.005').replace('range(7):','range(11):').replace('range(8):','range(11):').replace('cur_mpad = 0.04','cur_mpad = 0.005').replace('stall_steps >= 3','stall_steps >= 10')
 if tag=='slow':
  src=src.replace('if not sim_ok:', 'if False:').replace('range(18)','range(80)').replace('range(8):','range(11):').replace('stall_steps >= 3','stall_steps >= 10')
 exec(compile(src,'scratch','exec'),e.__dict__)
if __name__=='__main__':
 change(sys.argv[1])
 run((20,(),F('625.6'),F(775),F(745),True,int(sys.argv[2]),int(sys.argv[3])))
