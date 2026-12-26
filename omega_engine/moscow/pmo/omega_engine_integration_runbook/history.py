import subprocess as sp,csv,pathlib
def git(*args):return sp.check_output(['git',*args]).decode().strip()
def tree(ref,path):return {s.split('\t')[1]:s.split()[2] for s in git('ls-tree','-r',ref,'--',path).splitlines()}
with (pathlib.Path(__file__).resolve().parent/'historical-comparison.csv').open('w',newline='') as f:
 w=csv.writer(f);w.writerow('revision path original current same_path_same_blob changed old_only new_only'.split())
 for r,p in [('437be01e','atlas/ANA-006-COGOPS'),('7fb14a78','dag'),('794d711b','omega_engine/moscow/cogops'),('794d711b','omega_engine/moscow/govt'),('794d711b','omega_engine_government'),('b613f4c1','src/omega_engine'),('7ea534c1','code/rust'),('bddd1724','src/omega_engine_v0'),('661a3f5b','src/omega_engine_v0_runtime')]:
  a,b=tree(r,p),tree('HEAD',p);same=sum(h==b.get(k) for k,h in a.items())
  w.writerow([git('rev-parse',r),p,len(a),len(b),same,len(a.keys()&b.keys())-same,len(a.keys()-b.keys()),len(b.keys()-a.keys())])
