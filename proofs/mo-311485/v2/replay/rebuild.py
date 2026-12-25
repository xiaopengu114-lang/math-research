"""Sequential, kernel-checked reconstruction in bounded batches."""
from pathlib import Path
import argparse,os,sys,subprocess,time,hashlib
a=argparse.ArgumentParser()
a.add_argument('--exe',required=True)
a.add_argument('--parts',required=True)
a.add_argument('--prefix',required=True)
a.add_argument('--base',required=True)
a.add_argument('--dest',required=True)
a.add_argument('--setup',required=True)
a.add_argument('--start',type=int,default=1)
a.add_argument('--end',type=int,default=0)
args=a.parse_args()
root=Path(args.dest).resolve()
root.mkdir(exist_ok=True,parents=True)
env=os.environ.copy()
env['LEAN_PATH']=str(root)+os.pathsep+env.get('LEAN_PATH','')
parts=Path(args.parts)
t0=time.monotonic()
count=int((parts/'count').read_text())
for i in range(args.start,(args.end or count)+1):
 mod=args.prefix+f'{i:03d}'
 imports=Path(args.base)
 if i>1:
  imports=root/(mod+'.imports')
  imports.write_text(args.prefix+f'{i-1:03d}\n',encoding='utf8')
 inp=parts/f'part{i:03d}.bin'
 dst=root/(mod+'.olean')
 print(f'{i}/{count} {mod} start',flush=True)
 start=time.monotonic()
 r=subprocess.run([args.exe,args.setup,str(imports),mod,str(inp),str(dst)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 out=r.stdout.decode('utf8','replace')
 print(out[:1500],flush=True)
 if r.returncode or not dst.is_file() or "PANIC" in out or "error:" in out:
  print('FAILED',mod,r.returncode,flush=True)
  sys.exit(1)
 print(f'{dst.name} {dst.stat().st_size} bytes {time.monotonic()-start:.1f} s, elapsed {time.monotonic()-t0:.1f} s',flush=True)
print('kernel checks completed',flush=True)
