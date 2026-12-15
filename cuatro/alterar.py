"""Cambios deliberados en copias temporales. Ejecutar tras compilar el verificador."""
from pathlib import Path
import tempfile,subprocess,gzip,sys
def prueba(mode,src,control,exe):
    with gzip.open(src,'rt')as f:
        header=f.readline().split();row=f.readline().split();rest=f.read()
    def change(vec,i,n):
        return [*vec[:i],str(n),*vec[i+1:]]
    def data(c=header,w=row,b=rest):return ' '.join(c)+'\n'+' '.join(w)+'\n'+b
    checks={'premio':data(change(header,6,0)),'rama':data(change(header,9,0)),
            'índice':data(w=change(row,2,9000000)),'peso':data(w=change(row,0,0)),
            'tipo':data(w=change(row,1,90909)),'corte':data(b=''),
            'orientación':data(w=['1','0','0',row[2]],b='1 6 0 0 0 0\n')}
    for name,p in checks.items():
        with tempfile.TemporaryDirectory()as d:
            fn=Path(d)/'negativo.gz'
            fn.write_bytes(gzip.compress(p.encode(),compresslevel=1))
            try:control(fn,mode,False)
            except (AssertionError,ValueError,IndexError,KeyError):pass
            else:raise RuntimeError('Fallo en Python '+name)
            proc=subprocess.run([exe,mode],input=p.encode(),capture_output=True,timeout=45)
            if proc.returncode!=1:raise RuntimeError('Fallo en C++ '+name)
            print(mode,name,'rechazado por ambos')
if __name__=='__main__':
    from segundo import verify,cases,nombre
    if not __debug__:raise SystemExit('No usar -O')
    for s in cases:prueba(s,nombre(s),verify,sys.argv[1]if len(sys.argv)>1 else './segundo')
