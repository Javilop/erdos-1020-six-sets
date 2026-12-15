"""Pruebas negativas. Nunca se modifica el certificado de entrada."""
from criterio import leer
import sys,gzip,subprocess,tempfile
from pathlib import Path
def controles(r,programa,certificado=None):
    gz=Path(certificado or 'k4r%d.txt.gz'%r)
    with gzip.open(gz,'rt')as f:
        cab=f.readline();fila=f.readline();resto=f.read()
    datos=cab.split();datos[4]=str(int(datos[3])*100)
    alta=' '.join(datos)+'\n'
    u=fila.split();u[0]='0';nula=' '.join(u)+'\n'
    tests={'margen':alta+fila+resto,'peso':cab+nula+resto,'índice':cab+'1 1 0 987654321\n',
           'lado':cab+'1 6 0 0 0 0\n','tipo':cab+'1 7 0 0\n','corte':cab+fila}
    for clave,txt in tests.items():
        with tempfile.TemporaryDirectory()as d:
            ruta=Path(d)/'copia.gz'
            with gzip.open(ruta,'wt')as arc:arc.write(txt)
            try:leer(ruta,r,False)
            except ValueError:pass
            else:raise AssertionError(clave)
            z=subprocess.run([programa,str(r)],input=txt,text=True,capture_output=True)
            if z.returncode!=1 or 'fila rechazada' not in z.stderr:raise AssertionError((clave,z))
            print(r,clave,'rechazada por ambos')
if __name__=='__main__':controles(int(sys.argv[1]),sys.argv[2]if len(sys.argv)>2 else './elementos',sys.argv[3]if len(sys.argv)>3 else None)
