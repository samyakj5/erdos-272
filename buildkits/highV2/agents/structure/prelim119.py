"""Second minimum threshold >=12 on boards 80..119."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from age import *
from strong import Q,second
Q[12]=78
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    for n in range(80,120):
        assert second(n,12,78),n
    print('Passed 40 second threshold tests at 12.')
