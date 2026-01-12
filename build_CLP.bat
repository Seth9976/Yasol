cd Solver
del *.o
NMAKE -f makeJSol_clp
cd ..

cd QBPSolver
del *.o
NMAKE -f makeQBPS_clp
cd ..

cd Yasol

del *.o
NMAKE -f makeYasol_CLP

move Yasol_clp.exe ../bin/Yasol_CLP.exe

cd ..
