

cd Solver

del *.o
NMAKE -f makeJSol_cplex

cd ..

cd QBPSolver

del *.o

NMAKE -f makeQBPS_cplex

cd ..

cd Yasol


del *.o

NMAKE -f makeYasol_CPLEX

move Yasol_CPLEX.exe ../bin/Yasol_CPLEX.exe

cd ..
