/-
Root for the vendored Wang substrate (OUR file, not Wang's).
Imports the
modules the Kwon formalization actually uses; their transitive closure
(35 modules) is what is vendored. See PROVENANCE.md.
-/
module

public import Erdos1002.GaussTransferAdjoint
public import Erdos1002.GaussTransferContraction
public import Erdos1002.GaussTransferCorrelation
public import Erdos1002.PsiMixing
public import Erdos1002.ContinuedFractionCylinderCounting
public import Erdos1002.CompoundPoisson
public import Erdos1002.ContinuousCompoundPoisson
public import Erdos1002.LevyContinuity
public import Erdos1002.GaussCylinderContraction
public import Erdos1002.GaussLebesgueTransfer
public import Erdos1002.PoissonFactorialConvergence
