import Global.Yang
import Joint.Chart

noncomputable section
namespace Orbit89

def weighted (d : Fin 5 → ℝ) : CPair.Form := fun i j =>
  if (i,j) ∈ YangOrbit.edges then (d (PairLift.block i) : ℂ)
  else if (j,i) ∈ YangOrbit.edges then -(d (PairLift.block j) : ℂ) else 0

end Orbit89
