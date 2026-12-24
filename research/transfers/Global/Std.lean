import Global.Yang

noncomputable section
namespace YangOrbit

def std : CPair.Form := fun i j =>
  if (i,j) ∈ edges then (3:ℂ)/5 else if (j,i) ∈ edges then -(3:ℂ)/5 else 0

end YangOrbit
