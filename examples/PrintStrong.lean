import Strong

open Filter Asymptotics in
example :
    (fun N ↦ (Erdos272.maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) :=
  Erdos272.erdos_272.variants.szabo_strong

#check Erdos272.erdos_272.variants.szabo_strong
#print axioms Erdos272.erdos_272.variants.szabo_strong
