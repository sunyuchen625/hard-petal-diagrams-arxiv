import TintWitness
import GridConclusions

namespace HardPetal.Tint
open MedJM Omega PetalSmall
variable {p q : Word} {d : Dye} {n : ℕ}

theorem bound {p : Word} (u : below d n=true) (l : n≤9) (h : IsPetalWord p)
    (z : Detect d p) : n≤p.length := by
  by_contra! y
  by_cases k : p.length=1
  · rw [singleton h k] at z
    simp only [below,Bool.and_eq_true] at u
    exact z.elim (ruledOut rfl u.1.1) (ruledOut rfl u.1.2)
  have o := h.1
  obtain ⟨q,r,b⟩ := Sign.start (n:=p.length-1) h (by omega)
  have v := r.isPetalWord h
  have j := cyclicEq_length r
  have a := (step h (.cyclic r)).mp z
  have g : HasModUnitGap q := by
    by_contra e
    exact below_spec u (by omega) b ((gapFree_iff v).mpr e) (by omega) v.1 a
  obtain ⟨t,s,f,k⟩ := (orbit_admits_deletion_iff v (by omega)).mpr g
  have w := (Sign.orbit_path v f).bounded le_rfl
  have d' := w.preserves_isPetalWord v
  have i := (step d' (.tMinus k)).mp ((invariant (path_same v w)).mp a)
  have e := bound u l (d'.tMinusAtHead k) i
  obtain ⟨x,y,j',_,rfl⟩ := f
  have := orbitWord_length q x y j'
  have := tMinusAtHead_length k
  omega
termination_by p.length
decreasing_by
  obtain ⟨x,y,j',_,rfl⟩ := f
  have := orbitWord_length q x y j'
  have := tMinusAtHead_length k
  omega

theorem limit (u : below d n=true) (l : n≤9) (z : Detect d p)
    (h : IsPetalWord q) (t : Same p q) : n≤q.length :=
  bound u l h ((invariant t).mp z)

theorem target_minimal : Minimum FigureEight.target :=
  ⟨(isPetalWordB_true_iff _).mp (by decide +kernel),fun _ h t => limit belowEight (by decide) figure h t⟩

end HardPetal.Tint
#print axioms HardPetal.Tint.bound
#print axioms HardPetal.Tint.target_minimal
