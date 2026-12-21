import OrbitShield

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

abbrev Motion (m : ℕ) := Equiv.Perm (P m)
def act (d : P m) : Motion m := Equiv.equivCongr d.symm (Equiv.refl _)
def A (x : H m) := act (sm x)
def B (x : H m) := act (lg x)
theorem at_A (x : H m) (p : P m) (i : H m) : A x p i=p (sm x i) := rfl
theorem at_B (x : H m) (p : P m) (i : H m) : B x p i=p (lg x i) := rfl
theorem involA (h : 20≤m) (x : H m) (p : P m) : A x (A x p)=p := act_sm h x p
theorem involB (h : 20≤m) (x : H m) (p : P m) : B x (B x p)=p := act_lg h x p

theorem sm_mark (h : 20≤m) (x : H m) (p : P m) : mark x (A x p) ↔ mark x p := by
  obtain ⟨a,b,d,e⟩ := sm_rules h x
  simp only [mark,pair,Match,at_A,a,b,d,e,(sm_fixed h x).2.1]
  exact and_comm

theorem sm_three (h : 20≤m) (x : H m) (p : P m) : triple x (A x p) ↔ triple x p := by
  rw [triple,triple,sm_mark h]
  have u := sm_fixed h x
  simp only [pair,Match,at_A,u.1,u.2.1,u.2.2]

theorem lg_three (h : 20≤m) (x : H m) (p : P m) : triple x (B x p) ↔ triple x p := by
  obtain ⟨a,b,d,e⟩ := lg_rules h x
  obtain ⟨j,k,l⟩ := lg_fixed h x
  simp only [triple,mark,pair,Match,at_B,a,b,d,e,j,k,l]
  tauto

theorem sm_away (h : 20≤m) (e : i∉halo x) : sm x i=i := by
  apply sm_other h
  all_goals exact fun k => e (in_halo.mpr ⟨_,by decide,k⟩)
theorem lg_away (h : 20≤m) (e : i∉halo x) : lg x i=i := by
  apply lg_other h
  · exact fun k => e (mem_insert.mpr (.inl k))
  all_goals exact fun k => e (in_halo.mpr ⟨_,by decide,k⟩)

theorem kept (h : 20≤m) (g : far x y) (p : P m) : mark y (A x p) ↔ mark y p := by
  rw [←mem_room,←mem_room]
  exact iff_of_eq (samples y fun i k => by
    rw [at_A,sm_away h (disjoint_right.mp g (Series.inner y k))])

end
end PetalProbability.Orbit
