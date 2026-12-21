import AlternatingChords
import HardPetal.Mirror

namespace HardPetal.MedJM
open Chords Block Omega Shield
variable {p q : Word} {N : ℕ}

theorem mirror_runs (hp : IsPetalWord p) : tests (compWord p) = tests p := by
  unfold tests
  rw [compWord_length]
  apply List.map_congr_left
  intro k _
  rw [←compWord_rotPos]
  have v := hp.rotPos k
  generalize rotPos k p=q at v ⊢
  match q with
  | [] | [_] => rfl
  | a::b::t =>
    simp only [edgeTest,compWord,List.map_cons]
    apply run_map
    intro x m
    have l := v.mem_lt (x:=a) (by simp)
    have u := v.mem_lt (x:=b) (by simp)
    have z := v.mem_lt (x:=x) (by simp [m])
    simp only [side,decide_eq_decide]
    omega

theorem Minimum.mirror (h : Minimum p) : Minimum (compWord p) := by
  refine ⟨h.1.compWord,fun q v t => ?_⟩
  obtain ⟨_,a⟩ := (same_iff h.1.compWord).mp t
  have g := compWord_reachableBounded_mp h.1.compWord a
  rw [compWord_compWord h.1] at g
  simpa using h.2 _ v.compWord (path_same h.1 g)

theorem no_bad_cover (hp : IsPetalWord p) (t : 1∉tests p) : OneCover p := by
  refine ⟨0,hp.2.1,?_⟩
  rintro a b q ⟨k,e⟩ r
  apply False.elim
  apply t
  exact List.mem_map.mpr ⟨k%p.length,List.mem_range.mpr (Nat.mod_lt _ hp.2.1),
    by rw [rotPos_mod,e,edgeTest,r]⟩

def RigidCosts (p : Word) (N : ℕ) : Prop :=
  ∃ x y, x≠y ∧ Threshold x p N (N+2) ∧ Rigid x ∧ OneRun (N+2) x p ∧
    Threshold y p N (N+4) ∧ Rigid y ∧
    (Minimum p → Exact x p.length 2 ∧ Exact y p.length 4)

theorem costs (hp : IsPetalWord p) (t : 1∉tests p) (l : p.length+8≤N) (o : N%2=1) :
    RigidCosts p N := by
  obtain ⟨x,y,n,a,r,c,b,s,_⟩ := both_safe hp (Shield.rigid hp t) (no_bad_cover hp t) l o
  exact ⟨x,y,n,a,r,c,b,s,fun h => ⟨a.exact h,b.exact h⟩⟩

theorem Alternating.targets {d : ℕ} (h : Alternating p d) (l : 2*d+1+8≤N) (o : N%2=1) :
    RigidCosts p N ∧ RigidCosts (compWord p) N ∧ (Minimum p → Minimum (compWord p)) :=
  ⟨costs h.valid h.no_bad (by rwa [h.size]) o,
    costs h.valid.compWord (by rw [mirror_runs h.valid];exact h.no_bad)
      (by rwa [compWord_length,h.size]) o, Minimum.mirror⟩

end HardPetal.MedJM
