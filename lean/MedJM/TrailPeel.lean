import TrailBlock

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Chords Block Omega
variable {z : ℕ}

/-- Undo the last substitution using exactly two insertions. Later
substitutions in the reduction may of course use more. -/
def Peel (p q : Word) : Prop :=
  ∃ r : Word, r.length<p.length ∧
    ∃ t : Path p r, t.ordinary ∧ t.peak≤p.length+4 ∧ t.inserts=2 ∧
      Plain (p.length+4) r q

theorem Peel.follow (a : Peel p q) (b : Plain (p.length+4) q r) : Peel p r := by
  obtain ⟨w,g,t,o,f,k,d⟩ := a
  exact ⟨w,g,t,o,f,k,d.trans b⟩

theorem Peel.plain (a : Peel p q) : Plain (p.length+4) p q := by
  obtain ⟨w,g,t,o,f,k,d⟩ := a
  exact (t.plain o f).trans d

theorem choose_pair {j : ℕ} (h : j<8) (e : j%2=0) :
    ∃ w ops, certified w ops ∧ (ops.map letter).count .add=2 ∧ w.length=9+j := by
  have : j=0 ∨ j=2 ∨ j=4 ∨ j=6 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨_,_,nine,rfl,rfl⟩
  · exact ⟨_,_,eleven,rfl,rfl⟩
  · exact ⟨_,_,thirteen,rfl,rfl⟩
  · exact ⟨_,_,fifteen,rfl,rfl⟩

theorem peel_block {ops : List Shield.Op} (h : certified p ops)
    (two : (ops.map letter).count .add=2)
    (hq : IsPetalWord q) (c : covers q (z::v)) (b : below q (z::v)) :
    ∃ w : Word, IsPetalWord w ∧ w.length=q.length+p.length-1 ∧
      covers w (v.map (shift z p.length)) ∧ below w (v.map (shift z p.length)) ∧
      Peel w q := by
  have hp : valid p := (Bool.and_eq_true _ _).mp h |>.1
  have hz := b z (by simp)
  obtain ⟨l,r,rfl,_,_⟩ := circle hq hz
  have cut0 : CyclicEq (l++z::r) (z::(r++l)) := swapCut l (z::r)
  have h0 := cut_petal hq cut0
  let w := surround z (r++l) p
  have len : w.length=(l++z::r).length+p.length-1 := by
    simp [w];omega
  have big := size hp
  refine ⟨w,whole (word hp) h0,len,cover_step hp h0 (c.cut cut0),?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := b x (by simp [hx])
    unfold shift
    split <;> omega
  · obtain ⟨s,g,t⟩ := lift_block h h0
    refine ⟨_,?_,s,?_,g,?_,cut (cyclicEq_symm cut0) ?_⟩
    · rw [←cyclicEq_length cut0];omega
    · intro y a
      have : y.1 ∈ s.steps.map Prod.fst := List.mem_map_of_mem a
      rw [t] at this
      obtain ⟨op,_,k⟩ := List.mem_map.mp this
      rw [←k]
      cases op <;> simp [letter]
    · exact (congrArg (List.count Op.add) t).trans two
    rw [←cyclicEq_length cut0]
    omega


end HardPetal.Trail
