import FlowStep

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem three {x i : H m} : i∈arc x (x▹4) ↔ i=x▹1 ∨ i=x▹2 ∨ i=x▹3 := by
  rw [in_arc,sub_at _ (by omega)]
  have k (j : ℕ) (v : j≤4) : (i-x).val=j ↔ i=x▹j := by
    constructor
    · intro e
      rw [←e,atN,Fin.ofNat_val_eq_self,add_sub_cancel]
    rintro rfl;exact sub_at _ (by omega)
  rw [←k _ (by decide),←k _ (by decide),←k _ (by decide)]
  omega

theorem outer (a : mark x p) : blank p (x▹1) (x▹5) (x▹3) := by
  refine blank_iff.mpr ⟨a.1,?_⟩
  have k {i j : H m} (t : Match p (x▹3) i j)
      (u : i∈(arc (x▹1) (x▹5)).erase (x▹3)) :
      j∈(arc (x▹1) (x▹5)).erase (x▹3) := by
    have s : x▹5=x▹1▹4 := (span x 1 4).symm
    rw [s,mem_erase,three,span,span,span] at u ⊢
    refine ⟨(mate_ne t).2.2.symm,?_⟩
    rcases u.2 with rfl|rfl|rfl
    · exact .inr (.inr (p.injective (pair_unique t a.2)))
    · exact (u.1 rfl).elim
    exact .inl (p.injective (pair_unique t (mate_flip a.2)))
  exact fun _ _ t => ⟨k t,k (mate_flip t)⟩

theorem inner (a : mark x p) : blank p (x▹2) (x▹4) (x▹3) := by
  refine blank_iff.mpr ⟨a.2,?_⟩
  have e : arc (x▹2) (x▹4)={x▹3} := by
    have u := one_arc (x▹2)
    simp only [step] at u;exact u
  rw [e];simp [Closed]

theorem actual (h : 20≤m) (a : mark x p) :
    Block.circleX (word p) (word ((sm x).trans p)) := by
  have e := short h x
  rw [sm,word_change e]
  exact ⟨_,_,_,_,by rw [length];exact frame e,
    by rw [step,step];exact colors (outer a) (inner a),rfl⟩

def stable (p : P m) := Block.Safe (word p)
def exit (p : P m) := clear p ∧ ¬stable p

theorem clear_of (h : stable p) : clear p := by
  apply (avoid_iff _).mp
  apply (gapFree_iff_noOrbitTMinus _).mpr
  intro u g z d
  have k := (Chords.recut_iff_orbit (valid p)).mpr g
  have l := tMinusAtHead_length d
  have v := k.length
  have y : Block.Safe u := Block.Safe.step h (Block.reach_recut k le_rfl) v
  have := y z (.step _ _ _ le_rfl (.tMinus d) (.refl _ (by omega)))
  omega

theorem loses (h : 20≤m) (e : clear p) (a : mark x p) (t : ¬clear ((sm x).trans p)) : exit p :=
  ⟨e,fun b => t (clear_of (Block.Safe.exchange (valid p) b (actual h a)).1)⟩

end
end PetalProbability.Flow
