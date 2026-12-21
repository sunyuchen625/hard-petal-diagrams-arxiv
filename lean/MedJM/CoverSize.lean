import TrailCover
import ChanceLimit
import SampleWord

namespace PetalProbability.Events
open HardPetal Chords Block Omega MedJM PetalumaBridge Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal.Trail Space Petal
variable {p : Sample m}

def h (p : Sample m) := coverNumber _ (word_valid p)

theorem least_h (p : Sample m) :
    IsLeast {n | ∃ s, VertexCover (word p) s ∧ s.card=n} (h p) :=
  cover_least _

theorem h_one (p : Sample m) : h p=1 ↔ H p := cover_one _

theorem max_h (p : Sample m) (a : ¬Chance.stray p.val.symm) (b : ¬Chance.overlap p.val.symm) :
    h p=max 1 (Chance.X p.val.symm+Chance.Y p.val.symm) := by
  obtain ⟨⟨v,u,x⟩,z⟩ := Chance.size_cover a b
  have ok (w : Word) : Chance.ok p.val.symm w ↔
      Shield.below (word p) w ∧ 0<w.length ∧ Shield.covers (word p) w := by
    simp [Chance.ok,Shield.below,word,toWord_length]
  refine le_antisymm ((size_least (word_valid p)).2
    ⟨v,((ok v).mp u).1,((ok v).mp u).2.1,((ok v).mp u).2.2,x⟩) ?_
  obtain ⟨t,l,g,e,j⟩ := (size_least (word_valid p)).1
  exact (z t ((ok t).mpr ⟨l,g,e⟩)).trans j.le

theorem all_stable_positive (m : ℕ) : 0<prob (m:=m) D := by
  obtain ⟨x,e⟩ := PetalProbability.Sample.of_word (m:=m) (linearWord_isPetalWord (m+2))
    (by simp;omega) (by rw [getElem!_pos _ _ (by simp),linearWord_getElem];simp)
  have z : D x := r_d (by rw [R,e];exact theorem12_rigid _ (by omega))
  have l : 0<(univ.filter (D (m:=m))).card :=
    Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,z⟩⟩
  have a : 0<Fintype.card (Sample m) := Fintype.card_pos_iff.mpr ⟨x⟩
  exact div_pos (by exact_mod_cast l) (by exact_mod_cast a)

def noDescent (p : Sample m) :=
  ∀ q, ∀ t : Path (word p) q, t.peak≤2*m+5 → 2*m+5≤q.length

theorem d_path (p : Sample m) : D p ↔ noDescent p := by
  unfold D Safe noDescent
  rw [word_length]
  constructor
  · exact fun f q t l => f q (t.bounded.mono l)
  intro f q g
  obtain ⟨t,l⟩ := bounded_iff.mp g
  exact f q t l

theorem conditional_h :
    (∀ m, 0<prob (m:=m) noDescent) ∧
    Chance.decays (fun m => prob (m:=m) (fun p => noDescent p ∧ h p=1) /
      prob (m:=m) noDescent) (2/Real.exp 1) := by
  have e (m : ℕ) : prob (m:=m) noDescent=prob (m:=m) D :=
    prob_congr fun q => (d_path q).symm
  have a (m : ℕ) : prob (m:=m) (fun p => noDescent p ∧ h p=1)=
      prob (m:=m) (fun p => D p ∧ H p) :=
    prob_congr fun q => and_congr (d_path q).symm (h_one q)
  simp only [e,a]
  exact ⟨all_stable_positive,Chance.cover_limit⟩
end
end PetalProbability.Events
