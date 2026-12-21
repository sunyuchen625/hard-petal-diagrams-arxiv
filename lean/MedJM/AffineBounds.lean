import AffineShorten

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

open PetalSmall MedJM Petal Warp

def Lower (w : Word) (n : ℕ) :=
  ∀ q : Word, IsPetalWord q → Iso (curve w) (curve q) → n≤q.length

variable [Fact (Nat.Prime p)]

theorem denied (t : deny p d e n=true) (r : 0<d) (f : Legal w n)
    (h : w∈words (2*n)) (g : gapFree w=true) : ¬distinguish (F p) d e w := by
  have u := ((List.permutations_perm_permutations' ((List.range (2*n)).map (·+1))).map
    (0::·)).mem_iff.mp h
  exact rejected f r (List.all_eq_true.mp t _ (List.mem_filter.mpr ⟨u,g⟩))

theorem generic (r : 0<d) (l : n≤9) (x : distinguish (F p) d e w)
    (t : base p d e=true) (u : 5<n → deny p d e 2=true) (b : 7<n → deny p d e 3=true) :
    Lower w n := by
  intro q h y
  by_contra! a
  have k := (equivalent y).mp x
  rcases alternate h with j|⟨m,z,f,g,o,s,c⟩
  · exact fails t r ((equivalent (Petal.path h (j.bounded le_rfl)).1).mp k)
  have v := f.valid
  have w := f.width
  unfold Angular.N at w
  have t' := (equivalent (Petal.sound c)).mp k
  by_cases i : z.length<5
  · exact fails t r ((equivalent (Petal.sound (no_short_nontrivial v i))).mp t')
  rcases (show m=2 ∨ m=3 by omega) with rfl|rfl
  · exact denied (u (by omega)) r f g o t'
  exact denied (b (by omega)) r f g o t'

theorem lower5 (x : distinguish (F 3) 2 1 w) : Lower w 5 := by
  have v := simple
  simp only [Bool.and_eq_true] at v
  exact generic (by decide) (by decide) x v.1.1.1 (by omega) (by omega)

theorem lower7 (x : distinguish (F 5) 2 1 w) : Lower w 7 := by
  have v := simple
  have u := short
  simp only [Bool.and_eq_true] at v u
  exact generic (by decide) (by decide) x v.1.1.2 (fun _ => u.1) (by omega)

theorem lower9 (x : distinguish (F 29) 14 7 w) : Lower w 9 := by
  have v := simple
  have u := short
  simp only [Bool.and_eq_true] at v u
  exact generic (by decide) (by decide) x v.2 (fun _ => u.2) (fun _ => middle)

theorem to_peak (h : Exact w n e) (l : Lower w n) : ExactPeak w n e := by
  obtain ⟨u,_,t,a⟩ := h.attains
  have k := (Petal.path h.1 a).1
  have j := a.preserves_isPetalWord h.1
  have m : Minimal u := ⟨j,fun q v r => t ▸ l q v (k.trans r)⟩
  have z := Board.to_excess h (minimal_iff.mp m) t ((same_type h.1 j).mp k)
  exact ⟨h.1,l,⟨u,m,k,t⟩,by simpa only [minimal_iff] using z.2.2.2⟩

end
end HardPetal.AffineTest
