import AffineSmall

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

open MedJM Omega PetalSmall Warp Petal

theorem alternate {w : Word} (v : IsPetalWord w) :
    ReachableNonincreasing w [0] ∨
    ∃ n q, Legal q n ∧ q∈words (2*n) ∧ gapFree q=true ∧ q.length≤w.length ∧ Same w q := by
  by_cases j : w.length=1
  · rw [singleton v j]
    exact .inl (.refl _)
  have k := v.1
  obtain ⟨q,e,b⟩ := Sign.start (n:=2*(w.length/2)) v (by omega)
  have u := e.isPetalWord v
  have f := cyclicEq_length e
  by_cases g : HasModUnitGap q
  · obtain ⟨r,s,y,d⟩ := (orbit_admits_deletion_iff u (by omega)).mpr g
    have x := Sign.orbit_path u y
    have l : s.length+2=w.length := by
      obtain ⟨i,j,z,_,rfl⟩ := y
      have := orbitWord_length q i j z
      have := tMinusAtHead_length d
      omega
    have h : ReachableNonincreasing w s :=
      .step (.cyclic e) f.ge (x.trans (.step (.tMinus d) (by
        have := tMinusAtHead_length d;omega) (.refl _)))
    have m := h.bounded le_rfl
    rcases alternate (m.preserves_isPetalWord v) with p|⟨n,p,k,t,o,a,r⟩
    · exact .inl (h.trans p)
    exact .inr ⟨_,_,k,t,o,by omega,.trans _ _ _ (path_same v m) r⟩
  exact .inr ⟨_,_,⟨u,by omega,by unfold Angular.N;omega⟩,b,(gapFree_iff u).mpr g,f.ge,
    .rel _ _ ⟨v,.cyclic e⟩⟩
termination_by w.length
decreasing_by omega

variable [Fact (Nat.Prime p)]

theorem fails (t : base p d e=true) (l : 0<d) : ¬distinguish (F p) d e [0] := by
  have v : IsPetalWord [0,1,2] := (isPetalWordB_true_iff _).mp (by decide)
  have m := Petal.sound (no_short_nontrivial v (by decide))
  rw [←equivalent m]
  exact rejected ⟨v,by decide,rfl⟩ l t

theorem small_reduction (v : IsPetalWord w) (t : w.length≤7) (e : Iso (curve w) (curve [0])) :
    ReachableNonincreasing w [0] := by
  rcases alternate v with h|⟨n,q,k,o,b,g,s⟩
  · exact h
  have x := (Petal.sound s).symm.trans e
  have h := k.width
  unfold Angular.N at h
  have a := simple
  simp only [Bool.and_eq_true] at a
  rcases diverse_short k (by omega) o b with z|z|z
  · exact (fails a.1.1.1 (by decide) ((equivalent x).mp z)).elim
  · exact (fails a.1.1.2 (by decide) ((equivalent x).mp z)).elim
  exact (fails a.1.2 (by decide) ((equivalent x).mp z)).elim

theorem small_geometric (w : Word) (v : IsPetalWord w) (t : w.length≤7)
    (e : Iso (Board.diagram w) (Board.diagram [0])) : Same w [0] :=
  path_same v ((small_reduction v t ((same_type v Board.least_one.1).mpr e)).bounded le_rfl)

end
end HardPetal.AffineTest
