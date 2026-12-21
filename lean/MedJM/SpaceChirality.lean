import SpaceManuscript

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}


def FirstCost (w : Word) (e : ℕ) := ∀ B,
  (∃ q : Word, ReachableBounded B w q ∧ q.length<w.length) ↔ w.length+e≤B

theorem cost_of_descent {m H : ℕ} (s : Descent w N H m) (j : H=N+e) :
    FirstCost w e := by
  intro B
  rw [s.2.1,←j]
  exact s.2.2.2.1 B

theorem FirstCost.reflect (g : IsPetalWord w) (f : FirstCost w e) :
    FirstCost (compWord w) e := by
  intro B
  rw [compWord_length,←f]
  constructor
  · rintro ⟨q,p,t⟩
    have m := compWord_reachableBounded_mp g.compWord p
    rw [compWord_compWord g] at m
    exact ⟨_,m,by simpa using t⟩
  rintro ⟨q,p,t⟩
  exact ⟨_,compWord_reachableBounded_mp g p,by simpa using t⟩

theorem chiral {k : ℕ} (h : 2≤k) :
    let x := linearWord (2*k)
    let y := linearWord (2*k+1)
    Spherical (curve x) (Torus.target (2*k+1) true) ∧
    Spherical (curve (compWord y)) (Torus.target (2*k+1) true) ∧
    Spherical (curve y) (Torus.target (2*k+1) false) ∧
    Spherical (curve (compWord x)) (Torus.target (2*k+1) false) ∧
    FirstCost x 4 ∧ FirstCost (compWord y) 2 ∧
    FirstCost y 2 ∧ FirstCost (compWord x) 4 := by
  have g : 1≤k := by omega
  obtain ⟨a,b,u,v⟩ := torus k g
  obtain ⟨i,j,_⟩ := Petal.torus g
  have transfer {w u : Word} {A : Set V} (p : related w u) (t : Spherical (curve u) A)
      (m : Iso (curve u) A) : Spherical (curve w) A := by
    obtain ⟨f⟩ := m.identify
    let _ := isCompact_iff_compactSpace.mp (compact u)
    exact Spherical.trans p t (compact _) (compact _) (isCompact_iff_compactSpace.mpr f.compactSpace)
  have p := cost_of_descent (e:=4) (theorem12_plus h) (by omega)
  have q := cost_of_descent (e:=2) (theorem12_minus g) (by omega)
  exact ⟨a,transfer v a i,b,transfer u b j,p,q.reflect (linearWord_isPetalWord _),
    q,p.reflect (linearWord_isPetalWord _)⟩

theorem doubling_values :
    Values (linearWord 3) 7 2 ∧ Values (linearWord 4) 9 4 ∧
    Values (linearWord 5) 11 2 ∧ Values (linearWord 6) 13 4 ∧
    Values (linearWord 7) 15 2 := by
  obtain ⟨a,b,c,d,t⟩ := doubling
  exact ⟨values_of_size a rfl,values_of_size b rfl,values_of_size c rfl,
    values_of_size d rfl,values_of_size t rfl⟩

theorem doubling_positive (n : ℕ) (h : 3≤n) :
    petalNumber _ (presented (linearWord_isPetalWord n))<2*n+1 ∧
    ¬reaches (linearWord n) (2*n+1) ∧
    ∀ r : ReducibleToMinimum (linearWord n), 2≤excess _ r := by
  have k := theorem12.2.2.1 n h
  have s := linearWord_isPetalWord n
  have g := minimal_length (presented s) s (related.refl _)
  have j := (minimum (presented s)).1.2
    (show (linearWord n).length∈sizes (curve (linearWord n)) from ⟨_,s,related.refl _,rfl⟩)
  rw [←linearWord_length]
  exact ⟨lt_of_le_of_ne j (fun e => k.1 (g.mpr e.symm)),k.2,fun r => (positive_value s r).mp k⟩

end
end HardPetal.Space
