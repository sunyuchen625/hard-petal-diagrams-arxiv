import AngularWindow

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

def visit (n i : ℕ) := slot n (i/2) + i%2
theorem outgoing (n k : ℕ) : visit n (2*k)=slot n k := by
  simp [visit]
theorem incoming (n k : ℕ) : visit n (2*k+1)=slot n k+1 := by
  rw [visit,show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega]

theorem away_zero (p : x∈beam n i) : x≠0 := by
  obtain ⟨t,g,rfl⟩ := p
  exact smul_ne_zero g.ne' (nonzero n i)

theorem sheet (h : 1≤n) (l : i<L n) (p : x∈beam n i) (t : ‖x‖<1/4) (y : Board.Labels) :
    point n x (y (visit n i))∈display n y := by
  obtain ⟨a,e,rfl⟩ := p
  obtain ⟨k,g,rfl|rfl⟩ := parity l
  · have d : 0<size n k := by linarith [large n k]
    let r := a/size n k
    have u : a • dir n (2*k)=ray n (slot n k) r 0 := by
      change _=r • tip n _ 0
      rw [(rim g).1,smul_smul,div_mul_cancel₀ _ d.ne']
    rw [outgoing,display]
    have m := near_ray h (inside n k) _ _ (u ▸ t)
    apply mem_iUnion₂.mpr
    refine ⟨_,inside n k,(on_petal ..).mpr ⟨r,0,
      ⟨(div_pos e d).le,m.le,le_rfl,zero_le_one,.inl rfl⟩,?_,?_⟩⟩
    · rw [at_point,u]
    simp [point,Vertical.blend]
  have d : 0<size n k := by linarith [large n k]
  let r := a/size n k
  have u : a • dir n (2*k+1)=ray n (slot n k) r 1 := by
    change _=r • tip n _ 1
    rw [(rim g).2,smul_smul,div_mul_cancel₀ _ d.ne']
  rw [incoming,display]
  have m := near_ray h (inside n k) _ _ (u ▸ t)
  apply mem_iUnion₂.mpr
  refine ⟨_,inside n k,(on_petal ..).mpr ⟨r,1,
    ⟨(div_pos e d).le,m.le,zero_le_one,le_rfl,.inr (.inr rfl)⟩,?_,?_⟩⟩
  · rw [at_point,u]
  simp [point,Vertical.blend]

theorem Legal.height (f : Legal w n) (l : i<L n) (s : p∈band n b) (a : proj n p∈beam n i) :
    (p∈Flat.up (curve w) ↔ level w (visit n i)<b) ∧
    (p∈down (curve w) ↔ ¬level w (visit n i)<b) := by
  let q := point n (proj n p) (Board.heights w (visit n i))
  have t : q∈curve w := by rw [f.real];exact sheet f.depth l a s.1 _
  have e : proj n p=proj n q := (at_point ..).symm
  have d (r) (k : r∈curve w) (g : aligned p r) : r=q :=
    f.simple r k q t (((align n).mp g).symm.trans e) (by rw [←(align n).mp g];exact away_zero a)
  have z := compare s (level w (visit n i))
  rw [Flat.top,low,←z.2,←z.1]
  exact ⟨⟨fun g => g q t ((align n).mpr e),fun g r k h => by rw [d r k h];exact g⟩,
    ⟨fun g => g q t ((align n).mpr e),fun g r k h => by rw [d r k h];exact g⟩⟩

end
end HardPetal.Angular
