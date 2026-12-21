import CapStandard

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

/-- Boundary of the triangle on three given spatial vertices. -/
def delta (A B C : V) := arc A B ∪ arc A C ∪ arc B C

def moved (a b c u v : ℝ) := (1-u-v)*a + u*b + v*c
def cross (a b c d e f : ℝ) := (b-a)*(f-d)-(c-a)*(e-d)

theorem unique {a b c d e f u v x y : ℝ} (h : cross a b c d e f≠0)
    (p : moved a b c u v=moved a b c x y)
    (q : moved d e f u v=moved d e f x y) : u=x ∧ v=y := by
  unfold moved at p q
  have l : (u-x)*cross a b c d e f=0 := by
    unfold cross
    linear_combination (f-d)*p - (c-a)*q
  have m : (v-y)*cross a b c d e f=0 := by
    unfold cross
    linear_combination (b-a)*q - (e-d)*p
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_right h),
    sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right h)⟩

/-- Change any three vertex heights in a direction in which the
triangle projects nondegenerately. -/
theorem change (D : Axis) {a b c d e f : ℝ} (h : cross a b c d e f≠0)
    (g i j k l m : ℝ) :
    Iso (delta (D.turn.map (a,d,g)) (D.turn.map (b,e,i)) (D.turn.map (c,f,j)))
      (delta (D.turn.map (a,d,k)) (D.turn.map (b,e,l)) (D.turn.map (c,f,m))) := by
  let P : Rule := fun x y z t => ∃ u v, moved a b c u v=x ∧ moved d e f u v=y ∧
    moved g i j u v=z ∧ moved k l m u v=t
  have ok : Warp.Safe P := by
    rintro _ _ _ _ _ _ ⟨u,v,rfl,rfl,rfl,rfl⟩ ⟨s,t,p,q,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := unique h p q
    exact ⟨fun _ => le_rfl,fun v => False.elim (lt_irrefl _ v)⟩
  refine Wires.iso (d:=D) ((Wires.join (Wires.single ?_) (Wires.single ?_)).join
    (Wires.single ?_)) ok
  · intro t _ _;exact ⟨t,0,by simp [moved,blend]⟩
  · intro t _ _;exact ⟨0,t,by simp [moved,blend]⟩
  intro t _ _
  exact ⟨1-t,t,by simp [moved,blend]⟩

def unit := delta (0,0,0) (1,0,0) (0,0,1)

theorem reduce_along (h : area A B C≠0) (ne : A.1≠B.1) : Iso (delta A B C) unit := by
  obtain ⟨a,g,d⟩ := A
  obtain ⟨b,i,e⟩ := B
  obtain ⟨c,j,f⟩ := C
  have k : cross a b c d e f≠0 := by
    simp only [area] at h
    unfold cross;intro t;apply h;linarith
  have x : cross a b c 0 0 1≠0 := by simpa [cross,sub_eq_zero,ne_comm] using ne
  have t := change .Y k g i j 0 0 1
  have u := change .Z x d e f 0 1 0
  have v := change .X (show cross 0 0 1 0 1 0≠0 by norm_num [cross]) a b c 0 1 0
  have w := change .Z (show cross 0 1 0 0 0 1≠0 by norm_num [cross]) 0 1 0 0 0 1
  have q := change .Y (show cross 0 1 0 0 0 1≠0 by norm_num [cross]) 0 0 1 0 0 0
  exact t.trans (u.trans (v.trans (w.trans q)))

theorem to_unit (h : area A B C≠0) : Iso (delta A B C) unit := by
  by_cases g : A.1=B.1
  · have e : A.1≠C.1 := by intro k;apply h;simp [area,←g,←k]
    have v : area A C B≠0 := by unfold area at *;intro t;apply h;linarith
    rw [delta,union_comm (arc A B) (arc A C),show arc B C=arc C B from segment_symm ..]
    exact reduce_along v e
  exact reduce_along h g

end
end HardPetal.Petal.Fill
