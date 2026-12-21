import CapDelta

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open PetalProjection

/-- A one-petal diagram is a simple polygon with a triangulated
interior. The root is a boundary edge, and the other side of the
boundary must contain a vertex outside this edge. -/
def Loop (K : Set V) := ∃ A B U D, Cap A B U D ∧ U≠arc A B ∧ K=arc A B∪U

theorem tri_edge (A B C : V) : arc A B⊆convexTri A B C := by
  intro x s
  rw [arc,segment_eq_image] at s
  obtain ⟨r,⟨l,u⟩,rfl⟩ := s
  exact ⟨1-r,r,0,sub_nonneg.mpr u,l,le_rfl,by ring,by simp⟩

theorem common (f : area A B C≠0) {x : V} (a : x∈arc A B) (b : x∈arc A C) : x=A := by
  obtain ⟨p,u,l⟩ := A
  obtain ⟨q,v,m⟩ := B
  obtain ⟨s,w,j⟩ := C
  obtain ⟨t,_,_,rfl⟩ := interp.mp a
  obtain ⟨z,_,_,eq⟩ := interp.mp b
  have k : cross p q s l m j≠0 := by
    unfold cross;intro d;apply f;simp only [area];linarith
  have a := congrArg Prod.fst eq
  have b := congrArg (fun x : V => x.2.2) eq
  have h := unique (u:=0) (v:=z) (x:=t) (y:=0) k
    (by simpa [moved,blend] using a) (by simpa [moved,blend] using b)
  rw [←h.1]
  simp [blend]

theorem Loop.poly {K : Set V} (a : Loop K) : Poly K := by
  obtain ⟨_,_,_,_,g,_,rfl⟩ := a
  exact .join (.line ..) g.poly

theorem Loop.reduce {K : Set V} (a : Loop K) : Iso K unit := by
  obtain ⟨a,b,_,_,g,t,rfl⟩ := a
  cases g with
  | edge => contradiction
  | @node _ _ c u w d e f l r meet left right =>
    have i := l.contract ((Poly.line a b).join r.poly) (by
      rintro x (p|p) q
      · exact .inl (common f p (left x q x (tri_edge _ _ _ p) rfl).2)
      exact .inr (meet x q x (r.chain p) rfl).2)
    have j := r.contract ((Poly.line a b).join (.line a c)) (by
      rintro x (p|p) q
      · have h := (right x q x (tri_edge _ _ _ p) rfl).2
        have u : area b a c≠0 := by unfold area at *;intro k;apply f;linarith
        rw [arc,segment_symm] at h p
        exact .inr (common u p h)
      exact .inl (meet x (l.base p) x q rfl).2)
    rw [show arc c b=arc b c from segment_symm ..] at j
    rw [union_assoc,union_comm w u,union_assoc,union_comm w (arc a c)] at i
    rw [union_assoc (arc a b) (arc a c) w] at j
    exact i.trans (j.trans (to_unit f))

end
end HardPetal.Petal.Fill
