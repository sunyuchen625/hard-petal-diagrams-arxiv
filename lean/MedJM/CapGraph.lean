import CapRank

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open PetalProjection
variable {u v : V}

theorem line_graph (e : view A ≠ view B) : InjOn view (arc A B) := by
  intro x a y b k
  obtain ⟨p,q,w⟩ := A
  obtain ⟨i,j,l⟩ := B
  obtain ⟨r,_,_,rfl⟩ := interp.mp a
  obtain ⟨t,_,_,rfl⟩ := interp.mp b
  simp only [ne_eq,view,Prod.mk.injEq] at e k
  have r_eq : r=t := by
    by_contra g
    apply e
    unfold blend at k
    have h : (r-t)*(w-l)=0 := by linarith [k.1]
    have v : (r-t)*(p-i)=0 := by linarith [k.2]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr g)),
      sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr g))⟩
  rw [r_eq]

theorem face_graph (e : area A B C≠0) : InjOn view (convexTri A B C) := by
  rintro _ ⟨a,b,c,_,_,_,p,rfl⟩ _ ⟨d,f,g,_,_,_,q,rfl⟩ eq
  rw [show a=1-b-c by linarith,show d=1-f-g by linarith] at eq
  have h : cross A.2.2 B.2.2 C.2.2 A.1 B.1 C.1 ≠0 := by
    unfold cross area at *
    rwa [mul_comm (C.2.2-A.2.2)]
  obtain ⟨rfl,rfl⟩ := unique (u:=b) (v:=c) (x:=f) (y:=g) h
    (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  rw [show a=d by linarith]

theorem join_graph (l : InjOn view D) (r : InjOn view E)
    (s : ∀ x∈D, ∀ y∈E, view x=view y → x=y) : InjOn view (D∪E) := by
  rintro x (a|a) y (b|b) e
  · exact l a b e
  · exact s x a y b e
  · exact (s y b x a e.symm).symm
  exact r a b e

theorem Cap.single (a : Cap A B U D) : InjOn view D := by
  induction a with
  | edge e => exact line_graph e
  | node e _ _ z g j l r =>
    refine join_graph (join_graph l r fun p u q v t => (z p u q v t).1) (face_graph e) ?_
    rintro x (p|p) y q t
    · exact (g x p y q t).1
    exact (j x p y q t).1

theorem Loop.single (a : Loop F) : InjOn view F := by
  obtain ⟨_,_,_,_,c,_,rfl⟩ := a
  exact c.single.mono (union_subset c.base c.chain)

end
end HardPetal.Petal.Fill
