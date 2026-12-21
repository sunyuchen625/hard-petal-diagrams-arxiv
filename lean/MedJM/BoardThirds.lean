import BoardSymmetry

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

def pos (p q : V) (t : ℝ) : V :=
  (atStep p.1 q.1 t, atStep p.2.1 q.2.1 t, atStep p.2.2 q.2.2 t)
def pieces (p q : V) :=
  arc p (pos p q 1) ∪ arc (pos p q 1) (pos p q 2) ∪ arc q (pos p q 2)

theorem thirds (p q : V) : pieces p q=arc p q := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨d,e,f⟩ := q
  ext w
  simp only [pieces,pos,mem_union,interp,entry0,entry1,entry2]
  constructor
  · rintro ((⟨r,l,h,rfl⟩|⟨r,l,h,rfl⟩)|⟨r,l,h,rfl⟩)
    · exact ⟨r/3,by linarith,by linarith,rfl⟩
    · exact ⟨(1+r)/3,by linarith,by linarith,rfl⟩
    · exact ⟨(3-r)/3,by linarith,by linarith,rfl⟩
  rintro ⟨r,l,h,rfl⟩
  by_cases g : 3*r≤1
  · exact .inl (.inl ⟨3*r,by linarith,g,by simp only [atStep,show 3*r/3=r by ring]⟩)
  by_cases k : 3*r≤2
  · exact .inl (.inr ⟨3*r-1,by linarith,by linarith,by
      simp only [atStep,show (1+(3*r-1))/3=r by ring]⟩)
  exact .inr ⟨3-3*r,by linarith,by linarith,by
    simp only [atStep,show (3-(3-3*r))/3=r by ring]⟩

theorem thirds3 (u v a b c d : ℝ) :
    arc (u,a,c) (v,b,d) =
      arc (u,a,c) (atStep u v 1,atStep a b 1,atStep c d 1) ∪
      arc (atStep u v 1,atStep a b 1,atStep c d 1) (atStep u v 2,atStep a b 2,atStep c d 2) ∪
      arc (v,b,d) (atStep u v 2,atStep a b 2,atStep c d 2) :=
  (thirds ..).symm

@[simp] theorem step_stay (u i : ℝ) : atStep u u i=u := stay ..

theorem thirds2 (u v a b c : ℝ) :
    arc (u,a,c) (v,b,c) = slope3 u v a b c c := by
  rw [thirds3]
  simp only [slope3,step_stay]

theorem mid_step (u v r : ℝ) :
    atStep (atStep u v 1) (atStep u v 2) r=atStep u v (1+r/3) :=
  entry1 _ _ _

end
end HardPetal.Board
