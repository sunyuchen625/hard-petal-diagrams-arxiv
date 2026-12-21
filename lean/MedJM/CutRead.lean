import CutRescale

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Boundary
variable {p : Boundary n K}

open Space
variable (p : Boundary n K)

def read := scan (2*n+1) p.g.h

theorem valid : IsPetalWord p.read :=
  scan_valid p.g.row (by omega)

theorem length : p.read.length=2*n+1 := scan_length ..

theorem standard : Iso K (Petal.curve p.read) := by
  obtain ⟨δ,h⟩ := p.small
  have z : Iso ((Germs.zoom n h.pos).apply '' sketch n p.g.d (p.g.dye δ))
      (display n (heights p.read)) :=
    normalize p.count p.g.pencil _ (scan_order p.g.row)
  rw [p.g.rescale] at z
  have i := p.count
  rw [Petal.curve,ite_eq_right (by rw [p.length];omega),show p.read.length/2=n by rw [p.length];omega]
  exact h.replace.trans z

theorem actual : Spherical K (Petal.curve p.read) :=
  realized (compact_poly p.poly) p.standard

include p in
theorem knot : Knot K := p.standard.symm.knot (realization p.valid).1

theorem away (h : A∈p.rest) (l : B∈K) (e : view A=view B) : A=B := by
  obtain ⟨i,v,q⟩ := mem_iUnion₂.mp h
  have b := p.trace ▸ l
  rcases b with u|u
  · exact (p.meet i v _ q _ u e).1
  obtain ⟨j,k,z⟩ := mem_iUnion₂.mp u
  by_cases a : i=j
  · subst j
    exact (p.simple i v).single q z e
  exact (Roof.away (p.apart i v j k a) q z e).elim

include p in
theorem outside (a : A∈K) (b : B∈K) (e : view A=view B) (x : proj n A≠0) : A=B := by
  have k := p.trace ▸ a
  have l := p.trace ▸ b
  rcases k with m|m
  · rcases l with g|g
    · obtain ⟨i,v,t,u,r,z,rfl⟩ := Germs.all_mem m
      obtain ⟨j,f,y,w,s,d,rfl⟩ := Germs.all_mem g
      have h : 0<r := z.1.lt_of_ne (fun c => x (by rw [←c,Germs.projection];simp [polar]))
      obtain ⟨rfl,rfl,rfl⟩ := Germs.tips p.count v f u w e h d.1
      rfl
    exact (p.away g a e.symm).symm
  exact p.away m b e

theorem apex_mem (l : i<2*n+1) : apex n (p.g.h i)∈K := by
  have m := p.g.in_arms l (.inl rfl) le_rfl (p.g.pos _ l 0 (.inl rfl)).le
  rw [(p.g.point_zero i).1] at m
  exact (Set.ext_iff.mp p.trace _).mpr (.inl m)

theorem central : {A∈K | proj n A=0} =
    range (fun i : Fin (2*n+1) => apex n (p.g.h i)) := by
  ext A
  constructor
  · rintro ⟨z,k⟩
    rcases (Set.ext_iff.mp p.trace _).mp z with g|g
    · obtain ⟨i,v,t,u,r,h,rfl⟩ := Germs.all_mem g
      have w : r=0 := by
        by_contra e
        rw [Germs.projection] at k
        exact Loc.off p.count p.g.pencil zero_lt_one
          ⟨v,h.1.lt_of_ne (Ne.symm e),u.unit,.inr u⟩ k
      subst r
      rcases u with rfl|rfl
      · exact ⟨⟨i,v⟩,(p.g.point_zero i).1.symm⟩
      rw [(p.g.point_zero i).2]
      by_cases a : i+1<2*n+1
      · exact ⟨⟨i+1,a⟩,rfl⟩
      rw [show i+1=2*n+1 by omega,p.g.row.seam]
      exact ⟨⟨0,by omega⟩,rfl⟩
    exact (p.away_from_origin g k).elim
  rintro ⟨i,rfl⟩
  exact ⟨p.apex_mem i.isLt,by simp [proj,apex]⟩

theorem faithful (a : i<2*n+1) (b : j<2*n+1) :
    p.read[i]! ≤ p.read[j]! ↔ p.g.h i ≤ p.g.h j := by
  have l := p.length
  rw [getElem!_pos p.read _ (by omega),getElem!_pos p.read _ (by omega)]
  simpa [read,scan] using (rank_le (y:=p.g.h) a b)

end Boundary

end
end HardPetal.Petal.Fill.Cut
