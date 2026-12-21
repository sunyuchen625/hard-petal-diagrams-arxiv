import RoundingRows

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


open HardPetal

def entry (b : Branch) (k m s : ℤ) (oddRow : Bool) : Triple :=
  let l := layout k b
  let h := edge b l (if oddRow then .bh s else .ah s)
  let v := edge b l (if oddRow then .av s else .bv s)
  (h.a.x-m,v.a.x-m,h.b.x-m)

def pair (k m s : ℤ) (oddRow : Bool) :=
  (entry .plus k m s oddRow,entry .minus k m s oddRow)

/-- All eight cells, obtained from the same spatial edges as the
crossing test. No case depends on a range being nonempty. -/
theorem columns_eq (k m : ℤ) :
    [pair k m (2*m) true,pair k m (2*m+1) true,
     pair k m (2*m) false,pair k m (2*m+1) false]=columns k := by
  simp only [columns,pair,entry,layout,edge,ite_true,Bool.false_eq_true,ite_false,
    col,List.cons.injEq,Prod.mk.injEq,and_true]
  repeat' apply And.intro
  all_goals split_ifs <;> omega

def inside (u : Triple) := min u.1 u.2.2<u.2.1 ∧ u.2.1<max u.1 u.2.2

theorem odd_rows {k : ℤ} (h : 1≤k) (b : Branch) (s : ℤ) :
    actual k b (.av s,.bh s) ↔
    (0≤s ∧ s<(layout k b).n ∧ inside (entry b k 0 s true)) := by
  rw [actual_iff h]
  cases b <;> simp [valid,listed,inside,entry,edge,layout,col] <;> omega

theorem even_rows {k : ℤ} (h : 1≤k) (b : Branch) (s : ℤ) :
    actual k b (.bv s,.ah s) ↔
    (0≤s ∧ s+1<(layout k b).n ∧ inside (entry b k 0 s false)) := by
  rw [actual_iff h]
  cases b <;> simp [valid,listed,inside,entry,edge,layout,col] <;> omega

theorem positions {k : ℤ} (h : 1≤k) (b : Branch) (s : ℤ) :
    (actual k b (.av s,.bh s) ↔ ∃ m, 0≤m ∧ m<k ∧ 2*s+1=4*m+3) ∧
    (actual k b (.bv s,.ah s) ↔
      if b=.plus then ∃ m, 0≤m ∧ m<k-1 ∧ 2*s+2=4*m+4
      else ∃ m, 0≤m ∧ m<k ∧ 2*s+2=4*m+2) := by
  rw [actual_iff h,actual_iff h]
  cases b <;> simp [valid,listed,layout] <;> constructor <;> constructor
  all_goals first
    | (intro;exact ⟨s/2,by omega⟩)
    | (rintro ⟨m,_⟩;omega)

end
end PetalProjection.Rounded
