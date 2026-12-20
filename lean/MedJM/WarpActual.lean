import WarpLetter
import WarpRaw
import GridEmbedding

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

open Grid Chords
variable {N m i j : ℕ} {b : Bool}
namespace Linear
variable (l : Linear N m b)

open ReturnGrid
variable {n : ℕ}

theorem quarter (nn : N=2*n+1) (hn : 2≤n) (u : j<N) :
    ((ReturnGrid.row n j : ℤ) : ℝ)=tick (2*j%N) := by
  have t : ReturnGrid.row n j=((4*(2*j%N) : ℕ) : ℤ) := by
    rw [paperRows (by omega) (by omega) (by omega),nn]
    push_cast
    rfl
  rw [t,tick];push_cast;rfl

theorem actual_col (nn : N=2*n+1) (u : j<N) :
    ((ReturnGrid.col n j : ℤ) : ℝ)=l.frame.c (2*j%N+2) := by
  have h := l.big
  have t : ReturnGrid.col n j=((d N*j%N : ℕ) : ℤ) := by
    rw [paperColumns (by omega) (by omega) (by omega),
      show d N=n+1 by unfold d;omega,Nat.mul_comm (n+1),nn]
    push_cast
    rfl
  change _=(Grid.row (stride N 2) (past N _) : ℝ)
  rw [t,past_two h,Nat.mod_mod,l.rule.row_eq (Nat.mod_lt _ (by omega))]
  have e : q N m b*(2*j%N)%N=d N*j%N := by
    rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←Nat.mul_assoc]
    exact l.rule.product.mul_right j
  rw [e]
  exact_mod_cast rfl

theorem next_index (nn : N=2*n+1) (u : j<N) :
    ReturnGrid.next n j=(((j+1)%N:ℕ):ℤ) := by
  rw [ReturnGrid.next]
  split
  · rw [show j+1=N by omega,Nat.mod_self];rfl
  · rw [Nat.mod_eq_of_lt (by omega)];omega

def atRow (N j : ℕ) := (2*((j+1)%N))%N

theorem wrapped (h : 5≤N) (j : ℕ) :
    atRow N j<N ∧ past N (atRow N j)=2*j%N := by
  have e : atRow N j=(2*j+2)%N := by
    rw [atRow,Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,Nat.mul_succ]
  rw [e,past,Nat.mod_add_mod]
  exact ⟨Nat.mod_lt _ (by omega),past_two h⟩

theorem origin (nn : N=2*n+1) (u : j<N) :
    ((ReturnGrid.col n j : ℤ) : ℝ)=l.frame.c (atRow N j) := by
  rw [l.actual_col nn u]
  have h := l.big
  have t := (wrapped h j).2
  have e : past N (2*j%N+2)=past N (atRow N j) := by
    rw [past_two h,Nat.mod_mod,t]
  change (Grid.row _ _ : ℝ)=(Grid.row _ _ : ℝ)
  rw [e]


include l in
theorem hit {i : ℕ} (h : i<N) : ∃ j<N, atRow N j=i := by
  have big := l.big
  let p := stride N 2
  let y := past N i
  have a : y<N := Nat.mod_lt _ (by omega)
  have r := l.rule.index a
  have k : p.idxOf y<N := by
    rw [show N=p.length from (stride_length ..).symm]
    exact List.idxOf_lt_length_iff.mpr (List.count_pos_iff.mp
      (show 0<List.count y p by
        rw [l.rule.word.2.2 _ (by simpa [p] using a)];decide))
  refine ⟨_,k,?_⟩
  rw [atRow,Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,Nat.mul_succ,
    ←Nat.mod_add_mod,show 2*p.idxOf y%N=past N i from r,ahead big h]

def lines (n j : ℕ) (s : ReturnGrid.Step) := ReturnGrid.line (ReturnGrid.gridEdge n j s)
def four (n N j : ℕ) := lines n j .down ∪ lines n j .acrossX ∪
    lines n ((j+1)%N) .up ∪ lines n j .acrossY

theorem cell_eq {n : ℕ} (nn : N=2*n+1) (u : j<N) :
    l.frame.cell (atRow N j)=four n N j := by
  have t := l.big
  have h : 2≤n := by omega
  have m := Nat.mod_lt (j+1) (show 0<N by omega)
  simp only [four,lines,ReturnGrid.line,ReturnGrid.gridEdge,point,next_index nn u,
    l.origin nn u,l.actual_col nn m,quarter nn h u,quarter nn h m,
    Int.cast_zero,Int.cast_one,Loom.cell,atRow,bar,zero_div,sub_zero,add_zero]
  have e : past N (2*((j+1)%N)%N)=2*j%N := (wrapped t j).2
  rw [e,turn _ _ (tick (2*((j+1)%N)%N))]

theorem range_four {n : ℕ} (nn : N=2*n+1) (p : V) :
    p∈range (ReturnGrid.embed n) ↔ ∃ j<N, p∈four n N j := by
  rw [rangeGrid]
  constructor
  · rintro ⟨⟨⟨j,h⟩,s⟩,u⟩
    change p∈lines n j s at u
    have k : j<N := by omega
    cases s
    · let i := if j=0 then N-1 else j-1
      have a : i<N := by unfold i; split <;> omega
      have e : (i+1)%N=j := by
        unfold i; split
        · rw [Nat.sub_add_cancel (by omega),Nat.mod_self];omega
        · rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt k]
      refine ⟨i,a,.inl (.inr ?_)⟩
      rwa [e]
    · exact ⟨j,k,.inr u⟩
    · exact ⟨j,k,.inl (.inl (.inl u))⟩
    · exact ⟨j,k,.inl (.inl (.inr u))⟩
  · rintro ⟨j,h,((a|a)|a)|a⟩
    · exact ⟨(⟨j,by omega⟩,.down),a⟩
    · exact ⟨(⟨j,by omega⟩,.acrossX),a⟩
    · exact ⟨(⟨(j+1)%N,by rw [←nn]; exact Nat.mod_lt _ (by omega)⟩,.up),a⟩
    · exact ⟨(⟨j,by omega⟩,.acrossY),a⟩

theorem raw_eq {n : ℕ} (nn : N=2*n+1) : range (ReturnGrid.embed n)=l.frame.raw := by
  ext p
  rw [range_four nn,l.frame.raw_iff]
  constructor
  · rintro ⟨j,h,a⟩
    exact ⟨_,(wrapped l.big j).1,by rwa [l.cell_eq nn h]⟩
  · rintro ⟨i,h,a⟩
    obtain ⟨j,u,rfl⟩ := l.hit h
    exact ⟨j,u,by rwa [←l.cell_eq nn u]⟩

end Linear

end
end HardPetal.Warp
