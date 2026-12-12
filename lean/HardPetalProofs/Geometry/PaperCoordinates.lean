import DiskMoves
namespace ReturnGrid
noncomputable section
/-- Coordinates in the manuscript convention, with y measured in quarter rows. -/
theorem paperColumns {n j : ℤ} (hn : 1≤n) (hj : 0≤j) (hj' : j≤2*n) :
    col n j = (j*(n+1))%(2*n+1) := by
  unfold col
  have splitj : j = 2*(j/2)+(j%2) := by omega
  have hmod (a : ℤ) (h₀ : 0≤a) (h₁ : a<2*n+1) : (a+(j/2)*(2*n+1))%(2*n+1)=a := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h₀ h₁]
  split
  next h =>
    have e : j*(n+1) = j/2+(j/2)*(2*n+1) := by
      have q : j=2*(j/2) := by omega
      linear_combination (n+1)*q
    rw [e,hmod _ (by omega) (by omega)]
  next h =>
    have e : j*(n+1) = (n+1+j/2)+(j/2)*(2*n+1) := by
      have q : j=2*(j/2)+1 := by omega
      linear_combination (n+1)*q
    rw [e,hmod _ (by omega) (by omega)]
theorem paperRows {n j : ℤ} (_hn : 1≤n) (hj : 0≤j) (hj' : j≤2*n) :
    row n j = 4*((2*j)%(2*n+1)) := by
  unfold row; split
  next h => rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  next h =>
    have e : 2*j=(2*j-(2*n+1))+1*(2*n+1) := by ring
    calc
      _ = 4*(2*j-(2*n+1)) := by ring
      _ = 4*((2*j-(2*n+1)+1*(2*n+1))%(2*n+1)) := by
        rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
      _ = _ := by rw [←e]
def finalStage (b : Branch) : Stage := ⟨if b=.plus then .finished else .displaced,.finished⟩
def outerParts (l : Layout) : Bool→List Edge
  | true => edges [⟨l.X,l.top,l.h⟩,⟨l.X,4,l.h⟩,⟨l.X,3,l.h⟩]
  | false => edges [⟨l.Y,l.u+1,l.g⟩,⟨l.Y,l.u,l.g⟩,⟨l.Y,0,l.g⟩]
def outerSpine (l : Layout) : Bool→Edge
  | true => ⟨⟨l.X,l.top,l.h⟩,⟨l.X,3,l.h⟩⟩
  | false => ⟨⟨l.Y,l.u+1,l.g⟩,⟨l.Y,0,l.g⟩⟩
theorem finalEdges (k : ℤ) (b : Branch) :
    let l := layout k b
    (∀e∈outerParts l true,e∈one b l (finalStage b).one) ∧
    (∀e∈outerParts l false,e∈two b l (finalStage b).two) ∧
    (⟨⟨l.Y,0,0⟩,⟨l.p,0,0⟩⟩:Edge)∈two b l (finalStage b).two := by
  cases b <;> simp [outerParts,finalStage,one,two,edges]
theorem finalSpines {k : ℤ} (hk : 1≤k) (b : Branch) (which : Bool) :
    let l := layout k b
    poly (outerParts l which)=line (outerSpine l which) := by
  let l := layout k b
  have numeric (q : Pt) :
      (∃ e∈outerParts l which, inBox e q) ↔ inBox (outerSpine l which) q := by
    cases q; cases which <;> cases b <;>
      simp [l,outerParts,outerSpine,layout,edges,Layout.X,Layout.Y,Layout.top,Layout.u,inBox,bt] <;> omega
  have houter : axisAligned (outerSpine l which) := by cases which <;> simp [outerSpine,axisAligned]
  have halign (e : Edge) (h : e∈outerParts l which) : axisAligned e := by
    cases which <;> simp [outerParts,edges] at h <;> rcases h with rfl|rfl <;> simp [axisAligned]
  ext p
  rw [axisBox houter,←box_iff _ p,←numeric]
  constructor
  · rintro ⟨e,h,hp⟩; exact ⟨e,h,(box_iff ..).mpr (inBox_of_segment _ hp)⟩
  · rintro ⟨e,h,hp⟩; exact ⟨e,h,(axisBox (halign e h) _).mpr ((box_iff ..).mp hp)⟩
end
end ReturnGrid
