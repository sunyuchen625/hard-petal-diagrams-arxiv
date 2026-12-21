import NonincreaseTable

/- Columns of Tables 1, S1, S2 and S3 read from both editions.
The indexed ranges use addition so negative upper limits give no rows. -/
namespace HardPetal.MedJM.Columns

open FigureEight

theorem nonincreasing :
    (S1.rows.map fun r => (r,r.rep,r.members.length,r.exchanges,r.deletions)) =
    [
    (.A,[0,1,5,9,12,2,4,6,10,3,7,11,8],26,[.C,.D],[.B]),
    (.C,[0,1,4,6,10,3,7,11,8,12,2,5,9],26,[.A],[.F]),
    (.D,[0,1,5,7,10,2,4,6,11,8,12,3,9],26,[.A],[.G]),
    (.B,[0,1,3,5,9,2,6,10,7,4,8],22,[],[.E]),
    (.F,[0,1,4,8,3,5,9,2,6,10,7],22,[],[.E]),
    (.G,[0,2,4,7,10,1,8,3,5,9,6],22,[],[]),
    (.E,[0,2,6,1,7,4,8,3,5],9,[],[])] := by
  decide +kernel

inductive EdgesPlus (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | row0 : EdgesPlus k (0) (0) (11) (11)
  | row1 {i : ℕ} (h : i+4≤k) : EdgesPlus k (2*i+1) (11+2*i) (4*k-1-2*i) (9)
  | row2 {i : ℕ} (h : i+5≤k) : EdgesPlus k (2*i+2) (4*k-1-2*i) (13+2*i) (11)
  | row3 (h : 4≤k) : EdgesPlus k (2*k-6) (2*k+7) (2*k+5) (11)
  | row4 : EdgesPlus k (2*k-5) (2*k+5) (1) (2*k+6)
  | row5 : EdgesPlus k (2*k-4) (1) (7) (8)
  | row6 : EdgesPlus k (2*k-3) (7) (4) (11)
  | row7 : EdgesPlus k (2*k-2) (4) (6) (10)
  | row8 (h : 4≤k) : EdgesPlus k (2*k-1) (6) (4*k) (5)
  | row9 (h : k=3) : EdgesPlus k (2*k-1) (6) (10) (3)
  | row10 {i : ℕ} (h : i+4≤k) : EdgesPlus k (2*k+2*i) (4*k-2*i) (10+2*i) (9)
  | row11 {i : ℕ} (h : i+5≤k) : EdgesPlus k (2*k+2*i+1) (10+2*i) (4*k-2-2*i) (7)
  | row12 (h : 4≤k) : EdgesPlus k (4*k-7) (2*k+2) (2*k+4) (5)
  | row13 : EdgesPlus k (4*k-6) (2*k+4) (2) (2*k+6)
  | row14 : EdgesPlus k (4*k-5) (2) (5) (7)
  | row15 : EdgesPlus k (4*k-4) (5) (3) (8)
  | row16 : EdgesPlus k (4*k-3) (3) (8) (11)
  | row17 : EdgesPlus k (4*k-2) (8) (2*k+6) ((2*k+14)%(4*k+1))
  | row18 : EdgesPlus k (4*k-1) (2*k+6) (9) ((2*k+15)%(4*k+1))
  | row19 : EdgesPlus k (4*k) (9) (0) (9)

inductive EdgesMinus (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | row0 : EdgesMinus k (0) (0) (2*k+4) (2*k+4)
  | row1 {i : ℕ} (h : i+4≤k) : EdgesMinus k (2*i+1) (2*k+4-2*i) (2*k+6+2*i) (11)
  | row2 {i : ℕ} (h : i+4≤k) : EdgesMinus k (2*i+2) (2*k+6+2*i) (2*k+2-2*i) (9)
  | row3 : EdgesMinus k (2*k-5) (10) (1) (11)
  | row4 : EdgesMinus k (2*k-4) (1) (7) (8)
  | row5 : EdgesMinus k (2*k-3) (7) (4) (11)
  | row6 : EdgesMinus k (2*k-2) (4) (6) (10)
  | row7 : EdgesMinus k (2*k-1) (6) (2*k+5) ((2*k+11)%(4*k-1))
  | row8 : EdgesMinus k (2*k) (2*k+5) (2) (2*k+7)
  | row9 : EdgesMinus k (2*k+1) (2) (5) (7)
  | row10 : EdgesMinus k (2*k+2) (5) (3) (8)
  | row11 : EdgesMinus k (2*k+3) (3) (8) (11)
  | row12 : EdgesMinus k (2*k+4) (8) (2*k+3) ((2*k+11)%(4*k-1))
  | row13 : EdgesMinus k (2*k+5) (2*k+3) (2*k+1) (5)
  | row14 {i : ℕ} (h : i+4≤k) : EdgesMinus k (2*k+6+2*i) (2*k+1-2*i) ((2*k+7+2*i)%(4*k-1)) (9)
  | row15 {i : ℕ} (h : i+5≤k) : EdgesMinus k (2*k+7+2*i) (2*k+7+2*i) (2*k-1-2*i) (7)

inductive BlockPlus (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | row0 : BlockPlus k (2*k-3) (4*k-3) (2*k-1) (2*k-2) (0) (3) (7)
  | row1 : BlockPlus k (2*k-5) (4*k-6) (4*k-2) (2*k) (2) (1) (2*k+4)
  | row2 {i : ℕ} (h : i+4≤k) : BlockPlus k (2*i+1) (2*k+2*i) (4*k-6) (2*k) (2*(k-4-i)) (10+2*i) (4*k-1-2*i)
  | row3 {i : ℕ} (h : i+5≤k) : BlockPlus k (2*i+1) (2*k+2*i+2) (4*k-6) (2*k-2) (2*(k-5-i)) (11+2*i) (4*k-2-2*i)
  | row4 (h : 4≤k) : BlockPlus k (2*k) (4*k) (4*k-6) (2*k-2) (2*k-8) (9) (4*k)

inductive BlockMinus (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | row0 : BlockMinus k (2*k-3) (2*k+3) (2*k-1) (4) (0) (3) (7)
  | row1 {i : ℕ} (h : i+4≤k) : BlockMinus k (2*i+2) (2*k+6+2*i) (2*k) (2*k+2) (2*k-4-2*i) (2*k+1-2*i) (2*k+6+2*i)
  | row2 {i : ℕ} (lo : 1 ≤ i) (hi : i+4≤k) : BlockMinus k (2*i+2) (2*k+4+2*i) (2*k) (2*k) (2*k-4-2*i) (2*k+2-2*i) (2*k+5+2*i)

end HardPetal.MedJM.Columns
