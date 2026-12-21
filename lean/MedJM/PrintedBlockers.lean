import PrintedPairs

namespace HardPetal.MedJM.Columns
open Omega
variable {k j a b r t u v ℓ d : ℕ}
set_option maxHeartbeats 5000000

local macro "resolveData" : tactic => `(tactic|
  (simp only [pair,Prod.mk.injEq,Separates,Circular]
   split_ifs
   all_goals try simp
   all_goals omega))

theorem plus_data (h : 3≤k) (x : BlockPlus k u v t ℓ d a b) :
    data (4*k+1) (plusEdge k) u v t ℓ d a b := by
  cases x with
  | row0 =>
    unfold data
    rw [plus_edge_value h .row6,plus_edge_value h .row16]
    by_cases s : k=3
    · rw [plus_edge_value h (.row9 s)]
      resolveData
    rw [plus_edge_value h (.row8 (by omega))]
    resolveData
  | row1 =>
    unfold data
    rw [plus_edge_value h .row4,plus_edge_value h .row13,plus_edge_value h .row17]
    resolveData
  | row2 i =>
    unfold data
    rw [plus_edge_value h (.row1 i),plus_edge_value h (.row10 i),plus_edge_value h .row13]
    resolveData
  | @row3 i e =>
    unfold data
    rw [show 2*k+2*i+2=2*k+2*(i+1) by omega,
        plus_edge_value h (.row1 (i:=i) (by omega)),
        plus_edge_value h (.row10 (i:=i+1) (by omega)),plus_edge_value h .row13]
    resolveData
  | row4 e =>
    unfold data
    rw [plus_edge_value h .row19,plus_edge_value h .row13,
      show plusEdge k (2*k)=(4*k,10) from plus_edge_value h (.row10 (i:=0) (by omega))]
    resolveData

theorem minus_data (h : 5≤k) (x : BlockMinus k u v t ℓ d a b) :
    data (4*k-1) (minusEdge k) u v t ℓ d a b := by
  cases x with
  | row0 =>
    unfold data
    rw [minus_edge_value h .row5,minus_edge_value h .row11,minus_edge_value h .row7]
    resolveData
  | @row1 i e =>
    unfold data
    rw [minus_edge_value h (.row2 e),minus_edge_value h .row8]
    by_cases s : i+4=k
    · rw [show 2*k+6+2*i=4*k-2 by omega,minus_edge_value h .row16]
      resolveData
    rw [minus_edge_value h (.row14 (i:=i) (by omega))]
    resolveData
  | @row2 i l r =>
    unfold data
    rw [show 2*k+4+2*i=2*k+6+2*(i-1) by omega,
      minus_edge_value h (.row2 r),minus_edge_value h (.row14 (i:=i-1) (by omega)),
      minus_edge_value h .row8]
    resolveData

end HardPetal.MedJM.Columns
