import ZoneStates

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

abbrev N (n : ℕ) := 2*n+1
abbrev L (n : ℕ) := 4*n+2
def next (n i : ℕ) := if i+1=L n then 0 else i+1
def prev (n i : ℕ) := if i=0 then 4*n+1 else i-1
def dir (n i : ℕ) : Plane :=
  if i<N n then ((i:ℝ)-n,-1) else (3*(n:ℝ)+1-i,1)

theorem follows (l : i<L n) : next n i<L n := by unfold next L at *;split <;> omega
theorem precedes (l : i<L n) : prev n i<L n := by unfold prev L at *;split <;> omega
theorem forward (l : i<L n) : next n (prev n i)=i := by unfold next prev L at *;split_ifs <;> omega
theorem backward (_l : i<L n) : prev n (next n i)=i := by
  unfold next
  split
  · simp [prev]; unfold L at *;omega
  simp [prev]

theorem order (l : i<L n) (r : j<L n) :
    0<det (dir n i) (dir n j) ↔ (i<j ∧ j< i+N n) ∨ j+N n< i := by
  unfold dir
  have t : (i:ℝ)<4*n+2 := by exact_mod_cast l
  have s : (j:ℝ)<4*n+2 := by exact_mod_cast r
  have e : (i:ℝ)≥0 := Nat.cast_nonneg _
  have f : (j:ℝ)≥0 := Nat.cast_nonneg _
  have g : i<N n ↔ (i:ℝ)<2*n+1 := by unfold N;norm_cast
  have k : j<N n ↔ (j:ℝ)<2*n+1 := by unfold N;norm_cast
  simp only [g,k]
  have a : i<j ↔ (i:ℝ)<j := by norm_cast
  have b : j< i+N n ↔ (j:ℝ)< i+(2*n+1) := by unfold N;norm_cast
  have c : j+N n< i ↔ (j:ℝ)+(2*n+1)< i := by unfold N;norm_cast
  rw [a,b,c]
  split_ifs <;> simp only [det] <;> (try push Not at *) <;> grind

theorem direct (h : 1≤n) (l : i<L n) : 0<det (dir n i) (dir n (next n i)) := by
  rw [order l (follows l)]
  unfold next N L at *
  split <;> omega

theorem antipode (l : i<N n) : dir n (i+N n)= -dir n i := by
  rw [dir,dir,ite_eq_left l,ite_eq_right (by omega : ¬i+N n<N n)]
  unfold N
  ext <;> simp;ring

theorem nonzero (n i : ℕ) : dir n i≠0 := by
  intro e
  have k := congrArg Prod.snd e
  unfold dir at k
  split at k <;> norm_num at k

end
end HardPetal.Angular
