import SpaceShell

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open Cutoff

theorem norm_size (p : V) : ‖p‖=size p := by simp [Prod.norm_def,size]
theorem boundary (x : S3 R) : max |x.val.1| ‖x.val.2‖=R := by
  rw [norm_size];exact sphere_iff.mp x.property

def altitude (R : ℝ) (p : V) := 2*R-max R ‖p‖
def weight (R : ℝ) (p : V) := R/max R |altitude R p|
def raw (R : ℝ) (p : V) : W :=
  (weight R p*altitude R p, (weight R p*(R/max R ‖p‖)) • p)

theorem weight_pos (h : 0<R) (p : V) : 0<weight R p := div_pos h (h.trans_le (le_max_left ..))
theorem half (h : 0<R) (p : V) :
    max (altitude R p) (R/max R ‖p‖ * ‖p‖)=R := by
  unfold altitude
  rcases le_total ‖p‖ R with k|k
  · rw [max_eq_left k,div_self h.ne',one_mul,show 2*R-R=R by ring,max_eq_left k]
  rw [max_eq_right k,div_mul_cancel₀ _ (h.trans_le k).ne',max_eq_right (by linarith)]

theorem measured (h : 0<R) (p : V) :
    max (raw R p).1 ‖(raw R p).2‖=weight R p*R := by
  have a := weight_pos h p
  have t := div_pos h (h.trans_le (le_max_left R ‖p‖))
  simp only [raw,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos a t),mul_assoc,
    ←mul_max_of_nonneg _ _ a.le,half h]

theorem normalized (h : 0<R) (p : V) : raw R p∈sphere (0:W) R := by
  have a := weight_pos h p
  have t := div_pos h (h.trans_le (le_max_left R ‖p‖))
  have k : max |altitude R p| (R/max R ‖p‖*‖p‖)=max R |altitude R p| := by
    have z := half h p
    calc
      _ = max (max (altitude R p) (R/max R ‖p‖*‖p‖)) |altitude R p| := by
        rw [max_right_comm,max_eq_right (le_abs_self (altitude R p))]
      _ = _ := by rw [z]
  rw [sphere_iff,←norm_size]
  simp only [raw,abs_mul,abs_of_pos a,norm_smul,Real.norm_eq_abs,abs_of_pos t,
    mul_assoc,←mul_max_of_nonneg _ _ a.le,k]
  exact div_mul_cancel₀ _ (h.trans_le (le_max_left R _)).ne'

def chart (h : 0<R) (p : V) : S3 R := ⟨raw R p,normalized h p⟩
theorem chart_cont (h : 0<R) : Continuous (chart h) := by
  have d (p : V) : max R ‖p‖≠0 := (h.trans_le (le_max_left ..)).ne'
  have c (p : V) : max R |altitude R p|≠0 := (h.trans_le (le_max_left ..)).ne'
  have a : Continuous (altitude R) := by unfold altitude;fun_prop
  have w : Continuous (weight R) := by unfold weight;fun_prop (disch:=apply c)
  unfold chart raw
  fun_prop (disch:=apply d)

end
end HardPetal.Space
