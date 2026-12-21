import SpaceProject

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

def width (y : S3 R) := max y.val.1 ‖y.val.2‖
def screen (R : ℝ) := {y : S3 R | 0<width y}

theorem seen (h : 0<R) (p : V) : chart h p∈screen R :=
  show 0<max (raw R p).1 ‖(raw R p).2‖ by rw [measured h];exact mul_pos (weight_pos h _) h

theorem exposed (R : ℝ) : IsOpen (screen R) :=
  isOpen_lt continuous_const (by unfold width;fun_prop : Continuous (@width R))

theorem pole {x : S3 R} (t : x∉screen R) : x.val=(-R,0) := by
  have b := boundary x
  have l := max_le_iff.mp (le_of_not_gt (show ¬0<width x from t))
  have k := le_antisymm l.2 (norm_nonneg x.val.2)
  rw [k,max_eq_left (abs_nonneg _),abs_of_nonpos l.1] at b
  exact Prod.ext (by simp [←b]) (norm_eq_zero.mp k)

theorem missed (R : ℝ) : (screen R)ᶜ.Subsingleton := by
  intro x a y b
  exact Subtype.ext ((pole a).trans (pole b).symm)

def factor (x : S3 R) := 2*R-x.val.1/(width x/R)
def project (x : S3 R) := (factor x/width x) • x.val.2
theorem project_cont (h : 0<R) : ContinuousOn (@project R) (screen R) := by
  have w : Continuous (@width R) := by unfold width;fun_prop
  have e (x : S3 R) (k : x∈screen R) : width x≠0 := (show 0<width x from k).ne'
  have t (x : S3 R) (k : x∈screen R) : width x/R≠0 := div_ne_zero (e x k) h.ne'
  unfold project factor
  fun_prop (disch:=first | exact t | exact e | exact h.ne' | apply t;assumption | apply e;assumption)

theorem unpack (h : 0<R) (p : V) : project (chart h p)=p := by
  have e : width (chart h p)=weight R p*R := measured h p
  have a := (weight_pos h p).ne'
  have t : factor (chart h p)=max R ‖p‖ := by
    rw [factor,e,mul_div_cancel_right₀ _ h.ne']
    change 2*R-(weight R p*altitude R p)/weight R p=_
    rw [mul_div_cancel_left₀ _ a,altitude];ring
  rw [project,t,e]
  change _ • ((weight R p*(R/max R ‖p‖)) • p)=_
  have k : 0<max R ‖p‖ := h.trans_le (le_max_left ..)
  rw [smul_smul,show max R ‖p‖/(weight R p*R)*(weight R p*(R/max R ‖p‖))=1 by
    field_simp,one_smul]

theorem top (h : 0<R) (l : ‖p‖≤R) : (chart h p).val=(R,p) := by
  have a : altitude R p=R := by rw [altitude,max_eq_left l];ring
  have t : weight R p=1 := by rw [weight,a,abs_of_pos h,max_self,div_self h.ne']
  simp [chart,raw,t,a,max_eq_left l,div_self h.ne']

end
end HardPetal.Space
