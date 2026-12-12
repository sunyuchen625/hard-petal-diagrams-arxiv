import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import ReturnReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace PetalProbability
open Finset
def liftPairs {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m × Bool) := S ×ˢ univ
abbrev whole {m : ℕ} (S : Finset (Fin m × Bool)) := ∀i, (i,false)∈S ↔ (i,true)∈S
theorem whole_iff {m : ℕ} (S : Finset (Fin m × Bool)) :
    whole S ↔ liftPairs (S.image Prod.fst)=S := by
  constructor
  · intro h
    ext ⟨i,b⟩
    simp only [liftPairs,mem_product,mem_univ,and_true,mem_image,Prod.exists]
    constructor
    · rintro ⟨j,c,hc,rfl⟩
      cases b <;> cases c <;> first | exact hc | exact (h _).mp hc | exact (h _).mpr hc
    · exact fun hi=>⟨i,b,hi,rfl⟩
  · intro h i
    have a (b : Bool) : (i,b)∈S ↔ i∈S.image Prod.fst := by
      calc
        _ ↔ (i,b)∈liftPairs (S.image Prod.fst) := by rw [h]
        _ ↔ _ := by simp only [liftPairs,mem_product,mem_univ,and_true]
    exact (a false).trans (a true).symm
theorem card_whole (m t : ℕ) :
    ((univ : Finset (Fin m×Bool)).powersetCard (2*t) |>.filter (fun S=>decide (whole S))).card = m.choose t := by
  classical
  have repr : ((univ : Finset (Fin m×Bool)).powersetCard (2*t) |>.filter (fun S=>decide (whole S))) =
      ((univ : Finset (Fin m)).powersetCard t).image liftPairs := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,decide_eq_true_eq,mem_image]
    constructor
    · rintro ⟨hc,hw⟩
      have he: liftPairs (S.image Prod.fst)=S := (whole_iff S).mp hw
      refine ⟨_,?_,he⟩
      have H:=congrArg Finset.card he
      simp [liftPairs] at H; omega
    · rintro ⟨T,hT,rfl⟩
      exact ⟨by simp [liftPairs,hT,Nat.mul_comm],fun i=>by simp [liftPairs]⟩
  have inj : Function.Injective (@liftPairs m) := by
    intro s t eq; ext i
    have H := Finset.ext_iff.mp eq (i,false)
    simpa [liftPairs] using H
  rw [repr,card_image_of_injective _ inj,card_powersetCard]; simp
noncomputable def f (m t : ℕ) : ℝ := (m.choose t:ℝ)/( (2*m).choose (2*t):ℝ)
theorem probability_whole (m t : ℕ) :
    (((univ : Finset (Fin m×Bool)).powersetCard (2*t) |>.filter (fun S=>decide (whole S))).card : ℝ) /
      (((univ : Finset (Fin m×Bool)).powersetCard (2*t)).card : ℝ) = f m t := by
  rw [card_whole,card_powersetCard]; simp [f,Nat.mul_comm]
private theorem chooseStep {n t : ℕ} (h : t<n) : (n.choose (t+1):ℝ) =
    (n.choose t:ℝ)*((n:ℝ)-t)/(t+1) := by
  apply (eq_div_iff (by positivity)).mpr
  have H:=Nat.choose_succ_right_eq n t
  simpa [Nat.cast_sub h.le] using (congrArg (fun x : ℕ=>(x:ℝ)) H)
theorem ratio {m t : ℕ} (h : t<m) :
    f m (t+1)=f m t*((2*t+1:ℕ):ℝ)/(2*(m:ℝ)-2*t-1) := by
  have H₁ := chooseStep h
  have H₂ := chooseStep (n:=2*m) (t:=2*t) (by omega)
  have H₃ := chooseStep (n:=2*m) (t:=2*t+1) (by omega)
  have hc : (0:ℝ)<((2*m).choose (2*t):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2*t≤2*m)
  have hm : (t:ℝ)+1≤m := by exact_mod_cast h
  have hd : 0<2*(m:ℝ)-2*t-1 := by linarith
  have hp : 0<2*(m:ℝ)-2*t := by linarith
  unfold f
  rw [show 2*(t+1)=2*t+1+1 by omega,H₁,H₃,H₂]
  push_cast
  have hd' : 0<2*(m:ℝ)-(2*t+1) := by linarith
  rw [show 2*(m:ℝ)-2*t=2*((m:ℝ)-t) by ring,
      show 2*(m:ℝ)-(2*t+1)=2*(m:ℝ)-2*t-1 by ring,
      show 2*(t:ℝ)+1+1=2*((t:ℝ)+1) by ring]
  generalize (m.choose t:ℝ)=A
  generalize hc' : ((2*m).choose (2*t):ℝ)=B at *
  generalize hD : (m:ℝ)-t=D at *
  generalize hE : 2*(m:ℝ)-2*t-1=E at *
  generalize hF : (t:ℝ)+1=F at *
  generalize hG : 2*(t:ℝ)+1=G at *
  have DD : D≠0 := by linarith
  have FF : F≠0 := by linarith [show 0≤(t:ℝ) by positivity]
  have GG : G≠0 := by linarith [show 0≤(t:ℝ) by positivity]
  field_simp [DD,FF,GG,hc.ne',hd.ne'] <;> ring_nf
  rw [show -1+D*2=E by linarith]
  field_simp
end PetalProbability
