import Exposure
import SteinGradient

/-! Expected losses and gains in a fixed sector outside the two
adjacent cases. Only upper bounds are needed on the changing edges. -/
namespace PetalProbability.Switch
open Finset Stein
noncomputable section
variable {m : ℕ} {d : Height m}

def lost (p : Cycle m) (d : Height m) := up (p 1) (p 0)+up (p d) (p (d+1))
def gained (p : Cycle m) (d : Height m) := touch (p 1) (p (d+1))

theorem lost_bound (h : d ∈ active m) :
    (2*(m:ℝ)+3)*(∑ p ∈ sector d, (lost p d:ℝ)) ≤ 2*(sector d).card := by
  obtain ⟨a,b,c,_⟩:=slots h
  have e:=bound Subset.rfl a (d:=d)
    (fun p j => up (p j) (p 0)) 1
    (by
      intro j hj p
      rw [exchange_fix p a hj (show (0:Height m)∉free d by simp [free,indices]),
        exchange_apply,Equiv.swap_apply_left]) (fun p => to_label _ p _)
  have f:=(mem_erase.mp b).2
  have g:=bound Subset.rfl f (d:=d)
    (fun p j => up (p d) (p j)) 1
    (by
      intro j hj p
      rw [exchange_fix p f hj (show d∉free d by simp [free]),
        exchange_apply,Equiv.swap_apply_left]) (fun p => from_label _ p _)
  rw [c] at e g
  push_cast at e g
  simp only [lost,Nat.cast_add,sum_add_distrib]
  linarith

theorem gain_bound (h : d ∈ active m) :
    (2*(m:ℝ)+2)*(∑ p ∈ sector d, (gained p d:ℝ)) ≤ 2*(sector d).card := by
  obtain ⟨_,b,_,c⟩:=slots h
  have g:=bound (erase_subset _ _) b (d:=d)
    (fun p j => touch (p 1) (p j)) 2
    (by
      intro j hj p
      rw [exchange_fix p b hj (show (1:Height m)∉(free d).erase 1 by simp),
        exchange_apply,Equiv.swap_apply_left])
    (by
      intro p
      simp only [touch,sum_add_distrib]
      exact Nat.add_le_add (from_label _ p _) (to_label _ p _))
  rw [c] at g
  push_cast at g
  unfold gained
  linarith

def error (p : Cycle m) :=
  rate m * (sol (rate m) (count p+1)-sol (rate m) (count (after p)))

theorem active_error (hm : 2≤m) (h : d ∈ active m) (p : Cycle m) (hp : p ∈ sector d) :
    -(ceiling*(lost p d:ℝ)) ≤ error p ∧ error p ≤ ceiling*(gained p d:ℝ) := by
  obtain ⟨a,b,c⟩:=off h
  obtain ⟨lo,hi⟩:=rate_bounds m hm
  have e : count p+1+gained p d=count (after p)+lost p d := by
    rw [after,(mem_filter.mp hp).2]
    simpa only [lost,gained,add_assoc] using changes p a (in_sector.mp hp) b c
  have bot:=telescope lo hi (count p+1) (count (after p)) (lost p d) (by omega)
  exact ⟨by unfold error; linarith,telescope lo hi _ _ _ (by omega)⟩

def subtotal (d : Height m) := ∑ p ∈ sector d, error p

theorem active_subtotal (hm : 2≤m) (h : d ∈ active m) :
    -(ceiling*(2*(sector (1:Height m)).card)/(2*(m:ℝ)+3)) ≤ subtotal d ∧
      subtotal d ≤ ceiling*(2*(sector (1:Height m)).card)/(2*(m:ℝ)+2) := by
  have f:=lost_bound h
  have g:=gain_bound h
  have low:=sum_le_sum fun p hp => (active_error hm h p hp).1
  have high:=sum_le_sum fun p hp => (active_error hm h p hp).2
  rw [sum_neg_distrib,← mul_sum] at low
  rw [← mul_sum] at high
  rw [sector_size (off h).1] at f g
  refine ⟨le_trans ?_ low,le_trans high ?_⟩
  · apply neg_le_neg
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left f ceiling_pos.le using 1
    ring
  · rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left g ceiling_pos.le using 1
    ring

end
end PetalProbability.Switch
#print axioms PetalProbability.Switch.active_subtotal
