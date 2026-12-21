import DinnerForest

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {p : P m} {s : J m} {x y : H m} {T : Graph m}

def cuts (p : P m) (x : H m) (T : Graph m) :=
  univ.filter fun s => contains T (turn x s p)

def choices (p : P m) (x y : H m) : Finset (J m) :=
  {-deleted p x y,-(deleted p x y+1)}

theorem choices_card (p : P m) (x y : H m) : (choices p x y).card=2 :=
  card_pair (fun h => zero_ne _ (neg_injective h.symm))

theorem choices_iff : s ∈ choices p x y ↔ beside (deleted p x y) s := by
  simp only [choices,beside,mem_insert,mem_singleton]

theorem cuts_eq (a : free T x) (l : residual T p x) :
    cuts p x T = (T.image (key p x))ᶜ := by
  ext s
  simp [cuts,preserving a,l]

theorem adding (p : P m) (T : Graph m) (d : y≠x) :
    cuts p x (insert (x,y) T) = choices p x y ∩ cuts p x T := by
  ext s
  simp only [cuts,mem_filter,mem_univ,true_and,mem_inter,choices_iff,contains,
    forall_mem_insert,joins,center,rotated s p d,chart_beside]
  simp

theorem occupied (a : free T x) (d : y≠x) (l : residual T p x) :
    choices p x y ∩ T.image (key p x) =
    (T.filter fun e => meets e y).image (key p x) := by
  ext s
  rw [mem_inter,choices_iff,mem_image,mem_image]
  constructor
  · rintro ⟨k,e,b,rfl⟩
    exact ⟨e,mem_filter.mpr ⟨b,(near_key a l b d).mp k⟩,rfl⟩
  rintro ⟨e,b,rfl⟩
  obtain ⟨r,t⟩ := mem_filter.mp b
  exact ⟨(near_key a l r d).mpr t,e,r,rfl⟩

theorem counts (g : simple T) (a : free T x) (d : y≠x) (l : residual T p x) :
    (cuts p x T).card + T.card = M m ∧
    (cuts p x (insert (x,y) T)).card + degree T y = 2 := by
  rw [adding p _ d,cuts_eq a l]
  have k := key_inj g a l
  constructor
  · rw [←card_image_of_injOn k,card_compl,Fintype.card_fin]
    exact Nat.sub_add_cancel (by simpa using card_le_univ (T.image (key p x)))
  · have e : choices p x y ∩ (T.image (key p x))ᶜ =
        choices p x y \ (choices p x y ∩ T.image (key p x)) := by ext;simp
    have u := card_sdiff_add_card_eq_card (show choices p x y ∩ T.image (key p x) ⊆ choices p x y from inter_subset_left)
    rw [e,occupied a d l,degree]
    rw [choices_card,occupied a d l,card_image_of_injOn (k.mono (filter_subset _ _))] at u
    exact u

theorem cuts_identity (g : simple T) (a : free T x) (d : y≠x) (p : P m) :
    ((M m:ℝ)-T.card) * ((cuts p x (insert (x,y) T)).card:ℝ)=
    (2-(degree T y:ℝ)) * (cuts p x T).card := by
  by_cases l : residual T p x
  · have h := counts g a d l
    have b : ((cuts p x T).card:ℝ)+T.card=M m := by exact_mod_cast h.1
    have c : ((cuts p x (insert (x,y) T)).card:ℝ)+degree T y=2 := by exact_mod_cast h.2
    rw [←b,←c]
    ring
  have e : cuts p x T=∅ := by ext i;simp [cuts,preserving a,l]
  rw [adding p _ d,e]
  simp

theorem total (T : Graph m) (x : H m) :
    avg univ (fun p => ((cuts p x T).card:ℝ))=M m * weight T := by
  have f (p : P m) : ((cuts p x T).card:ℝ) = ∑ s, bit (contains T (turn x s p)) := by
    simp [cuts,bit]
  have u (s : J m) : avg univ (fun p => bit (contains T (turn x s p)))=weight T := by
    unfold weight Pr mean avg
    congr 1
    exact Equiv.sum_comp (shuffle x s) (fun p => bit (contains T p))
  simp_rw [f]
  rw [sums]
  simp only [u,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem leaf (g : simple T) (a : free T x) (d : y≠x) :
    ((M m:ℝ)-T.card)*weight (insert (x,y) T)=(2-(degree T y:ℝ))*weight T := by
  have u := same (s:=univ) (fun p _ => cuts_identity g a d p)
  rw [Chance.mul,Chance.mul,total,total] at u
  have t : 0<(M m:ℝ) := by unfold M;positivity
  exact mul_left_cancel₀ t.ne' (by linarith)

theorem no_edges (m : ℕ) : weight (m:=m) ∅=1 := by
  unfold weight Pr mean
  simp only [contains,notMem_empty,false_implies,implies_true,yes trivial]
  exact const univ_nonempty _

end
end PetalProbability.Dinner
