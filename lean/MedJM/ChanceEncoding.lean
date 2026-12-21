import ChanceSubset

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {x y z : H m} {s : Finset (H m)} {p : P m} {j : ℕ}

def label (p : P m) (z : H m) (v : Fin (m+2) × Bool) :=
  p.symm (positions (p z) (some v))
def encode (p : P m) (z : H m) (s : Finset (H m)) :=
  univ.filter fun i => label p z (i,false)∈s

theorem matched (p : P m) (z : H m) (i : Fin (m+2)) (d : Bool) :
    Match p z (label p z (i,d)) (label p z (i,!d)) :=
  ⟨i,d,(p.apply_symm_apply _).symm,(p.apply_symm_apply _).symm⟩

theorem code_in {i : Fin (m+2)} {d : Bool} (h : Closed p z s) :
    i∈encode p z s ↔ label p z (i,d)∈s := by
  simp only [encode,mem_filter,mem_univ,true_and]
  cases d
  · rfl
  exact h _ _ (matched p z i false)

theorem recover (h : Closed p z s) (v : z∉s) :
    (liftPairs (encode p z s)).image (label p z)=s := by
  ext a
  constructor
  · intro t
    obtain ⟨⟨i,d⟩,b,rfl⟩ := mem_image.mp t
    exact (code_in h).mp (mem_product.mp b).1
  intro t
  obtain ⟨i,k⟩ := (positions (p z)).surjective (p a)
  rcases i with _|⟨i,d⟩
  · rw [base] at k;exact (v ((p.injective k).symm ▸ t)).elim
  have u : label p z (i,d)=a := p.symm_apply_eq.mpr k
  exact mem_image.mpr ⟨(i,d),mem_product.mpr ⟨(code_in (d:=d) h).mpr (u ▸ t),mem_univ _⟩,u⟩

theorem code_size (h : Closed p z s) (v : z∉s) :
    s.card=2*(encode p z s).card := by
  have u : Function.Injective (label p z) :=
    fun _ _ a => Option.some.inj ((positions _).injective (p.symm.injective a))
  have t := congrArg Finset.card (recover h v)
  rw [card_image_of_injective _ u,liftPairs,card_product,card_univ,Fintype.card_bool,
    Nat.mul_comm] at t
  exact t.symm

def selections (x y z : H m) (j : ℕ) := (others x y z).powersetCard (2*j)

theorem leftover (k : s ⊆ others x y z) : x∉s ∧ y∉s ∧ z∉s :=
  ⟨fun a => mem_compl.mp (k a) (by simp),fun a => mem_compl.mp (k a) (by simp),
    fun a => mem_compl.mp (k a) (by simp)⟩

theorem layer_size (p : P m) (x y z : H m) (j : ℕ) :
    (∑ s ∈ selections x y z j, bit (isolate x y z s p)) ≤
      (m+1).choose j*bit (Match p z x y) := by
  by_cases h : Match p z x y
  · rw [yes h,mul_one]
    obtain ⟨i,d,r,_⟩ := h
    let v := fun s => isolate x y z s p
    let D := (selections x y z j).filter v
    have g {s} (e : s∈D) :
        Closed p z s ∧ x∉s ∧ z∉s ∧ s.card=2*j := by
      obtain ⟨a,_,b⟩ := mem_filter.mp e
      have t := mem_powersetCard.mp a
      exact ⟨b,(leftover t.1).1,(leftover t.1).2.2,t.2⟩
    have e : (∑ s ∈ selections x y z j, bit (isolate x y z s p))=(D.card:ℝ) := by
      change (∑ s ∈ selections x y z j, bit (v s)) = _
      simp [D,bit]
    rw [e,Nat.cast_le]
    let T := (univ.erase i).powersetCard j
    have k : T.card=(m+1).choose j := by
      rw [show T=_ from rfl,card_powersetCard,card_erase_of_mem (mem_univ i),card_univ,
        Fintype.card_fin]
      rfl
    rw [←k]
    apply card_le_card_of_injOn (encode p z)
    · intro s a
      obtain ⟨c,l,u,w⟩ := g a
      apply mem_powersetCard.mpr
      refine ⟨?_,by have := code_size c u;omega⟩
      intro t b
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      rintro rfl
      exact l ((p.symm_apply_eq.mpr r) ▸ (code_in (d:=d) c).mp b)
    · intro s a t b e
      have u := g a
      have v := g b
      exact (recover u.1 u.2.2.1).symm.trans (by rw [e,recover v.1 v.2.2.1])
  simp [isolate,h,bit]

theorem isolation_bound (b : x≠y) (u : z≠x) (v : z≠y)
    (h : s ⊆ others x y z) (c : s.card=2*j) (l : j≤m+1) :
    Pr (isolate x y z s) ≤ f (m+1) j / (N m-2) := by
  have n : (others x y z).card=2*(m+1) := by
    simp [others,card_compl,b,u.symm,v.symm,H,Height]
    omega
  have d := mono (s:=univ) fun p _ => layer_size p x y z j
  rw [sums,mul,show avg univ (fun p => bit (Match p z x y))=_ from prob_pair u.symm b.symm v.symm] at d
  have e : ∀ t ∈ selections x y z j, avg univ (fun p => bit (isolate x y z t p)) =
      Pr (isolate x y z s) := by
    intro t k
    obtain ⟨i,g⟩ := mem_powersetCard.mp k
    exact same_chance i h (g.trans c.symm)
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,selections,card_powersetCard,n] at d
  have a : 0<((2*(m+1)).choose (2*j):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [f,div_right_comm,le_div_iff₀ a,mul_comm]
  exact d.trans_eq (by ring)

end
end PetalProbability.Chance
