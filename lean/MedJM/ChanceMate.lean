import ChanceLocal

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {x y z u : H m}
def pairedPos (b i j : H m) :=
  ∃ t d, positions b (some (t,d))=i ∧ positions b (some (t,!d))=j

theorem base (b : H m) : positions b none=b := by
  change b+0=b
  exact add_zero b

theorem pair_near (a : pairedPos z x y) : near x y := by
  obtain ⟨t,d,rfl,rfl⟩ := a
  have h : positions z (some (t,false))+1=positions z (some (t,true)) := by
    rw [positions_pair,positions_pair,add_assoc]
    congr 1
    apply Fin.ext
    rw [Fin.val_add_one,ite_eq_right]
    · simp;omega
    intro e
    have v := congrArg Fin.val e
    simp [Fin.val_last] at v
    omega
  cases d
  · exact .inl h.symm
  · exact .inr h.symm

theorem pair_unique (a : pairedPos z x y) (b : pairedPos z x u) : y=u := by
  obtain ⟨t,d,rfl,rfl⟩ := a
  obtain ⟨i,e,v,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((positions z).injective v))
  rfl

theorem count_two (p : P m) (a : x≠y) :
    (∑ i ∈ ({x,y} : Finset (H m))ᶜ, bit (pairedPos (p y) (p x) (p i)))=1 := by
  obtain ⟨k,w⟩ := (positions (p y)).surjective (p x)
  rcases k with _|⟨t,d⟩
  · rw [base] at w
    exact (a (p.injective w.symm)).elim
  obtain ⟨i,h⟩ := p.surjective (positions (p y) (some (t,!d)))
  have e : pairedPos (p y) (p x) (p i) := ⟨t,d,w,h.symm⟩
  have k : i ∈ ({x,y} : Finset (H m))ᶜ := by
    simp only [mem_compl,mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact no_near _ (pair_near e)
    · have := (positions _).injective (h.symm.trans (base (p i)).symm)
      contradiction
  rw [sum_eq_single_of_mem i k]
  · exact yes e
  · exact fun j _ b => no (fun f => b (p.injective (pair_unique f e)))

def mean (f : P m → ℝ) := avg univ f
def Pr (A : P m → Prop) := mean fun p => bit (A p)

theorem prob_edge (h : x≠y) :
    Pr (fun p => near (p x) (p y))=2/(N m-1) := by
  have v := expose (full {x}) (x:=y) (by simp [h.symm])
    (fun p z => bit (near (p x) z))
    (fun p q e => by rw [e x (by simp)])
  simp only [card_singleton,Nat.cast_one,count_one,const univ_nonempty] at v
  rw [Pr,mean,eq_div_iff (by unfold N; linarith [(Nat.cast_nonneg (α:=ℝ) m)] : N m-1≠0),
    mul_comm]
  exact v

theorem prob_pair (a : x≠y) (b : z≠x) (c : z≠y) :
    Pr (fun p => pairedPos (p y) (p x) (p z))=1/(N m-2) := by
  have v := expose (full {x,y}) (x:=z) (by simp [b,c])
    (fun p t => bit (pairedPos (p y) (p x) t))
    (fun p q e => by rw [e x (by simp),e y (by simp)])
  simp only [card_insert_of_notMem (show x∉({y}:Finset (H m)) by simp [a]),
    card_singleton,Nat.cast_add,Nat.cast_one,count_two _ a,const univ_nonempty] at v
  rw [Pr,mean,eq_div_iff (by unfold N;linarith [(Nat.cast_nonneg (α:=ℝ) m)] : N m-2≠0),
    mul_comm,show (2:ℝ)=1+1 by norm_num]
  exact v

end
end PetalProbability.Chance
