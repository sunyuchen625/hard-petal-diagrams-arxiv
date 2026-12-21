import ChanceFlags

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {s : Panel m} {S T : Finset (H m)} {a b : Flag m} {x y z : H m}

theorem bit_le {p q : Prop} (g : p → q) : bit p ≤ bit q := by
  by_cases t : p
  · rw [yes t,yes (g t)]
  rw [no t];exact nn _

theorem near_free (h : 10≤m) (g : Free s S) (d : S.card≤9) (b : x≠y)
    (a : x ∉ S ∨ y ∉ S) :
    avg s (fun p => bit (near (p x) (p y))) ≤ 4/N m := by
  rcases a with t|t
  · exact near_le h g d t b
  · refine le_trans (mono ?_) (near_le h g d t b.symm)
    exact fun p _ => bit_le (near_symm _ _).mp

theorem marginal (h : 10≤m) (a : Flag m) : Pr (event a) ≤ 4/N m :=
  (mono (fun _ _ => bit_le occurs)).trans
    (near_le h (full ∅) (by simp) (by simp) (ends a).1)

theorem adjacent_reads (x y : H m) :
    Reads {x,y} (fun p => near (p x) (p y)) := by
  intro p q k
  dsimp only
  rw [k x (by simp),k y (by simp)]

theorem two_edges (h : 10≤m) (x y u v : H m) (a : x≠y) (b : u≠v)
    (t : x∉({u,v}:Finset (H m)) ∨ y∉({u,v}:Finset (H m))) :
    Pr (fun p => near (p u) (p v) ∧ near (p x) (p y)) ≤ 16/(N m)^2 := by
  have z : 0<N m := by linarith [big h]
  have d : ({u,v}:Finset (H m)).card ≤ 9 := by
    exact (card_le_two).trans (by omega)
  have j : Free (univ.filter fun p : P m => near (p u) (p v)) {u,v} := by
    simpa using (full (∅ : Finset (H m))).keep (adjacent_reads u v)
  have e := near_free h j d a t
  unfold Pr mean
  simp only [←and_mul]
  rw [restrict]
  have l := near_le h (full ∅) (by simp) (by simp) b
  exact (mul_le_mul l e (lower (fun _ _ => nn _)) (by positivity)).trans_eq (by ring)

theorem joint (h : 10≤m) (d : a≠b) :
    Pr (fun p => event a p ∧ event b p) ≤ 16/(N m)^2 := by
  refine le_trans (mono ?_) (two_edges h _ _ _ _ (ends b).1 (ends a).1 (unusual d.symm))
  exact fun _ _ => bit_le (fun ⟨t,l⟩ => ⟨occurs t,occurs l⟩)

def pin (x y : H m) (p : P m) := p x=y

theorem seen (h : 10≤m) (g : Free s S) (d : S.card≤3) (x : H m) (u : x∉S)
    (a : Flag m) (f : Disjoint (supp a) S) (y : H m) :
    avg s (fun p => bit (p x=y ∧ event a p)) ≤ 8/(N m)^2 := by
  have z : 0<N m := by linarith [big h]
  have r : a.2∉insert x S ∨ tip a∉insert x S := by
    have b := ends a
    simp only [mem_insert,disjoint_left.mp f b.2.1,disjoint_left.mp f b.2.2,or_false]
    by_contra! k
    exact b.1 (k.1.trans k.2.symm)
  have t := card_insert_le x S
  have gf : Free (s.filter (pin x y)) (insert x S) := by
    intro p q k
    change (p∈s.filter (pin x y))=(q∈s.filter (pin x y))
    rw [mem_filter,mem_filter,show (p∈s)=(q∈s) from g (fun i z => k i (mem_insert_of_mem z))]
    unfold pin
    rw [k x (by simp)]
  have e := near_free h gf (by omega) (ends a).1 r
  have k : avg s (fun p => bit (pin x y p)) ≤ 2/N m := pin_le h g (by omega) u y
  change avg s (fun p => bit (pin x y p ∧ event a p)) ≤ _
  simp only [←and_mul]
  rw [restrict]
  have l : avg (s.filter (pin x y)) (fun p => bit (event a p)) ≤ 4/N m :=
    (mono (fun _ _ => bit_le (occurs (a:=a)))).trans e
  exact (mul_le_mul k l (lower (fun _ _ => nn _)) (by positivity)).trans_eq (by ring)

end
end PetalProbability.Chance
