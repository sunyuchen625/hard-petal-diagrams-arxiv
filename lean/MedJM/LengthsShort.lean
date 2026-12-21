import LengthsDeal

namespace PetalProbability.Lengths
open Finset Chance Local Marks Series
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def triple (x : H m) (p : P m) := mark x p ∧ pair (x▹3) x (x▹6) p
def large (p : P m) := ∃ r : Cut p, 4≤r.width

theorem shift_index (x : H m) (n : ℕ) : (x-1)▹(n+1)=x▹n := by
  rw [Nat.add_comm n 1,←span,at1,sub_add_cancel]

theorem first (r : Cut p) (d : r.rows.card=0) :
    r.width=1 ∧ mark (r.loc-1) p := by
  obtain ⟨_,v,w⟩ := r.parts
  rw [baseChoices,d,ite_eq_left rfl,mem_singleton] at v
  rw [d,v] at w
  have t : r.width=1 := w
  have a := r.outer
  have b := r.inner
  rw [r.height_eq v,t] at a b
  refine ⟨t,?_⟩
  unfold mark pair
  rw [shift_index _ 0,shift_index _ 2,shift_index _ 4,shift_index _ 1,shift_index _ 3,at0]
  exact ⟨a,b⟩

theorem next (r : Cut p) (d : r.rows.card=1) :
    r.width=3 ∧ triple r.loc p := by
  have k := r.size
  rw [d] at k
  obtain ⟨w,v,i,e,l,u⟩ := onePair r.small r.points r.separate r.filled k
  have a := r.outer
  have b := r.inner
  have c := r.matched (some (some i)) e
  rw [Cut.atRow,Cut.atRow,r.value (some (some (some i),e)) l,
    r.value (some (some (some i),!e)) u] at c
  rw [r.height_eq v,w] at a b
  rw [r.height_eq v] at c
  exact ⟨w,⟨b,c⟩,a⟩

theorem either (r : Cut p) (e : ¬large p) :
    (r.width=1 ∧ mark (r.loc-1) p) ∨ (r.width=3 ∧ triple r.loc p) := by
  have j : r.width<4 := lt_of_not_ge (fun h => e ⟨r,h⟩)
  have := r.width_bounds
  rcases (show r.rows.card=0 ∨ r.rows.card=1 by omega) with u|u
  · exact .inl (first _ u)
  exact .inr (next _ u)

theorem classify (e : clear p) (g : hasExchange p.symm) :
    anyMark p ∨ large p := by
  by_cases w : large p
  · exact .inr w
  obtain ⟨b,x,u,v,k⟩ := g
  obtain ⟨y,o,a,l,t,j,_⟩ := placed k
  rcases either (p:=p) ⟨b,y,o,a,l,t,j,e⟩ w with ⟨_,d⟩|⟨_,d⟩
  · exact .inl ⟨_,member.mpr d⟩
  exact .inl ⟨_,member.mpr d.1⟩

theorem sub_at (x : H m) {k : ℕ} (d : k<2*m+5) : ((x▹k)-x).val=k := by
  rw [atN,add_sub_cancel_left,Fin.val_ofNat,Nat.mod_eq_of_lt d]

theorem placed_pair {j : ℕ} (a : k<2*m+5) (b : j<2*m+5)
    (v : Match p z (x▹k) (x▹j)) : paired p.symm (p z) x k j := by
  obtain ⟨i,d,w,t⟩ := v
  exact ⟨i,d,by rw [entry,w,Equiv.symm_apply_apply,sub_at x a],
    by rw [entry,t,Equiv.symm_apply_apply,sub_at x b]⟩

theorem allowed (k : mark x p) : ExchangeAt p.symm (p (x▹3)) (x▹1) 0 3 := by
  have a (d : ℕ) : (x▹1)▹d=x▹(d+1) := by rw [span,Nat.add_comm]
  have g : Match p (x▹3) (x▹1▹0) (x▹1▹4) := by rw [a,a];exact k.1
  have f : Match p (x▹3) (x▹1▹1) (x▹1▹3) := by rw [a,a];exact k.2
  refine ⟨by decide,by omega,placed_pair (by omega) (by omega) g,
    placed_pair (by omega) (by omega) f,?_⟩
  intro i
  have notin (d : Bool) : entry p.symm (p (x▹3)) (x▹1) i d∉Ico 2 3 := by
    intro t
    have v := mem_Ico.mp t
    have b : entry p.symm (p (x▹3)) (x▹1) i d=2 := by omega
    have y : (x▹3-(x▹1)).val=2 := by
      rw [←a 2,sub_at _ (by omega)]
    have u := sub_left_inj.mp (Fin.ext (b.trans y.symm))
    have l := (positions (p (x▹3))).injective
      (show positions (p (x▹3)) (some (i,d))=positions (p (x▹3)) none by
        rw [Chance.base,←p.symm_apply_eq];exact u)
    contradiction
  exact iff_of_false (notin false) (notin true)

theorem exchange (e : anyMark p) : hasExchange p.symm := by
  obtain ⟨i,k⟩ := e
  exact ⟨_,_,_,_,allowed (member.mp k)⟩

end
end PetalProbability.Lengths
