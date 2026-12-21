import LocalPairs

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

def zone (D T : Finset (H m)) := (touch T).filter (loose D)
def safe (D : Finset (H m)) (p : P m) := ∀ i, loose D i → ¬edge i p

theorem in_zone : i∈zone D T ↔ i∈touch T ∧ loose D i := mem_filter
theorem after (a : D ⊆ T) (b : i∈touch T) (j : H m) (v : j∉touch T) :
    loose (D∪endsOf i) j := by
  obtain ⟨x,t,r⟩ := unique (show j≠i by rintro rfl;contradiction)
  have u : x∉D∪endsOf i := fun l => disjoint_left.mp (outside.mp v)
    (show x∈supp (U j) by simp only [endsOf,mem_insert,mem_singleton] at t;simp [supp];tauto)
    (a ((mem_union.mp l).resolve_right r))
  rcases mem_insert.mp t with k|k
  · exact .inl (k ▸ u)
  exact .inr ((mem_singleton.mp k) ▸ u)

theorem safe_off (a : D ⊆ T) (v : safe D p) : off T p := fun j k =>
  v j (.inl fun h => k (within.mpr (.inl (a h))))

theorem patch (_a : D ⊆ T) (v : off T p) (k : ¬safe D p) :
    ∃ i∈zone D T, edge i p := by
  unfold safe at k
  push Not at k
  obtain ⟨i,t,u⟩ := k
  exact ⟨i,in_zone.mpr ⟨by by_contra l;exact v i l u,t⟩,u⟩

theorem localize (h : 20≤m) (d : D.card≤15) (l : T.card≤17) (a : D⊆T)
    (f : Free s D) (b : i∈zone D T) :
    |avg s (fun p => bit (edge i p)*bit (off T p))-c*avg s (fun p => bit (edge i p))|
      ≤ 15600/(N m)^2 := by
  have t := pos m
  have k : (endsOf i).card≤2 := card_le_two
  have z := card_union_le D (endsOf i)
  rw [Chance.restrict,mul_comm c,←mul_sub,abs_mul,abs_of_nonneg (lower (fun _ _ => nn _))]
  rcases (s.filter (edge i)).eq_empty_or_nonempty with e|e
  · rw [pr,e,card_empty,Nat.cast_zero,zero_div,zero_mul];positivity
  have u := remote h (by omega) l (f.keep (read_edge i)) e (after a (in_zone.mp b).1)
  exact (mul_le_mul (either h f (by omega) (apart i).symm (in_zone.mp b).2)
    u (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem safe_bound (h : 20≤m) (d : D.card≤15) (f : Free s D) (n : s.Nonempty) :
    |avg s (fun p => bit (safe D p))-c| ≤ 4100/N m := by
  have z := pos m
  let E := fun p => ∃ i∈zone D D, edge i p
  have k : ((zone D D).card:ℝ)≤45 := by
    exact_mod_cast (card_filter_le (touch D) (loose D)).trans ((bound D).trans (by omega : 3*D.card≤45))
  have b := union_bound (u:=s) (A:=E) (zone D D) (fun p i => edge i p) (fun _ _ a => a)
    (fun i r => either h f (by omega) (apart i).symm (in_zone.mp r).2)
  have r (p) (_ : p∈s) (x : ¬E p) : safe D p ↔ off D p :=
    ⟨safe_off (Subset.refl _), fun e => by by_contra v;exact x (patch (Subset.refl _) e v)⟩
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add ((change r).trans
    (b.trans (mul_le_mul_of_nonneg_right k (by positivity))))
    (remote h (by omega) (by omega) f n (fun _ e => loose_of e))) ?_)
  field_simp
  norm_num

end
end PetalProbability.Local
