import BlockLock
import HardPetal.OmegaSpectrum

/-! A designated height need not be the cutting height in either order.
Insert the inner permutation in the given representative, then relate it
to the two-cut normal form. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

def image (z : Nat) (p : Word) (x : Nat) : Word :=
  if x<z then [x] else if x=z then raised z p else [x+p.length-1]

def inflate (z : Nat) (p q : Word) : Word := q.flatMap (image z p)

theorem cat (z : Nat) (p q u : Word) :
    inflate z p (q++u) = inflate z p q ++ inflate z p u := by
  simp only [inflate,List.flatMap_append]

theorem avoid (h : z∉q) (p : Word) :
    inflate z p q = q.map (fun x => if x<z then x else x+p.length-1) := by
  induction q with
  | nil => rfl
  | cons a t ih =>
    simp at h
    change image z p a ++ inflate z p t = _
    rw [ih h.2]
    by_cases l : a<z <;> simp [image,l,Ne.symm h.1]

theorem parity (hp : p.length%2=1) (z : Nat) (q : Word) :
    (inflate z p q).length % 2 = q.length % 2 := by
  induction q with
  | nil => rfl
  | cons a t ih =>
    change (image z p a ++ inflate z p t).length%2=_
    simp only [List.length_append,List.length_cons,image]
    split
    · simp; omega
    split <;> simp [raised] <;> omega

theorem circle (hq : IsPetalWord q) (hz : z<q.length) :
    ∃ l r : Word, q=l++z::r ∧ z∉r++l ∧ Recut q (z::(r++l)) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (hq.perm_range.mem_iff.mpr (List.mem_range.mpr hz))
  have c := (Recut.refl _).cut (swapCut l (z::r))
  change Recut _ (z::(r++l)) at c
  exact ⟨l,r,rfl,(List.nodup_cons.mp (c.petal hq).nodup).1,c⟩

theorem inflated_cut (l r p : Word) (z : Nat) : Recut (inflate z p (l++z::r))
    (raised z p ++ inflate z p (r++l)) := by
  rw [cat,cat]
  have c := (Recut.refl _).cut (swapCut (inflate z p l) (inflate z p (z::r)))
  simpa [inflate,image,List.append_assoc] using c

theorem size (hq : IsPetalWord q) (hz : z<q.length) (p : Word) :
    (inflate z p q).length = p.length + q.length - 1 := by
  obtain ⟨l,r,rfl,n,_⟩ := circle hq hz
  have c := inflated_cut l r p z
  rw [← c.length,avoid n]
  simp [raised]; omega

theorem recut_rigid (hq : IsPetalWord q) (g : Rigid q) (c : Recut q u) : Rigid u :=
  fun v d => g v ((recut_iff_orbit hq).mp (compose c ((recut_iff_orbit (c.petal hq)).mpr d)))

private theorem offset (hx : x<N) (hz : z<N) (h : 0<a) :
    (a+((x+(N-z))%N)-1+z)%(a+N-1) = if x<z then x else x+a-1 := by
  split
  · rw [Nat.mod_eq_of_lt (by omega : x+(N-z)<N),
        Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : N≤x+(N-z)),
        Nat.mod_eq_of_lt (by omega : x+(N-z)-N<N),Nat.mod_eq_of_lt (by omega)]
    omega

theorem normalized (hp : IsPetalWord p) (hq : IsPetalWord q) (hz : z<q.length) :
    ∃ t, Recut q (0::t) ∧ (IsPetalWord (substitute p t) →
      Recut (substitute p t) (inflate z p q)) := by
  obtain ⟨l,r,rfl,ne,cut⟩ := circle hq hz
  let M := (l++z::r).length
  let f := fun x => (x+(M-z))%M
  have first : f z=0 := by
    have hz' : z<M := hz
    rw [show f z=(z+(M-z))%M from rfl, Nat.add_sub_of_le hz'.le,Nat.mod_self]
  have shift := shift_recut (cut.petal hq) (M-z)
  rw [cut.length] at shift
  change Recut _ (f z :: (r++l).map f) at shift
  rw [first] at shift
  refine ⟨_,compose cut shift,fun h => ?_⟩
  have back := shift_recut h z
  have len : (substitute p ((r++l).map f)).length=p.length+M-1 := by
    simp [substitute,M]; omega
  rw [len] at back
  let g := fun x => (x+z)%(p.length+M-1)
  have hz' : z<M := hz
  have inside : p.map g = raised z p := by
    apply List.map_congr_left
    intro x hx; have := hp.mem_lt hx
    exact Nat.mod_eq_of_lt (by omega)
  have outside : (r++l).map ((g ∘ (fun x => p.length+x-1)) ∘ f) = inflate z p (r++l) := by
    rw [avoid ne]
    apply List.map_congr_left
    intro x hx
    have lt := (cut.petal hq).mem_lt (List.mem_cons_of_mem z hx)
    rw [cut.length] at lt
    exact offset lt hz hp.2.1
  have backEq : (substitute p ((r++l).map f)).map g = raised z p ++ inflate z p (r++l) := by
    unfold substitute
    rw [List.map_append,inside,List.map_map,List.map_map,outside]
  rw [backEq] at back
  refine compose back ?_
  have c := (Recut.refl _).cut (swapCut (inflate z p (z::r)) (inflate z p l))
  simpa [inflate,image,List.append_assoc] using c

theorem at_height (hp : IsPetalWord p) (hn : 1<p.length) (h : Safe p)
    (hq : IsPetalWord q) (hm : 5≤q.length) (rigid : Rigid q) (hz : z<q.length) :
    IsPetalWord (inflate z p q) ∧ ∀ u, Recut (inflate z p q) u → Safe u := by
  obtain ⟨t,c,r⟩ := normalized hp hq hz
  obtain ⟨val,_,safe⟩ := lemma42 hp hn h (c.petal hq) (c.length.symm ▸ hm)
    (recut_rigid hq rigid c)
  exact ⟨(r val).petal val,fun u b => safe u (compose (r val) b)⟩

theorem inflate_raised (a z : Nat) (p q : Word) (h : 1≤p.length) :
    inflate (z+a) p (raised a q) = raised a (inflate z p q) := by
  induction q with
  | nil => rfl
  | cons x q ih =>
    change image (z+a) p (x+a) ++ inflate (z+a) p (raised a q) =
      raised a (image z p x ++ inflate z p q)
    rw [ih]; unfold raised; rw [List.map_append]
    congr 1
    simp only [image,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
    split
    · rfl
    split
    · simp [raised,List.map_map,Function.comp_def, Nat.add_assoc]
    · simp; omega

theorem low (l : Word) (h : ∀ x∈l,x<z) (p : Word) : inflate z p l = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change image z p x ++ inflate z p l = _
    rw [ih (by intro a ha; exact h a (by simp [ha]))]
    simp [image,h x (by simp)]

end HardPetal.Block
#print axioms HardPetal.Block.at_height
