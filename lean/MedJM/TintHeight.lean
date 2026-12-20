import TintRotate

namespace HardPetal.Tint
open Sign (Below shift shift_lt shift_inv)
noncomputable section
variable {p q : Word} {n t : ℕ} {d : Dye}

def carried (L : Dual) (g : ℕ → ℕ) : Dual where
  toFun f := L (f ∘ g)
  map_add' a b := L.map_add (a ∘ g) (b ∘ g)
  map_smul' a b := L.map_smul a (b ∘ g)

theorem map_word (a : Marked d p) (len : p.length=n) (b : Below n p)
    (f g j : ℕ → ℕ) (range : ∀ i, i<n → g i<n)
    (inverse : ∀ i, i<n → j (g i)=i)
    (rule : ∀ (k : Dye) s, Below n s → s.length%2=0 →
      ∃ c : F, ∀ i, i<n → mask k (s.map f) (g i)=c*mask k s i) : Marked d (p.map f) := by
  obtain ⟨L,u,w,h⟩ := a
  rw [len] at u
  have go (k : Dye) (s : Word) (lt : Below n s) (e : s.length%2=0) (z : L (mask k s)=0) :
      carried L g (mask k (s.map f))=0 := by
    obtain ⟨c,r⟩ := rule k s lt e
    change L (mask k (s.map f) ∘ g)=0
    rw [u (mask k (s.map f) ∘ g) (c • mask k s) (fun i hi => r i hi),map_smul,z,smul_zero]
  refine ⟨carried L g,?_,?_,?_⟩
  · rw [List.length_map,len]
    exact fun _ _ k => u _ _ (fun i hi => k _ (range _ hi))
  · intro e
    apply w
    ext k
    change L k=0
    rw [u _ ((k ∘ j) ∘ g) (fun i hi => congrArg k (inverse _ hi).symm)]
    exact DFunLike.congr_fun e (k ∘ j)
  · intro x y e
    obtain ⟨s,r,split,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    simp only [List.length_map]
    have t := h _ _ split
    subst p
    exact ⟨fun l => go d s (fun _ m => b _ (List.mem_append_left _ m)) l (t.1 l),
      fun l => go d.turn r (fun _ m => b _ (List.mem_append_right _ m)) l (t.2 l)⟩

theorem shift_sign (d : Dye) (a : t≤n) {x i : ℕ} (b : x<n) (c : i<n) :
    test d (shift n t x) (shift n t i)=test d.turn x t*test d i t*test d x i := by
  unfold test shift
  split_ifs <;> first | omega | simp

theorem shift_row (d : Dye) (a : t≤n) {p : Word} (b : Below n p) {i : ℕ} (c : i<n)
    (e : p.length%2=0) :
    mask d (p.map (shift n t)) (shift n t i)=mask d.turn p t*mask d p i := by
  match p with
  | [] => simp
  | [_] => simp at e
  | x::y::p =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp b
    obtain ⟨w,z⟩ := List.forall_mem_cons.mp v
    have r : test d i t*test d.turn i t=1 := by unfold test; split <;> simp
    simp only [List.map_cons,cons,Pi.mul_apply,shift_sign _ a u c,shift_sign _ a w c,Dye.next,
      shift_row d a z c (by simp at e; omega)]
    conv => rhs; rw [←one_mul (_*_ : F),←r]
    ring

theorem shift_word (a : t≤n) (len : p.length=n) (b : Below n p) (h : Marked d p) :
    Marked d (p.map (shift n t)) := by
  apply map_word h len b _ (shift n t) (shift n (n-t)) (fun i => shift_lt a)
    (fun i => shift_inv a)
  exact fun k _ m e => ⟨_,fun _ v => shift_row k a m v e⟩

theorem shift_iff (a : t≤n) (len : p.length=n) (b : Below n p) :
    Marked d p ↔ Marked d (p.map (shift n t)) := by
  refine ⟨shift_word a len b,fun h => ?_⟩
  have z := shift_word (Nat.sub_le n t) ((List.length_map ..).trans len) (by
    intro x m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    exact shift_lt a (b _ u)) h
  rw [List.map_map,List.map_congr_left (f:=shift n (n-t) ∘ shift n t) (g:=id) (fun x m => shift_inv a (b x m)),List.map_id] at z
  exact z

end
end HardPetal.Tint
