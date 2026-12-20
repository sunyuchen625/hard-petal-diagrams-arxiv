import SignRotate

namespace HardPetal.Sign
noncomputable section

variable {p q : Word} {n t : ℕ}

def Below (n : ℕ) (p : Word) := ∀ x∈p, x<n

def carried (L : Dual) (g : ℕ → ℕ) : Dual where
  toFun f := L (f ∘ g)
  map_add' a b := L.map_add (a ∘ g) (b ∘ g)
  map_smul' a b := L.map_smul a (b ∘ g)

theorem map_word (a : Marked p) (len : p.length=n) (b : Below n p)
    (f g j : ℕ → ℕ) (range : ∀ i, i<n → g i<n)
    (inverse : ∀ i, i<n → j (g i)=i)
    (rule : ∀ s, Below n s → s.length%2=0 →
      ∃ c : F, ∀ i, i<n → mask (s.map f) (g i)=c*mask s i) : Marked (p.map f) := by
  obtain ⟨L,u,d,h⟩ := a
  rw [len] at u
  have go (s : Word) (lt : Below n s) (e : s.length%2=0) (z : L (mask s)=0) :
      carried L g (mask (s.map f))=0 := by
    obtain ⟨c,r⟩ := rule s lt e
    change L (mask (s.map f) ∘ g)=0
    rw [u (mask (s.map f) ∘ g) (c • mask s) (fun i hi => r i hi),map_smul,z,smul_zero]
  refine ⟨carried L g,?_,?_,?_⟩
  · rw [List.length_map,len]
    exact fun _ _ k => u _ _ (fun i hi => k _ (range _ hi))
  · intro e
    apply d
    ext k
    change L k=0
    rw [u _ ((k ∘ j) ∘ g) (fun i hi => congrArg k (inverse _ hi).symm)]
    exact DFunLike.congr_fun e (k ∘ j)
  · intro x y e
    obtain ⟨s,r,split,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    simp only [List.length_map]
    have t := h _ _ split
    subst p
    exact ⟨fun l => go s (fun _ m => b _ (List.mem_append_left _ m)) l (t.1 l),
      fun l => go r (fun _ m => b _ (List.mem_append_right _ m)) l (t.2 l)⟩

def shift (n t x : ℕ) := if x<t then x+(n-t) else x-t

theorem shift_lt (a : t≤n) {x : ℕ} (b : x<n) : shift n t x<n := by
  unfold shift; split <;> omega

theorem shift_inv (a : t≤n) {x : ℕ} (b : x<n) :
    shift n (n-t) (shift n t x)=x := by
  unfold shift; split_ifs <;> omega

theorem shift_sign (a : t≤n) {x i : ℕ} (b : x<n) (c : i<n) :
    test (shift n t x) (shift n t i)=test x t*test i t*test x i := by
  unfold test shift
  split_ifs <;> first | omega | simp

theorem shift_row (a : t≤n) (b : Below n p) {i : ℕ} (c : i<n) :
    mask (p.map (shift n t)) (shift n t i)=mask p t*(test i t)^p.length*mask p i := by
  induction p with
  | nil => simp
  | cons x p ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp b
    simp only [List.map_cons,mask_cons,Pi.mul_apply,shift_sign a u c,ih v,List.length_cons,pow_succ]
    ring

theorem shift_word (a : t≤n) (len : p.length=n) (b : Below n p) (h : Marked p) :
    Marked (p.map (shift n t)) := by
  apply map_word h len b _ (shift n t) (shift n (n-t)) (fun i => shift_lt a)
    (fun i => shift_inv a)
  intro s m e
  refine ⟨mask s t,fun i v => ?_⟩
  have pow : test i t ^ s.length=1 := by
    rw [show s.length=2*(s.length/2) by omega,pow_mul,test]
    split <;> simp
  rw [shift_row a m v,pow,mul_one]

theorem shift_iff (a : t≤n) (len : p.length=n) (b : Below n p) :
    Marked p ↔ Marked (p.map (shift n t)) := by
  refine ⟨shift_word a len b,fun h => ?_⟩
  have z := shift_word (Nat.sub_le n t) ((List.length_map ..).trans len) (by
    intro x m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    exact shift_lt a (b _ u)) h
  rw [List.map_map,List.map_congr_left (f:=shift n (n-t) ∘ shift n t) (g:=id) (fun x m => shift_inv a (b x m)),List.map_id] at z
  exact z

end
end HardPetal.Sign
