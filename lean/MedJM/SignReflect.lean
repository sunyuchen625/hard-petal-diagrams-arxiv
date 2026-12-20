import SignHeight

namespace HardPetal.Sign
noncomputable section

variable {p : Word} {n : ℕ}

def complement (n x : ℕ) := n-1-x
def flipGap (n i : ℕ) := if i=0 then 0 else n-i

theorem reflected_row (b : Below n p) {i : ℕ} (a : i<n) :
    mask (p.map (complement n)) (n-i)=(-1:F)^p.length*mask p i := by
  induction p with
  | nil => simp
  | cons x p ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp b
    have e : test (complement n x) (n-i) = -test x i := by
      unfold test complement; split_ifs <;> first | omega | simp
    simp only [List.map_cons,mask_cons,Pi.mul_apply,e,ih v,List.length_cons,pow_succ]
    ring

theorem reflected (b : Below n p) (len : p.length=n) (a : Marked p) :
    Marked (p.map (complement n)) := by
  apply map_word a len b _ (flipGap n) (flipGap n)
  · intro i h; unfold flipGap; split <;> omega
  · intro i h; unfold flipGap; split_ifs <;> omega
  · intro s m e
    refine ⟨1,fun i h => ?_⟩
    by_cases d : i=0
    · simp [d,flipGap,atZero]
    have z : (-1:F)^s.length=1 := by
      rw [show s.length=2*(s.length/2) by omega,pow_mul]; simp
    rw [flipGap,ite_eq_right d,reflected_row m h,z]

theorem reverse_iff : Marked p ↔ Marked p.reverse :=
  ⟨Marked.rev,fun a => by simpa using a.rev⟩

theorem sym (h : IsPetalWord p) : Marked p ↔ Marked (symWord p) := by
  rw [reverse_iff, symWord]
  change Marked p.reverse ↔ Marked (p.reverse.map (complement p.length))
  refine ⟨reflected (fun _ m => h.mem_lt (List.mem_reverse.mp m)) List.length_reverse,
    fun a => ?_⟩
  have t := reflected (n:=p.length) (by
    intro x m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    have w := h.2.1
    unfold complement; omega) (by simp) a
  have e : ∀ x∈p.reverse, (complement p.length ∘ complement p.length) x = id x := by
    intro x m
    have := h.mem_lt (List.mem_reverse.mp m)
    simp only [Function.comp_apply,complement,id_eq]; omega
  rwa [List.map_map,List.map_congr_left e,List.map_id] at t

theorem rot (h : IsPetalWord p) : Marked p ↔ Marked (rotHeight p) := by
  have e : rotHeight p=p.map (shift p.length (p.length-1)) := by
    apply List.map_congr_left
    intro x m
    have k := h.mem_lt m
    rw [shift]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show x+1=p.length by omega,Nat.mod_self]
      omega
  rw [e]
  exact shift_iff (Nat.sub_le ..) rfl (fun _ m => h.mem_lt m)

end
end HardPetal.Sign
