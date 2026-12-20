import TintHeight

namespace HardPetal.Tint
open Sign (Below complement flipGap shift)
noncomputable section
variable {p : Word} {d : Dye} {n : ℕ}

theorem rev_even (d : Dye) {p : Word} (k : p.length%2=0) :
    mask d p.reverse=mask d.turn p := by
  match p with
  | [] => rfl
  | [_] => simp at k
  | x::y::p =>
    have e : p.length%2=0 := by simp at k; omega
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,
      evenAppend d p.reverse _ (by simpa using e),rev_even _ e]
    simp only [List.cons_append,List.nil_append,cons,nil,mul_one,Dye.next]
    ac_rfl

theorem Marked.rev (a : Marked d p) : Marked d p.reverse := by
  obtain ⟨L,u,r,c⟩ := a
  refine ⟨L,by rwa [List.length_reverse],r,?_⟩
  intro x y e
  have v := c y.reverse x.reverse (by rw [←List.reverse_append,←e,List.reverse_reverse])
  constructor
  · intro k
    have z := v.2 (by simpa using k)
    rwa [rev_even _ k,Dye.next] at z
  · intro k
    have z := v.1 (by simpa using k)
    rwa [rev_even _ k] at z

theorem row (d : Dye) {p : Word} (b : Below n p) {i : ℕ} (a : i<n) (e : p.length%2=0) :
    mask d (p.map (complement n)) (n-i)=mask d.turn p i := by
  match p with
  | [] => rfl
  | [_] => simp at e
  | x::y::p =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp b
    obtain ⟨w,z⟩ := List.forall_mem_cons.mp v
    have s (k : Dye) (x : ℕ) (h : x<n) :
        test k (complement n x) (n-i)=k.u*test k.turn x i := by
      unfold complement test; split_ifs <;> first | omega | simp
    simp only [List.map_cons,cons,Pi.mul_apply,s _ x u,s _ y w,Dye.next,row d z a (by simp at e; omega)]
    conv => rhs; rw [←one_mul (_*_ : F),←d.unit]
    ring

theorem reflected (b : Below n p) (len : p.length=n) (a : Marked d p) :
    Marked d.turn (p.map (complement n)) := by
  obtain ⟨L,u,r,c⟩ := a
  rw [len] at u
  let g := flipGap n
  have go (k : Dye) (s : Word) (m : Below n s) (e : s.length%2=0)
      (q : L (mask k.turn s)=0) : carried L g (mask k (s.map (complement n)))=0 := by
    refine (u _ _ ?_).trans q
    intro i h
    change mask k (s.map (complement n)) (flipGap n i)=_
    by_cases j : i=0
    · simp [j,flipGap,atZero]
    rw [flipGap,ite_eq_right j,row _ m h e]
  refine ⟨carried L g,?_,?_,?_⟩
  · rw [List.length_map,len]
    exact fun _ _ j => u _ _ (fun i h => j _ (by unfold g flipGap; split <;> omega))
  · intro z
    apply r
    ext v
    change L v=0
    rw [u _ ((v ∘ g) ∘ g) (fun i h => congrArg v (by unfold g flipGap; split_ifs <;> omega))]
    exact DFunLike.congr_fun z (v ∘ g)
  · intro x y w
    obtain ⟨s,t,e,rfl,rfl⟩ := List.map_eq_append_iff.mp w
    simp only [List.length_map]
    have v := c s t e
    subst p
    exact ⟨fun h => go d.turn s (fun _ i => b _ (List.mem_append_left _ i)) h (v.1 h),
      fun h => go d t (fun _ i => b _ (List.mem_append_right _ i)) h (v.2 h)⟩

theorem mirror (h : IsPetalWord p) (u : Marked d p) : Marked d.turn (symWord p) :=
  reflected (n:=p.length) (fun _ i => h.mem_lt (List.mem_reverse.mp i)) List.length_reverse u.rev

theorem sym (h : IsPetalWord p) : Marked d p ↔ Marked d.turn (symWord p) := by
  refine ⟨mirror h,fun u => ?_⟩
  have t := mirror h.symWord u
  rwa [Dye.next,symWord_symWord p (fun _ i => h.mem_lt i)] at t

theorem rot (h : IsPetalWord p) : Marked d p ↔ Marked d (rotHeight p) := by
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
end HardPetal.Tint
