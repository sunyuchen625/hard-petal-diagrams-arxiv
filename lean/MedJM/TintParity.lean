import TintBalance

namespace HardPetal.Tint
open Sign (Edge)
noncomputable section
variable {m w x i a b : ℕ} {p s t : Word}

def atGap (d : Dye) (p : Word) (i : ℕ) := if p.idxOf i%2=0 then d else d.turn

theorem skip (d : Dye) (h : x≠i) (s : Word) : atGap d (x::s) i=atGap d.turn s i := by
  simp only [atGap,List.idxOf_cons_ne _ h,Dye.next]; split_ifs <;> first | rfl | omega

theorem opposite (d : Dye) {p : Word} (n : p.Nodup) (e : Edge p a b) :
    atGap d p b=(atGap d p a).turn := by
  match p with
  | [] | [_] => obtain ⟨_,_,z,_⟩ := e; simp [pairsAdj] at z
  | x::y::p =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at n
    rcases Sign.Edge.step.mp e with j|j
    · have z := n.1.1
      rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [atGap,List.idxOf_cons_ne _ z]
    · have k (i : ℕ) (h : i∈p) : atGap d (x::y::p) i=atGap d p i := by
        rw [skip d (by rintro rfl; exact n.1.2 h),skip d.turn (by rintro rfl; exact n.2.1 h)]
        rfl
      rw [k b j.mem.2,k a j.mem.1,opposite _ n.2.2 j]

theorem inTail (d : Dye) (n : (x::p).Nodup) (e : Edge p a b) :
    atGap d (x::p) b=(atGap d (x::p) a).turn := by
  have k := List.nodup_cons.mp n
  rw [skip d (by rintro rfl; exact k.1 e.mem.2 : x≠b),
    skip d (by rintro rfl; exact k.1 e.mem.1 : x≠a),opposite _ k.2 e]

theorem adjacent (d : Dye) (i : ℕ) (s : Word) (n : s.Nodup) :
    mask d s (i+1) = (if i∈s then (atGap d s i).u else 1) * mask d s i := by
  induction s generalizing d with
  | nil => simp
  | cons x s ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    by_cases a : x=i
    · subst x; simp [test,ih d.turn v,u,atGap]
    have z : test d x (i+1)=test d x i := by unfold test; split_ifs <;> first | rfl | omega
    simp only [List.mem_cons,Ne.symm a,false_or,cons,Pi.mul_apply,ih d.turn v,z,skip d a]
    ring

theorem atPrefix (d : Dye) (n : p.Nodup) (e : p=s++t) (h : i∈s) :
    mask d s (i+1) = (atGap d p i).u * mask d s i := by
  subst p
  rw [adjacent _ _ _ (List.nodup_append.mp n).1,ite_eq_left h,atGap,atGap,List.idxOf_append_of_mem h]

theorem unchanged (d : Dye) {i : ℕ} (a : i≠m+1) (b : i≠w+1) (s : Word) :
    mask d (s.map (swapMW m w)) i=mask d s i := by
  induction s generalizing d with
  | nil => rfl
  | cons x s ih =>
    have h : test d (swapMW m w x) i=test d x i := by
      unfold test swapMW; split_ifs <;> first | rfl | omega
    simp only [List.map_cons,cons,Pi.mul_apply,h,ih]

theorem renumber (g : m+2≤w) (d : Dye) (s : Word) (i : ℕ) :
    atGap d (s.map (swapMW m w)) (swapMW m w i)=atGap d s i := by
  have f := Function.LeftInverse.injective (swapMW_invol m w g)
  suffices (s.map (swapMW m w)).idxOf (swapMW m w i)=s.idxOf i by rw [atGap,atGap,this]
  induction s with
  | nil => rfl
  | cons x s ih => simp only [List.map_cons,List.idxOf_cons,beq_iff_eq,f.eq_iff,ih]

end
end HardPetal.Tint
