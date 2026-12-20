import TintRule

namespace HardPetal.Tint
open Sign (Ahead Edge)
noncomputable section
variable {m w x : ℕ} {p s t : Word}

theorem before (d : Dye) (g : m+2≤w) (n : s.Nodup) (a : m+1∉s) (b : w∉s) :
    mid m w (mask d s)=inner m w (mask d s) ∧
    mid m w (mask d (s.map (swapMW m w)))=mask d s m-mask d s (w+2) := by
  constructor
  · have u := adjacent d (m+1) s n
    have v := adjacent d w s n
    rw [ite_eq_right a,one_mul] at u
    rw [ite_eq_right b,one_mul] at v
    rw [mid,inner,u,v]
  · have t := n.map (Function.LeftInverse.injective (swapMW_invol m w g))
    have u := adjacent d m _ t
    have v := adjacent d (w+1) _ t
    have a' : m∉s.map (swapMW m w) := by
      rw [Sign.swapped_mem g,(swapMW_eval_lt m w m g).1 rfl]; exact a
    have b' : w+1∉s.map (swapMW m w) := by
      rw [Sign.swapped_mem g,(swapMW_eval_lt m w (w+1) g).2.2.2.1 rfl]; exact b
    rw [ite_eq_right a',one_mul] at u
    rw [ite_eq_right b',one_mul] at v
    rw [mid,u,←v,unchanged d (by omega : m≠m+1) (by omega),
      unchanged d (by omega : w+2≠m+1) (by omega)]

theorem after (d : Dye) (g : m+2≤w) (n : (x::p).Nodup) (e : x::p=s++t)
    (z : Edge p m (w+1)) (a : m∈s) (b : w+1∈s) :
    let u := (atGap d (x::p) m).u
    mid m w (mask d s)=u*(mask d s m-mask d s (w+2)) ∧
    inner m w (mask d s)=u*mid m w (mask d (s.map (swapMW m w))) := by
  dsimp only
  have o := inTail d n z
  constructor
  · have u := atPrefix d n e a
    have v := atPrefix d n e b
    rw [o] at v
    rw [mid,u,v,mul_sub,←mul_assoc _ (atGap _ _ _).turn.u,Dye.unit,one_mul]
  · have i := n.map (Function.LeftInverse.injective (swapMW_invol m w g))
    have r := congrArg (List.map (swapMW m w)) e
    rw [List.map_append] at r
    have u := atPrefix d i r (List.mem_map_of_mem (f:=swapMW m w) a)
    have v := atPrefix d i r (List.mem_map_of_mem (f:=swapMW m w) b)
    rw [renumber g,(swapMW_eval_lt m w m g).1 rfl,
      unchanged d (by omega : m+1+1≠m+1) (by omega)] at u
    rw [renumber g,(swapMW_eval_lt m w (w+1) g).2.2.2.1 rfl,o,
      unchanged d (by omega : w≠m+1) (by omega)] at v
    rw [mid,inner,u,v,mul_sub,←mul_assoc _ (atGap _ _ _).turn.u,Dye.unit,one_mul]

theorem forward (d : Dye) (g : m+2≤w) (f : w+1<(x::p).length) (h : IsPetalWord (x::p))
    (z : Edge p m (w+1)) (a : Ahead p m (w+1) (m+1) w) (e : x::p=s++t) (k : s.length%2=0) :
    Changes m w (x::p).length (.fwd (atGap d (x::p) m)) d s := by
  have b : Sign.Below (x::p).length s :=
    fun _ v => h.mem_lt (by rw [e]; exact List.mem_append_left _ v)
  unfold Changes Rule.action
  rw [(fixed g f b k d).1,(fixed g f b k d).2]
  rcases splitOrder (a.cons x) h.nodup e with ⟨r,l⟩|⟨r,l⟩
  · have n := h.nodup
    rw [e] at n
    obtain ⟨u,v⟩ := before d g (List.nodup_append.mp n).1 r l
    rw [u,v]; simp only [Rule.fwd]; ring
  · obtain ⟨u,v⟩ := after d g h.nodup e z r l
    rw [u,v]; simp only [Rule.fwd]; ring

end
end HardPetal.Tint
