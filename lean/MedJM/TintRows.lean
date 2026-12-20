import TintPrefix

namespace HardPetal.Tint
open Sign (Edge Paired Ahead)
noncomputable section
variable {m w x : ℕ} {p s t : Word}

theorem reversed (g : m+2≤w) (a : Edge p m (w+1)) (b : Edge p (m+1) w) :
    Edge (p.map (swapMW m w)) m (w+1) ∧ Edge (p.map (swapMW m w)) (m+1) w := by
  have h := a.mapped (swapMW m w)
  have k := b.mapped (swapMW m w)
  rw [(swapMW_eval_lt m w m g).1 rfl,(swapMW_eval_lt m w (w+1) g).2.2.2.1 rfl] at h
  rw [(swapMW_eval_lt m w (m+1) g).2.1 rfl,(swapMW_eval_lt m w w g).2.2.1 rfl] at k
  exact ⟨k,h⟩

theorem reverseOrder (g : m+2≤w) (a : Ahead p (m+1) w m (w+1)) :
    Ahead (p.map (swapMW m w)) m (w+1) (m+1) w := by
  obtain ⟨l,r,e,h,k,q,v⟩ := a
  refine ⟨l.map (swapMW m w),r.map (swapMW m w),by rw [e,List.map_append],?_⟩
  simp only [Sign.swapped_mem g,(swapMW_eval_lt m w m g).1 rfl,
    (swapMW_eval_lt m w (m+1) g).2.1 rfl,(swapMW_eval_lt m w w g).2.2.1 rfl,
    (swapMW_eval_lt m w (w+1) g).2.2.2.1 rfl]
  exact ⟨h,k,q,v⟩

theorem allPrefixes (d : Dye) (g : m+2≤w) (f : w+1<(x::p).length) (h : IsPetalWord (x::p))
    (h' : IsPetalWord ((x::p).map (swapMW m w))) (a : Edge p m (w+1)) (b : Edge p (m+1) w) :
    ∃ r, ∀ s t, x::p=s++t → s.length%2=0 → Changes m w (x::p).length r d s := by
  rcases Sign.order g a b with u|u
  · exact ⟨_,fun _ _ e k => forward d g f h a u e k⟩
  · refine ⟨.back (atGap d ((x::p).map (swapMW m w)) m),fun s t e k => ?_⟩
    have l : Sign.Below (x::p).length s :=
      fun _ v => h.mem_lt (by rw [e]; exact List.mem_append_left _ v)
    apply goBack g f l k
    have y := congrArg (List.map (swapMW m w)) e
    rw [List.map_append,List.map_cons] at y
    rw [List.map_cons] at h'
    have j := forward d g (by simpa using f) h' (reversed g a b).1 (reverseOrder g u)
      y (by simpa using k)
    simpa only [List.map_cons,List.length_cons,List.length_map] using j

theorem allSuffixes (d : Dye) (g : m+2≤w) (f : w+1<(x::p).length) (h : IsPetalWord (x::p))
    (v : Paired m w p) (r : Rule) (e : x::p=s++t) (k : t.length%2=0) :
    Changes m w (x::p).length r d t := by
  have l := h.1
  rw [e,List.length_append] at l
  have a : Paired m w t := by
    cases s with
    | nil => simp at l; omega
    | cons _ s =>
      obtain ⟨_,rfl⟩ := List.cons.inj e
      exact v.drop (by simp at l; omega)
  have b : Sign.Below (x::p).length t :=
    fun _ u => h.mem_lt (by rw [e]; exact List.mem_append_right _ u)
  have j : (t.map (swapMW m w)).length%2=0 := by simpa using k
  unfold Changes Rule.action
  rw [(fixed g f b k d).1,(fixed g f b k d).2]
  unfold inner mid
  rw [align d g k a (.inl ⟨rfl,rfl⟩),align d g k a (.inr (.inl ⟨rfl,rfl⟩)),
    align d g k a (.inr (.inr ⟨rfl,rfl⟩)),align d g j (a.swapped g) (.inr (.inl ⟨rfl,rfl⟩))]
  ring

end
end HardPetal.Tint
