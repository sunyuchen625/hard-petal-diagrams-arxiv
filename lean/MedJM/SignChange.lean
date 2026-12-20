import SignOrder

/-! Only the two adjacent gaps see a sign change. In the last
column an even test row closes across gap zero. -/
namespace HardPetal.Sign
noncomputable section
variable {p s t : Word} {m w n : ℕ}

def endGap (w n : ℕ) := if w+2<n then w+2 else 0

def boundary (m w n : ℕ) (a : Vec) : F := (a m-a (m+2))+(a w-a (endGap w n))

def Changes (m w n : ℕ) (z : F) (s : Word) :=
  let old := mask s
  let new := mask (s.map (swapMW m w))
  (new (m+1)-old (m+1))-(new (w+1)-old (w+1))=z*boundary m w n new

theorem boundary_mask (g : m+2≤w) (f : w+1<n) (b : Below n s) (k : s.length%2=0) :
    boundary m w n (mask (s.map (swapMW m w))) =
      (mask s m-mask s (m+2))+(mask s w-mask s (w+2)) := by
  have e : mask (s.map (swapMW m w)) (endGap w n)=mask s (w+2) := by
    unfold endGap
    split
    · exact unchanged g (by omega) (by omega) _
    · rw [atZero,show w+2=n by omega,high b k]
  unfold boundary
  rw [e,unchanged g (by omega : m≠m+1) (by omega),
    unchanged g (by omega : m+2≠m+1) (by omega),unchanged g (by omega : w≠m+1) (by omega)]

theorem allPrefixes (g : m+2≤w) (f : w+1<p.length) (h : IsPetalWord p)
    (o : Ahead p m (w+1) (m+1) w ∨ Ahead p (m+1) w m (w+1)) :
    ∃ z, ∀ s t, p=s++t → s.length%2=0 → Changes m w p.length z s := by
  have A (s t) (e : p=s++t) (k : s.length%2=0) :
      s.Nodup ∧ boundary m w p.length (mask (s.map (swapMW m w))) =
        (mask s m-mask s (m+2))+(mask s w-mask s (w+2)) := by
    have d := h.nodup
    rw [e] at d
    exact ⟨(List.nodup_append.mp d).1,boundary_mask g f (fun _ r =>
      h.mem_lt (by rw [e]; exact List.mem_append_left _ r)) k⟩
  rcases o with o|o
  · refine ⟨1,fun s t e k => ?_⟩
    obtain ⟨d,u⟩ := A s t e k
    obtain ⟨a,b⟩ := o.row h.nodup e
    unfold Changes
    dsimp only
    rw [u,(jump g d m (.inl rfl)).1 a,(jump g d w (.inr rfl)).2 b,one_mul,sub_neg_eq_add]
  · refine ⟨-1,fun s t e k => ?_⟩
    obtain ⟨d,u⟩ := A s t e k
    obtain ⟨a,b⟩ := o.row h.nodup e
    unfold Changes
    dsimp only
    rw [u,(jump g d m (.inl rfl)).2 a,(jump g d w (.inr rfl)).1 b]
    ring

theorem Paired.drop {s : Word} (h : Paired m w (s++t)) (k : s.length%2=0) : Paired m w t := by
  match s with
  | [] => exact h
  | [_] => simp at k
  | _::_::s =>
    simp only [List.cons_append] at h
    exact h.step.2.drop (by simp at k; omega)

theorem allSuffixes {x : ℕ} (g : m+2≤w) (f : w+1<(x::p).length) (h : IsPetalWord (x::p))
    (v : Paired m w p) (z : F) (e : x::p=s++t) (k : t.length%2=0) :
    Changes m w (x::p).length z t := by
  have l := h.1
  rw [e,List.length_append] at l
  have a : Paired m w t := by
    cases s with
    | nil => simp at l; omega
    | cons _ s =>
      obtain ⟨_,rfl⟩ := List.cons.inj e
      exact v.drop (by simp at l; omega)
  have b : Below (x::p).length t :=
    fun _ u => h.mem_lt (by rw [e]; exact List.mem_append_right _ u)
  have j : (t.map (swapMW m w)).length%2=0 := by simpa using k
  unfold Changes
  dsimp only
  rw [boundary_mask g f b k,
    a.align g k (.inl ⟨rfl,rfl⟩),a.align g k (.inr (.inl ⟨rfl,rfl⟩)),
    a.align g k (.inr (.inr ⟨rfl,rfl⟩)),
    (a.swapped g).align g j (.inr (.inl ⟨rfl,rfl⟩))]
  ring

end
end HardPetal.Sign
