import TintParity

/-! Row operations for an exchange. They involve only the two
affected columns and their neighbours. The upper outer neighbour
is gap zero when the height interval meets the cut. -/
namespace HardPetal.Tint
open Sign (Ahead Paired Edge endGap)
noncomputable section
variable {m w n x : ℕ} {p s t : Word} {d : Dye}

structure Rule where
  a : F
  b : F
  c : F
  ok : a≠0

def Rule.fwd (d : Dye) : Rule := ⟨-d.u,d.u,1,neg_ne_zero.mpr d.nz⟩
def Rule.back (d : Dye) : Rule := ⟨-d.turn.u,1,d.turn.u,neg_ne_zero.mpr d.turn.nz⟩
def mid (m w : ℕ) (a : Vec) : F := a (m+1)-a (w+1)
def outer (m w n : ℕ) (a : Vec) := a m-a (endGap w n)
def inner (m w : ℕ) (a : Vec) := a (m+2)-a w
def Rule.action (r : Rule) (m w n : ℕ) (a : Vec) : F :=
  r.a*mid m w a+r.b*outer m w n a+r.c*inner m w a

def Changes (m w n : ℕ) (r : Rule) (d : Dye) (s : Word) :=
  mid m w (mask d s)=r.action m w n (mask d (s.map (swapMW m w)))

theorem atEnd (d : Dye) (f : w+1<n) (b : Sign.Below n s) (k : s.length%2=0) :
    mask d s (endGap w n)=mask d s (w+2) := by
  unfold endGap
  split
  · rfl
  · rw [atZero,show w+2=n by omega,across _ b k]

theorem fixed (g : m+2≤w) (f : w+1<n) (b : Sign.Below n s) (k : s.length%2=0)
    (d : Dye) :
    outer m w n (mask d (s.map (swapMW m w)))=mask d s m-mask d s (w+2) ∧
    inner m w (mask d (s.map (swapMW m w)))=inner m w (mask d s) := by
  have u : endGap w n≠m+1 ∧ endGap w n≠w+1 := by unfold endGap; split <;> omega
  unfold outer inner
  rw [unchanged d u.1 u.2,atEnd d f b k,
    unchanged d (by omega : m≠m+1) (by omega),
    unchanged d (by omega : m+2≠m+1) (by omega),unchanged d (by omega : w≠m+1) (by omega)]
  exact ⟨rfl,rfl⟩

theorem goBack (g : m+2≤w) (f : w+1<n) (b : Sign.Below n s) (k : s.length%2=0)
    (c : Dye) (e : Changes m w n (.fwd c) d (s.map (swapMW m w))) :
    Changes m w n (.back c) d s := by
  have i : swapMW m w ∘ swapMW m w=id := funext (swapMW_invol m w g)
  unfold Changes Rule.action at e ⊢
  rw [List.map_map,i,List.map_id] at e
  rw [e,(fixed g f b k d).1,(fixed g f b k d).2]
  simp only [Rule.back,Rule.fwd,outer,atEnd d f b k]
  have t := c.unit'
  linear_combination (mask d s m-mask d s (w+2)-mid m w (mask d s)) * t

theorem splitOrder {a b c j : ℕ} (u : Ahead p a b c j) (n : p.Nodup) (e : p=s++t) :
    (c∉s ∧ j∉s) ∨ (a∈s ∧ b∈s) := by
  obtain ⟨l,r,z,h,k,q,v⟩ := u
  rw [z] at n
  have dis := (List.nodup_append.mp n).2.2
  rcases List.append_eq_append_iff.mp (z.symm.trans e) with ⟨i,rfl,_⟩|⟨i,rfl,_⟩
  · right; simp [h,k]
  · exact .inl ⟨fun t => dis _ (List.mem_append_left _ t) _ q rfl,
      fun t => dis _ (List.mem_append_left _ t) _ v rfl⟩

end
end HardPetal.Tint
