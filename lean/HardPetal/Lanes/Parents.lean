import HardPetal.Lanes.Cover

namespace HardPetal.Lanes
open FigureEight

def rootMask (t : Table) (initial : Bool) :=
  let u := span t.size
  if initial then eqRow u t.data (f.map (digit u)) else 0

def accounting (t : Table) (initial : Bool) (r s e x a : List Hint) :=
  subset (span t.size) (rootMask t initial ||| someMask Hint.use r |||
    someMask Hint.use s ||| someMask Hint.use e ||| someMask Hint.use x ||| someMask Hint.use a)

def Previous (t : Table) (i : Nat) (s : Table) : Prop :=
  ∃ j, j<s.size ∧ num j s.rank < num i t.rank ∧ Follows (row j s.data) (row i t.data)

/-- A nonempty vertex is either the single initial seed, the image of
an insertion from a previous layer, or the successor of a lower rank. -/
def Incoming (t s a : Table) (initial : Bool) : Prop :=
  ∀ i, i<t.size →
    (initial=true ∧ row i t.data=f) ∨ Previous t i t ∨ Previous t i s ∨
      ∃ p∈a.words, Inserted p (row i t.data)

theorem root_spec {t : Table} {initial : Bool} {i : Nat} (hi : i<t.size)
    (h : on (rootMask t initial) i) : initial=true ∧ row i t.data=f := by
  have hu := on_span.mpr hi
  cases initial
  · simp [rootMask] at h
  · simp only [rootMask,ite_true,on_eqRow hu] at h
    refine ⟨rfl,h.trans ?_⟩
    simp [row,Function.comp_def,num_digit hu]

theorem incoming {t d a : Table} {initial : Bool} {r s e x y : List Hint}
    (vt : t.sane=true) (vd : d.sane=true) (va : a.sane=true)
    (total : accounting t initial r s e x y = true)
    (hr : ∀ h∈r, back t t .rotate h = true)
    (hs : ∀ h∈s, back t t .reflect h = true)
    (he : ∀ h∈e, back t d .erase h = true)
    (hx : ∀ h∈x, back t t .exchange h = true)
    (hy : ∀ h∈y, back t a .insert h = true) : Incoming t d a initial := by
  intro i hi
  have active := subset_spec total (on_span.mpr hi)
  simp only [on_or,on_some] at active
  rcases active with (((((root|⟨h,m,u⟩)|⟨h,m,u⟩)|⟨h,m,u⟩)|⟨h,m,u⟩)|⟨h,m,u⟩)
  · exact .inl (root_spec hi root)
  · exact .inr (.inl (back_spec vt (hr _ m) hi u))
  · exact .inr (.inl (back_spec vt (hs _ m) hi u))
  · exact .inr (.inr (.inl (back_spec vd (he _ m) hi u)))
  · exact .inr (.inl (back_spec vt (hx _ m) hi u))
  · obtain ⟨j,hj,rel⟩ := back_spec va (hy _ m) hi u
    exact .inr (.inr (.inr ⟨_,Table.mem.mpr ⟨j,hj,rfl⟩,rel⟩))

def blank (n : Nat) : Table := ⟨0,List.replicate n [],[]⟩

@[simp] theorem blank_words (n : Nat) : (blank n).words=[] := rfl

theorem blank_sane {n : Nat} : (blank (n+1)).sane=true := by
  simp only [blank,List.replicate_succ,Table.sane]
  simp [subset,span]

def Grows (s d : Table) : Prop :=
  ∀ p∈s.words, ∀ q, Inserted p q → q∈d.words

end HardPetal.Lanes
