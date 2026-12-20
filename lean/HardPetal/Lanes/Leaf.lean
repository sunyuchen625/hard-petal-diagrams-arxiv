import HardPetal.Lanes.Grow

namespace HardPetal.Lanes

/-- A single nonempty length class in one layer. The fields are true
of the decoded list. Sibling and predecessor tables occur explicitly. -/
structure Page (t : Table) (n : Nat) (down up parent : Table) (initial : Bool) : Prop where
  length : t.data.length = n
  sane : t.sane = true
  sorted : t.sorted = true
  out : Outgoing t down
  sources : Incoming t up parent initial

theorem empty_page (n : Nat) (down up parent : Table) (initial : Bool) :
    Page (blank (n+1)) (n+1) down up parent initial := by
  refine ⟨by simp [blank],blank_sane,?_,⟨by simp⟩,?_⟩
  · simp [Table.sorted,blank,span,subset]
  · simp [Incoming,blank]

structure Data where
  r : List Hint
  s : List Hint
  e : List Hint
  x : List Hint
  pr : List Hint
  ps : List Hint
  pe : List Hint
  px : List Hint
  pa : List Hint

def Data.covers (w : Data) (t : Table) (initial : Bool) :=
  allUsed t w.r && allUsed t w.s && deleteCover t w.e &&
  accounting t initial w.pr w.ps w.pe w.px w.pa

theorem page {t down up parent : Table} {initial : Bool} {n : Nat} (w : Data)
    (len : t.data.length=n) (sane : t.sane=true) (su : up.sane=true) (sa : parent.sane=true)
    (sorted : t.sorted=true)
    (part : w.covers t initial=true) (cover : exchangeCover t w.x=true)
    (or₀ : w.r.all (sent t t .rotate)=true)
    (os₀ : w.s.all (sent t t .reflect)=true)
    (oe₀ : w.e.all (sent t down .erase)=true)
    (ox₀ : w.x.all (sent t t .exchange)=true)
    (ir₀ : w.pr.all (back t t .rotate)=true)
    (is₀ : w.ps.all (back t t .reflect)=true)
    (ie₀ : w.pe.all (back t up .erase)=true)
    (ix₀ : w.px.all (back t t .exchange)=true)
    (ia₀ : w.pa.all (back t parent .insert)=true) :
    Page t n down up parent initial := by
  simp only [Data.covers,Bool.and_eq_true] at part
  obtain ⟨⟨⟨ar,as'⟩,ae⟩,ai⟩ := part
  exact ⟨len,sane,sorted,outgoing sane ar as' ae cover (List.all_eq_true.mp or₀)
      (List.all_eq_true.mp os₀) (List.all_eq_true.mp oe₀) (List.all_eq_true.mp ox₀),
    incoming sane su sa ai (List.all_eq_true.mp ir₀) (List.all_eq_true.mp is₀)
      (List.all_eq_true.mp ie₀) (List.all_eq_true.mp ix₀) (List.all_eq_true.mp ia₀)⟩

/-- Separate kernel reductions bound peak memory on large tables. -/
theorem shard {l : List Hint} {f : Hint → Bool}
    (a : (l.take 2).all f=true) (b : (l.drop 2).all f=true) : l.all f=true := by
  have e := List.all_append (xs:=l.take 2) (ys:=l.drop 2) (f:=f)
  rw [List.take_append_drop,a,b] at e
  exact e

end HardPetal.Lanes
