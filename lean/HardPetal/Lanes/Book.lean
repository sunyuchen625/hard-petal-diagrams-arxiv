import HardPetal.Lanes.Leaf

namespace HardPetal.Lanes
open FigureEight

structure Book where
  a : Table
  b : Table
  c : Table
  d : Table

def emptyBook : Book := ⟨blank 7,blank 9,blank 11,blank 13⟩
def Book.pages (b : Book) := [b.a,b.b,b.c,b.d]
def Book.words (b : Book) := b.a.words ++ (b.b.words ++ (b.c.words ++ b.d.words))
def Book.inputs (b : Book) := b.a.words ++ (b.b.words ++ b.c.words)
def Book.size (b : Book) := b.a.size + (b.b.size + (b.c.size + b.d.size))

structure Certified (b a : Book) (initial : Bool) : Prop where
  seven : Page b.a 7 (blank 5) b.b (blank 5) initial
  nine : Page b.b 9 b.a b.c a.a initial
  eleven : Page b.c 11 b.b b.d a.b initial
  thirteen : Page b.d 13 b.c (blank 15) a.c initial

structure Linked (a b : Book) : Prop where
  seven : Grows a.a b.b
  nine : Grows a.b b.c
  eleven : Grows a.c b.d

variable {b a : Book} {initial : Bool} {p q : Word} {n : Nat} {s u d t : Table}

theorem Page.width (g : Page t n d u s initial) {p : Word} (hp : p∈t.words) : p.length=n := by
  obtain ⟨i,_,rfl⟩ := Table.mem.mp hp
  rw [row_len,g.length]

theorem Page.first (g : Page t n d u s initial) {p : Word} (hp : p∈t.words) : p.head?=some 0 := by
  obtain ⟨i,hi,rfl⟩ := Table.mem.mp hp
  exact (Table.sane_spec g.sane hi).1

theorem Page.filter (g : Page t n d u s initial) (k : Nat) :
    (t.words.filter fun p => p.length == k) = if n=k then t.words else [] := by
  split
  · next h => exact List.filter_eq_self.mpr fun p hp => beq_iff_eq.mpr ((g.width hp).trans h)
  · next h =>
    exact List.filter_eq_nil_iff.mpr fun p hp eq => h ((g.width hp).symm.trans (beq_iff_eq.mp eq))

theorem Book.mem : p ∈ b.words ↔ ∃ t∈b.pages, p∈t.words := by
  simp only [Book.words,Book.pages,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem Book.len (b : Book) : b.words.length=b.size := by
  simp only [Book.words,Book.size,List.length_append,Table.length]

theorem Certified.shape (c : Certified b a initial) (hp : p∈b.words) :
    p.head?=some 0 ∧ (p.length=7 ∧ b.a.size>0 ∨ p.length=9 ∨ p.length=11 ∨ p.length=13) := by
  simp only [Book.words,List.mem_append] at hp
  rcases hp with h|h|h|h
  · obtain ⟨i,hi,_⟩ := Table.mem.mp h
    exact ⟨c.seven.first h,.inl ⟨c.seven.width h,by omega⟩⟩
  · exact ⟨c.nine.first h,.inr (.inl (c.nine.width h))⟩
  · exact ⟨c.eleven.first h,.inr (.inr (.inl (c.eleven.width h)))⟩
  · exact ⟨c.thirteen.first h,.inr (.inr (.inr (c.thirteen.width h)))⟩

theorem Certified.inputs (c : Certified b a initial) :
    p∈b.inputs ↔ p∈b.words ∧ p.length+2≤13 := by
  simp only [Book.inputs,Book.words,List.mem_append]
  have h₇ := c.seven.width (p:=p)
  have h₉ := c.nine.width (p:=p)
  have h₁ := c.eleven.width (p:=p)
  have h₃ := c.thirteen.width (p:=p)
  grind

theorem Linked.grow (l : Linked a b) (hp : p∈a.inputs) (e : Inserted p q) : q∈b.words := by
  simp only [Book.inputs,List.mem_append] at hp
  simp only [Book.words,List.mem_append]
  rcases hp with h|h|h
  · exact .inr (.inl (l.seven p h q e))
  · exact .inr (.inr (.inl (l.nine p h q e)))
  · exact .inr (.inr (.inr (l.eleven p h q e)))

theorem Certified.stable (c : Certified b a initial) (hp : p∈b.words) (e : Follows p q) :
    q∈b.words ∧ q.length≤p.length := by
  simp only [Book.words,List.mem_append] at hp ⊢
  rcases hp with h|h|h|h
  · rcases c.seven.out.stable p h q e with h'|⟨k,_⟩
    · exact ⟨.inl h',by rw [c.seven.width h,c.seven.width h']; exact Nat.le_refl _⟩
    · simp at k
  · rcases c.nine.out.stable p h q e with h'|⟨k,k'⟩
    · exact ⟨.inr (.inl h'),by rw [c.nine.width h,c.nine.width h']; exact Nat.le_refl _⟩
    · exact ⟨.inl k,by omega⟩
  · rcases c.eleven.out.stable p h q e with h'|⟨k,k'⟩
    · exact ⟨.inr (.inr (.inl h')),by rw [c.eleven.width h,c.eleven.width h']; exact Nat.le_refl _⟩
    · exact ⟨.inr (.inl k),by omega⟩
  · rcases c.thirteen.out.stable p h q e with h'|⟨k,k'⟩
    · exact ⟨.inr (.inr (.inr h')),by rw [c.thirteen.width h,c.thirteen.width h']; exact Nat.le_refl _⟩
    · exact ⟨.inr (.inr (.inl k)),by omega⟩

/-- A ranking proof of the reverse inclusion for a whole layer. -/
theorem Certified.induction (c : Certified b a initial) (P : Word → Prop)
    (root : initial=true → P f)
    (seed : ∀ p∈a.inputs, ∀ q, Inserted p q → P q)
    (next : ∀ p, P p → ∀ q, Follows p q → P q) (hp : p∈b.words) : P p := by
  suffices all : ∀ r, ∀ t∈b.pages, ∀ i, i<t.size → num i t.rank=r → P (row i t.data) by
    obtain ⟨t,mt,pt⟩ := Book.mem.mp hp
    obtain ⟨i,hi,rfl⟩ := Table.mem.mp pt
    exact all _ t mt i hi rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro t mt i hi eq
    have use {s u : Table} (src : Incoming t s u initial)
        (ms : s∈b.pages ∨ s.size=0) (mu : ∀ w∈u.words,w∈a.inputs) : P (row i t.data) := by
      rcases src i hi with ⟨st,e⟩|⟨j,hj,lt,rel⟩|⟨j,hj,lt,rel⟩|⟨w,hw,ins⟩
      · rw [e]; exact root st
      · exact next _ (ih _ (eq ▸ lt) _ mt j hj rfl) _ rel
      · rcases ms with h|h
        · exact next _ (ih _ (eq ▸ lt) _ h j hj rfl) _ rel
        · omega
      · exact seed w (mu w hw) _ ins
    simp only [Book.pages,List.mem_cons,List.not_mem_nil,or_false] at mt
    rcases mt with rfl|rfl|rfl|rfl
    · exact use c.seven.sources (.inl (by simp [Book.pages])) (by simp)
    · exact use c.nine.sources (.inl (by simp [Book.pages]))
        (fun w hw => List.mem_append_left _ hw)
    · exact use c.eleven.sources (.inl (by simp [Book.pages]))
        (fun w hw => List.mem_append_right _ (List.mem_append_left _ hw))
    · exact use c.thirteen.sources (.inr rfl)
        (fun w hw => List.mem_append_right _ (List.mem_append_right _ hw))

theorem Certified.nodup (c : Certified b a initial) : b.words.Nodup := by
  simp only [Book.words,List.nodup_append,List.mem_append]
  have h₇ := fun p => c.seven.width (p:=p)
  have h₉ := fun p => c.nine.width (p:=p)
  have h₁ := fun p => c.eleven.width (p:=p)
  have h₃ := fun p => c.thirteen.width (p:=p)
  refine ⟨Table.nodup c.seven.sorted,⟨Table.nodup c.nine.sorted,
    ⟨Table.nodup c.eleven.sorted, Table.nodup c.thirteen.sorted,?_⟩,?_⟩,?_⟩ <;> grind

theorem Certified.filter (c : Certified b a initial) (k : Nat) :
    (b.words.filter fun p => p.length == k) =
    (if 7=k then b.a.words else []) ++ ((if 9=k then b.b.words else []) ++
    ((if 11=k then b.c.words else []) ++ (if 13=k then b.d.words else []))) := by
  simp only [Book.words,List.filter_append,c.seven.filter,c.nine.filter,c.eleven.filter,c.thirteen.filter]

end HardPetal.Lanes
