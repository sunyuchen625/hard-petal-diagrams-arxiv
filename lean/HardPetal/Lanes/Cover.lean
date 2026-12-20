import HardPetal.Lanes.Edges

namespace HardPetal.Lanes
open FigureEight

def allUsed (t : Table) (hs : List Hint) := subset (span t.size) (someMask Hint.use hs)

def deleteCover (t : Table) (hs : List Hint) : Bool :=
  let u := span t.size
  (List.range t.data.length).all fun j =>
    subset (u &&& unit u (cut j t.data))
      (someMask (fun h => h.use &&& eqN u h.a (digit u j)) hs)

def exchangeTest (t : Table) (hs : List Hint) (j m w : Nat) : Bool :=
  let u := span t.size
  subset (u &&& legal u (cut j t.data) (digit u m) (digit u w))
    (someMask (fun h => h.use &&& eqN u h.a (digit u m) &&&
      eqN u h.b (digit u w) &&& eqN u h.c (digit u j)) hs)

def exchangeBand (t : Table) (hs : List Hint) (j : Nat) : Bool :=
  let n := t.data.length
  (List.range n).all fun m => (List.range n).all fun w =>
    if m+2 ≤ w ∧ w+1 < n then exchangeTest t hs j m w else true

def exchangeCover (t : Table) (hs : List Hint) : Bool :=
  (List.range t.data.length).all (exchangeBand t hs)

variable {t d : Table} {i : Nat} {hs : List Hint}

theorem allUsed_spec (hi : i<t.size) (h : allUsed t hs=true) :
    ∃ a ∈ hs, on a.use i :=
  (on_some Hint.use hs).mp (subset_spec h (on_span.mpr hi))

theorem deleteCover_spec (hi : i<t.size) (h : deleteCover t hs=true)
    {j : Nat} (hj : j<(row i t.data).length)
    {v : Word} (e : TMinusAtHead (rotPos j (row i t.data)) v) :
    ∃ a ∈ hs, on a.use i ∧ num i a.a=j := by
  have hu := on_span.mpr hi
  rw [row_len] at hj
  rw [←row_cut] at e
  have q := ((delete_spec hu _ _).mp e).1
  have c := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have a := subset_spec c (on_and.mpr ⟨hu,q⟩)
  simp only [on_some,on_and,on_eqN hu,num_digit hu] at a
  exact a

theorem exchangeCover_spec (hi : i<t.size) (h : exchangeCover t hs=true)
    {j m w : Nat} (hj : j<(row i t.data).length)
    (valid : isValidXMW (pairsAtZero (rotPos j (row i t.data))) (row i t.data).length m w=true) :
    ∃ a ∈ hs, on a.use i ∧ num i a.a=m ∧ num i a.b=w ∧ num i a.c=j := by
  have hu := on_span.mpr hi
  have bounds := valid
  simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,row_len] at bounds
  have hmw := bounds.1.1.1.1
  have hw := bounds.1.1.1.2
  rw [row_len] at hj
  have e := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have r := List.all_eq_true.mp (List.all_eq_true.mp e m (List.mem_range.mpr (by omega)))
    w (List.mem_range.mpr (by omega))
  simp only [hmw,hw,and_self,ite_true,exchangeTest] at r
  have v : on (legal (span t.size) (cut j t.data) (digit (span t.size) m)
      (digit (span t.size) w)) i := by
    rw [legal_spec hu,row_cut,rotPos_length,num_digit hu,num_digit hu]
    exact valid
  have a := subset_spec r (on_and.mpr ⟨hu,v⟩)
  simp only [on_some,on_and,on_eqN hu,num_digit hu,and_assoc] at a
  exact a

structure Outgoing (t d : Table) : Prop where
  stable : ∀ p∈t.words, ∀ q, Follows p q → q∈t.words ∨ (q∈d.words ∧ q.length+2=p.length)

theorem outgoing {r s e x : List Hint} (ok : t.sane=true)
    (r₀ : allUsed t r=true) (s₀ : allUsed t s=true)
    (d₀ : deleteCover t e=true) (x₀ : exchangeCover t x=true)
    (r₁ : ∀ h∈r, sent t t .rotate h=true)
    (s₁ : ∀ h∈s, sent t t .reflect h=true)
    (d₁ : ∀ h∈e, sent t d .erase h=true)
    (x₁ : ∀ h∈x, sent t t .exchange h=true) :
    Outgoing t d := by
  constructor
  intro p hp q next
  obtain ⟨i,hi,rfl⟩ := Table.mem.mp hp
  rcases next with rfl|rfl|⟨j,hj,v,hv|hv,rfl⟩
  · obtain ⟨a,ma,ha⟩ := allUsed_spec hi r₀
    exact .inl (sent_spec ok (r₁ a ma) hi ha trivial)
  · obtain ⟨a,ma,ha⟩ := allUsed_spec hi s₀
    exact .inl (sent_spec ok (s₁ a ma) hi ha trivial)
  · obtain ⟨a,ma,ha,ea⟩ := deleteCover_spec hi d₀ hj hv
    have yes : can (row i t.data) (num i a.a) (num i a.b) (num i a.c) .erase := by
      rw [ea,can,erased hv]
      exact ⟨hj,hv⟩
    have n := sent_spec ok (d₁ a ma) hi ha yes
    rw [raw,ea,erased hv] at n
    right
    refine ⟨n,?_⟩
    obtain ⟨a,b,t',heq,_,rfl⟩ := hv
    have el := congrArg List.length heq
    rw [rotPos_length] at el
    have len (p : Word) : (fromZero p).length = p.length := rotPos_length _ _
    rw [len,el,List.length_map]; simp
  · rw [XMoveAtZero,rotPos_length] at hv
    obtain ⟨odd,big,m,w,g₁,g₂,g₃,g₄,g₅,rfl⟩ := hv
    have valid : isValidXMW (pairsAtZero (rotPos j (row i t.data))) (row i t.data).length m w=true := by
      simp only [isValidXMW,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true]
      exact ⟨⟨⟨⟨g₁,g₂⟩,g₃⟩,g₄⟩,g₅⟩
    obtain ⟨a,ma,ha,ea,eb,ec⟩ := exchangeCover_spec hi x₀ hj valid
    have yes : can (row i t.data) (num i a.a) (num i a.b) (num i a.c) .exchange := by
      rw [ea,eb,ec,can]
      exact ⟨hj,odd,big,valid⟩
    have n := sent_spec ok (x₁ a ma) hi ha yes
    rw [raw,ea,eb,ec] at n
    exact .inl n

end HardPetal.Lanes
