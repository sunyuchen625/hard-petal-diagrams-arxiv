import FrequencyMark

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


theorem cuts {P : Matrix} {F : Matrix → ℕ} {f : Word → Prop}
    (l : 0<P.length) (t : ∀ j, on (F (cut j P)) i ↔ f (row i (cut j P))) :
    on (someMask (fun j => F (cut j P)) (List.range P.length)) i ↔
    ∃ w, CyclicEq (row i P) w ∧ f w := by
  rw [reduced (by simpa)]
  simp only [on_some,List.mem_range,t,row_cut,row_len]

def one (u : ℕ) (P : Matrix) :=
  someMask (fun b => someMask (fun a => mono u a b P) (List.range b))
    (List.range P.length)

def chords (u : ℕ) (P : Matrix) :=
  someMask (fun j => one u (cut j P)) (List.range P.length)

theorem one_ok {P : Matrix} (h : on u i) (e : IsPetalWord (row i P)) :
    on (one u P) i ↔ isolated (row i P) := by
  simp only [one,on_some,List.mem_range,mono_ok h]
  constructor
  · rintro ⟨b,l,a,k,w⟩
    exact has_pair e k (by simpa) w
  intro k
  obtain ⟨a,b,l,t,y⟩ := has_mark e k
  exact ⟨b,by simpa using t,a,l,y⟩

theorem chords_ok {P : Matrix} (h : on u i) (e : IsPetalWord (row i P)) :
    on (chords u P) i ↔ 1∈tests (row i P) := by
  rw [tests_iff e.1]
  exact cuts (F:=one u) (f:=isolated) (P:=P) (by rw [←row_len (i:=i) P];exact e.2.1)
    (fun j => one_ok h (by rw [row_cut];exact e.rotPos j))

end PetalProbability.Frequency
