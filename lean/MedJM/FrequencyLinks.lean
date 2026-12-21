import FrequencyAction

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


variable {h : Hint} {l : List Hint}

def atKey (u : ℕ) (h : Hint) (e : ℕ × ℕ) :=
  eqN u h.a (digit u e.1) &&& eqN u h.b (digit u e.2)

theorem at_key (s : on u i) (h : Hint) (e : ℕ × ℕ) :
    on (atKey u h e) i ↔ key h i=e := by
  simp only [atKey,on_and,on_eqN s,num_digit s,key,Prod.ext_iff]

def link (t : Table) (h : Hint) :=
  let u := span t.size
  subset h.use (route h.tr u) &&
    subset h.use (eqRow u (recenter u (action u t.data h) h.c) (move h.tr t.data))

def follow (t : Table) (h : Hint) (i : ℕ) :=
  (row i t.data).map (changeAt t.data.length (key h i))

theorem lookup (s : i<t.size) (l : link t h=true)
    (a : on h.use i) (p : IsPetalWord (follow t h i)) :
    ∃ j<t.size, Recut (follow t h i) (row j t.data) ∧
    num i (t.rank.map (route h.tr))=num j t.rank := by
  have c := on_span.mpr s
  obtain ⟨f,d⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨j,k,b⟩ := copy f a
  have y := (on_eqRow c _ _).mp (subset_spec d a)
  rw [row_move b] at y
  refine ⟨j,k,?_,read_route b _⟩
  have x : row i (action (span t.size) t.data h)=follow t h i := action_ok c _ _
  rw [←y,←x]
  exact rebase c _ (x.symm ▸ p)

def routes (t : Table) (l : List Hint) :=
  let u := span t.size
  (pairs t.data.length).all fun e =>
    subset (available u t.data e &&& u)
      (someMask (fun h => h.use &&& atKey u h e) l)

theorem routing (s : i<t.size) (a : routes t l=true) (f : l.all (link t)=true)
    (p : circleX (row i t.data) q) (v : IsPetalWord q) :
    ∃ j<t.size, Recut q (row j t.data) := by
  have c := on_span.mpr s
  obtain ⟨e,j,y,rfl⟩ := as_key p
  rw [row_len] at j
  have h : 0<t.data.length := by
    have k := v.2.1
    rwa [List.length_map,row_len] at k
  have b := (available_ok c h _).mpr y
  have t' := subset_spec (List.all_eq_true.mp a e j) (on_and.mpr ⟨b,c⟩)
  obtain ⟨g,k,r⟩ := (on_some ..).mp t'
  obtain ⟨u,o⟩ := on_and.mp r
  have z := (at_key c _ _).mp o
  rw [row_len,←z] at v ⊢
  obtain ⟨n,i,w,_⟩ := lookup s (List.all_eq_true.mp f g k) u v
  exact ⟨n,i,w⟩

end PetalProbability.Frequency
