import FrequencyChords

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


/-- An unordered pair of disjoint successor edges on the height circle.
The case in which the second edge crosses zero is included. -/
def pairs (N : ℕ) :=
  (List.range N).flatMap fun a =>
    (((List.range N).filter fun c => decide (a+1<c ∧ (c+1<N ∨ 0<a)))).map
      (fun c => (a,c))

theorem in_pairs {N c : ℕ} : (a,c)∈pairs N ↔
    a+1<c ∧ c<N ∧ (c+1<N ∨ 0<a) := by
  simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  grind

theorem valid {N c : ℕ} (h : 5≤N) (k : (a,c)∈pairs N) :
    Frame N a (inc N a) c (inc N c) := by
  rw [in_pairs] at k
  constructor <;> grind [inc,Suc]

theorem of_frame {N c : ℕ} (h : Frame N a b c d) (e : a<c) :
    (a,c)∈pairs N ∧ b=inc N a ∧ d=inc N c := by
  obtain ⟨_,_,_,_,_,f,g,_,_,_,_⟩ := h
  simp only [inc,in_pairs]
  unfold Suc at f g
  split_ifs <;> omega

def changeAt (N : ℕ) (key : ℕ × ℕ) :=
  sw key.1 (inc N key.1) key.2 (inc N key.2)

def permitted (p : Word) (key : ℕ × ℕ) :=
  test p key.1 (inc p.length key.1) key.2 (inc p.length key.2)

theorem as_key (h : circleX p q) :
    ∃ k∈pairs p.length, permitted p k ∧ q=p.map (changeAt p.length k) := by
  obtain ⟨a,b,c,d,f,t,rfl⟩ := h
  rcases f.ac.lt_or_gt with e|e
  · obtain ⟨j,rfl,rfl⟩ := of_frame f e
    exact ⟨_,j,t,rfl⟩
  rw [f.swap_alt]
  obtain ⟨j,rfl,rfl⟩ := of_frame f.alt e
  exact ⟨_,j,t.alt,rfl⟩

theorem perform (l : 5≤p.length) {e : ℕ × ℕ} (g : e∈pairs p.length)
    (h : permitted p e) : circleX p (p.map (changeAt p.length e)) :=
  ⟨_,_,_,_,valid l g,h,rfl⟩

end PetalProbability.Frequency
