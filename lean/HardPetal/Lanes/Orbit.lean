import HardPetal.Lanes.Moves

/-! Simultaneous evaluation of the original test on all height
rotations, both reflections and every traversal cut. -/
namespace HardPetal.Lanes.Orbit
variable {i u : Nat}

def tryPair (u : Nat) (p : Matrix) (v : Dig × Dig) : Nat :=
  let l := less v.1 v.2
  let lo := pick l v.1 v.2
  let hi := pick l v.2 v.1
  anyBits hi &&& legal u p lo (minus hi (digit u 1))

def single (u : Nat) (p : Matrix) := someMask (tryPair u p) (paired p)

def candidate (p : Word) (v : Nat × Nat) : Bool :=
  let m := min v.1 v.2
  let hi := max v.1 v.2
  if hi == 0 then false else isValidXMW (pairsAtZero p) p.length m (hi-1)

theorem try_spec (h : on u i) (p : Matrix) (v : Dig × Dig) :
    on (tryPair u p v) i ↔ candidate (row i p) (readPair i v) = true := by
  simp only [tryPair,on_and,nonzero,legal_spec h,num_minus,num_digit h,if_pick (on_less _ _),
    candidate,readPair]
  split
  · next l =>
    simp only [Nat.min_eq_left (Nat.le_of_lt l),Nat.max_eq_right (Nat.le_of_lt l)]
    simp [show num i v.2 ≠ 0 by omega]
  · next l =>
    simp only [Nat.min_eq_right (Nat.le_of_not_lt l),Nat.max_eq_left (Nat.le_of_not_lt l)]
    by_cases t : num i v.1=0 <;> simp [t]

theorem single_spec (h : on u i) (p : Matrix) (a : p.length%2=1) (b : 5≤p.length) :
    on (single u p) i ↔ hasXMoveAtZeroB (row i p) = true := by
  have t : hasXMoveAtZeroB (row i p) =
      (pairsAtZero (row i p)).any (candidate (row i p)) := by
    unfold hasXMoveAtZeroB
    rw [ite_eq_right (by simp [a,b,row_len])]
    rfl
  rw [t,single,on_some,← row_pairs,List.any_map,List.any_eq_true]
  simp only [try_spec h,Function.comp_apply]

def scanAll (u : Nat) (p : Matrix) :=
  someMask (fun j => single u (cut j p) ||| single u (cut j (flip u p))) (List.range p.length)

def everyCut (p : Word) :=
  (List.range p.length).all fun j => !hasXMoveAtZeroB (rotPos j p) &&
    !hasXMoveAtZeroB (rotPos j (symWord p))

theorem scan_spec (h : on u i) (p : Matrix) (a : p.length%2=1) (b : 5≤p.length) :
    ¬on (scanAll u p) i ↔ everyCut (row i p) = true := by
  have t : (flip u p).length=p.length := by simp [flip]
  have v (j : Nat) := single_spec h (cut j p) (by simpa) (by simpa)
  have w (j : Nat) := single_spec h (cut j (flip u p)) (by simpa [t]) (by simpa [t])
  simp only [scanAll,on_some,on_or,v,w,row_cut,flip_spec h,everyCut,row_len,
    List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  simp

def shifted (u : Nat) (p : Matrix) : Nat → Matrix
  | 0 => p
  | h+1 => turn u (shifted u p h)

theorem shifted_len (u : Nat) (p : Matrix) (h : Nat) : (shifted u p h).length=p.length := by
  induction h <;> simp_all [shifted,turn]

theorem shifted_spec (a : on u i) (p : Matrix) (g : ∀ x∈row i p, x<p.length) (h : Nat) :
    row i (shifted u p h) = (row i p).map (fun x => (x+h)%p.length) := by
  induction h with
  | zero =>
    rw [shifted]
    have z : ∀ x∈row i p, (x+0)%p.length=id x := by
      intro x b; exact Nat.mod_eq_of_lt (g x b)
    rw [List.map_congr_left z,List.map_id]
  | succ h ih =>
    have f : ∀ x∈row i (shifted u p h), x<(shifted u p h).length := by
      rw [ih,shifted_len]
      intro x hx
      obtain ⟨y,j,rfl⟩ := List.mem_map.mp hx
      have := g y j
      exact Nat.mod_lt _ (by omega)
    rw [shifted,turn_spec a _ f,rotHeight,row_len,shifted_len,ih,List.map_map]
    apply List.map_congr_left
    intro x _
    rw [Function.comp_apply,Nat.mod_add_mod,Nat.add_assoc]

def flags (u : Nat) (p : Matrix) :=
  someMask (fun h => scanAll u (shifted u p h)) (List.range p.length)

def passes (p : Word) :=
  (List.range p.length).all fun h => everyCut (p.map fun x => (x+h)%p.length)

theorem flags_spec (h : on u i) (p : Matrix) (a : p.length%2=1) (b : 5≤p.length)
    (g : ∀ x∈row i p, x<p.length) : ¬on (flags u p) i ↔ passes (row i p)=true := by
  have t (j : Nat) := scan_spec h (shifted u p j)
    (by simpa [shifted_len]) (by simpa [shifted_len])
  simp only [flags,on_some,not_exists,not_and,t,shifted_spec h p g,passes,List.all_eq_true,row_len]

end HardPetal.Lanes.Orbit
