import BlockBoundary
/-! The number of distinguished vertices in the substituted block is
zero, one or four. Two and three would give a common edge. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

theorem ordered (fr : Frame N a b c d) (lt : a<c) :
    a+1=b ∧ b<c ∧ (c+1=d ∨ c+1=N ∧ d=0) := by
  obtain ⟨_,_,_,_,_,i,j,_,_,_,_⟩ := fr
  unfold Suc at i j; exact ⟨by omega,by omega,j⟩

theorem outside_free_of_inner (ha : a<N) (hd : d<N) (hx : N≤x) (hy : N≤y) :
    mark a d x = mark a d y := by
  rw [same_mark]; omega

theorem either_end (n : 0<p.length) : ∃ i, endPt p i := by
  cases p with
  | nil => contradiction
  | cons x l => exact ⟨x,.inl ⟨l,rfl⟩⟩

theorem keep_end {f : Nat → Bool × Bool} {g : Nat → Bool × Bool}
    (t : possible (p++q) (fun x => (f x,g x))) (h : endPt p z)
    (odd : p.length%2=1) (ev : q.length%2=0) (hn : p.Nodup)
    (same : ∀ i ∈ p, i≠z → ∀ j ∈ p, j≠z → (f i,g i)=(f j,g j)) :
    possible (z::q) (fun x => (f x,g x)) := by
  have o : (z::q).length%2=1 := by simp; omega
  rcases h with ⟨u,rfl⟩|⟨u,rfl⟩
  · have e : u.length%2=0 := by simp only [List.length_cons] at odd; omega
    have c : CyclicEq ((z::u)++q) (u++(q++[z])) := by
      simpa using swapCut [z] (u++q)
    have r : (q++[z]).length%2=1 := by simp; omega
    apply possible.cut _ (swapCut q [z])
    apply (t.cut c).drop_even e r
    have zt := (List.nodup_cons.mp hn).1
    exact fun i hi j hj => same i (by simp [hi]) (fun eq => zt (eq ▸ hi))
      j (by simp [hj]) (fun eq => zt (eq ▸ hj))
  · have e : u.length%2=0 := by simp at odd; omega
    rw [List.append_assoc,List.singleton_append] at t
    apply t.drop_even e o
    have zt : z ∉ u := by
      intro hz
      exact (List.nodup_append.mp hn).2.2 z hz z (by simp) rfl
    exact fun i hi j hj => same i (by simp [hi]) (fun eq => zt (eq ▸ hi))
      j (by simp [hj]) (fun eq => zt (eq ▸ hj))

variable (s : Setup p q)
include s

theorem Setup.even : q.length % 2=0 := by
  have i := s.inner.1
  have h := s.whole.1
  simp only [List.length_append] at h
  omega

theorem Setup.which (fr : Frame (p++q).length a b c d) (lt : a<c)
    (t : test (p++q) a b c d) :
    (a<p.length ∧ b<p.length ∧ c<p.length ∧ d<p.length) ∨
    (p.length≤b ∧ p.length≤c ∧ (p.length≤a ∨ p.length≤d)) := by
  obtain ⟨ad,bc⟩ := traversal s.whole fr t
  obtain ⟨e,f,g⟩ := ordered fr lt
  have nq := s.exterior
  rw [List.length_append] at g
  by_cases hi : b<p.length
  · have ha : a<p.length := by omega
    by_cases hc : c<p.length
    · by_cases hd : d<p.length
      · left; exact ⟨ha,hi,hc,hd⟩
      · exact (s.corner (s.across ad ha (by omega)).2 hc (.inl fr.cd)).elim
    · have ends := s.across bc hi (by omega)
      by_cases hd : d<p.length
      · exact (s.corner ends.2 hd (.inr fr.cd)).elim
      have k := s.across ad ha (by omega)
      exact (s.free _ _ (near_of_ends k.1 ends.1 (by omega)) (.inl (.inl e))).elim
  right
  refine ⟨by omega,by omega,?_⟩
  by_cases ha : a<p.length
  · right
    by_cases hd : d<p.length
    · exact (s.free _ _ (s.inside ad ha hd) (.inl (.inr ⟨by omega,by omega⟩))).elim
    omega
  · left; omega

theorem Setup.choose (fr : Frame (p++q).length a b c d)
    (t : test (p++q) a b c d) (h : p.length≤a ∨ p.length≤d) :
    ∃ i, endPt p i ∧ (a=i ∨ p.length≤a) ∧ (d=i ∨ p.length≤d) := by
  have ad := (traversal s.whole fr t).1
  by_cases ha : a<p.length
  · exact ⟨a,(s.across ad ha (by omega)).1,.inl rfl,.inr (by omega)⟩
  by_cases hd : d<p.length
  · exact ⟨d,(s.across ad.sym hd (by omega)).1,.inr (by omega),.inl rfl⟩
  obtain ⟨i,hi⟩ := either_end (show 0<p.length by have := s.n; omega)
  exact ⟨i,hi,.inr (by omega),.inr (by omega)⟩

end HardPetal.Block
#print axioms HardPetal.Block.Setup.which
