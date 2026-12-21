import TwoCosts

namespace HardPetal.MedJM
open Chords Block Omega Shield
variable {p q : Word} {N : ℕ}

def OneCover (p : Word) : Prop := ∃ x, x < p.length ∧ covers p [x]

private theorem locate {a b : ℕ} {t : Word} (h : (a,b) ∈ pairsAdj t) :
    ∃ u v, t=u++a::b::v ∧ u.length%2=0 := by
  match t with
  | [] | [_] => simp [pairsAdj] at h
  | c::d::l =>
    rw [pairsAdj,List.mem_cons] at h
    rcases h with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨[],l,rfl,rfl⟩
    · obtain ⟨u,v,rfl,hu⟩ := locate e
      exact ⟨c::d::u,v,rfl,by simp; omega⟩

theorem meets_cover {v : Word} {e : Edge} (odd : p.length%2=1)
    (h : covers p v) (c : CyclicEq p q) (g : Chords.clear (pairsAtZero q) e) :
    e.1∈v ∨ e.2∈v := by
  obtain ⟨a,b⟩ := e
  obtain ⟨m,t⟩ := g
  have l := cyclicEq_length c
  match q with
  | [] => simp [pairsAtZero] at m
  | z::r =>
    rw [pairsAtZero] at m t
    obtain ⟨u,w,rfl,hu⟩ := locate m
    rw [pairsAdj_append_even _ _ hu,pairsAdj] at t
    have s : CyclicEq (z::(u++a::b::w)) (a::b::(w++z::u)) := by
      simpa using swapCut (z::u) (a::b::w)
    apply h _ _ _ (cyclicEq_trans c s)
    exact (oneHole_iff _ _).mp ⟨w,z,u,rfl,
      ⟨by simp at l; omega,fun e k => t e (List.mem_append.mpr (.inr (.tail _ k)))⟩,
      ⟨hu,fun e k => t e (List.mem_append.mpr (.inl k))⟩⟩

theorem one_no_exchange (hp : IsPetalWord p) (h : OneCover p) (o : InDihedralOrbit p q)
    (z : Word) : ¬XMoveAtZero q z := by
  intro hx
  obtain ⟨x,_,cv⟩ := h
  have r := (recut_iff_orbit hp).mpr o
  obtain ⟨u,c,e,f,ne,a,b⟩ := recut_pull hp r (two:=true)
    ⟨q,cyclicEq_refl _,two_of_exchange (r.petal hp) hx⟩
  have d := disjoint_word ((Recut.cut (.refl _) c).petal hp) e a.1 f b.1 ne
  have i := meets_cover hp.1 cv c a
  have j := meets_cover hp.1 cv c b
  simp only [List.mem_singleton] at i j
  unfold apart at d
  omega

theorem both_safe (hp : IsPetalWord p) (r : Rigid p) (h : OneCover p)
    (b : p.length+8≤N) (o : N%2=1) :
    ∃ x y, x≠y ∧ Threshold x p N (N+2) ∧ Rigid x ∧ OneRun (N+2) x p ∧
      Threshold y p N (N+4) ∧ Rigid y ∧ 1∉tests y := by
  have s : Safe p := by
    intro v a
    obtain ⟨_,_,_,_,rfl⟩ := r.component hp a
    rw [orbitWord_length]
  obtain ⟨x,_,vx,lx,rx,low,op,_,_,_⟩ := Fixed.theorem14_fixed hp s b o
  have run := from_opening op
  rw [lx] at run
  have t := threshold (by omega : p.length<N) vx lx low run.projections.1
  obtain ⟨a,m,c⟩ := h
  have z : below p [a] := by simpa [below]
  obtain ⟨y,vy,ly,ty,ry,j,py,_⟩ := cover_bound hp z c (by simp) (by simpa using b) o
  have u := threshold (by omega : p.length<N) vy ly j py
  refine ⟨x,y,?_,t,rx r,run,u,ry,ty⟩
  rintro rfl
  have := (u.target _).mp ((t.target _).mpr le_rfl)
  omega

end HardPetal.MedJM
