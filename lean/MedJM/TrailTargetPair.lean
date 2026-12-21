import TrailCover

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Block Omega Space Petal

structure TwoAt (p w : Word) (N : ℕ) : Prop where
  valid : IsPetalWord w
  size : w.length=N
  rigid : Rigid p → Rigid w
  knot : Spherical (curve w) (curve p)
  lower : ∀ q, ∀ t : Path w q, q.length<N → N+2≤t.peak ∧ 1≤t.inserts
  attains : ∃ q, ∃ s : Path w q, ∃ z : Path q p, s.first ∧
    (s.join z).ordinary ∧ s.peak=N+2 ∧ s.inserts=1 ∧ (s.join z).peak=N+2 ∧
      (s.join z).inserts=1
  value : Least p → Values w N 2

theorem first_two (g : IsPetalWord p) (s : Safe p) (l : p.length+8≤N) (o : N%2=1) :
    ∃ w, TwoAt p w N := by
  obtain ⟨w,_,v,j,rigid,low,op,_,k,_,d,_⟩ := Fixed.theorem14_fixed g s l o
  have e := Space.path v k.bounded
  have bound (q : Word) (t : Path w q) (f : q.length<N) :
      N+2≤t.peak ∧ 1≤t.inserts := by
    have := low _ _ f t.bounded
    have := t.ceiling
    omega
  refine ⟨_,v,j,rigid,e,bound,?_,fun a => values_of_size (from_size v a e rfl d) j⟩
  have a := from_opening op
  rw [j] at a
  obtain ⟨t,b,h,f⟩ := one_path a
  obtain ⟨q,u,z,rfl,m⟩ := t.split_first (by omega)
  have g' := bound q u (by rw [←j];exact m.1)
  refine ⟨q,u,z,m,b,?_,?_,h,f⟩
  · rw [Path.join_peak] at h
    omega
  rw [Path.join_inserts] at f
  omega

theorem both_rigid (g : IsPetalWord p) (s : Safe p) (h : coverNumber p g=1)
    (l : p.length+8≤N) (o : N%2=1) :
    ∃ x y, x≠y ∧ Rigid x ∧ TwoAt p x N ∧ FourAt p y N := by
  obtain ⟨x,a⟩ := first_two g s l o
  obtain ⟨y,b⟩ := first_by_cover g (by rwa [h]) o
  have f : Rigid p := by
    intro q orb u
    refine ⟨?_,one_no_exchange g ((cover_one g).mp h) orb _⟩
    intro i
    have d := (Chords.recut_iff_orbit g).mpr orb
    have z := s.step (reach_recut d le_rfl) d.length
    have := tMinusAtHead_length i
    have := z u (.step _ _ _ le_rfl (.tMinus i) (.refl _ (by omega)))
    omega
  refine ⟨x,y,?_,a.rigid f,a,b⟩
  rintro rfl
  obtain ⟨q,t,z,_,_,_,_,j,_⟩ := a.attains
  have := b.lower p (t.join z) (by omega)
  omega
end HardPetal.Trail
