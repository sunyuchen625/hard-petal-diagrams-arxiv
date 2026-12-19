import BlockProject

/-! The lower bound in Lemma 4.2 with the original StepM and
ReachableBounded relations. The only condition on the carried diagram
is that the original cap does not permit a decrease. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

theorem circleX.length (e : circleX p u) : u.length=p.length := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := e
  simp

theorem Setup.closed (s : Setup p q) (r : Recut (p++q) u) (xv : XMoveAtZero u v) :
    ∃ w, Setup w q ∧ Recut (w++q) v := by
  have hp := r.petal s.whole
  have hv := StepM.preserves_isPetalWord hp (.xMove xv)
  obtain ⟨t,ht,g⟩ := recut_transport hp (fromX hp xv) (inverse s.whole r)
  obtain ⟨w,wp,rfl⟩ := s.locality g
  obtain ⟨safe,hw⟩ := s.minimal.exchange s.inner wp
  refine ⟨w,⟨hw,?_,s.exterior,?_,ht.petal hv,?_,safe,?_⟩,inverse hv ht⟩
  · rw [wp.length]; exact s.n
  · rw [wp.length]; exact s.high
  · rw [wp.length]; exact s.small
  · rw [wp.length]; exact s.rigid

theorem preserve {B : Nat} (path : ReachableBounded B u v) {p q : Word}
    (s : Setup p q) (r : Recut (p++q) u) (cap : B<u.length+2) :
    ∃ w, Setup w q ∧ Recut (w++q) v ∧ v.length=u.length := by
  induction path generalizing p with
  | refl => exact ⟨p,s,r,rfl⟩
  | step u y v he e path ih =>
    have hu := r.petal s.whole
    cases e with
    | cyclic h =>
      obtain ⟨w,t,d,l⟩ := ih s (r.cut h) (by rw [← cyclicEq_length h]; exact cap)
      exact ⟨w,t,d,l.trans (cyclicEq_length h).symm⟩
    | rot =>
      obtain ⟨w,t,d,l⟩ := ih s r.turn (by simpa using cap)
      exact ⟨w,t,d,l.trans (rotHeight_length _)⟩
    | sym =>
      obtain ⟨w,t,d,l⟩ := ih s r.flip (by simpa using cap)
      exact ⟨w,t,d,l.trans (symWord_length _)⟩
    | xMove h =>
      obtain ⟨w,t,d⟩ := s.closed r h
      have eq := (fromX hu h).length
      obtain ⟨z,j,k,l⟩ := ih t d (by rw [eq]; exact cap)
      exact ⟨z,j,k,l.trans eq⟩
    | tMinus h =>
      have n := s.n
      exact (s.no_common.undeletable s.whole (by simp; omega) r h).elim
    | tPlus h =>
      obtain ⟨j,m,b,k,_,rfl⟩ := h
      have l := tPlusAt_length u j m b k
      have := path.head_le
      omega

theorem Setup.safe (s : Setup p q) (r : Recut (p++q) u) : Safe u := by
  intro v path
  obtain ⟨_,_,_,h⟩ := preserve path s r (by omega)
  exact h.ge

/-- The designated strand is first and at height 0 in the host.
The traversal and height cuts are independent. -/
def substitute (p tail : Word) : Word :=
  p ++ tail.map (fun x => p.length+x-1)

theorem setup (hp : IsPetalWord p) (hn : 3≤p.length) (h : Safe p)
    (hq : IsPetalWord (0::q)) (hm : 5≤(0::q).length) (rigid : Rigid (0::q)) :
    Setup p (q.map (fun x => p.length+x-1)) := by
  let f := fun x => p.length+x-1
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hq.nodup
  have pos (x) (hx : x∈q) : 0<x := by
    have k : x≠0 := fun e => fresh (e ▸ hx)
    omega
  have hi (x) (hx : x ∈ q.map f) : p.length ≤ x := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := pos y hy
    unfold f; omega
  have eq : host p.length (q.map f) = 0::q := by
    rw [host,List.map_map]
    have a : q.map (crush p.length ∘ f) = q.map id := by
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,id,crush,f]; omega
    rw [a,List.map_id]
  refine ⟨hp,hn,by simp only [List.length_cons,List.length_map] at hm ⊢; omega,
     hi,?_,eq.symm ▸ hq,h,eq.symm ▸ rigid⟩
  have g : (q.map f).Nodup := by
    apply nodup_map_mem q nd
    intro i j _ _ e
    unfold f at e; omega
  have o := hq.1
  have a := hp.1
  change IsPetalWord (p++q.map f)
  apply IsPetalWord.of_nodup_lt
  · simp only [List.length_append,List.length_map,List.length_cons] at o ⊢; omega
  · simp; omega
  · refine List.nodup_append.mpr ⟨hp.nodup,g,?_⟩
    intro i hi' j hj
    have := hp.mem_lt hi'
    have := hi _ hj
    omega
  · intro i hi'
    simp only [List.length_append,List.length_map]
    rcases List.mem_append.mp hi' with l|l
    · have := hp.mem_lt l; omega
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp l
    have h := hq.mem_lt (x:=j) (by simp [hj])
    simp only [List.length_cons] at h
    unfold f; omega

theorem lemma42 (hp : IsPetalWord p) (nontrivial : 1 < p.length) (h : Safe p)
    (hq : IsPetalWord (0::q)) (hm : 5≤(0::q).length) (rigid : Rigid (0::q)) :
    IsPetalWord (substitute p q) ∧ (substitute p q).length=p.length+q.length ∧
    ∀ u, Recut (substitute p q) u → Safe u := by
  have odd := hp.1
  have s := setup hp (by omega) h hq hm rigid
  exact ⟨s.whole,by simp [substitute],fun _ r => s.safe r⟩

theorem peak (hp : IsPetalWord p) (nontrivial : 1 < p.length) (h : Safe p)
    (hq : IsPetalWord (0::q)) (hm : 5≤(0::q).length) (rigid : Rigid (0::q))
    (r : Recut (substitute p q) u) {B : Nat} (path : ReachableBounded B u v)
    (drop : v.length<u.length) : u.length+2≤B := by
  have odd := hp.1
  have s := setup hp (by omega) h hq hm rigid
  by_contra bad
  obtain ⟨_,_,_,l⟩ := preserve path s r (by omega)
  omega

end HardPetal.Block
#print axioms HardPetal.Block.preserve
#print axioms HardPetal.Block.lemma42
#print axioms HardPetal.Block.peak
