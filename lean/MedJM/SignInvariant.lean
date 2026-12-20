import SignTransform

namespace HardPetal.Sign
noncomputable section

variable {m w x : ℕ} {p q : Word}

theorem exchange (g : m+2≤w) (f : w+1<(x::p).length) (h : IsPetalWord (x::p))
    (a : Edge p m (w+1)) (b : Edge p (m+1) w) (v : Paired m w p) (u : Marked (x::p)) :
    Marked ((x::p).map (swapMW m w)) := by
  obtain ⟨L,d,n,c⟩ := u
  have e : Ends L p := fun s t r => (c (x::s) t (by rw [r]; rfl)).2
  have k : p.length%2=0 := by have := h.1; simp at this; omega
  have bal := balance g k v a e (vanishes g k v b e)
  obtain ⟨z,j⟩ := allPrefixes g f h
    ((order g a b).imp (fun l => l.cons x) (fun l => l.cons x))
  refine ⟨transform m w (x::p).length L z, by rw [List.length_map]; exact transform_uses g f d,
    transform_ne g n,?_⟩
  intro r l y
  obtain ⟨s,t,r',rfl,rfl⟩ := List.map_eq_append_iff.mp y
  simp only [List.length_map]
  exact ⟨fun i => transform_row g bal (j s t r' i) ((c s t r').1 i),
    fun i => transform_row g bal (allSuffixes g f h v z r' i) ((c s t r').2 i)⟩

theorem cross (h : IsPetalWord p) (e : XMoveAtZero p q) : Marked p ↔ Marked q := by
  have d := h.xMoveAtZero e
  obtain ⟨_,_,m,w,g,f,u,v,c,rfl⟩ := e
  cases p with
  | nil => simp at f
  | cons x p =>
    have a : Edge p m (w+1) := edge.mp u
    have b : Edge p (m+1) w := edge.mp v
    have z := regular g (List.nodup_cons.mp h.nodup).2 a b c
    refine ⟨exchange g f h a b z,fun i => ?_⟩
    have a' := a.mapped (swapMW m w)
    have b' := b.mapped (swapMW m w)
    rw [(swapMW_eval_lt m w m g).1 rfl,(swapMW_eval_lt m w (w+1) g).2.2.2.1 rfl] at a'
    rw [(swapMW_eval_lt m w (m+1) g).2.1 rfl,(swapMW_eval_lt m w w g).2.2.1 rfl] at b'
    rw [List.map_cons] at i d
    have e := exchange g (by simpa using f) d b' a' (z.swapped g) i
    rw [← List.map_cons,List.map_map] at e
    have y : swapMW m w ∘ swapMW m w=id := funext (swapMW_invol m w g)
    rwa [y,List.map_id] at e

theorem step (h : IsPetalWord p) (e : StepM p q) : Marked p ↔ Marked q := by
  cases e with
  | cyclic k =>
    exact ⟨fun a => a.cut h.1 k,fun a => a.cut (k.isPetalWord h).1 (cyclicEq_symm k)⟩
  | rot => exact rot h
  | sym => exact sym h
  | tPlus t => exact plus h t
  | tMinus t => exact minus h t
  | xMove t => exact cross h t

theorem invariant (h : MedJM.Same p q) : Marked p ↔ Marked q := by
  induction h with
  | rel _ _ e => exact step e.1 e.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem excluded (h : Marked p) : ¬MedJM.Same p [0] := fun t => trivial ((invariant t).mp h)

end
end HardPetal.Sign
#print axioms HardPetal.Sign.invariant
