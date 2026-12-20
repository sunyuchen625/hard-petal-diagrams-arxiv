import TintTransform

namespace HardPetal.Tint
open Sign (Edge Paired edge regular)
noncomputable section
variable {m w x : ℕ} {p q : Word} {d : Dye}

theorem exchange (g : m+2≤w) (f : w+1<(x::p).length) (h : IsPetalWord (x::p))
    (h' : IsPetalWord ((x::p).map (swapMW m w)))
    (a : Edge p m (w+1)) (b : Edge p (m+1) w) (v : Paired m w p) (u : Marked d (x::p)) :
    Marked d ((x::p).map (swapMW m w)) := by
  obtain ⟨L,l,n,c⟩ := u
  have e : Ends d.turn L p := fun s t r => (c (x::s) t (by rw [r]; rfl)).2
  have k : p.length%2=0 := by have := h.1; simp at this; omega
  have bal := balance g k v a e (vanishes g k v b e)
  obtain ⟨z,j⟩ := allPrefixes d g f h h' a b
  refine ⟨transform m w (x::p).length L z, by rw [List.length_map]; exact transform_uses g f l,
    transform_ne g n,?_⟩
  intro r y i
  obtain ⟨s,t,r',rfl,rfl⟩ := List.map_eq_append_iff.mp i
  simp only [List.length_map]
  exact ⟨fun i => transform_row g bal (j s t r' i) ((c s t r').1 i),
    fun i => transform_row g bal (allSuffixes d.turn g f h v z r' i) ((c s t r').2 i)⟩

theorem cross (h : IsPetalWord p) (e : XMoveAtZero p q) : Marked d p ↔ Marked d q := by
  have l := h.xMoveAtZero e
  obtain ⟨_,_,m,w,g,f,u,v,c,rfl⟩ := e
  cases p with
  | nil => simp at f
  | cons x p =>
    have a : Edge p m (w+1) := edge.mp u
    have b : Edge p (m+1) w := edge.mp v
    have z := regular g (List.nodup_cons.mp h.nodup).2 a b c
    refine ⟨exchange g f h l a b z,fun i => ?_⟩
    have y : swapMW m w ∘ swapMW m w=id := funext (swapMW_invol m w g)
    have r : ((x::p).map (swapMW m w)).map (swapMW m w)=x::p := by rw [List.map_map,y,List.map_id]
    have t : IsPetalWord (((x::p).map (swapMW m w)).map (swapMW m w)) := r.symm ▸ h
    rw [List.map_cons] at i l t
    obtain ⟨k,j⟩ := reversed g a b
    have e := exchange g (by simpa using f) l t k j (z.swapped g) i
    rwa [← List.map_cons,r] at e

theorem cut (h : IsPetalWord p) (k : CyclicEq p q) : Marked d p ↔ Marked d q :=
  ⟨fun a => a.cut h.1 k,fun a => a.cut (k.isPetalWord h).1 (cyclicEq_symm k)⟩

theorem step (h : IsPetalWord p) (e : StepM p q) : Detect d p ↔ Detect d q := by
  unfold Detect
  cases e with
  | cyclic k => exact or_congr (cut h k) (cut h k)
  | rot => exact or_congr (rot h) (rot h)
  | sym => exact (or_congr (sym h) (sym h)).trans or_comm
  | tPlus t => exact or_congr (plus h t) (plus h t)
  | tMinus t => exact or_congr (minus h t) (minus h t)
  | xMove t => exact or_congr (cross h t) (cross h t)

theorem invariant (h : MedJM.Same p q) : Detect d p ↔ Detect d q := by
  induction h with
  | rel _ _ e => exact step e.1 e.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end
end HardPetal.Tint
#print axioms HardPetal.Tint.invariant
