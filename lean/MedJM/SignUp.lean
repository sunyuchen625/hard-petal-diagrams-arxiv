import SignPair

namespace HardPetal.Sign
noncomputable section
variable {p : Word} {a b : ℕ} {L : Dual}

theorem Clear.extendPair (c : Clear L p) (h : Near a b) (o : p.length%2=1) :
    Clear (extend L p) (a::b::up p) := by
  intro x y e
  match x with
  | [] =>
    simp only [List.nil_append] at e
    subst y
    refine ⟨fun _ => ?_, by simp [up]; omega⟩
    exact (old L p 1).trans c.one
  | [u] =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨by simp,fun _ => final_row L p (by unfold Near at h; omega)⟩
  | u::v::xs =>
    obtain ⟨rfl,e'⟩ := List.cons.inj e
    obtain ⟨rfl,e''⟩ := List.cons.inj e'
    obtain ⟨s,t,l,rfl,rfl⟩ := List.map_eq_append_iff.mp e''
    change (_ → extend L p (mask (a::b::up s))=0) ∧
      (_ → extend L p (mask (up t))=0)
    rw [mask_pair h,map_sub,map_add,middle,zero_add,sub_zero,old,mask_up,old]
    constructor
    · intro t'
      exact (c s t l).1 (by simp at t'; omega)
    · intro t'
      exact (c s t l).2 (by simpa using t')

theorem upward (h : Near a b) (o : p.length%2=1) (m : Marked p) :
    Marked (a::b::up p) := by
  obtain ⟨L,u,d,c⟩ := m
  refine ⟨extend L p,?_,?_,c.extendPair h o⟩
  · intro x y e
    simp only [up,List.length_cons,List.length_map] at e
    have k : L (lower x)=L (lower y) := u _ _ (fun i t => e (i+2) (by omega))
    change L (lower x)+53*L (mask p)*(x 0-x 2)=L (lower y)+53*L (mask p)*(y 0-y 2)
    rw [k,e 0 (by omega),e 2 (by omega)]
  · intro z
    apply d
    ext v
    rw [←old L p v,z]; rfl

theorem pair (h : Near a b) (o : p.length%2=1) :
    Marked p ↔ Marked (a::b::up p) := ⟨upward h o,down h o⟩

end
end HardPetal.Sign
