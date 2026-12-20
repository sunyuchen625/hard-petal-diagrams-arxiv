import TintPair

namespace HardPetal.Tint
open Sign (Near up)
noncomputable section
variable {p : Word} {a b : ℕ} {L : Dual} {d : Dye}

theorem Clear.extendPair (c : Clear d L p) (h : Near a b) (o : p.length%2=1) :
    Clear d (extend d L p) (a::b::up p) := by
  intro x y e
  match x with
  | [] =>
    simp only [List.nil_append] at e
    subst y
    refine ⟨fun _ => ?_, by simp [up]; omega⟩
    exact (old d L p 1).trans c.one
  | [u] =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨by simp,fun _ => final_row d L p (by unfold Near at h; omega)⟩
  | u::v::xs =>
    obtain ⟨rfl,e'⟩ := List.cons.inj e
    obtain ⟨rfl,e''⟩ := List.cons.inj e'
    obtain ⟨s,t,l,rfl,rfl⟩ := List.map_eq_append_iff.mp e''
    change (_ → extend d L p (mask d (a::b::up s))=0) ∧
      (_ → extend d L p (mask d.turn (up t))=0)
    rw [mask_pair d h,map_add,map_smul,middle,smul_zero,add_zero,old,mask_up,old]
    constructor
    · intro t'
      exact (c s t l).1 (by simp at t'; omega)
    · intro t'
      exact (c s t l).2 (by simpa using t')

theorem upward (h : Near a b) (o : p.length%2=1) (m : Marked d p) :
    Marked d (a::b::up p) := by
  obtain ⟨L,u,v₀,c⟩ := m
  refine ⟨extend d L p,?_,?_,c.extendPair h o⟩
  · intro x y e
    simp only [up,List.length_cons,List.length_map] at e
    have k : L (lower x)=L (lower y) := u _ _ (fun i t => e (i+2) (by omega))
    change L (lower x)+alpha d*L (mask d p)*(x 0-x 2)=L (lower y)+alpha d*L (mask d p)*(y 0-y 2)
    rw [k,e 0 (by omega),e 2 (by omega)]
  · intro z
    apply v₀
    ext v
    rw [←old d L p v,z]; rfl

theorem pair (h : Near a b) (o : p.length%2=1) :
    Marked d p ↔ Marked d (a::b::up p) := ⟨upward h o,down h o⟩

end
end HardPetal.Tint
