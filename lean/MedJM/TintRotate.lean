import TintForm

namespace HardPetal.Tint
noncomputable section
variable {p q : Word} {L : Dual} {x : ℕ} {d : Dye}

def twist (L : Dual) (w : Vec) : Dual where
  toFun f := L (w*f)
  map_add' a b := by rw [mul_add,map_add]
  map_smul' c f := by rw [mul_smul_comm,map_smul]; rfl

theorem Clear.twisted (h : Clear d L (x::p)) (o : p.length%2=0) :
    Clear d (twist L (mask d.turn p)) (p++[x]) := by
  have z : twist L (mask d.turn p) 1=0 := by
    change L (mask d.turn p*1)=0
    rw [mul_one]; exact (h [x] p rfl).2 o
  have k (a b : Word) (e : p=a++b) :
      (a.length%2=0 → twist L (mask d.turn p) (mask d a)=0) ∧
      ((b++[x]).length%2=0 → twist L (mask d.turn p) (mask d.turn (b++[x]))=0) := by
    subst p
    have t := h (x::a) b rfl
    simp only [List.length_append,List.length_cons,List.length_nil] at o t ⊢
    constructor
    · intro m
      change L (mask d.turn (a++b)*mask d a)=0
      rw [evenAppend _ _ _ m,mul_comm _ (mask d a),←mul_assoc,invMask,one_mul]
      exact t.2 (by omega)
    · intro m
      change L (mask d.turn (a++b)*mask d.turn (b++[x]))=0
      rw [oddAppend _ _ _ (by omega),oddAppend _ _ _ (by omega),Dye.next,
        ←mul_assoc,mul_assoc (mask d.turn a),invMask,mul_one,cons,nil,mul_one,mul_comm]
      exact t.1 (by omega)
  intro a b e
  rcases List.append_eq_append_iff.mp e with ⟨c,rfl,u⟩|⟨c,u,rfl⟩
  · rcases List.append_eq_singleton_iff.mp u.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using k p [] (by simp)
    · exact ⟨by simp; omega,fun _ => z⟩
  · exact k a c u

theorem Marked.turn (a : Marked d (x::p)) (o : p.length%2=0) : Marked d (p++[x]) := by
  obtain ⟨L,s,z,h⟩ := a
  refine ⟨twist L (mask d.turn p),?_,?_,h.twisted o⟩
  · intro f g e
    apply s
    intro i hi
    simp at hi e
    rw [Pi.mul_apply,Pi.mul_apply,e i hi]
  · intro e
    apply z
    ext f
    have r := DFunLike.congr_fun e (mask d p*f)
    change L (mask d.turn p*(mask d p*f))=0 at r
    rwa [←mul_assoc,mul_comm (mask d.turn p),invMask,one_mul] at r

theorem Marked.rotate (a : Marked d p) (o : p.length%2=1) (k : ℕ) :
    Marked d (p.rotate k) := by
  induction k generalizing p with
  | zero => simpa
  | succ k ih =>
    cases p with
    | nil => simp at o
    | cons x s =>
      rw [List.rotate_cons_succ]
      simp only [List.length_cons] at o
      exact ih (a.turn (by omega)) (by simp; omega)

theorem Marked.cut (a : Marked d p) (o : p.length%2=1) (k : CyclicEq p q) : Marked d q := by
  obtain ⟨k,rfl⟩ := k
  have big : 0 < p.length := by omega
  rw [rotPos,ite_eq_right big.ne',←List.rotate_eq_drop_append_take (Nat.mod_lt k big).le]
  exact a.rotate o _

theorem recut (a b : Word) (o : (a++b).length%2=1) : Marked d (a++b) ↔ Marked d (b++a) := by
  have k (a b : Word) (h : (a++b).length%2=1) (m : Marked d (a++b)) :
      Marked d (b++a) := by simpa using m.rotate h a.length
  exact ⟨k a b o,k b a (by simpa [Nat.add_comm] using o)⟩

end
end HardPetal.Tint
