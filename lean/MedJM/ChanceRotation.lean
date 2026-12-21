import ChanceOpen

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Shield MedJM PetalumaBridge
variable {p q : P m} {x y z i j : H m} {w : Word}

def atBase (p : P m) (z : H m) :=
  rotPos (p z).val (toWord p.symm)

theorem recut (p : P m) (z : H m) : CyclicEq (toWord p.symm) (atBase p z) :=
  ⟨_,rfl⟩

theorem recut_full (e : CyclicEq (toWord p.symm) w) : ∃ z, w=atBase p z := by
  obtain ⟨t,rfl⟩ := e
  refine ⟨p.symm (Fin.ofNat (2*m+5) t),?_⟩
  rw [atBase,p.apply_symm_apply,Fin.val_ofNat,←toWord_length p.symm,rotPos_mod]

theorem pair_list (l : Word) (a : Edge) :
    a∈pairsAdj l ↔ ∃ k, 2*k+1<l.length ∧ a=(l[2*k]!,l[2*k+1]!) := by
  match l with
  | []|[_] => simp [pairsAdj]
  | x::y::t =>
    rw [pairsAdj,List.mem_cons,pair_list]
    have eq (k : ℕ) : ((x::y::t)[2*(k+1)]!,(x::y::t)[2*(k+1)+1]!) =
        (t[2*k]!,t[2*k+1]!) := by
      rw [show 2*(k+1)=2*k+2 by omega,show 2*k+2+1=2*k+1+2 by omega]
      rfl
    constructor
    · rintro (rfl|⟨k,h,e⟩)
      · exact ⟨0,by simp,rfl⟩
      exact ⟨k+1,by simp;omega,e.trans (eq k).symm⟩
    rintro ⟨_|k,h,e⟩
    · exact .inl e
    exact .inr ⟨k,by simp at h;omega,e.trans (eq k)⟩

theorem get (p : P m) (z : H m) (k : Fin (m+2)) (d : Bool) :
    (atBase p z)[d.toNat+2*k.val+1]! = (label p z (k,d)).val := by
  have h : d.toNat+2*k.val+1<2*m+5 := by cases d <;> simp <;> omega
  rw [atBase,getElem!_pos _ _ (by rw [rotPos_length,toWord_length];exact h),
    rotPos_getElem (by rw [toWord_length];omega),toWord_getElem _ (by rw [toWord_length];exact Nat.mod_lt _ (by omega))]
  simp only [toWord_length,label,positions_pair]
  congr 2
  apply Fin.ext
  rw [Fin.val_add]
  simp [Nat.add_comm]

theorem pairs_word {a : Edge} :
    a∈pairsAtZero (atBase p z) ↔ ∃ k, a=((label p z (k,false)).val,(label p z (k,true)).val) := by
  have l : (atBase p z).length=2*m+5 := by rw [atBase,rotPos_length,toWord_length]
  have e : pairsAtZero (atBase p z)=pairsAdj (atBase p z).tail := by
    cases q : atBase p z with
    | nil => rw [q] at l;simp at l
    | cons => rfl
  have u (k : Fin (m+2)) :
      ((atBase p z).tail[2*k.val]!, (atBase p z).tail[2*k.val+1]!) =
        ((label p z (k,false)).val,(label p z (k,true)).val) := by
    rw [←get,←get]
    simp only [Bool.toNat_false,Bool.toNat_true,zero_add,Nat.add_comm 1 (2*k.val)]
    cases q : atBase p z with
    | nil => rw [q] at l;simp at l
    | cons => rfl
  rw [e,pair_list,List.length_tail,l]
  constructor
  · rintro ⟨k,b,v⟩
    exact ⟨⟨k,by omega⟩,v.trans (u ⟨k,by omega⟩)⟩
  rintro ⟨k,f⟩
  exact ⟨k.val,by omega,f.trans (u k).symm⟩

end
end PetalProbability.Chance
