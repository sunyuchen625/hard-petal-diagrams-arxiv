import MarksRows

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

structure Five (z a b u v : H m) : Prop where
  za : z≠a
  zb : z≠b
  zu : z≠u
  zv : z≠v
  ab : a≠b
  au : a≠u
  av : a≠v
  bu : b≠u
  bv : b≠v
  uv : u≠v

variable (t : Five z a b u v)
include t

theorem Five.flip : Five z b a u v :=
  ⟨t.zb,t.za,t.zu,t.zv,t.ab.symm,t.bu,t.bv,t.au,t.av,t.uv⟩
theorem Five.roll : Five z u v a b :=
  ⟨t.zu,t.zv,t.za,t.zb,t.uv,t.au.symm,t.bu.symm,t.av.symm,t.bv.symm,t.ab⟩
theorem Five.right : Five z a b v u := t.roll.flip.roll

theorem Five.no_pin (p : P m) (w : p∈sole z a b) (x : H m) (k : Match p z u x) :
    x∉insert u ({z,a,b}:Finset (H m)) := by
  have l := in_sole.mp w
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl)
  · exact (mate_ne k).1 rfl
  · exact (mate_ne k).2.2 rfl
  · exact t.bu (p.injective (pair_unique l (mate_flip k)))
  · exact t.au (p.injective (pair_unique (mate_flip l) (mate_flip k)))

theorem Five.second (h : 20≤m) :
    avg (sole z a b) (fun p => bit (pair z u v p))=1/(N m-4) := by
  have l := pin_probability (grow (free_sole z a b) u) (one_nonempty h t.ab t.za t.zb)
    (b:=v) (by simp) (by simp) t.zu.symm
    (by simp [t.zv.symm,t.av.symm,t.bv.symm,t.uv.symm]) t.no_pin
  have g : (insert u ({z,a,b}:Finset (H m))).card=4 := by
    simp [t.zu.symm,t.au.symm,t.bu.symm,t.za,t.zb,t.ab]
  rw [g,Nat.cast_ofNat,mul_comm] at l
  exact (eq_div_iff (positive h _ (by norm_num)).ne').mpr l

theorem Five.probability (h : 20≤m) :
    Pr (fun p => pair z a b p ∧ pair z u v p)=1/((N m-2)*(N m-4)) := by
  unfold Pr mean
  simp only [←and_mul]
  rw [Chance.restrict]
  change Pr (pair z a b)*avg (sole z a b) _=_
  rw [single t.ab t.za t.zb,t.second h,div_mul_div_comm,one_mul]

theorem Five.exists (h : 20≤m) : (twice z a b u v).Nonempty := by
  apply present;rw [t.second h];exact one_div_pos.mpr (positive h _ (by norm_num))

theorem Five.drop (h : 20≤m) (l : x∈({u,z,a,b}:Finset (H m))) (k : y∈({u,z,a,b}:Finset (H m))) :
    freq (twice z a b u v) x y=freq (sole z a b) x y :=
  forget (grow (free_sole z a b) u) (one_nonempty h t.ab t.za t.zb) (by simp) (by simp)
    t.zu.symm (by simp [t.zv.symm,t.av.symm,t.bv.symm,t.uv.symm]) t.no_pin l k

theorem Five.base (h : 20≤m) : freq (twice z a b u v) z a=2/(N m-1) :=
  (t.drop h (by simp) (by simp)).trans (base_rate t.ab t.za t.zb)
theorem Five.cross (h : 20≤m) : freq (twice z a b u v) a u=1/(N m-1) :=
  (t.drop h (by simp) (by simp)).trans (one_other h t.ab t.za t.zb
    (by simp [t.zu.symm,t.au.symm,t.bu.symm]))

end
end PetalProbability.Marks
