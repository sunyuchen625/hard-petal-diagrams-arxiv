import GridTwist
namespace HardPetal.Grid

variable {G : Type*} [Group G] {s n i : Nat} {g : Nat → G}

def mirror (w : Braid) : Braid := w.map (fun a => (a.1,!a.2))
def evalLetter (g : Nat → G) (a : Letter) : G := if a.2 then g a.1 else (g a.1)⁻¹
def eval (g : Nat → G) (w : Braid) : G := (w.map (evalLetter g)).prod

theorem eval_append (g : Nat → G) (v w : Braid) : eval g (v++w)=eval g v*eval g w := by
  simp [eval]

theorem eval_power (g : Nat → G) (w : Braid) (n : Nat) : eval g (power w n)=eval g w^n := by
  induction n with
  | zero => simp [eval,power]
  | succ n ih =>
    rw [power,List.replicate_succ,List.flatten_cons,eval_append,←power,ih,pow_succ']

theorem reverse_index (s : Nat) (hs : 1≤s) :
    (List.range' 1 (s-1)).reverse=(List.range' 1 (s-1)).map (fun i => s-i) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_reverse,List.getElem_map,List.getElem_range',List.length_range']
  simp only [List.length_reverse,List.length_range'] at hi
  omega

theorem step_inv {h f e : G} (z : h*f=e*h) : h*f⁻¹=e⁻¹*h := by
  rw [eq_inv_mul_iff_mul_eq,←mul_assoc,←z,mul_inv_cancel_right]

theorem pull_conjugate {h : G} {α : Type} (l : List α) (u v : α → G)
    (step : ∀ i∈l, h*u i=v i*h) : h*(l.map u).prod=(l.map v).prod*h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,←mul_assoc,
      step a List.mem_cons_self,mul_assoc,ih (fun i m => step i (List.mem_cons_of_mem _ m)),mul_assoc]

theorem Artin.reverse_tile (a : Artin s g) (hs : 2≤s) :
    twist g (s-1)*eval g (delta s false) =
      eval g (mirror (delta s true))*twist g (s-1) := by
  simp only [delta,mirror,eval,Bool.false_eq_true,↓reduceIte,reverse_index s (by omega),
    List.map_map,Function.comp_def,evalLetter,Bool.not_true]
  apply pull_conjugate
  intro i hi
  obtain ⟨j,h,k⟩ := List.mem_range'.mp hi
  simp only [Nat.one_mul] at k
  have c := a.conjugate (i:=i) (n:=s-1) (by omega) (by omega) (by omega)
  rw [show s-1+1=s by omega] at c
  exact step_inv c

theorem Artin.reverse_power (a : Artin s g) (hs : 2≤s) (n : Nat) :
    twist g (s-1)*eval g (power (delta s false) n) =
      eval g (power (mirror (delta s true)) n)*twist g (s-1) := by
  rw [eval_power,eval_power]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,←mul_assoc,ih,mul_assoc,a.reverse_tile hs,mul_assoc]

theorem inverse_tile (s : Nat) (g : Nat → G) :
    eval g (delta s false)=(eval g (delta s true))⁻¹ := by
  have aux (l : List Nat) : (l.map fun i => (g i)⁻¹).prod=(l.reverse.map g).prod⁻¹ := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,ih,List.reverse_cons,List.map_append,List.prod_append,
        mul_inv_rev]
      simp
  simpa [delta,eval,evalLetter,Function.comp_def] using aux (List.range' 1 (s-1))

end HardPetal.Grid
#print axioms HardPetal.Grid.Artin.reverse_power
#print axioms HardPetal.Grid.inverse_tile
