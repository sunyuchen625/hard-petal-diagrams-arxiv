import Obstructions

namespace HardPetal.MedJM.Runs
open PetalDescent
variable {h a b n H r : ℕ} {U V : Word}

/-- Cut at the start of the second run. The two intervening lists
consist of the lower heights in their current traversal order. -/
def word (h a b : ℕ) (U V : Word) :=
  block (h+1) b ++ U ++ block h a ++ V

structure State (h a b : ℕ) (U V : Word) : Prop where
  low : ∀ x ∈ U, x < h
  low' : ∀ x ∈ V, x < h
  size : U.length+V.length = h
  balanced : b≤a ∧ a≤b+1
  distance : (b+U.length)%2=1
  odd : (a+b+h)%2=1

theorem length : (word h a b U V).length = a+b+(U.length+V.length) := by
  simp [word]; omega

def insert (h a b : ℕ) (U V : Word) :=
  [h+3,h+5,h+1,h] ++ block (h+7) b ++ U ++ [h+2,h+4,h+6] ++ block (h+8) a ++ V

def switched (h a b : ℕ) (U V : Word) :=
  [h+3,h+4,h+2,h] ++ block (h+7) b ++ U ++ [h+1,h+5,h+6] ++ block (h+8) a ++ V

def middle (h a b : ℕ) (U V : Word) :=
  [h+3,h+4,h+2,h] ++ block (h+5) b ++ U ++ [h+1] ++ block (h+6) a ++ V

theorem map_block (s t n : ℕ) (f : ℕ → ℕ)
    (h : ∀ i : ℕ, i<n → f (s+i*2)=t+i*2) :
    (block s n).map f=block t n := by
  apply List.ext_getElem
  · simp
  intro i u v
  simpa [Nat.mul_comm] using h i (by simpa using v)

theorem initial (s : State h (a+3) (b+2) U V) :
    insert h a b U V=tPlusAt (word h (a+3) (b+2) U V) 2 h true := by
  have l := fixed (f:=gShift h) (fun x k => ite_eq_left (s.low x k))
  have m := fixed (f:=gShift h) (fun x k => ite_eq_left (s.low' x k))
  have c := map_block (h+5) (h+7) b (gShift h) (by intros; unfold gShift; split <;> omega)
  have d := map_block (h+6) (h+8) a (gShift h) (by intros; unfold gShift; split <;> omega)
  change _=tPlusAt ([h+1,h+3]++block (h+5) b++U++([h,h+2,h+4]++block (h+6) a)++V) 2 h true
  simp only [tPlusAt,↓reduceIte,List.map_append,l,m,c,d]
  simp (disch := omega) [insert,gShift,List.append_assoc]

theorem labels (s : State h (a+3) (b+2) U V) :
    switched h a b U V=(insert h a b U V).map (swapMW (h+1) (h+4)) := by
  let f := swapMW (h+1) (h+4)
  have l := fixed (f:=f) (fun x k => by
    have := s.low x k; unfold f swapMW; (repeat' split) <;> omega)
  have m := fixed (f:=f) (fun x k => by
    have := s.low' x k; unfold f swapMW; (repeat' split) <;> omega)
  have c := map_block (h+7) (h+7) b f (by intros; unfold f swapMW; (repeat' split) <;> omega)
  have d := map_block (h+8) (h+8) a f (by intros; unfold f swapMW; (repeat' split) <;> omega)
  change _=(insert h a b U V).map f
  simp only [insert, List.map_append,l,m,c,d]
  simp [switched,f,swapMW]
  (repeat' split) <;> omega

private theorem tail_map (r : ℕ) (t : h<r)
    (s : State h (a+3) (b+2) U V) :
    U.map (fun z => if z<r then z else z-2) = U ∧
    V.map (fun z => if z<r then z else z-2) = V :=
  ⟨fixed (fun x k => ite_eq_left ((s.low x k).trans t)),
   fixed (fun x k => ite_eq_left ((s.low' x k).trans t))⟩

theorem first (s : State h (a+3) (b+2) U V) :
    DeleteCyclic (switched h a b U V) (middle h a b U V) := by
  let f := fun z => if z<h+5 then z else z-2
  obtain ⟨l,m⟩ := tail_map (h+5) (by omega) s
  have c := map_block (h+7) (h+5) b f (by intros; unfold f; split <;> omega)
  have d := map_block (h+8) (h+6) a f (by intros; unfold f; split <;> omega)
  have t := deleteCyclic ([h+3,h+4,h+2,h]++block (h+7) b++U++[h+1])
    (block (h+8) a++V) (h+5) (h+6) (Or.inl rfl)
  unfold f at c d
  simpa [List.map_append,l,m,c,d,switched,middle,List.append_assoc] using t

theorem second (s : State h (a+3) (b+2) U V) :
    TMinusAtHead (middle h a b U V)
      ([h+2,h] ++ block (h+3) b ++ U ++ [h+1] ++ block (h+4) a ++ V) := by
  let f := fun z => if z<h+3 then z else z-2
  obtain ⟨l,m⟩ := tail_map (h+3) (by omega) s
  have c := map_block (h+5) (h+3) b f (by intros; unfold f; split <;> omega)
  have d := map_block (h+6) (h+4) a f (by intros; unfold f; split <;> omega)
  refine ⟨h+3,h+4,[h+2,h]++block (h+5) b++U++[h+1]++block (h+6) a++V,rfl,Or.inl rfl,?_⟩
  unfold f at c d
  simp [List.map_append,l,m,c,d]

end HardPetal.MedJM.Runs
