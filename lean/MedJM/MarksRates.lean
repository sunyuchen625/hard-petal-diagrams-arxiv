import MarksWindow

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

theorem left_out (h : 20≤m) (x : H m) : x∉window x := by
  have g := in_window (x:=x) h (show 0≤40 by decide)
  simp [at0] at g;exact g
theorem right_out (h : 20≤m) (x : H m) : x▹6∉window x := by
  simp [in_window h (show 6≤40 by decide)]

/-- Conditional probabilities of the four edges in the immediate-exit test. -/
theorem exit_rates (h : 20≤m) (x : H m) :
    freq (room x) (x▹3) (x▹1)=2/(N m-1) ∧ freq (room x) (x▹3) (x▹5)=2/(N m-1) ∧
    freq (room x) (x▹2) x=1/(N m-1) ∧ freq (room x) (x▹4) (x▹6)=1/(N m-1) :=
  (shape h x).missing h (left_out h x) (right_out h x)

theorem contact (h : 20≤m) (x : H m) :
    (∑ i∈insert x (window x), freq (room x) i (i+1))=8/(N m-1) := by
  have t := shape h x
  have l := (t.four h (left_out h x)).1
  have r := (t.four h (right_out h x)).2.1
  have a := t.roll.base h
  have b := t.roll.flip.base h
  have y := t.cross h
  have z := t.roll.flip.right.cross h
  rw [Marks.roll (a:=x▹1) (u:=x▹2)] at a
  rw [Marks.flip (a:=x▹2),Marks.roll (a:=x▹1) (u:=x▹2)] at b
  rw [Marks.right (u:=x▹1),Marks.flip (a:=x▹2),Marks.roll (a:=x▹1) (u:=x▹2)] at z
  rw [sum_insert (left_out h x),←at1 x]
  unfold room window
  rw [t.sum]
  simp only [step]
  rw [l,sym _ (x▹5) _,r,sym _ (x▹2) _,a,b,y,z]
  ring

theorem outside (h : 20≤m) (x : H m) :
    (∑ i∈(insert x (window x))ᶜ, freq (room x) i (i+1))=2-6/(N m-1) := by
  have t := shape h x
  have k : (((insert x (window x))ᶜ.card:ℕ):ℝ)=N m-6 := by
    rw [card_compl,Nat.cast_sub (card_le_univ _),size,card_insert_of_notMem (left_out h x)]
    unfold window;rw [t.count];norm_num
  have d := positive h 6 (by norm_num)
  apply mul_left_cancel₀ d.ne'
  rw [mul_sum]
  have a (i) (e : i∈(insert x (window x))ᶜ) : (N m-6)*freq (room x) i (i+1)=2-6/(N m-1) := by
    have j := mem_compl.mp e
    apply t.other h (fun y => j (mem_insert_of_mem y)) _ (apart i).symm
    intro y
    obtain ⟨k,g,b,p⟩ := (window_eq _).mp y
    have u : i=x▹(k-1) := add_right_cancel (by rwa [step,Nat.sub_add_cancel g])
    rcases g.eq_or_lt with rfl|f
    · exact j (mem_insert.mpr (.inl (u.trans (at0 x))))
    exact j (mem_insert_of_mem ((window_eq _).mpr ⟨_,by omega,by omega,u⟩))
  rw [sum_congr rfl a,sum_const,nsmul_eq_mul,k]

theorem mean_eq (h : 20≤m) (x : H m) : avg (room x) w=mean (m:=m) w := by
  unfold w mean
  rw [sums,sums,←sum_add_sum_compl (insert x (window x))]
  change (∑ i∈insert x (window x), freq (room x) i (i+1))+
    (∑ i∈(insert x (window x))ᶜ, freq (room x) i (i+1))=(∑ i : H m, Pr (event (U i)))
  simp_rw [contact h,outside h,singleU]
  rw [sum_const,card_univ,nsmul_eq_mul,size]
  have := positive h 1 (by norm_num)
  field_simp
  ring

end
end PetalProbability.Marks
