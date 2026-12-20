import SignUp

namespace HardPetal.Sign
noncomputable section
variable {p q : Word} {a b m : ℕ}

theorem atHead (o : p.length%2=1) (c : Below p.length p) (t : m≤p.length)
    (h : a=m ∧ b=m+1 ∨ a=m+1 ∧ b=m) :
    Marked p ↔ Marked (a::b::p.map (gShift m)) := by
  have z : Below (p.length+2) (a::b::p.map (gShift m)) := by
    intro x i
    simp only [List.mem_cons, List.mem_map] at i
    rcases i with rfl|rfl|⟨v,u,rfl⟩
    · omega
    · omega
    · have := c v u
      unfold gShift; split <;> omega
  have eq : (p.map (gShift m)).map (shift (p.length+2) m) =
      up (p.map (shift p.length m)) := by
    rw [up,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,shift,gShift]
    split_ifs <;> omega
  rw [shift_iff t rfl c,shift_iff (by omega : m≤p.length+2) (by simp) z,
    List.map_cons,List.map_cons,eq]
  exact pair (by unfold Near shift; split_ifs <;> omega) (by simpa using o)

theorem plus (h : IsPetalWord p) (t : TPlusStep p q) : Marked p ↔ Marked q := by
  obtain ⟨j,m,rev,_,u,rfl⟩ := t
  let x := p.take j
  let y := p.drop j
  let d := if rev then [m+1,m] else [m,m+1]
  have l : (y++x).length=p.length := by simp [y,x]; omega
  have o : (y++x).length%2=1 := l ▸ h.1
  have c : Below (y++x).length (y++x) := by
    intro a i
    rw [l]; apply h.mem_lt
    exact (List.mem_append.mp i).elim List.mem_of_mem_drop List.mem_of_mem_take
  have e : p=x++y := (List.take_append_drop j p).symm
  have k : (x.map (gShift m)++(d++y.map (gShift m))).length%2=1 := by
    have := h.1
    cases rev <;> simp [x,y,d] <;> omega
  have r : Marked p ↔ Marked (y++x) := by
    conv => lhs; rw [e]
    exact recut _ _ (by rw [←e]; exact h.1)
  have s : tPlusAt p j m rev = x.map (gShift m)++(d++y.map (gShift m)) := by
    simp [tPlusAt,x,y,d]
  rw [r,s,recut _ _ k,List.append_assoc,←List.map_append]
  cases rev <;> exact atHead o c (by rwa [l]) (by simp)

theorem minus (h : IsPetalWord p) (t : TMinusAtHead p q) : Marked p ↔ Marked q := by
  have c := h.tMinusAtHead t
  obtain ⟨a,b,r,rfl,u,rfl⟩ := t
  have n := h.nodup
  simp only [List.nodup_cons,List.mem_cons,not_or] at n
  have x := h.mem_lt (show a∈a::b::r by simp)
  have y := h.mem_lt (show b∈a::b::r by simp)
  simp only [List.length_cons] at x y
  have k := atHead c.1 (fun _ i => c.mem_lt i) (m:=min a b)
    (by rw [List.length_map]; omega) (a:=a) (b:=b) (by omega)
  have z : ∀ i∈r, (gShift (min a b) ∘ fun v => if v < min a b then v else v-2) i=id i := by
    intro i m
    have ha : i≠a := by rintro rfl; exact n.1.2 m
    have hb : i≠b := by rintro rfl; exact n.2.1 m
    simp only [Function.comp_apply,id_eq,gShift]
    split_ifs <;> omega
  rw [List.map_map,List.map_congr_left z,List.map_id] at k
  exact k.symm

end
end HardPetal.Sign
