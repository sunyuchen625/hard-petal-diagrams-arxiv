import TintInvariant

/-! A rank test in the kernel. Every pivot must be nonzero. After
elimination the old rows remain available, with earlier entries zero. -/
namespace HardPetal.Tint
noncomputable section

def eliminate (x : Vec) (i : ℕ) (v : Vec) : Vec := x i • v - v i • x
def echelon : ℕ → ℕ → List Vec → Bool
  | 0,_,_ => true
  | n+1,i,rs =>
    match rs.find? (fun x => decide (x i≠0)) with
    | none => false
    | some x => echelon n (i+1) (rs.map (eliminate x i))

def Early (i : ℕ) (v : Vec) := ∀ j, j < i → v j=0

theorem advance {i : ℕ} {x v : Vec} (a : Early i x) (b : Early i v) : Early (i+1) (eliminate x i v) := by
  intro j h
  simp only [eliminate,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases t : j=i
  · rw [t,mul_comm,sub_self]
  · rw [a j (by omega),b j (by omega),mul_zero,mul_zero,sub_self]

theorem clear_all (L : Dual) (n i : ℕ) (rs : List Vec)
    (u : Uses L (i+n)) (c : ∀ x∈rs, L x=0 ∧ Early i x)
    (h : echelon n i rs=true) (v : Vec) (e : Early i v) : L v=0 := by
  induction n generalizing i rs v with
  | zero =>
    exact (u v 0 (fun j a => e j a)).trans (map_zero L)
  | succ n ih =>
    rw [echelon] at h
    split at h
    · contradiction
    next x t =>
      have q := c x (List.mem_of_find?_eq_some t)
      have z := List.find?_some t
      have r : x i≠0 := of_decide_eq_true z
      have b : ∀ w∈rs.map (eliminate x i), L w=0 ∧ Early (i+1) w := by
        intro w z
        obtain ⟨y,j,rfl⟩ := List.mem_map.mp z
        obtain ⟨l,o⟩ := c y j
        exact ⟨by simp [eliminate,l,q.1],advance q.2 o⟩
      have a := ih (i+1) _ (by rwa [show i+1+n=i+n.succ by omega]) b h _ (advance q.2 e)
      rw [eliminate,map_sub,map_smul,map_smul,q.1,smul_zero,sub_zero,smul_eq_mul] at a
      exact (mul_eq_zero.mp a).resolve_left r

def equation (d : Dye) (p : Word) (i : ℕ) : Vec :=
  if i%2=0 then mask d (p.take i) else mask d.turn (p.drop i)

def nonsingular (d : Dye) (p : Word) :=
  echelon p.length 0 ((List.range p.length).map (equation d p))

theorem ruledOut {d : Dye} {p : Word} (o : p.length%2=1) (f : nonsingular d p=true) :
    ¬Marked d p := by
  rintro ⟨L,u,n,c⟩
  apply n
  ext x
  refine clear_all L p.length 0 _ (by simpa) ?_ f x (by intro i h; omega)
  intro y h
  obtain ⟨i,t,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp t
  have s := c _ _ (List.take_append_drop i p).symm
  refine ⟨?_,by intro j k; omega⟩
  unfold equation
  split
  · exact s.1 (by rwa [List.length_take,min_eq_left (by omega)])
  · exact s.2 (by rw [List.length_drop]; omega)

end
end HardPetal.Tint
