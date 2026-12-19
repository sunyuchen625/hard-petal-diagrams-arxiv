import BlockCases

/-! Projecting an exchange to the host or the internal word. The retained
endpoint is relabelled zero. Distinguish the two open height intervals. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

variable {n : Nat}

theorem increasing (_hz : z<n) (hx : x=z ∨ n≤x) (hy : y=z ∨ n≤y) :
    (crush n x < crush n y ↔ x<y) ∧ (crush n x = crush n y ↔ x=y) := by
  unfold crush; omega

theorem compress_mark (hz : z<n) (ha : a=z ∨ n≤a) (hb : b=z ∨ n≤b)
    (hx : x=z ∨ n≤x) (hy : y=z ∨ n≤y) (e : mark a b x = mark a b y) :
    mark (crush n a) (crush n b) (crush n x) = mark (crush n a) (crush n b) (crush n y) := by
  simp only [same_mark,min_lt_iff,lt_max_iff] at e ⊢
  rw [(increasing hz hx ha).2,(increasing hz hy ha).2,
      (increasing hz hx hb).2,(increasing hz hy hb).2,
      (increasing hz hx ha).1,(increasing hz hy ha).1,
      (increasing hz hx hb).1,(increasing hz hy hb).1,
      (increasing hz ha hx).1,(increasing hz ha hy).1,
      (increasing hz hb hx).1,(increasing hz hb hy).1]
  exact e

theorem residue_colors (hx : x<n) (hy : y<n) (ha : n≤a+1)
    (hd : n≤d ∨ d=0) (hb : n≤b) (hc : n≤c)
    (xa : x≠a) (ya : y≠a) (xd : x≠d) (yd : y≠d) :
    colors a b c d x = colors a b c d y := by
  simp only [colors,Prod.mk.injEq,same_mark]
  constructor
  · rcases hd with hd|hd <;> omega
  · omega

theorem project_frame (fr : Frame (n+N) a b c d) (h : a<c) (hn : 3≤n) (hN : 4≤N)
    (hb : n≤b) (hc : n≤c) (hd : n≤a ∨ n≤d) :
    Frame (N+1) (crush n a) (crush n b) (crush n c) (crush n d) := by
  obtain ⟨e,f,g⟩ := ordered fr h
  have cd := fr.hd
  have cN := fr.hc
  have ad := fr.ad
  have bd := fr.bd
  unfold crush
  constructor
  all_goals first | omega | unfold Suc; omega

variable (s : Setup p q)
include s

theorem Setup.collapse (fr : Frame (p++q).length a b c d) (h : a<c)
    (t : test (p++q) a b c d) (hb : p.length≤b) (hc : p.length≤c)
    (hd : p.length≤a ∨ p.length≤d) :
    test (host p.length q) (crush p.length a) (crush p.length b)
      (crush p.length c) (crush p.length d) := by
  obtain ⟨i,hi,ia,ii⟩ := s.choose fr t hd
  have zi := s.inner.mem_lt hi.mem
  obtain ⟨e,_,g⟩ := ordered fr h
  have test' : test (i::q) a b c d := by
    apply keep_end (f:=mark a d) (g:=mark b c) t hi s.inner.1 s.even s.inner.nodup
    intro x hx ex y hy ey
    have u := s.inner.mem_lt hx
    have v := s.inner.mem_lt hy
    exact residue_colors u v (by omega) (by omega) hb hc
      (by omega) (by omega) (by omega) (by omega)
  have eq : host p.length q = (i::q).map (crush p.length) := by
    rw [host,List.map_cons,show crush p.length i=0 by unfold crush; omega]
  rw [eq]
  unfold test at *
  apply test'.map
  intro x hx y hy he
  have markOK (u) (hu : u∈i::q) : u=i ∨ p.length≤u :=
    (List.mem_cons.mp hu).imp id (s.high u)
  simp only [colors,Prod.mk.injEq] at he ⊢
  exact ⟨compress_mark zi ia ii (markOK _ hx) (markOK _ hy) he.1,
    compress_mark zi (.inr hb) (.inr hc) (markOK _ hx) (markOK _ hy) he.2⟩

theorem Setup.all_inside (fr : Frame (p++q).length a b c d) (h : a<c)
    (t : test (p++q) a b c d) :
    a<p.length ∧ b<p.length ∧ c<p.length ∧ d<p.length := by
  rcases s.which fr h t with g|⟨hb,hc,hd⟩
  · exact g
  have ht := s.collapse fr h t hb hc hd
  rw [List.length_append] at fr
  have k := project_frame fr h s.n s.exterior hb hc hd
  have e : (host p.length q).length=q.length+1 := by simp [host]
  rw [←e] at k
  exact (impossible s.small s.rigid ⟨_,_,_,_,k,ht,rfl⟩).elim

theorem Setup.project (fr : Frame (p++q).length a b c d) (h : a<c)
    (t : test (p++q) a b c d) :
    circleX p (p.map (sw a b c d)) ∧
    (p++q).map (sw a b c d) = p.map (sw a b c d) ++ q := by
  obtain ⟨ha,hb,hc,hd⟩ := s.all_inside fr h t
  have small : Frame p.length a b c d := by
    have odd := s.inner.1
    have len := s.exterior
    obtain ⟨e,f,g⟩ := ordered fr h
    rw [List.length_append] at g
    refine ⟨by omega,ha,hb,hc,hd,.inl e,.inl (by omega),fr.ac,fr.ad,fr.bc,fr.bd⟩
  have r : test p a b c d := by
    have v : possible (q++p) (colors a b c d) := possible.cut t (swapCut p q)
    apply v.drop_even s.even s.inner.1
    intro x hx y hy
    have u := s.high _ hx
    have w := s.high _ hy
    exact Prod.ext (outside_free_of_inner ha hd u w) (outside_free_of_inner hb hc u w)
  refine ⟨⟨_,_,_,_,small,r,rfl⟩,?_⟩
  have eq : q.map (sw a b c d) = q.map id := by
    apply List.map_congr_left
    intro i hi
    have g := s.high _ hi
    simp only [sw,id]
    split <;> first | omega | split <;> first | omega | split <;> first | omega | split <;> omega
  rw [List.map_append,eq,List.map_id]

theorem Setup.locality (e : circleX (p++q) v) :
    ∃ w, circleX p w ∧ v=w++q := by
  obtain ⟨a,b,c,d,fr,test,rfl⟩ := e
  rcases Nat.lt_or_gt_of_ne fr.ac with h|h
  · exact ⟨_,s.project fr h test⟩
  rw [fr.swap_alt]
  exact ⟨_,s.project fr.alt h test.alt⟩

end HardPetal.Block
#print axioms HardPetal.Block.Setup.locality
