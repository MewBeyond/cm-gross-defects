import Gross.Bounds

/-!
A simultaneous count on two rectangles sharing the same square.
The left kernel of the horizontal rectangle explains when the
exterior equations can have an unusually large kernel.
-/

noncomputable section
namespace Gross.CrossBlock

open Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F S Z J H : Type} [Field K] [Field F] [Algebra F K]

/-- Read the common square only once. The second summand records the
remaining entries of the transposed horizontal rectangle. -/
def entries (B C : Matrix (S ⊕ Z) S K) : ((S ⊕ Z) × S) ⊕ (Z × S) → K :=
  Sum.elim (fun i => B i.1 i.2) (fun i => C (.inr i.1) i.2)

def price (k t z : ℕ) := k*(k+z) + t*(t+z-k)

variable (M N : Matrix (S ⊕ Z) S K) [Fintype J] [Fintype H]
  (f : J → S) (g : H → S) (c : S → J → K) (e : S → H → K)

def slice : Matrix (J ⊕ Z) S K := N.submatrix (Sum.map f id) id

variable [Fintype S]

/-- First store the rows at the selected columns of M, together with
the extra rows of N. The square overlap saves a second copy. -/
def pack (U : Finset S) :
    (((J ⊕ Z) × H) ⊕ (spare g × H)) ⊕ ((Z × J) ⊕ (U × J)) → K :=
  Sum.elim (packageCols (slice N f) g e (spare g))
    (Sum.elim (fun a => M (.inr a.1) (f a.2)) (fun a => c a.1 a.2))

omit [Fintype J] in
lemma recover
    (h : ∀ i j, M (.inl i) j = N (.inl j) i)
    (he : ∀ j i, (∑ k, e j k * N i (g k)) = N i j)
    (U : Finset S) (W : Subfield K) (hp : ∀ i, pack M N f g c e U i ∈ W) :
    (∀ i, packageCols M f c U i ∈ W) ∧ (∀ i j, N (.inr i) j ∈ W) := by
  have hs (i : J ⊕ Z) (j : S) : slice N f i j ∈ W :=
    unpack (slice N f) g e (fun a b => he a (Sum.map f id b)) (spare g)
      W (fun a => hp (.inl a)) j id i
  refine ⟨?_,fun i j => hs (.inr i) j⟩
  rintro (⟨i|i,j⟩|j)
  · change M (.inl i) (f j) ∈ W
    rw [h]
    exact hs (.inl j) i
  · exact hp (.inr (.inl (i,j)))
  · exact hp (.inr (.inr j))

variable (B C : Matrix (S ⊕ Z) S K) (d : S → K)

omit [Fintype S] in
lemma overlap (h : ∀ i j, B (.inl i) j = C (.inl j) i) (i j : S) :
    shift B d (.inl i) j = shift C d (.inl j) i := by
  by_cases hij : i = j
  · subst j
    simp [shift,h]
  simp [shift,h,hij,Ne.symm hij]

omit [Fintype S] in
lemma back (W : Subfield K) (hd : ∀ i, d i ∈ W)
    (hm : ∀ i j, shift B d i j ∈ W) (hn : ∀ i j, shift C d (.inr i) j ∈ W) :
    ∀ i, entries B C i ∈ W := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact unshift B d W hd hm i j
  · simpa [entries,shift] using hn i j

lemma count {a b k t s z : ℕ} (h : a+k = s) (l : b+t = s) (u : k ≤ t+z) :
    price k t z + ((a+z)*b+t*b+(z*a+k*a)) = (s+z)*s+z*s := by
  unfold price
  rw [Nat.mul_sub]
  have ht : t*k ≤ t*(t+z) := Nat.mul_le_mul_left _ u
  have eq : k*(k+z) + t*(t+z) + ((a+z)*b+t*b+(z*a+k*a)) =
      (s+z)*s+z*s+t*k := by
    rw [← h]
    have he := congrArg (fun x : ℕ => (a+z+t)*x) (l.trans h.symm)
    dsimp only at he
    nlinarith
  omega

variable [Fintype Z]

/-- A rational reconstruction from x and an auxiliary list. -/
def Reads {V W : Type} [Fintype W] (x : V → K) (y : W → K) (n : ℕ) : Prop :=
  ∃ (U : Type) (inst : Fintype U), letI := inst; ∃ a : U → K,
    n + Fintype.card U ≤ Fintype.card W ∧
      ∀ L : Subfield K, (∀ i, x i ∈ L) → (∀ i, a i ∈ L) → ∀ i, y i ∈ L

lemma Reads.cost {V W : Type} [Fintype W] {x : V → K} {y : W → K} {n : ℕ}
    (h : Reads x y n) (hi : AlgebraicIndependent F y) : Costs F x n := by
  obtain ⟨U,inst,a,hc,he⟩ := h
  letI := inst
  exact account hi x a hc he

/-- If x also determines a marked list t, count it on top of n. -/
lemma Reads.mark {V W T : Type} [Fintype W] [Fintype T]
    {x : V → K} {y : W → K} {n : ℕ} (h : Reads x y n) (t : T → K)
    (ht : ∀ L : Subfield K, (∀ i, x i ∈ L) → ∀ j, t j ∈ L) :
    Reads x (Sum.elim y t) (n + Fintype.card T) := by
  obtain ⟨U,inst,a,hc,he⟩ := h
  letI := inst
  refine ⟨U,inst,a,?_,?_⟩
  · rw [Fintype.card_sum]; omega
  · intro L hx ha
    rintro (i|j)
    · exact he L hx ha i
    · exact ht L hx j

/-- Common packing of the slopes and the marked direction. -/
theorem reading
    (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (v : S → K) (hv : v ∈ solution B d) (hne : ∀ j, v j ≠ 0)
    (hk : 1 ≤ finrank K (solution B d))
    (hu : finrank K (solution B d) ≤ finrank K (solution C d) + Fintype.card Z) :
    let k := finrank K (solution B d)
    let t := finrank K (solution C d)
    let q := price k t (Fintype.card Z)
    Reads d (entries B C) q ∧ Reads (Sum.elim d v) (entries B C) (Fintype.card S + (q-k)) := by
  dsimp only
  let M := shift B d
  let N := shift C d
  obtain ⟨J,inst,f,c,hf,hj,hm⟩ := columns M
  letI := inst
  obtain ⟨H,inst',g,e,hg,hl,hn⟩ := columns N
  letI := inst'
  have ha : Fintype.card J + finrank K (solution B d) = Fintype.card S := by
    rw [hj]; exact shift_size B d
  have hb : Fintype.card H + finrank K (solution C d) = Fintype.card S := by
    rw [hl]; exact shift_size C d
  have hf' := spare_count hf
  have hg' := spare_count hg
  have ef : #(spare f) = finrank K (solution B d) := by omega
  have eg : #(spare g) = finrank K (solution C d) := by omega
  have hcount := count ha hb hu
  constructor
  · refine ⟨_,inferInstance,pack M N f g c e (spare f),?_,?_⟩
    · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe,ef,eg]
      exact hcount.le
    · intro W hd hw
      obtain ⟨hM,hN⟩ := recover M N f g c e (overlap B C d hc) hn _ W hw
      exact back B C d W hd (fun i j => unpack M f c hm _ W hM j id i) hN
  · obtain ⟨j,hj'⟩ := Finset.card_pos.mp (show 0 < #(spare f) by omega)
    have he : #((spare f).erase j) + 1 = finrank K (solution B d) := by
      rw [Finset.card_erase_of_mem hj']
      omega
    refine ⟨_,inferInstance,pack M N f g c e ((spare f).erase j),?_,?_⟩
    · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe,eg]
      have hq : finrank K (solution B d) ≤
          price (finrank K (solution B d)) (finrank K (solution C d)) (Fintype.card Z) :=
        (Nat.le_mul_of_pos_right _ (by omega : 0 < finrank K (solution B d) + Fintype.card Z)).trans
          (Nat.le_add_right _ _)
      rw [← he,add_mul _ 1 _,one_mul] at hcount
      rw [← he] at hq ⊢
      omega
    · intro W hd hw
      obtain ⟨hM,hN⟩ := recover M N f g c e (overlap B C d hc) hn _ W hw
      have hv' : M.mulVecLin v = 0 := by
        rw [show M = shift B d from rfl,shift_eq]
        exact LinearMap.mem_ker.mp hv
      exact back B C d W (fun i => hd (.inl i))
        (unpack_drop M f c hm v hv' j (hne j) W (fun i => hd (.inr i)) hM) hN

/-- Simultaneous cost of the slopes and the marked direction. -/
theorem prices (h : AlgebraicIndependent F (entries B C))
    (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (v : S → K) (hv : v ∈ solution B d) (hne : ∀ j, v j ≠ 0)
    (hk : 1 ≤ finrank K (solution B d))
    (hu : finrank K (solution B d) ≤ finrank K (solution C d) + Fintype.card Z) :
    let k := finrank K (solution B d)
    let t := finrank K (solution C d)
    let q := price k t (Fintype.card Z)
    Costs F d q ∧ Costs F (Sum.elim d v) (Fintype.card S + (q-k)) := by
  have h' := reading B C d hc v hv hne hk hu
  exact ⟨h'.1.cost h,h'.2.cost h⟩

end Gross.CrossBlock
