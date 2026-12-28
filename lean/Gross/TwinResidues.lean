import Gross.TwinProducts

/-! Prime orders and logarithmic residues from the same p-adic
evaluations. Each assertion is checked on all labelled pairs. -/

noncomputable section
namespace Gross.Twin

open OcticData PadicInt Residue Frame
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def positive (x : ℤ) (b : Bool) : ℤ := if b then x else -x

def value₀ (s : Bool) (q : Divisor) (j : Tag) : ℤ :=
  poly q.a (t₀ j.1) + positive (y₀ s j.1) j.2 * poly q.b (t₀ j.1)

def value₁ (s : Bool) (q : Divisor) (j : Tag) : Zp :=
  value q.a (t j.1) + point s j * value q.b (t j.1)

def chosen (s : Bool) (i : Four) (j : Tag) :=
  if (i,true) = j then (pi s i).h else 0

def number (s : Bool) (i : Four) (j : Tag) : ℤ :=
  fq 101 (value₀ s (pi s i) j / (101:ℤ)^(chosen s i j))

def top (s : Bool) (i : Fin 3) (j : Four) : ℤ :=
  matrix (augmented (table s)) (uRow i) j

theorem first_check : ∀ s i j,
    checkPart 101 (value₀ s (unit i) j) 0 (top s i j.1) 24 = true := by
  decide +kernel

theorem second_check : ∀ s i j,
    checkPart 101 (value₀ s (pi s i) j) (chosen s i j) (number s i j) 24 = true := by
  decide +kernel

theorem final_check : ∀ s i j, ((pi s i).h : ZMod 101) ≠ 0 ∧
    (number s i (j,true) : ZMod 101) - number s i (j,false) =
      (pi s i).h * large 101 (table s).R i j := by
  decide +kernel

variable (s : Bool)

lemma image_element (a : List ℤ) (j : Tag) :
    emb s j (element s a) = (value a (t j.1) : Qp) := by
  induction a with
  | nil => simp [element,OcticField.polynomial,value]
  | cons c a ih =>
    rw [cons,map_add,map_mul,map_intCast,emb_theta,ih]
    change _ = (((c:Zp)+t j.1 * value a (t j.1):Zp) : Qp)
    push_cast
    rfl

lemma image_produce (q : Divisor) (j : Tag) :
    emb s j (produce s q) = (value₁ s q j:Qp) := by
  rw [produce,map_add,map_mul,image_element,image_element,emb_gen,value₁]
  push_cast
  rfl

lemma precision (q : Divisor) (j : Tag) :
    Approx (value₁ s q j) (value₀ s q j) 24 := by
  have hu : Approx (point s j) (positive (y₀ s j.1) j.2) 24 := by
    unfold point positive
    split
    · exact y_precision s _
    · exact (y_precision s _).neg
  have h := hu.step ((t_precision j.1).eval q.b) (poly q.a (t₀ j.1))
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := (t_precision j.1).eval q.a
  refine ⟨a+b,?_⟩
  rw [value₁,value₀,hb]
  linear_combination ha

lemma local_valuation {x : Zp} {n r : ℤ} {v : ℕ} (hx : Approx x n 24)
    (h : checkPart 101 n v r 24 = true) : (x:Qp).valuation = v := by
  obtain ⟨u,hu,he,_⟩ := unit_part hx h
  have hn : (u:Qp) ≠ 0 := PadicInt.coe_ne_zero.mpr hu.ne_zero
  have hm : ‖(u:Qp)‖ = 1 := PadicInt.isUnit_iff.mp hu
  rw [Padic.norm_eq_zpow_neg_valuation hn,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast prime.ne_one),neg_eq_zero] at hm
  rw [he,coe_mul,coe_pow,coe_natCast,Padic.valuation_mul
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr prime.ne_zero)) hn,Padic.valuation_pow,Padic.valuation_p,
    mul_one,hm,add_zero]

def ord (x : K s) (j : Tag) := (emb s j x).valuation

lemma gen_order (i : Four) (j : Tag) :
    ord s (produce s (pi s i)) j = chosen s i j := by
  rw [ord,image_produce]
  exact local_valuation (precision s _ j) (second_check s i j)

lemma unit_order (i : Fin 3) (j : Tag) :
    ord s (produce s (unit i)) j = 0 := by
  rw [ord,image_produce]
  exact local_valuation (precision s _ j) (first_check s i j)

variable (L : Normalized 101)

def lg (x : K s) (j : Tag) : Qp := (((101:ℕ):Qp)-1)/101 * L.value (emb s j x)

def U : Matrix (Fin 3) Four Qp := Matrix.of fun i j =>
  lg s L (produce s (unit i)) (j,true)

def R : M4 Qp := Matrix.of fun i j =>
  let v := lg s L (produce s (pi s i))
  (v (j,true)-v (j,false)) / ((pi s i).h:Qp)

lemma same_unit (i : Fin 3) (j : Tag) :
    lg s L (produce s (unit i)) j = U s L i j.1 := by
  have hh (k : Tag) : value₁ s (unit i) k = value (unit i).a (t k.1) := by
    simp [value₁,(unit_products s i).2.2,value]
  simp only [U,Matrix.of_apply,lg,image_produce,hh]

lemma reduces_gen (i : Four) (j : Tag) :
    Reduces (lg s L (produce s (pi s i)) j) (number s i j : ZMod 101) := by
  rw [lg,image_produce]
  exact correct L (by decide) (precision s (pi s i) j) (second_check s i j)

theorem lower :
    ∃ M : M4 Zp, toZMod.mapMatrix M = large 101 (table s).R ∧ atField M = R s L := by
  apply integral
  intro i j
  have h := (reduces_gen s L i (j,true)).sub (reduces_gen s L i (j,false))
  rw [(final_check s i j).2] at h
  exact h.div (final_check s i j).1

theorem upper : UnitMatches (table s) (U s L).mulVecLin := by
  have ht (a : Fin 3) (j : Four) :
      Reduces (U s L a j) (large 101 (augmented (table s)) (uRow a) j) := by
    simp only [U,Matrix.of_apply,lg,image_produce]
    exact correct L (by decide) (precision s (unit a) (j,true)) (first_check s a (j,true))
  have hi (i j : Four) : Reduces (augment (U s L) i j)
      (large 101 (augmented (table s)) i j) := by
    rcases i with ⟨b,c⟩
    cases b <;> cases c
    · exact ht 0 j
    · exact ht 1 j
    · exact ht 2 j
    · refine ⟨if (true,true) = j then 1 else 0,?_,?_⟩
      · change ((↑(if (true,true) = j then (1:Zp) else 0)):Qp) = if (true,true) = j then 1 else 0
        split <;> rfl
      · rcases j with ⟨b,c⟩
        cases b <;> cases c <;> simp [large,matrix,vec,augmented]
  obtain ⟨A,ha,he⟩ := integral _ _ hi
  exact ⟨A,ha,fun v => by rw [he,augment_mul]⟩

end Gross.Twin
