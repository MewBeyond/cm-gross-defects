import Gross.Chart
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A matrix certificate for the coordinate chart. Its identities are
polynomial, so the certificate can be transported through ring maps. -/

noncomputable section
namespace Gross
namespace Frame

open Matrix
set_option autoImplicit false

abbrev M4 (K : Type) := Matrix Four Four K
abbrev M2 (K : Type) := Matrix Bool Bool K

variable {K W : Type} [CommRing K] [CommRing W]

def stack (R : M4 K) (b : Bool) : M4 K := Matrix.of fun i j =>
  if i.2 then R (b,i.1) j else if (b,i.1) = j then 1 else 0

def piece (P : M4 K) (b c : Bool) : M2 K :=
  P.submatrix (fun i => (b,i)) (fun j => (c,j))

structure Good (R P : M4 K) (J T : M2 K) : Prop where
  reg : IsUnit R
  full : ∀ b, IsUnit (stack R b)
  parts : ∀ b c, IsUnit (piece P b c)
  system : P * stack R false = stack R true
  align : J * piece P true false = piece P false false
  final : T * piece P false true = J * piece P true true

variable (f : K →+* W)

@[simp] lemma map_stack (R : M4 K) (b : Bool) :
    f.mapMatrix (stack R b) = stack (f.mapMatrix R) b := by
  ext i j
  simp [stack,RingHom.mapMatrix_apply, apply_ite f]

@[simp] lemma map_piece (P : M4 K) (b c : Bool) :
    f.mapMatrix (piece P b c) = piece (f.mapMatrix P) b c := rfl

lemma Good.map {R P : M4 K} {J T : M2 K} (h : Good R P J T) :
    Good (f.mapMatrix R) (f.mapMatrix P) (f.mapMatrix J) (f.mapMatrix T) := by
  refine ⟨h.reg.map f.mapMatrix,fun b => ?_,fun b c => ?_,?_,?_,?_⟩
  · rw [← map_stack]
    exact (h.full b).map f.mapMatrix
  · rw [← map_piece]
    exact (h.parts b c).map f.mapMatrix
  · rw [← map_stack,← map_stack,← map_mul,h.system]
  · rw [← map_piece,← map_piece,← map_mul,h.align]
  · rw [← map_piece,← map_piece,← map_mul,← map_mul,h.final]

def binary (A : M2 K) : Binary K :=
  ⟨A false false,A false true,A true false,A true true⟩

section Chart

variable {E : Type} [Field E]

def pack : (Bool → E) ≃ₗ[E] E × E where
  toFun x := (x false,x true)
  invFun v i := if i then v.2 else v.1
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack4 : (Four → E) ≃ₗ[E] (E × E) × (E × E) where
  toFun x := ((x (false,false),x (false,true)),(x (true,false),x (true,true)))
  invFun v i := pack.symm (if i.1 then v.2 else v.1) i.2
  left_inv x := by funext i; rcases i with ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def equiv {D : Type} [Fintype D] [DecidableEq D]
    (A : Matrix D D E) (h : IsUnit A) : (D → E) ≃ₗ[E] (D → E) :=
  LinearEquiv.ofBijective A.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr h,mulVec_surjective_iff_isUnit.mpr h⟩

def act (A : M2 E) (x : E × E) := pack (A *ᵥ (pack.symm x))

lemma act_mul (A B : M2 E) (x : E × E) : act (A * B) x = act A (act B x) := by
  rw [act,← Matrix.mulVec_mulVec,act,act,LinearEquiv.symm_apply_apply]

lemma act_eq (A : M2 E) (x : E × E) : act A x = (binary A).linear x := by
  apply Prod.ext <;>
    simp [act,pack,binary,Binary.linear_apply,Matrix.mulVec,dotProduct,add_comm]

def rotation (A : M2 E) (h : IsUnit A) : (E × E) ≃ₗ[E] (E × E) :=
  pack.symm.trans ((equiv A h).trans pack)

def stacked (R : M4 E) (b : Bool) (h : IsUnit (stack R b)) :=
  (equiv (stack R b) h).trans pack4

lemma read_row (R : M4 E) (b c : Bool) (x : Four → E) :
    pack (fun i => (stack R b *ᵥ x) (c,i)) = localPair R.mulVecLin (b,c) x := by
  apply Prod.ext
  · change (∑ j, (if (b,c) = j then (1:E) else 0) * x j) = x (b,c)
    simp
  · rfl

lemma sum_parts (P : M4 E) (c : Bool) (y : Four → E) :
    pack (fun i => (P *ᵥ y) (c,i)) =
      act (piece P c false) (pack4 y).1 + act (piece P c true) (pack4 y).2 := by
  have he (b : Bool) :
      pack.symm (if b then (pack4 y).2 else (pack4 y).1) = (fun i => y (b,i)) := by
    funext i
    cases b <;> cases i <;> rfl
  have h1 : pack.symm (pack4 y).1 = (fun i => y (false,i)) := he false
  have h2 : pack.symm (pack4 y).2 = (fun i => y (true,i)) := he true
  rw [act,act,h1,h2,← map_add]
  apply congrArg pack
  funext i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Pi.add_apply]
  rw [Fintype.sum_bool,add_comm]
  rfl

variable {R P : M4 E} {J T : M2 E} (h : Good R P J T)

include h in
lemma parts_apply (c : Bool) (x : Four → E) :
    localPair R.mulVecLin (true,c) x =
      act (piece P c false) (pack4 (stack R false *ᵥ x)).1 +
      act (piece P c true) (pack4 (stack R false *ᵥ x)).2 := by
  rw [← sum_parts,Matrix.mulVec_mulVec,h.system,read_row]

def blocks : Blocks (localPair R.mulVecLin) where
  raw := stacked R false (h.full false)
  first := read_row R false false
  second := read_row R false true
  C := rotation _ (h.parts false false)
  D := rotation _ (h.parts false true)
  E := rotation _ (h.parts true false)
  F := rotation _ (h.parts true true)
  third := parts_apply h false
  fourth := parts_apply h true
  last x h₃ h₄ := by
    apply (stacked R true (h.full true)).injective
    rw [map_zero]
    exact Prod.ext ((read_row R true false x).trans h₃) ((read_row R true true x).trans h₄)

theorem transv : (blocks h).transv.toLinearMap = (binary T).linear := by
  apply LinearMap.ext
  intro u
  let B := blocks h
  let v := B.D.symm u
  let w := B.E.symm (B.F v)
  have hw : act (piece P true false) w = act (piece P true true) v :=
    B.E.apply_symm_apply (B.F v)
  have hv : act (piece P false true) v = u := B.D.apply_symm_apply u
  change act (piece P false false) w = _
  rw [← h.align,act_mul,hw,← act_mul,← h.final,act_mul,hv,act_eq]

end Chart
end Frame
end Gross
