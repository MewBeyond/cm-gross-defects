import Gross.Quadratic
import Gross.Split

/-! Normalizing four complementary pairs by independent changes of
coordinates in the source and in each local target. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {K P V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P]

lemma along_change (f : P ≃ₗ[K] P) (x y : P) : Along K (f x) (f y) ↔ Along K x y := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,f.injective (by rw [map_smul,ha])⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,map_smul f _ _⟩

structure Blocks (L : Four → V →ₗ[K] P) where
  raw : V ≃ₗ[K] P × P
  first : ∀ x, (raw x).1 = L (false,false) x
  second : ∀ x, (raw x).2 = L (false,true) x
  C : P ≃ₗ[K] P
  D : P ≃ₗ[K] P
  E : P ≃ₗ[K] P
  F : P ≃ₗ[K] P
  third : ∀ x, L (true,false) x = C (raw x).1 + D (raw x).2
  fourth : ∀ x, L (true,true) x = E (raw x).1 + F (raw x).2
  last : ∀ x, L (true,false) x = 0 → L (true,true) x = 0 → x = 0

namespace Blocks
variable {L : Four → V →ₗ[K] P} (D : Blocks L)

def coord : V ≃ₗ[K] P × P := D.raw.trans (D.C.prodCongr D.D)

def transv : P ≃ₗ[K] P := D.D.symm.trans (D.F.trans (D.E.symm.trans D.C))

def change : Four → P ≃ₗ[K] P
  | (false,false) => D.C
  | (false,true) => D.D
  | (true,false) => LinearEquiv.refl K P
  | (true,true) => D.E.symm.trans D.C

theorem normal (x : V) (i : Four) :
    chart D.transv.toLinearMap i (D.coord x) = D.change i (L i x) := by
  obtain ⟨a,b⟩ := i
  cases a <;> cases b
  · exact congrArg D.C (D.first x)
  · exact congrArg D.D (D.second x)
  · exact (D.third x).symm
  · rw [D.fourth]
    simp [chart,coord,transv,change]

theorem mem (x y : V) :
    D.coord y ∈ fiber (chart D.transv.toLinearMap) (D.coord x) ↔ y ∈ fiber L x := by
  simp only [mem_fiber,D.normal,along_change]

def coordFiber (x : V) :
    fiber L x ≃ₗ[K] fiber (chart D.transv.toLinearMap) (D.coord x) where
  toFun y := ⟨D.coord y.val,(D.mem _ _).mpr y.2⟩
  invFun y := ⟨D.coord.symm y.val,(D.mem _ _).mp (by rw [LinearEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv y := Subtype.ext (D.coord.symm_apply_apply y.val)
  right_inv y := Subtype.ext (D.coord.apply_symm_apply y.val)
  map_add' u v := Subtype.ext (map_add D.coord _ _)
  map_smul' a u := Subtype.ext (map_smul D.coord _ _)

theorem no_fixed (w : P) (he : D.transv w = w) : w = 0 := by
  let x := D.coord.symm (-w,w)
  have hx : D.coord x = (-w,w) := D.coord.apply_symm_apply _
  have h₃ : L (true,false) x = 0 := by
    apply (D.change (true,false)).injective
    rw [← D.normal,hx,map_zero]
    exact neg_add_cancel w
  have h₄ : L (true,true) x = 0 := by
    apply (D.change (true,true)).injective
    rw [← D.normal,hx,map_zero]
    change -w + D.transv w = 0
    rw [he,neg_add_cancel]
  rw [D.last x h₃ h₄,map_zero] at hx
  exact congrArg Prod.snd hx.symm

theorem eigen_regular {w : P} (hw : w ≠ 0) {l : K} (he : D.transv w = l • w) :
    l ≠ 0 ∧ l ≠ 1 := by
  constructor
  · rintro rfl
    rw [zero_smul] at he
    exact hw (D.transv.injective (he.trans (map_zero _).symm))
  · rintro rfl
    rw [one_smul] at he
    exact hw (D.no_fixed _ he)

theorem formula [FiniteDimensional K P] (x : V) (hx : x ≠ 0) :
    defect L x =
      if OnEigenline D.transv.toLinearMap (D.coord x).1 (D.coord x).2 then 1 else 0 := by
  have hn : D.coord x ≠ 0 := fun e => hx (D.coord.injective (e.trans (map_zero _).symm))
  have he : defect L x = defect (chart D.transv.toLinearMap) (D.coord x) := by
    rw [defect,defect,(D.coordFiber x).finrank_eq]
  exact he.trans (four_formula _ _ _ hn)

end Blocks

theorem octic [CharZero K] (A : (Four → K) →ₗ[K] (Four → K))
    (hi : Function.Injective A) (D : Blocks (localPair A))
    (a : K) (x : Four → K) (hne : (a,x) ≠ 0) :
    defect (signed A) (a,x) =
      if a = 0 ∧ OnEigenline D.transv.toLinearMap (D.coord x).1 (D.coord x).2 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    have hx : x ≠ 0 := fun h => hne (by rw [h]; rfl)
    rw [anti hi hx,D.formula x hx]
    simp
  rw [mixed hi ha,if_neg (fun h => ha h.1)]

end Gross
