import Gross.RealControl

/-! Doubling the torsion and the norm image. -/
noncomputable section
namespace Gross.RealControl

open Gross.Capitulation
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {A : Type} [AddCommGroup A] {u : AddMonoid.End A}

/-- A congruence on a module, with no freeness assumption. -/
def TrivialMod (u : AddMonoid.End A) (c : ℕ) : Prop :=
  ∀ x : A, ∃ y, u x = x + c • y

lemma square_four (hu : TrivialMod u 2) : TrivialMod (u^2) 4 := by
  intro x
  obtain ⟨y,hy⟩ := hu x
  obtain ⟨z,hz⟩ := hu y
  refine ⟨y+z,?_⟩
  rw [pow_two,on_mul,hy,map_add,map_nsmul,hy,hz]
  simp only [show (4 : ℕ) = 2*2 by rfl,mul_smul,two_nsmul]
  abel

lemma iterate_mod {c : ℕ} (hu : TrivialMod u c) (j : ℕ) : TrivialMod (u^j) c := by
  intro x
  induction j with
  | zero => exact ⟨0,by rw [pow_zero,AddMonoid.End.one_apply,smul_zero,add_zero]⟩
  | succ j ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := hu x
    exact ⟨z+u y,by rw [pow_succ',on_mul,hy,map_add,hz,map_nsmul,smul_add,add_assoc]⟩

lemma solve_norm {e : ℕ} (he : ∀ x : A, 2^e • x = 0) (h : TrivialMod u 4)
    (i : ℕ) : ∀ x : A, ∃ y, y + u y = (2^i*2) • x := by
  suffices hs : ∀ j k : ℕ, e ≤ j+k → ∀ x : A, ∃ y, y + u y = (2^k*2) • x by
    exact hs e i (Nat.le_add_right _ _)
  intro j
  induction j with
  | zero =>
    intro k hk x
    have hke : e ≤ k := by simpa using hk
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hke
    refine ⟨0,?_⟩
    rw [pow_add,mul_assoc,mul_smul,he,map_zero,add_zero]
  | succ j ih =>
    intro k hk x
    obtain ⟨z,hz⟩ := h x
    obtain ⟨y,hy⟩ := ih (k+1) (by omega) z
    refine ⟨2^k • x-y,?_⟩
    have hf : (2^(k+1)*2) • z = 2^k • (4:ℕ) • z := by
      rw [pow_succ,mul_assoc,mul_smul,show (2:ℕ)*2 = 4 by rfl]
    rw [hf] at hy
    rw [map_sub,map_nsmul,hz,smul_add,←hy,mul_smul,two_nsmul,smul_add]
    abel

theorem norm_image {e : ℕ} (he : ∀ x : A, 2^e • x = 0)
    (h : TrivialMod u 4) (x : A) :
    (∃ y, x = y + u y) ↔ ∃ z, x = (2:ℕ) • z := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := h y
    refine ⟨y+(2:ℕ) • z,?_⟩
    rw [hz,show (4:ℕ) = 2*2 by rfl,mul_smul,smul_add,two_nsmul y,add_assoc]
  · rintro ⟨z,rfl⟩
    obtain ⟨y,hy⟩ := solve_norm he h 0 z
    rw [pow_zero,one_mul] at hy
    exact ⟨y,hy.symm⟩

/-- Norm followed by extension realizes the lower group as exactly the
doubles. This form applies also to non-free finite modules. -/
theorem extension_image {B : Type} [AddCommGroup B] {e m n : ℕ}
    (he : ∀ x : A, 2^e • x = 0) (h : TrivialMod (u^m) 2) (hn : 2*m ∣ n)
    (N : A →+ B) (i : B →+ A) (hs : Function.Surjective N)
    (hi : ∀ x, i (N x) = x + (u^n) x) :
    ∀ x, x ∈ i.range ↔ ∃ z, x = (2:ℕ) • z := by
  have ht : TrivialMod (u^n) 4 := by
    obtain ⟨k,rfl⟩ := hn
    rw [Nat.mul_comm 2,pow_mul,pow_mul]
    exact iterate_mod (square_four h) k
  intro x
  rw [← norm_image he ht x]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hs y
    exact ⟨z,hi z⟩
  · rintro ⟨y,rfl⟩
    exact ⟨N y,hi y⟩

end Gross.RealControl
