import Gross.Grow
import Gross.Split

/-! Extension of the construction to ambient spaces of characters,
including spaces with further global characters. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K V W I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Carries (L : I → V →ₗ[K] K × K) (N : J → W →ₗ[K] K × K) (f : V →ₗ[K] W) :=
  ∀ x y : V, y ∈ fiber L x → f y ∈ fiber N (f x)

theorem transport {L : I → V →ₗ[K] K × K} {N : J → W →ₗ[K] K × K}
    {f : V →ₗ[K] W} (hf : Function.Injective f) (hc : Carries L N f)
    [FiniteDimensional K V] [FiniteDimensional K W] (x : V) :
    finrank K (fiber L x) ≤ finrank K (fiber N (f x)) := by
  let g := f.comp (fiber L x).subtype
  have hi : Function.Injective g := hf.comp Subtype.val_injective
  have hr : LinearMap.range g ≤ fiber N (f x) := by
    rintro _ ⟨y,rfl⟩
    exact hc x y.val y.2
  rw [← LinearMap.finrank_range_of_inj hi]
  exact finrank_mono hr

theorem push_pencil {L : I → V →ₗ[K] K × K} {N : J → W →ₗ[K] K × K}
    {f : V →ₗ[K] W} (hf : Function.Injective f) (hc : Carries L N f)
    [FiniteDimensional K V] [FiniteDimensional K W] {k : ℕ} (h : Pencil L k) :
    Pencil N k := by
  obtain ⟨x,y,hx,hy,hd,he⟩ := h
  have hp (u v : V) (ht : Along K (f u) (f v)) : Along K u v := by
    obtain ⟨a,ha⟩ := ht
    exact ⟨a,hf (by rw [map_smul,ha])⟩
  refine ⟨f x,f y,fun h => hx (hf (h.trans (map_zero f).symm)),fun e => hy (hp _ _ e),
    fun a b t => hd a b (hp _ _ (by simpa using t)),he.subset ?_⟩
  intro a ha
  exact lt_of_le_of_lt (transport hf hc (x + a • y)) (by rw [map_add,map_smul]; exact ha)

theorem threshold (k : ℕ) (hk : 1 ≤ k) :
    need (k-1) k = (k-1) * 2^k + 1 := by
  have h : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have e : (k-1) * (2^k - 1) + (k-1) = (k-1)*2^k := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  unfold need
  omega

theorem family [Fintype I] [Infinite K] (A : (I → K) →ₗ[K] (I → K))
    (k : ℕ) (hk : 2 ≤ k) (hn : (k-1) * 2^k + 1 ≤ Fintype.card I) :
    Pencil (localPair A) k := by
  obtain ⟨U,hU,ht⟩ := thin_exists (localPair A) (k-1) k
    (by rwa [threshold k (by omega)]) (by rw [finrank_pi]; omega)
  exact ht.pencil hk hU.ge

def antiIn (I K : Type*) [Field K] : (I → K) →ₗ[K] K × (I → K) :=
  LinearMap.inr K K (I → K)

theorem signed_family [Fintype I] [Infinite K] (A : (I → K) →ₗ[K] (I → K))
    (k : ℕ) (hk : 2 ≤ k) (hn : (k-1) * 2^k + 1 ≤ Fintype.card I) :
    Pencil (signed A) k := by
  have hi : Function.Injective (antiIn I K) := fun _ _ h => congrArg Prod.snd h
  exact push_pencil hi (fun x y => (anti_iff A x y).mpr) (family A k hk hn)

theorem five [Fintype I] [Infinite K] (A : (I → K) →ₗ[K] (I → K))
    (h : 5 ≤ Fintype.card I) : Pencil (signed A) 2 :=
  signed_family A 2 (by decide) h

end Gross
