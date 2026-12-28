import Gross.LayerBound

/-! Local proportionality from inclusion of kernels. The source can be
an arbitrary module. No freeness of the image is assumed. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {N : ℕ} [NeZero N]

lemma annihilator {a b : ZMod N} (h : ∀ t, t*a = 0 → t*b = 0) : a ∣ b := by
  let d := a.val.gcd N
  obtain ⟨m,hm⟩ : d ∣ N := Nat.gcd_dvd_right _ _
  have hn : 0 < m := Nat.pos_of_ne_zero fun hz =>
    NeZero.ne N (by rw [hm,hz,mul_zero])
  have ha : (m : ZMod N)*a = 0 := by
    have hd : N ∣ m*a.val := by
      calc
        N = m*d := hm.trans (mul_comm d m)
        _ ∣ m*a.val := Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rwa [Nat.cast_mul,ZMod.natCast_zmod_val] at he
  have hb : N ∣ m*b.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
    exact h m ha
  have h' : m*d ∣ m*b.val := (hm.trans (mul_comm d m)) ▸ hb
  obtain ⟨s,hs⟩ := (Nat.dvd_of_mul_dvd_mul_left hn h' : d ∣ b.val)
  refine ⟨a⁻¹ * (s : ZMod N),?_⟩
  rw [← mul_assoc,ZMod.mul_inv_eq_gcd,← Nat.cast_mul,← show b.val = a.val.gcd N*s from hs,
    ZMod.natCast_zmod_val]

variable {E : Type} [AddCommGroup E] [Module (ZMod N) E]

theorem factors (f g : E →ₗ[ZMod N] ZMod N) :
    LinearMap.ker f ≤ LinearMap.ker g ↔ ∃ c : ZMod N, g = c • f := by
  constructor
  · intro h
    haveI : IsAddCyclic (LinearMap.range f) :=
      isAddCyclic_of_injective (LinearMap.range f).subtype.toAddMonoidHom
        (LinearMap.range f).subtype_injective
    obtain ⟨a,ha⟩ := IsAddCyclic.exists_zsmul_surjective (G := LinearMap.range f)
    obtain ⟨u,hu⟩ := a.property
    obtain ⟨c,hc⟩ : f u ∣ g u := by
      apply annihilator
      intro t ht
      have hh : t • u ∈ LinearMap.ker f := by rw [LinearMap.mem_ker,map_smul]; exact ht
      have he := LinearMap.mem_ker.mp (h hh)
      rwa [map_smul] at he
    refine ⟨c,?_⟩
    ext x
    obtain ⟨k,hk⟩ := ha ⟨f x,x,rfl⟩
    have hx : f x = k • f u := by rw [hu]; exact congrArg Subtype.val hk.symm
    have h0 : x - k • u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,map_sub,map_zsmul,hx,sub_self]
    have he := LinearMap.mem_ker.mp (h h0)
    rw [map_sub,map_zsmul,sub_eq_zero] at he
    rw [he,hc,LinearMap.smul_apply,hx,smul_eq_mul,mul_comm (f u),mul_smul_comm]
  · rintro ⟨c,rfl⟩ u h
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.smul_apply,LinearMap.mem_ker.mp h,smul_zero])

def evaluate (w : ZMod N × ZMod N) : (ZMod N × ZMod N) →ₗ[ZMod N] ZMod N :=
  w.1 • LinearMap.fst _ _ _ + w.2 • LinearMap.snd _ _ _

theorem pair (v w : ZMod N × ZMod N) :
    LinearMap.ker (evaluate v) ≤ LinearMap.ker (evaluate w) ↔
      ∃ c : ZMod N, w = c • v := by
  rw [factors]
  constructor
  · rintro ⟨c,h⟩
    have ha := LinearMap.congr_fun h (1,0)
    have hb := LinearMap.congr_fun h (0,1)
    refine ⟨c,Prod.ext ?_ ?_⟩
    · simpa [evaluate] using ha
    · simpa [evaluate] using hb
  · rintro ⟨c,rfl⟩
    exact ⟨c,by simp [evaluate,smul_add,smul_smul]⟩

theorem local_kernels (M : M4 (ZMod N)) (x y : Point (ZMod N)) :
    (∀ i s, LinearMap.ker (evaluate (place M i s x)) ≤
      LinearMap.ker (evaluate (place M i s y))) ↔ y ∈ localSpace M x :=
  forall_congr' fun i => forall_congr' fun s => pair (place M i s x) (place M i s y)

end Gross.Layer
