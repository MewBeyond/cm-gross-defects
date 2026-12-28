import Gross.Closure

/-!
Higher superlevels. The auxiliary local lines are parameters in a
compact space. Projection of a closed rank condition now suffices.
-/

noncomputable section
namespace Gross

open Module Submodule Metric
open scoped Classical
set_option autoImplicit false

variable {K V I : Type} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V]

abbrev LineChoices (I K : Type) [NontriviallyNormedField K] :=
  I → sphere (0 : K × K) 1

theorem unit_line (v : K × K) : ∃ w : sphere (0 : K × K) 1, Along K w.val v := by
  let x := anchor v
  have h : x ≠ 0 := anchor_ne _
  have he : ∃ a : K, ‖a‖ = ‖x‖ := by
    rw [Prod.norm_def]
    rcases le_total ‖x.1‖ ‖x.2‖ with hl|hl
    · exact ⟨_,(max_eq_right hl).symm⟩
    · exact ⟨_,(max_eq_left hl).symm⟩
  obtain ⟨a,ha⟩ := he
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ norm_ne_zero_iff.mpr h)
  have hm : a⁻¹ • x ∈ sphere (0 : K × K) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,ha,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  exact ⟨⟨_,hm⟩,(show Along K (a⁻¹ • x) x from
    ⟨a,(smul_inv_smul₀ hn _).symm⟩).trans (anchor_along v)⟩

variable (L : I → V →ₗ[K] K × K)

def equations : (I → K × K) →ₗ[K] V →ₗ[K] (I → K) where
  toFun w := LinearMap.pi fun i =>
    ((w i).1 • LinearMap.snd K K K - (w i).2 • LinearMap.fst K K K).comp (L i)
  map_add' w t := by
    ext x i
    simp only [LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.snd_apply,LinearMap.fst_apply,smul_eq_mul,
      Prod.fst_add,Prod.snd_add,LinearMap.add_apply,Pi.add_apply]
    ring
  map_smul' a w := by
    ext x i
    simp only [LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.snd_apply,LinearMap.fst_apply,smul_eq_mul,
      Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply]
    ring

def chosen (w : LineChoices I K) := equations L (fun i => (w i).val)

lemma vanishes (w : LineChoices I K) (x : V) :
    chosen L w x = 0 ↔ ∀ i, Along K (w i).val (L i x) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  have hn : (w i).val ≠ 0 := by
    have he := (Metric.mem_sphere.mp (w i).2)
    intro e
    rw [e,dist_self] at he
    exact zero_ne_one he
  change (w i).val.1 * (L i x).2 - (w i).val.2 * (L i x).1 = 0 ↔ _
  rw [sub_eq_zero]
  exact ⟨of_cross hn,cross⟩

variable [FiniteDimensional K V]

theorem onThin_iff (x : V) (k : ℕ) : OnThin L x k ↔
    ∃ w : LineChoices I K, chosen L w x = 0 ∧ k ≤ finrank K (LinearMap.ker (chosen L w)) := by
  constructor
  · rintro ⟨U,hx,ht,hd⟩
    choose v hv using ht
    choose w hw using fun i => unit_line (v i)
    have he : U ≤ LinearMap.ker (chosen L w) := fun y hy =>
      LinearMap.mem_ker.mpr ((vanishes L w y).mpr fun i => (hw i).trans (hv i y hy))
    exact ⟨w,LinearMap.mem_ker.mp (he hx),hd.trans (finrank_mono he)⟩
  · rintro ⟨w,hx,hd⟩
    exact ⟨_,LinearMap.mem_ker.mpr hx,fun i => ⟨(w i).val,
      fun y hy => (vanishes L w y).mp (LinearMap.mem_ker.mp hy) i⟩,hd⟩

variable [Fintype I] [CompleteSpace K]

theorem closed_kernel (k : ℕ) :
    IsClosed {w : LineChoices I K | k ≤ finrank K (LinearMap.ker (chosen L w))} := by
  let f : (I → K × K) →ₗ[K] (V →L[K] (I → K)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (equations L)
  let g : LineChoices I K → (I → K × K) := fun w i => (w i).val
  have hg : Continuous g := continuous_pi fun i => (continuous_apply i).subtype_val
  let n := (finrank K V + 1) - k
  have h := (isOpen_setOf_nat_le_rank (𝕜 := K) (E := V) (F := I → K) n).preimage
    (f.continuous_of_finiteDimensional.comp hg)
  rw [← isOpen_compl_iff]
  convert h using 1
  ext w
  change (¬ k ≤ finrank K (LinearMap.ker (chosen L w))) ↔
    (↑n : Cardinal) ≤ Module.rank K (LinearMap.range (chosen L w))
  rw [← Module.finrank_eq_rank,Nat.cast_le]
  have := (chosen L w).finrank_range_add_finrank_ker
  omega

variable [ProperSpace K]

theorem closed_thin (k : ℕ) : IsClosed {x | OnThin L x k} := by
  let T := {v : V × LineChoices I K | chosen L v.2 v.1 = 0 ∧
    k ≤ finrank K (LinearMap.ker (chosen L v.2))}
  have hf : Continuous (fun v : V × LineChoices I K => chosen L v.2 v.1) := by
    apply continuous_pi
    intro i
    have hw : Continuous (fun v : V × LineChoices I K => (v.2 i).val) :=
      ((continuous_apply i).comp continuous_snd).subtype_val
    have hx : Continuous (fun v : V × LineChoices I K => L i v.1) :=
      (L i).continuous_of_finiteDimensional.comp continuous_fst
    exact (hw.fst.mul hx.snd).sub (hw.snd.mul hx.fst)
  have hT : IsClosed T := (isClosed_eq hf continuous_const).inter
    ((closed_kernel L k).preimage continuous_snd)
  have he : {x | OnThin L x k} = Prod.fst '' T := by
    ext x
    rw [Set.mem_setOf_eq,onThin_iff]
    exact ⟨fun ⟨w,h⟩ => ⟨(x,w),h,rfl⟩,fun ⟨(_,w),h,rfl⟩ => ⟨w,h⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace T hT

theorem levels (hs : Separates L) (x : V) (r : ℕ) :
    x ∈ closure {v | v ≠ 0 ∧ r ≤ defect L v} ↔ OnThin L x (r+1) := by
  constructor
  · intro h
    refine closure_minimal ?_ (closed_thin L (r+1)) h
    intro v hv
    exact ⟨_,self_mem L v,thin_fiber L v,by rw [size_fiber L hv.1]; exact Nat.add_le_add_right hv.2 _⟩
  · rintro ⟨U,hu,ht,hd⟩
    obtain ⟨y,_,hy,hU⟩ := ht.realize (by omega)
    refine closure_mono ?_ (limit_of_nested (hU hu))
    intro v hv
    change fiber L v = fiber L y at hv
    have hn : v ≠ 0 := by
      intro e
      have he : y ∈ fiber L v := hv.symm ▸ self_mem L y
      rw [e,fiber_zero hs] at he
      exact hy he
    have hf := hd.trans (finrank_mono hU)
    rw [← hv,size_fiber L hn] at hf
    exact ⟨hn,Nat.le_of_succ_le_succ hf⟩

end Gross
