import Gross.TwinSigned
import Gross.DiagonalFiber

/-! Diagonal continuous characters and the quotient localization
map. No logarithm or arithmetic certificate occurs in the definition
of the character space. -/

noncomputable section
namespace Gross.Twin

open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable (s : Bool)

def diagonal : Submodule Qp ((Tag → Qp → Qp)) where
  carrier := {f | (∀ i, Local.Character (f i)) ∧
    ∀ x : K s, PUnit s x → ∑ i, f i (emb s i x) = 0}
  zero_mem' := by
    refine ⟨fun _ => ⟨rfl,fun _ _ _ _ => (zero_add _).symm,fun _ _ => continuousAt_const⟩,?_⟩
    intro x _
    simp
  add_mem' := by
    rintro f g ⟨hf,af⟩ ⟨hg,ag⟩
    constructor
    · intro i
      refine ⟨?_,?_,fun x hx => ((hf i).cont x hx).add ((hg i).cont x hx)⟩
      · simp only [Pi.add_apply,(hf i).zero,(hg i).zero,add_zero]
      · intro x y hx hy
        simp only [Pi.add_apply,(hf i).add x y hx hy,(hg i).add x y hx hy]
        ring
    · intro x hx
      simp only [Pi.add_apply,Finset.sum_add_distrib,af x hx,ag x hx,add_zero]
  smul_mem' := by
    rintro a f ⟨hf,af⟩
    constructor
    · intro i
      refine ⟨?_,?_,fun x hx => continuousAt_const.mul ((hf i).cont x hx)⟩
      · simp only [Pi.smul_apply,smul_eq_mul,(hf i).zero,mul_zero]
      · intro x y hx hy
        simp only [Pi.smul_apply,smul_eq_mul,(hf i).add x y hx hy,mul_add]
    · intro x hx
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,af x hx,mul_zero]

def component (i : Tag) : diagonal s →ₗ[Qp] (Qp → Qp) :=
  (LinearMap.proj i).comp (diagonal s).subtype

variable (L : Normalized 101)

def realize : Dir →ₗ[Qp] diagonal s where
  toFun v := ⟨fun i => Local.pair L (columns s L v i),
    fun i => Local.character L (columns s L v i),all_good s L v⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    change Local.pair L (signed _ i (x+y)) = Local.pair L (signed _ i x) + Local.pair L (signed _ i y)
    rw [map_add,map_add]
  map_smul' a x := by
    apply Subtype.ext
    funext i
    change Local.pair L (signed _ i (a • x)) = a • Local.pair L (signed _ i x)
    rw [map_smul,map_smul]

lemma realizes : Function.Bijective (realize s L) := by
  constructor
  · intro x y e
    apply columns_inj s L
    funext i
    exact Local.pair_injective L (congrFun (congrArg Subtype.val e) i)
  · intro f
    have he (i : Tag) : ∃! c, Local.pair L c = f.val i :=
      (Local.basis L _).mp (f.property.1 i)
    let c := fun i => (he i).choose
    have ht : (fun i => Local.pair L (c i)) = f.val := funext fun i => (he i).choose_spec.1
    have hc : good s L c := by
      intro x hx
      have hf := f.property.2 x hx
      rw [← ht] at hf
      exact hf
    obtain ⟨v,hv⟩ := sufficient s L hc
    refine ⟨v,Subtype.ext ?_⟩
    change (fun i => Local.pair L (columns s L v i)) = _
    rw [hv,ht]

def equiv : Dir ≃ₗ[Qp] diagonal s :=
  LinearEquiv.ofBijective (realize s L) (realizes s L)

theorem finite : FiniteDimensional Qp (diagonal s) :=
  Module.Finite.of_surjective (realize s (LogLimit.normalized 101))
    (realizes s (LogLimit.normalized 101)).2

lemma in_fiber (u v : Dir) :
    equiv s L v ∈ fiber (component s) (equiv s L u) ↔
      v ∈ fiber (signed (R s L).mulVecLin) u := by
  rw [mem_fiber,mem_fiber]
  exact forall_congr' fun i => OcticField.span_iff L (columns s L u i) (columns s L v i)

def defectAt (w : diagonal s) := finrank Qp (LinearMap.ker (localization (component s) w))

theorem kernel (u : Dir) (hu : u ≠ 0) :
    defectAt s (equiv s L u) = defect (signed (R s L).mulVecLin) u := by
  have he : (fiber (signed (R s L).mulVecLin) u).map (equiv s L).toLinearMap =
      fiber (component s) (equiv s L u) := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact (in_fiber s L u v).mpr hv
    · intro y hy
      obtain ⟨v,rfl⟩ := (equiv s L).surjective y
      exact ⟨v,(in_fiber s L u v).mp hy,rfl⟩
  letI := finite s
  rw [defectAt,quotient_formula _ _ ((map_ne_zero_iff _ (equiv s L).injective).mpr hu),
    defect,defect,← he]
  exact congrArg (fun n : ℕ => n-1) ((equiv s L).finrank_map_eq _)

lemma chart :
    let A := (R s L).mulVecLin
    Function.Injective A ∧ ∃ (B : Blocks (localPair A)) (T : Binary Qp),
      B.transv.toLinearMap = T.linear ∧ LocalSquare.Matches T (table s) := by
  obtain ⟨M,hm,he⟩ := lower s L
  rw [← he]
  exact Frame.certified_chart M (table s) (certified s) hm

theorem empty_side : ∀ w : diagonal false, w ≠ 0 → defectAt false w = 0 := by
  let log := LogLimit.normalized 101
  obtain ⟨hi,B,T,hT,ht⟩ := chart false log
  obtain ⟨hb,hn⟩ := absent ht
  intro w hw
  obtain ⟨⟨a,x⟩,rfl⟩ := (equiv false log).surjective w
  have hv : (a,x) ≠ 0 := fun h => hw (by rw [h,map_zero])
  rw [kernel _ _ _ hv, Gross.octic _ hi B a x hv,hT]
  apply if_neg
  rintro ⟨_,h⟩
  obtain ⟨z,_,hz,_⟩ := (T.parametric hb _ _).mp h
  exact hn ⟨T.root z,(T.square_iff hb z).mpr hz⟩

theorem split_side :
    let A := (R true (LogLimit.normalized 101)).mulVecLin
    ∃ e : Dir ≃ₗ[Qp] diagonal true,
      (∀ v ≠ 0, defectAt true (e v) = defect (signed A) v) ∧
      ∃ (B : Blocks (localPair A)) (T : Binary Qp),
        B.transv.toLinearMap = T.linear ∧ Lines.Classified A B T := by
  let log := LogLimit.normalized 101
  obtain ⟨hi,B,T,hT,ht⟩ := chart true log
  obtain ⟨hb,hd,hr⟩ := present ht
  exact ⟨equiv true log,kernel true log,B,T,hT,Lines.split _ hi B T hT hb hd hr⟩

end Gross.Twin
