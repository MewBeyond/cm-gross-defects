import Gross.Correspondence

/-! Every full-support marked point is represented in a chart with the specified normalization. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Matrix Module Submodule Finset CrossBlock

variable {S Z K : Type} [Fintype S] [Fintype Z] [Field K]
    {B C : Matrix (S ⊕ Z) S K} {v a : S → K} {p : S}

theorem cover (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (hv : v ∈ solution B a) (hp : v p = 1) :
    ∃ (J H : Type) (inst : Fintype J) (inst' : Fintype H),
    letI := inst; letI := inst'; ∃ (d : Index S J H) (x : d.Data Z → K),
      d.p = p ∧ d.slope x = a ∧ d.vector x = v ∧ d.output x = entries B C ∧
      d.k = finrank K (solution B a) ∧ d.t = finrank K (solution C a) ∧
      Pivots (d.vert x) d.f ∧ Pivots (d.horiz x) d.g := by
  let M := shift B a
  let N := shift C a
  have hm : M.mulVecLin v = 0 := by
    unfold M
    rw [shift_eq]
    exact LinearMap.mem_ker.mp hv
  obtain ⟨J,inst,f,r,hr,hf⟩ := frame M _ Subtype.val_injective (omit_column M p v hp hm)
  letI := inst
  obtain ⟨H,inst',g,s,hs,_⟩ := frame N id Function.injective_id
    (fun j => subset_span ⟨j,rfl⟩)
  letI := inst'
  have hen : p ∈ spare f := by
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨j,_,e⟩ := mem_image.mp h
    obtain ⟨i,hi⟩ := hf j
    exact i.2 (hi.trans e)
  let d : Index S J H := ⟨f,g,hr.inj,hs.inj,p,hen⟩
  let x := d.encode M N a v r s
  have e := overlap B C a hc
  obtain ⟨h1,h2⟩ := d.decode M N a v r s e hr hs
  refine ⟨J,H,inst,inst',d,x,rfl,rfl,d.marked M N a v r s e hr hs hm hp,
    d.original h1 h2,?_,?_,?_,?_⟩
  · have h := spare_count hr.inj
    rw [hr.size] at h
    have he := shift_size B a
    change #(spare f) = _
    unfold M at h
    omega
  · have h := spare_count hs.inj
    rw [hs.size] at h
    have he := shift_size C a
    change #(spare g) = _
    unfold N at h
    omega
  · change Pivots (d.vert (d.encode M N a v r s)) f
    rw [h1]
    exact hr.piv
  · change Pivots (d.horiz (d.encode M N a v r s)) g
    rw [h2]
    exact hs.piv

end Gross.Spectrum
