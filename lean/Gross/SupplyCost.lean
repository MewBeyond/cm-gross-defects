import Gross.Bounds
import Gross.SupplyFibre

/-! Cost of slopes on a supplied space. Active coordinate forms may be
dependent or repeated. Silent rows do not have a slope. -/

noncomputable section
namespace Gross.Supply

open Module Submodule Matrix Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K F S Z T : Type} [Field K] [Field F] [Algebra F K]
  [Fintype S] [Fintype Z] [Fintype T]

def restrictRows (B : Matrix (S ⊕ Z) T K) (C : Matrix S T K) (d : S → K) :
    Matrix (S ⊕ Z) T K :=
  Matrix.of fun i j => B i j - Sum.elim (fun a => d a * C a j) (fun _ => 0) i

variable {B : Matrix (S ⊕ Z) T K} {C : Matrix S T K} {d : S → K}

omit [Fintype S] [Fintype Z] [Fintype T] in
lemma recover (W : Subfield K) (hd : ∀ i, d i ∈ W)
    (hC : ∀ i j, C i j ∈ W) (hB : ∀ i j, restrictRows B C d i j ∈ W)
    (i : S ⊕ Z) (j : T) : B i j ∈ W := by
  have h := hB i j
  change B i j - Sum.elim (fun a => d a * C a j) (fun _ => 0) i ∈ W at h
  have he : Sum.elim (fun a => d a * C a j) (fun _ => (0 : K)) i ∈ W := by
    cases i with
    | inl a => exact W.mul_mem (hd a) (hC a j)
    | inr _ => exact W.zero_mem
  simpa using W.add_mem h he

/-- The number of independent slopes is bounded below by the
rectangular rank codimension even for a non-coordinate supplied space. -/
theorem cost (hB : Generic F B) (hC : ∀ i j, C i j ∈ known F ∅)
    (d : S → K) (m : ℕ) (hm : Fintype.card T + m = Fintype.card S) :
    let k := finrank K (LinearMap.ker (restrictRows B C d).mulVecLin)
    Costs F d (k * (k + Fintype.card Z + m)) := by
  let M := restrictRows B C d
  let k := finrank K (LinearMap.ker M.mulVecLin)
  obtain ⟨J,inst,f,c,hf,hj,hc⟩ := columns M
  letI := inst
  have he := spare_count hf
  have hn : Fintype.card J + k = Fintype.card T := by
    rw [hj,Matrix.rank]
    exact M.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi K)
  have eq : #(spare f) = k := by omega
  change Costs F d (k * (k + Fintype.card Z + m))
  intro P _ g hg
  let entries := packageCols M f c (spare f)
  let a := Sum.elim g entries
  let W := known F (Set.range a)
  have hd (i : S) : d i ∈ W := by
    apply known_mono _ (hg i)
    rintro _ ⟨j,rfl⟩
    exact ⟨.inl j,rfl⟩
  have we (i) : entries i ∈ W := known_mem F ⟨.inr i,rfl⟩
  have mb (i j) : M i j ∈ W := unpack M f c hc _ W we j id i
  have inc : known F (∅ : Set K) ≤ W := known_mono (Set.empty_subset _)
  have bnd := independent_cost hB _ a
    (fun v => recover W hd (fun i j => inc (hC i j)) mb v.1 v.2)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,eq] at bnd
  change k * (k + Fintype.card Z + m) ≤ Fintype.card P
  rw [← hm,← hn] at bnd
  nlinarith

theorem dimension (hB : Generic F B) (hC : ∀ i j, C i j ∈ known F ∅)
    (d : S → K) (m : ℕ) (hm : Fintype.card T + m = Fintype.card S)
    (hk : 0 < finrank K (LinearMap.ker (restrictRows B C d).mulVecLin)) :
    let k := finrank K (LinearMap.ker (restrictRows B C d).mulVecLin)
    k * (k + Fintype.card Z) + (k-1) * m ≤ Fintype.card T := by
  have h := (cost hB hC d m hm).card
  rw [← hm] at h
  generalize finrank K (LinearMap.ker (restrictRows B C d).mulVecLin) = k at *
  dsimp only
  have h1 : k-1+1 = k := by omega
  nlinarith [congrArg (fun t : ℕ => t*m) h1]

end Gross.Supply
