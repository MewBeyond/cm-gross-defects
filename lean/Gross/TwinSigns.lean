import Gross.TwinVieta

/-! The equation of signed sums, including uniqueness of the coefficients
for a given omitted index. All signs are fixed at one local embedding. -/

noncomputable section
namespace Gross.Twin

open PadicInt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

def S : Four → Four → ℤ := Frame.matrix
  ((0,-1,-1,1),(1,0,-1,-1),(1,1,0,1),(-1,1,-1,0))

def tiny (n : ℤ) : Prop := n = 0 ∨ n = 1 ∨ n = -1

theorem entries : (∀ i, S i i = 0) ∧ ∀ i j, tiny (S i j) := by
  unfold tiny
  decide +kernel

def coeff (a b c d : Fin 3) : Four → ℤ := Frame.vec
  ((a.val:ℤ)-1,(b.val:ℤ)-1,(c.val:ℤ)-1,(d.val:ℤ)-1)

def modSum (w : Four → ℤ) : ZMod 101 :=
  ∑ k, (w k:ZMod 101) * (y₀ false k:ZMod 101)

theorem unique_test : ∀ (a b c d : Fin 3) (i : Four),
    coeff a b c d i = 0 → modSum (coeff a b c d) = y₀ true i →
    ∀ k, coeff a b c d k = S k i := by
  decide +kernel

lemma encode (w : Four → ℤ) (hw : ∀ j, tiny (w j)) :
    ∃ a b c d, w = coeff a b c d := by
  have h (k : Four) : ∃ a : Fin 3, w k = (a.val:ℤ)-1 := by
    rcases hw k with e|e|e
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
    · exact ⟨0,e⟩
  choose f hf using h
  refine ⟨f (false,false),f (false,true),f (true,false),f (true,true),?_⟩
  funext i
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> exact hf _

lemma recognize (w : Four → ℤ) (i : Four) (hz : w i = 0)
    (hw : ∀ k, tiny (w k))
    (he : (∑ k, (w k : Qp)*localY false k) = localY true i) :
    ∀ k, w k = S k i := by
  have e : (∑ k, (w k:Zp) * y false k) = y true i := by
    apply PadicInt.ext
    simpa only [Fintype.sum_prod_type,Fintype.sum_bool,coe_add,coe_mul,coe_intCast] using he
  have hr : modSum w = y₀ true i := by
    simpa only [modSum,map_sum,map_mul,map_intCast,reduce_y] using congrArg toZMod e
  obtain ⟨a,b,c,d,rfl⟩ := encode w hw
  exact unique_test a b c d i hz hr

lemma sum_rest (i : Four) (v : Four → Qp) :
    (∑ k, v k) = v i + v (j₁ i) + v (j₂ i) + v (j₃ i) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [Fintype.sum_prod_type,j₁,j₂,j₃] <;> ring

def ternary (i : Four) (a b c : Bool) (k : Four) : ℤ :=
  if k = i then 0 else if k = j₁ i then epsilon a else
    if k = j₂ i then epsilon b else epsilon c

theorem expansion (i : Four) :
    (∑ k, (S k i : Qp) * localY false k) = localY true i := by
  obtain ⟨a,b,c,he⟩ := omitted i
  let v := ternary i a b c
  have hv : v i = 0 := by simp [v,ternary]
  have hs : ∀ k, tiny (v k) := by
    intro k
    simp only [v,ternary,tiny,epsilon]
    split_ifs <;> simp
  have ht : ∀ i a b c,
      ternary i a b c (j₁ i) = epsilon a ∧ ternary i a b c (j₂ i) = epsilon b ∧
      ternary i a b c (j₃ i) = epsilon c := by decide +kernel
  obtain ⟨ha,hb,hc⟩ := ht i a b c
  have h : (∑ k, (v k:Qp)*localY false k) = localY true i := by
    rw [sum_rest i,he]
    simp [v,ha,hb,hc,show ternary i a b c i = 0 from hv,three]
  have hu := recognize v i hv hs h
  simpa only [hu] using h

theorem orthogonal : (∀ i j, (∑ k, S i k * S j k) = if i = j then 3 else 0) ∧
    ∀ i j, (∑ k, S k i * S k j) = if i = j then 3 else 0 := by decide +kernel

end Gross.Twin
