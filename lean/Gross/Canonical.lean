import Gross.Window

/-! Solve both systems in the adapted coordinates. -/

noncomputable section
namespace Gross.Bilateral.Window

open Matrix
open scoped Classical
set_option autoImplicit false

variable {P S I J F : Type} [Field F] [Fintype S]

lemma pick_right (M : Matrix P S F) (f : I → S) (i : P) (j : I) :
    (M * pick (F := F) f) i j = M i (f j) := by
  simp [pick,Matrix.mul_apply,mul_ite]

lemma pick_left (M : Matrix S P F) (f : I → S) (i : I) (j : P) :
    ((pick (F := F) f)ᵀ * M) i j = M (f i) j := by
  simp [pick,Matrix.mul_apply,ite_mul]

lemma pick_pair (f : I → S) (hf : Function.Injective f) :
    (pick f)ᵀ * pick f = (1 : Matrix I I F) := by
  ext i j
  rw [pick_right]
  simp [pick,hf.eq_iff,Matrix.one_apply,eq_comm]

variable {q z r : ℕ} {E : Type} [Fintype E] (l h : Window q z r)

def index (i : Fin l.a) : Full q z E := .inl (l.low i)

omit [Fintype E] in
lemma inj : Function.Injective (l.index : Fin l.a → Full q z E) := by
  intro i j e
  exact l.inject_low (Sum.inl.inj e)

omit [Fintype E] in
lemma kills (i : Full q z E) (j : Fin l.a) :
    (l.canonical h i (l.index j) : F) = 0 := by
  cases i with
  | inl a =>
    by_cases e : a = l.low j
    · subst a
      simp [canonical,index,inactive]
    · simp [canonical,index,e]
  | inr a => simp [canonical,index,pick,Ne.symm (l.separate j a)]

def base : Base (Full q z E) (Fin l.a) (Fin h.a) F where
  N := l.canonical h
  U := pick l.index
  V := (pick h.index)ᵀ
  L := (pick l.index)ᵀ
  G := pick h.index
  nu := by ext i j; rw [pick_right,l.kills]; rfl
  vn := by
    ext i j
    rw [pick_left]
    change (l.canonical h)ᵀ j (h.index i) = (0:F)
    rw [trans,h.kills]
  lu := pick_pair _ l.inj
  vg := pick_pair _ h.inj

variable (D : Matrix (Full q z E) (Full q z E) F)

def force (i : Fin l.a) (s : Full q z E) := D s (l.index i)

def compatible : Prop := ∀ i j, l.kernelForm (l.force D i) j = 0

def basisStep : Matrix (Full q z E) (Fin l.a) F :=
  Matrix.of fun j i => -l.fill (l.force D i) j

lemma normalized :
    (pick (F := F) (l.index (E := E)))ᵀ * l.basisStep D = 0 := by
  ext i j
  rw [pick_left]
  simp [basisStep,index]

lemma solve (hc : l.compatible D) :
    l.canonical h * l.basisStep D = -(D * pick (F := F) (l.index (E := E))) := by
  ext i j
  have he := congrFun (l.applied h _ (hc j)) i
  rw [Matrix.mul_apply,Matrix.neg_apply,pick_right]
  change (∑ t, l.canonical h i t * -(l.fill (l.force D j) t)) = _
  simp only [mul_neg,Finset.sum_neg_distrib]
  exact congrArg Neg.neg he

def correction (hr : l.compatible D) (hl : h.compatible Dᵀ) :
    Step (l.base h) D where
  H := l.basisStep D
  J := (h.basisStep Dᵀ)ᵀ
  nh := l.solve h D hr
  jn := by
    have he := congrArg Matrix.transpose (h.solve l Dᵀ hl)
    rw [transpose_mul,trans,transpose_neg,transpose_mul,transpose_transpose] at he
    exact he
  lh := l.normalized D
  jg := by
    have he := congrArg Matrix.transpose (h.normalized Dᵀ)
    rw [transpose_mul,transpose_transpose,transpose_zero] at he
    exact he

end Gross.Bilateral.Window
