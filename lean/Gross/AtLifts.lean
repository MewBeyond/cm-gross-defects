import Gross.LogResidue
import Gross.UnitLift

/-! The two matrices computed from any four sufficiently accurate
local roots, using the specified integer generators. -/

noncomputable section
namespace Gross.Residue

open Matrix PadicInt OcticData Frame
set_option autoImplicit false

def index : Four → ℕ
  | (false,false) => 0
  | (false,true) => 1
  | (true,false) => 2
  | (true,true) => 3

def gen (d : Table) (i : Four) : Generator :=
  d.gens.getD (index i) ⟨0,0,0,[],[],[]⟩

def places (d : Table) (i j : Four) := if i = j then (gen d i).h else 0

def constant (i : Fin 3) := (i.val:ℤ)+1

def unitNum (d : Table) (i : Fin 3) (j : Four) : ℤ :=
  constant i + (gen d j).lift * (gen d j).lift

def uRow (i : Fin 3) : Four :=
  if i = 0 then (false,false) else if i = 1 then (false,true) else (true,false)

def unitCheck (p : ℕ) (d : Table) (i : Fin 3) (j : Four) : Bool :=
  checkPart p (unitNum d i j) 0 (matrix (augmented d) (uRow i) j)

def regCheck (p : ℕ) (d : Table) (i j : Four) : Bool :=
  let a := gen d i
  let m := poly a.g (gen d j).lift
  let n := poly a.g (-(gen d j).lift)
  let v := places d i j
  let r := fq p (m / (p:ℤ)^v)
  let s := fq p n
  checkPart p m v r && checkPart p n 0 s &&
    decide ((a.h:ZMod p) ≠ 0 ∧ (r:ZMod p)-s = a.h * large p d.R i j)

def Verified (p : ℕ) (d : Table) : Prop :=
  (∀ i j, unitCheck p d i j = true) ∧ (∀ i j, regCheck p d i j = true)

variable {p : ℕ} [Fact p.Prime] (L : Normalized p) (d : Table) (β : Four → ℤ_[p])

def At : Prop := ∀ j, Approx (β j) (gen d j).lift

def units : Matrix (Fin 3) Four ℚ_[p] := Matrix.of fun i j =>
  scaled L ((constant i:ℤ_[p])+β j*β j)

def raw : M4 ℚ_[p] := Matrix.of fun i j =>
  let g := (gen d i).g
  (scaled L (value g (β j)) - scaled L (value g (-β j))) / ((gen d i).h:ℚ_[p])

def augment (M : Matrix (Fin 3) Four ℚ_[p]) : M4 ℚ_[p] := Matrix.of fun i j =>
  assemble (fun t => M t j) (if (true,true) = j then 1 else 0) i

lemma augment_mul (M : Matrix (Fin 3) Four ℚ_[p]) (s : Four → ℚ_[p]) :
    augment M *ᵥ s = assemble (M.mulVecLin s) (s (true,true)) := by
  funext i
  rcases i with ⟨b,c⟩
  cases b <;> cases c
  · rfl
  · rfl
  · rfl
  · change (∑ j, (if (true,true) = j then (1:ℚ_[p]) else 0)*s j) = s (true,true)
    simp [ite_mul]

lemma integral (M : M4 ℚ_[p]) (r : Square)
    (h : ∀ i j, Reduces (M i j) (large p r i j)) :
    ∃ A : M4 ℤ_[p], toZMod.mapMatrix A = large p r ∧ atField A = M := by
  unfold Reduces at h
  choose a ha hb using h
  exact ⟨Matrix.of a,Matrix.ext hb,Matrix.ext ha⟩

theorem minus (hp : 3 ≤ p) (hv : Verified p d) (h : At d β) :
    ∃ R : M4 ℤ_[p], toZMod.mapMatrix R = large p d.R ∧ atField R = raw L d β := by
  apply integral
  intro i j
  have hh := hv.2 i j
  simp only [regCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨ha,hb⟩,hn,he⟩ := hh
  have h₁ := correct L hp ((h j).eval (gen d i).g) ha
  have h₂ := correct L hp ((h j).neg.eval (gen d i).g) hb
  have hi := h₁.sub h₂
  rw [he] at hi
  exact hi.div hn

theorem plus (hp : 3 ≤ p) (hv : Verified p d) (h : At d β) :
    UnitMatches d (units L β).mulVecLin := by
  have top (t : Fin 3) (j : Four) :
      Reduces (units L β t j) (large p (augmented d) (uRow t) j) :=
    correct L hp ((h j).step (h j) (constant t)) (hv.1 t j)
  have hi (i j : Four) : Reduces (augment (units L β) i j) (large p (augmented d) i j) := by
    rcases i with ⟨b,c⟩
    cases b <;> cases c
    · exact top 0 j
    · exact top 1 j
    · exact top 2 j
    · refine ⟨if (true,true) = j then 1 else 0,?_,?_⟩
      · change ((↑(if (true,true) = j then (1:ℤ_[p]) else 0)):ℚ_[p]) = if (true,true) = j then 1 else 0
        split <;> rfl
      · rcases j with ⟨b,c⟩
        cases b <;> cases c <;> simp [large,matrix,vec,augmented]
  obtain ⟨A,ha,he⟩ := integral _ _ hi
  exact ⟨A,ha,fun s => by rw [he,augment_mul]⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 5200000

theorem inputs509 : Verified 509 at509 := by
  constructor <;> decide +kernel

theorem inputs1619 : Verified 1619 at1619 := by
  constructor <;> decide +kernel

end Gross.Residue
