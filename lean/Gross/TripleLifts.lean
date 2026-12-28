import Gross.TripleSecond

/-! Changes of basis and ordered lifts at every level. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}


variable {n : ℕ} {s : Bool} {D : M4 (Coeff n)} (B : Data D)

lemma reduces_pair (h : Fits (atPrime n) s B) (X Y : Coeff n) (x y : Vec (Coeff n)) :
    reduce n (pair B X Y x y) =
      pair (basic s) (reduce n X) (reduce n Y) (reduce n ∘ x) (reduce n ∘ y) := by
  have ha (i) : reduce n (B.A i) = (basic s).A i := congrFun h.1 i
  have hd (i) : reduce n (B.D i) = (basic s).D i := congrFun h.2 i
  simp only [formula,Norm.dot,Norm.cross,quad,i₀,i₁,i₂,i₃,Data.tail_at,Function.comp_apply,
    map_add,map_mul,map_neg,map_sub,ha,hd]

lemma reduce_unit (x : Coeff n) : IsUnit x ↔ IsUnit (reduce n x) :=
  ⟨fun e => e.map _,fun e => (atPrime n).lift e.ne_zero⟩

lemma reduces_test (h : Fits (atPrime n) s B) (x y : Vec (Coeff n)) :
    test B x y ↔ test (basic s) (reduce n ∘ x) (reduce n ∘ y) := by
  have ha (i) : reduce n (B.A i) = (basic s).A i := congrFun h.1 i
  have hd (i) : reduce n (B.D i) = (basic s).D i := congrFun h.2 i
  unfold test
  rw [reduce_unit]
  simp only [pf,Data.tail_at,map_add,map_mul,map_neg,map_sub,reduces_pair B h,
    ha,hd,map_zero,map_one]

variable {X Y Z : Type}

def lift_pairs (e : X ≃ Y × Z) : (X × X) ≃ (Y × Y) × (Z × Z) :=
  (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)

def select_lifts (e : X ≃ Y × Z) (P : X → Prop) (Q : Y → Prop)
    (h : ∀ x, P x ↔ Q (e x).1) :
    {x // P x} ≃ {y // Q y} × Z where
  toFun x := (⟨(e x.val).1,(h _).mp x.2⟩,(e x.val).2)
  invFun y := ⟨e.symm (y.1.val,y.2),by rw [h,Equiv.apply_symm_apply]; exact y.1.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (y.1.val,y.2)))
    · exact (congrArg Prod.snd (e.apply_symm_apply (y.1.val,y.2)) :
        (e (e.symm (y.1.val,y.2))).2 = y.2)

lemma gl_lift (n : ℕ) : Nat.card (FramePair (Coeff n)) = Nat.card (FramePair F) * (101^n)^4 := by
  let e := lift_pairs (lift_pairs (digits n))
  have h (x : (Coeff n × Coeff n) × (Coeff n × Coeff n)) :
      IsUnit (area x.1 x.2) ↔ IsUnit (area (e x).1.1 (e x).1.2) := by
    rw [reduce_unit,area,map_sub,map_mul,map_mul]
    rfl
  have ht := Nat.card_congr
    (select_lifts e (fun x => IsUnit (area x.1 x.2)) (fun x => IsUnit (area x.1 x.2)) h)
  rw [ht,Nat.card_prod,Nat.card_prod,Nat.card_prod,zero_card]
  ring

def vecDigits (n : ℕ) : Vec (Coeff n) ≃ Vec F × Vec (ZeroDigits n) where
  toFun x := (reduce n ∘ x,high n ∘ x)
  invFun y i := Layer.join n (y.1 i) (y.2 i)
  left_inv x := funext fun i => (digits n).symm_apply_apply (x i)
  right_inv y := Prod.ext (funext fun i => join_mod n (y.1 i) (y.2 i))
    (funext fun i => high_join n (y.1 i) (y.2 i))

lemma good_lift (h : Fits (atPrime n) s B) :
    Nat.card (Good B) = Nat.card (Good (basic s)) * (101^n)^8 := by
  have ht := Nat.card_congr (select_lifts (lift_pairs (vecDigits n))
    (fun x => test B x.1 x.2) (fun x => test (basic s) x.1 x.2)
    (fun x => reduces_test B h x.1 x.2))
  rw [ht,Nat.card_prod,Nat.card_prod,Nat.card_fun,zero_card,
    show Nat.card Four = 4 by rw [Nat.card_eq_fintype_card];decide]
  ring

def number (s : Bool) : ℕ :=
  if s then 101*100*(101^2-1) else 101*102*(101^2+1)

lemma at_one (s : Bool) : Nat.card (Good (basic s)) = number s * Nat.card (FramePair F) := by
  cases s
  · rw [first_card,gl_card]
    rfl
  · rw [second_card,gl_card]
    rfl

theorem count_all (h : Fits (atPrime n) s B) :
    Nat.card (Planes B) = number s * 101^(4*n) := by
  have hh : 0 < Nat.card (FramePair (Coeff n)) := by
    rw [gl_lift,gl_card]
    exact Nat.mul_pos (by decide) (by positivity)
  apply Nat.eq_of_mul_eq_mul_right hh
  rw [← plane_count,good_lift B h,at_one,gl_lift,mul_comm 4 n,pow_mul]
  ring

theorem arithmetic (s : Bool) :
    ∃ M : M4 Twin.Zp, atField M = Twin.R s (LogLimit.normalized 101) ∧
      ∃ D : Data M, ∀ n, Nat.card (Planes (D.map (atLevel n))) = number s * 101^(4*n) := by
  obtain ⟨L,hd,he⟩ := Twin.lower s (LogLimit.normalized 101)
  obtain ⟨V,h⟩ := Data.exists_lift red s L hd
  exact ⟨L,he,V,fun n => count_all _ (h.change n)⟩

end Gross.Triple
