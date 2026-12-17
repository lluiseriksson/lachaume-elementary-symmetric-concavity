/-!
Init-only Lean 4.36.0 formalization of the core algebraic identities,
inequalities, and explicit integer/rational witnesses for:
  "Complete Resolution of Lachaume's Five Conjectures on Elementary
   Symmetric Concavity and Semi-Symmetric Hyperbolicity"
Author: Lluis Eriksson
Standard axioms only: subset of {propext, Quot.sound} (zero Classical.choice, zero sorry).
-/

namespace LachaumeConcavity

/-! ### Self-contained constructive polynomial normalizer over `Int` (zero axioms) -/
section PolyReflect

private inductive PExpr where
  | c (k : Int)
  | v (i : Nat)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | neg (a : PExpr)
  | mul (a b : PExpr)

private def evalExpr (env : Nat → Int) : PExpr → Int
  | .c k => k
  | .v i => env i
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .neg a => -evalExpr env a
  | .mul a b => evalExpr env a * evalExpr env b

private def evalMon (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: ms => env i * evalMon env ms

private def evalPoly (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, k) :: rest => k * evalMon env m + evalPoly env rest

private def insertVar (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => match Nat.ble i j with | true => i :: j :: js | false => j :: insertVar i js

private theorem evalMon_insertVar (env : Nat → Int) (i : Nat) (m : List Nat) :
    evalMon env (insertVar i m) = env i * evalMon env m := by
  induction m with
  | nil => simp [insertVar, evalMon]
  | cons j js ih =>
    simp only [insertVar]
    cases Nat.ble i j with
    | true => simp [evalMon]
    | false =>
      simp only [evalMon, ih]
      exact Int.mul_left_comm (env j) (env i) (evalMon env js)

private def mergeMon : List Nat → List Nat → List Nat
  | [], m2 => m2
  | i :: m1, m2 => insertVar i (mergeMon m1 m2)

private theorem evalMon_mergeMon (env : Nat → Int) (m1 m2 : List Nat) :
    evalMon env (mergeMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  induction m1 with
  | nil => simp [mergeMon, evalMon]
  | cons i m1 ih =>
    simp only [mergeMon, evalMon_insertVar, ih, evalMon]
    exact (Int.mul_assoc (env i) (evalMon env m1) (evalMon env m2)).symm

private def cmpMon : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | i :: m1, j :: m2 =>
    match Nat.beq i j with
    | true => cmpMon m1 m2
    | false => match Nat.ble i j with | true => .lt | false => .gt

private theorem cmpMon_eq (m1 m2 : List Nat) : cmpMon m1 m2 = .eq → m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => intro _; rfl
    | cons _ _ => simp [cmpMon]
  | cons i m1 ih =>
    cases m2 with
    | nil => simp [cmpMon]
    | cons j m2 =>
      simp only [cmpMon]
      cases hbeq : Nat.beq i j with
      | true =>
        intro h
        have hij : i = j := Nat.eq_of_beq_eq_true hbeq
        rw [hij, ih m2 h]
      | false =>
        cases Nat.ble i j <;> intro h <;> cases h

private def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

private theorem eq_zero_of_isZeroInt {k : Int} (h : isZeroInt k = true) : k = 0 := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

private def insertTerm (m : List Nat) (k : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => match isZeroInt k with | true => [] | false => [(m, k)]
  | (m', k') :: rest =>
    match cmpMon m m' with
    | .lt => match isZeroInt k with | true => (m', k') :: rest | false => (m, k) :: (m', k') :: rest
    | .eq =>
      let s := k + k'
      match isZeroInt s with | true => rest | false => (m', s) :: rest
    | .gt => (m', k') :: insertTerm m k rest

private theorem evalPoly_insertTerm (env : Nat → Int) (m : List Nat) (k : Int)
    (p : List (List Nat × Int)) :
    evalPoly env (insertTerm m k p) = k * evalMon env m + evalPoly env p := by
  induction p with
  | nil =>
    simp only [insertTerm]
    cases hz : isZeroInt k with
    | true =>
      have hk : k = 0 := eq_zero_of_isZeroInt hz
      simp [hk, evalPoly]
    | false => simp [evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m', k'⟩
    simp only [insertTerm]
    cases heq : cmpMon m m' with
    | lt =>
      simp only
      cases hz : isZeroInt k with
      | true =>
        have hk : k = 0 := eq_zero_of_isZeroInt hz
        simp [hk, evalPoly]
      | false => simp [evalPoly]
    | eq =>
      have hm : m = m' := cmpMon_eq m m' heq
      subst hm
      simp only
      cases hz : isZeroInt (k + k') with
      | true =>
        have hs : k + k' = 0 := eq_zero_of_isZeroInt hz
        simp only [evalPoly]
        have hsum : k * evalMon env m + k' * evalMon env m = (k + k') * evalMon env m :=
          (Int.add_mul k k' (evalMon env m)).symm
        rw [hs, Int.zero_mul] at hsum
        omega
      | false =>
        simp only [evalPoly]
        have hsum : (k + k') * evalMon env m = k * evalMon env m + k' * evalMon env m :=
          Int.add_mul k k' (evalMon env m)
        omega
    | gt =>
      simp only [evalPoly, ih]
      omega

private def addPoly : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], q => q
  | (m, k) :: rest, q => insertTerm m k (addPoly rest q)

private theorem evalPoly_addPoly (env : Nat → Int) (p q : List (List Nat × Int)) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m, k⟩
    simp only [addPoly, evalPoly_insertTerm, ih, evalPoly]
    omega

private def negPoly : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, k) :: rest => (m, -k) :: negPoly rest

private theorem evalPoly_negPoly (env : Nat → Int) (p : List (List Nat × Int)) :
    evalPoly env (negPoly p) = -evalPoly env p := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m, k⟩
    simp only [negPoly, evalPoly, ih, Int.neg_mul]
    omega

private def mulTermPoly (m : List Nat) (k : Int) :
    List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', k') :: rest => insertTerm (mergeMon m m') (k * k') (mulTermPoly m k rest)

private theorem evalPoly_mulTermPoly (env : Nat → Int) (m : List Nat) (k : Int)
    (q : List (List Nat × Int)) :
    evalPoly env (mulTermPoly m k q) = k * evalMon env m * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m', k'⟩
    simp only [mulTermPoly, evalPoly_insertTerm, ih, evalMon_mergeMon, evalPoly]
    rw [Int.mul_add]
    have h1 : k * k' * (evalMon env m * evalMon env m') =
        k * evalMon env m * (k' * evalMon env m') := by
      rw [Int.mul_assoc, Int.mul_left_comm k' (evalMon env m) (evalMon env m'), ← Int.mul_assoc]
    rw [h1]

private def mulPoly : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, k) :: rest, q => addPoly (mulTermPoly m k q) (mulPoly rest q)

private theorem evalPoly_mulPoly (env : Nat → Int) (p q : List (List Nat × Int)) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m, k⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_mulTermPoly, ih, evalPoly, Int.add_mul]

private def normExpr : PExpr → List (List Nat × Int)
  | .c k => match isZeroInt k with | true => [] | false => [([], k)]
  | .v i => [([i], 1)]
  | .add a b => addPoly (normExpr a) (normExpr b)
  | .sub a b => addPoly (normExpr a) (negPoly (normExpr b))
  | .neg a => negPoly (normExpr a)
  | .mul a b => mulPoly (normExpr a) (normExpr b)

private theorem evalPoly_normExpr (env : Nat → Int) (e : PExpr) :
    evalPoly env (normExpr e) = evalExpr env e := by
  induction e with
  | c k =>
    simp only [normExpr, evalExpr]
    cases hz : isZeroInt k with
    | true =>
      have hk : k = 0 := eq_zero_of_isZeroInt hz
      simp [hk, evalPoly]
    | false => simp [evalPoly, evalMon]
  | v i => simp [normExpr, evalPoly, evalMon, evalExpr]
  | add a b iha ihb => simp [normExpr, evalPoly_addPoly, iha, ihb, evalExpr]
  | sub a b iha ihb =>
    simp only [normExpr, evalPoly_addPoly, evalPoly_negPoly, iha, ihb, evalExpr, Int.sub_eq_add_neg]
  | neg a iha => simp [normExpr, evalPoly_negPoly, iha, evalExpr]
  | mul a b iha ihb => simp [normExpr, evalPoly_mulPoly, iha, ihb, evalExpr]

private theorem poly_eq_of_norm (env : Nat → Int) (e1 e2 : PExpr)
    (h : normExpr e1 = normExpr e2) : evalExpr env e1 = evalExpr env e2 := by
  rw [← evalPoly_normExpr env e1, ← evalPoly_normExpr env e2, h]

end PolyReflect

/-! ### Core Formalized Theorems -/

/-- Helper: every square of an integer is nonnegative. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := Int.neg_nonneg_of_nonpos hx
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    simpa [Int.neg_mul_neg] using hmul

/--
1. Quadratic Hessian block determinant identity (Lemma 2.3):
With A_0 = m*(m-1)*d_0, A_1 = 2*(m-1)*d_1, A_2 = 2*d_2 (scaled by m*(m-1) from
a_0 = d_0, a_1 = 2*d_1/m, a_2 = 2*d_2/(m*(m-1))):
  2*(m-1)*A_0*A_2 - m*A_1^2 = 4*m*(m-1)^2*(d_0*d_2 - d_1^2).
-/
theorem p2_hessian_det_identity (m d0 d1 d2 : Int) :
    let A0 := m * (m - 1) * d0
    let A1 := 2 * (m - 1) * d1
    let A2 := 2 * d2
    2 * (m - 1) * A0 * A2 - m * (A1 * A1) = 4 * m * (m - 1) * (m - 1) * (d0 * d2 - d1 * d1) := by
  let env : Nat → Int := fun | 0 => m | 1 => d0 | 2 => d1 | _ => d2
  let vm := PExpr.v 0; let vd0 := PExpr.v 1; let vd1 := PExpr.v 2; let vd2 := PExpr.v 3
  let m1 := PExpr.sub vm (.c 1)
  let eA0 := PExpr.mul (PExpr.mul vm m1) vd0
  let eA1 := PExpr.mul (PExpr.mul (.c 2) m1) vd1
  let eA2 := PExpr.mul (.c 2) vd2
  let lhs := PExpr.sub (PExpr.mul (PExpr.mul (PExpr.mul (.c 2) m1) eA0) eA2) (PExpr.mul vm (PExpr.mul eA1 eA1))
  let rhs := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (.c 4) vm) m1) m1)
              (PExpr.sub (PExpr.mul vd0 vd2) (PExpr.mul vd1 vd1))
  exact poly_eq_of_norm env lhs rhs (by decide)

/--
2. Exact cubic Laguerre quadratic identity (Theorem 2(a)):
For f(t) = c0 + 3*c1*t + 3*c2*t^2 + c3*t^3,
  3 * f(t) * f''(t) - 2 * (f'(t))^2
  = 18*(c0*c2 - c1^2) + 18*(c0*c3 - c1*c2)*t + 18*(c1*c3 - c2^2)*t^2.
-/
theorem cubic_laguerre_identity (c0 c1 c2 c3 t : Int) :
    let f   := c0 + 3 * c1 * t + 3 * c2 * t * t + c3 * t * t * t
    let fp  := 3 * c1 + 6 * c2 * t + 3 * c3 * t * t
    let fpp := 6 * c2 + 6 * c3 * t
    3 * f * fpp - 2 * (fp * fp) =
      18 * (c0 * c2 - c1 * c1) + 18 * (c0 * c3 - c1 * c2) * t + 18 * (c1 * c3 - c2 * c2) * t * t := by
  let env : Nat → Int := fun | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => t
  let v0 := PExpr.v 0; let v1 := PExpr.v 1; let v2 := PExpr.v 2; let v3 := PExpr.v 3; let vt := PExpr.v 4
  let ef := PExpr.add (PExpr.add (PExpr.add v0 (PExpr.mul (PExpr.mul (.c 3) v1) vt))
              (PExpr.mul (PExpr.mul (PExpr.mul (.c 3) v2) vt) vt))
              (PExpr.mul (PExpr.mul (PExpr.mul v3 vt) vt) vt)
  let efp := PExpr.add (PExpr.add (PExpr.mul (.c 3) v1) (PExpr.mul (PExpr.mul (.c 6) v2) vt))
              (PExpr.mul (PExpr.mul (PExpr.mul (.c 3) v3) vt) vt)
  let efpp := PExpr.add (PExpr.mul (.c 6) v2) (PExpr.mul (PExpr.mul (.c 6) v3) vt)
  let lhs := PExpr.sub (PExpr.mul (PExpr.mul (.c 3) ef) efpp) (PExpr.mul (.c 2) (PExpr.mul efp efp))
  let rhs := PExpr.add
              (PExpr.add
                (PExpr.mul (.c 18) (PExpr.sub (PExpr.mul v0 v2) (PExpr.mul v1 v1)))
                (PExpr.mul (PExpr.mul (.c 18) (PExpr.sub (PExpr.mul v0 v3) (PExpr.mul v1 v2))) vt))
              (PExpr.mul (PExpr.mul (PExpr.mul (.c 18) (PExpr.sub (PExpr.mul v1 v3) (PExpr.mul v2 v2))) vt) vt)
  exact poly_eq_of_norm env lhs rhs (by decide)

/--
3. Cubic ULC + no internal zeros implies nonpositivity of the Laguerre quadratic on t >= 0:
If c0, c1, c2, c3, t >= 0, c1^2 >= c0*c2, c2^2 >= c1*c3, and no internal zeros
(c1 = 0 or c2 = 0 -> c0*c3 = 0), then c0*c3 <= c1*c2 and 3*f*f'' - 2*(f')^2 <= 0.
-/
theorem cubic_ulc_cross_ineq {c0 c1 c2 c3 : Int}
    (_h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (hu1 : c0 * c2 ≤ c1 * c1) (hu2 : c1 * c3 ≤ c2 * c2)
    (hnoz : (c1 = 0 ∨ c2 = 0) → c0 * c3 = 0) :
    c0 * c3 ≤ c1 * c2 := by
  if h10 : c1 = 0 then
    have hz : c0 * c3 = 0 := hnoz (Or.inl h10)
    rw [hz, h10, Int.zero_mul]
    exact Int.le_refl 0
  else if h20 : c2 = 0 then
    have hz : c0 * c3 = 0 := hnoz (Or.inr h20)
    rw [hz, h20, Int.mul_zero]
    exact Int.le_refl 0
  else
    have hc1_pos : 0 < c1 := by omega
    have hc2_pos : 0 < c2 := by omega
    have hprod_pos : 0 < c1 * c2 := Int.mul_pos hc1_pos hc2_pos
    have h13 : 0 ≤ c1 * c3 := Int.mul_nonneg h1 h3
    have h1_mul : (c0 * c2) * (c1 * c3) ≤ (c1 * c1) * (c1 * c3) := by
      have hd : 0 ≤ (c1 * c1 - c0 * c2) * (c1 * c3) := Int.mul_nonneg (by omega) h13
      have he : (c1 * c1 - c0 * c2) * (c1 * c3) = (c1 * c1) * (c1 * c3) - (c0 * c2) * (c1 * c3) :=
        Int.sub_mul (c1 * c1) (c0 * c2) (c1 * c3)
      omega
    have h2_mul : (c1 * c1) * (c1 * c3) ≤ (c1 * c1) * (c2 * c2) := by
      have hd : 0 ≤ (c1 * c1) * (c2 * c2 - c1 * c3) := Int.mul_nonneg (int_sq_nonneg c1) (by omega)
      have he : (c1 * c1) * (c2 * c2 - c1 * c3) = (c1 * c1) * (c2 * c2) - (c1 * c1) * (c1 * c3) :=
        Int.mul_sub (c1 * c1) (c2 * c2) (c1 * c3)
      omega
    have hchain : (c0 * c3) * (c1 * c2) ≤ (c1 * c2) * (c1 * c2) := by
      have htrans : (c0 * c2) * (c1 * c3) ≤ (c1 * c1) * (c2 * c2) := by omega
      have hrew1 : (c0 * c2) * (c1 * c3) = (c0 * c3) * (c1 * c2) := by
        let env : Nat → Int := fun | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
        exact poly_eq_of_norm env
          (.mul (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3)))
          (.mul (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))) (by decide)
      have hrew2 : (c1 * c1) * (c2 * c2) = (c1 * c2) * (c1 * c2) := by
        let env : Nat → Int := fun | 0 => c1 | _ => c2
        exact poly_eq_of_norm env
          (.mul (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1)))
          (.mul (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 1))) (by decide)
      rw [hrew1, hrew2] at htrans
      exact htrans
    if hgt : c1 * c2 < c0 * c3 then
      have hdiff_pos : 0 < c0 * c3 - c1 * c2 := by omega
      have hprod_diff : 0 < (c0 * c3 - c1 * c2) * (c1 * c2) := Int.mul_pos hdiff_pos hprod_pos
      have hexp : (c0 * c3 - c1 * c2) * (c1 * c2) = (c0 * c3) * (c1 * c2) - (c1 * c2) * (c1 * c2) :=
        Int.sub_mul (c0 * c3) (c1 * c2) (c1 * c2)
      omega
    else
      omega

theorem cubic_ulc_implies_laguerre_nonpos {c0 c1 c2 c3 t : Int}
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (ht : 0 ≤ t)
    (hu1 : c0 * c2 ≤ c1 * c1) (hu2 : c1 * c3 ≤ c2 * c2)
    (hnoz : (c1 = 0 ∨ c2 = 0) → c0 * c3 = 0) :
    let f   := c0 + 3 * c1 * t + 3 * c2 * t * t + c3 * t * t * t
    let fp  := 3 * c1 + 6 * c2 * t + 3 * c3 * t * t
    let fpp := 6 * c2 + 6 * c3 * t
    3 * f * fpp - 2 * (fp * fp) ≤ 0 := by
  dsimp only
  rw [cubic_laguerre_identity c0 c1 c2 c3 t]
  have hcross : c0 * c3 ≤ c1 * c2 := cubic_ulc_cross_ineq h0 h1 h2 h3 hu1 hu2 hnoz
  have t1 : 18 * (c0 * c2 - c1 * c1) ≤ 0 := by omega
  have t2_coeff : 18 * (c0 * c3 - c1 * c2) ≤ 0 := by omega
  have t2 : 18 * (c0 * c3 - c1 * c2) * t ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg t2_coeff ht
  have t3_coeff : 18 * (c1 * c3 - c2 * c2) ≤ 0 := by omega
  have t3a : 18 * (c1 * c3 - c2 * c2) * t ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg t3_coeff ht
  have t3 : 18 * (c1 * c3 - c2 * c2) * t * t ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg t3a ht
  omega

/--
4. Exact universal product Laguerre identity (Lemma 3.1):
For any degrees a, b and values A, Ap, App, B, Bp, Bpp:
  a*b * ((a+b)*(A*B)*(App*B + 2*Ap*Bp + A*Bpp) - (a+b-1)*(Ap*B + A*Bp)^2)
  = b*(a+b)*B^2 * (a*A*App - (a-1)*Ap^2)
    + a*(a+b)*A^2 * (b*B*Bpp - (b-1)*Bp^2)
    - (b*Ap*B - a*A*Bp)^2.
-/
theorem product_laguerre_identity (a b A Ap App B Bp Bpp : Int) :
    let P   := A * B
    let Pp  := Ap * B + A * Bp
    let Ppp := App * B + 2 * Ap * Bp + A * Bpp
    a * b * ((a + b) * P * Ppp - (a + b - 1) * (Pp * Pp)) =
      b * (a + b) * (B * B) * (a * A * App - (a - 1) * (Ap * Ap)) +
      a * (a + b) * (A * A) * (b * B * Bpp - (b - 1) * (Bp * Bp)) -
      ((b * Ap * B - a * A * Bp) * (b * Ap * B - a * A * Bp)) := by
  let env : Nat → Int := fun
    | 0 => a | 1 => b | 2 => A | 3 => Ap | 4 => App | 5 => B | 6 => Bp | _ => Bpp
  let va := PExpr.v 0; let vb := PExpr.v 1
  let vA := PExpr.v 2; let vAp := PExpr.v 3; let vApp := PExpr.v 4
  let vB := PExpr.v 5; let vBp := PExpr.v 6; let vBpp := PExpr.v 7
  let eP := PExpr.mul vA vB
  let ePp := PExpr.add (PExpr.mul vAp vB) (PExpr.mul vA vBp)
  let ePpp := PExpr.add (PExpr.add (PExpr.mul vApp vB) (PExpr.mul (PExpr.mul (.c 2) vAp) vBp)) (PExpr.mul vA vBpp)
  let ab := PExpr.add va vb
  let lhs := PExpr.mul (PExpr.mul va vb)
              (PExpr.sub (PExpr.mul (PExpr.mul ab eP) ePpp)
                         (PExpr.mul (PExpr.sub ab (.c 1)) (PExpr.mul ePp ePp)))
  let lA := PExpr.sub (PExpr.mul (PExpr.mul va vA) vApp) (PExpr.mul (PExpr.sub va (.c 1)) (PExpr.mul vAp vAp))
  let lB := PExpr.sub (PExpr.mul (PExpr.mul vb vB) vBpp) (PExpr.mul (PExpr.sub vb (.c 1)) (PExpr.mul vBp vBp))
  let cross := PExpr.sub (PExpr.mul (PExpr.mul vb vAp) vB) (PExpr.mul (PExpr.mul va vA) vBp)
  let rhs := PExpr.sub
              (PExpr.add
                (PExpr.mul (PExpr.mul (PExpr.mul vb ab) (PExpr.mul vB vB)) lA)
                (PExpr.mul (PExpr.mul (PExpr.mul va ab) (PExpr.mul vA vA)) lB))
              (PExpr.mul cross cross)
  exact poly_eq_of_norm env lhs rhs (by decide)

/--
Corollary: If a > 0, b > 0, and both A (degree a) and B (degree b) satisfy the Laguerre
inequality, then their product P = A*B (degree a + b) also satisfies the Laguerre inequality.
-/
theorem product_laguerre_nonpos {a b A Ap App B Bp Bpp : Int}
    (ha : 0 < a) (hb : 0 < b)
    (hLA : a * A * App - (a - 1) * (Ap * Ap) ≤ 0)
    (hLB : b * B * Bpp - (b - 1) * (Bp * Bp) ≤ 0) :
    let P   := A * B
    let Pp  := Ap * B + A * Bp
    let Ppp := App * B + 2 * Ap * Bp + A * Bpp
    (a + b) * P * Ppp - (a + b - 1) * (Pp * Pp) ≤ 0 := by
  dsimp only
  have hab_pos : 0 < a * b := Int.mul_pos ha hb
  have h1_nonneg : 0 ≤ b * (a + b) * (B * B) := by
    have hb0 : 0 ≤ b := Int.le_of_lt hb
    have hab0 : 0 ≤ a + b := Int.le_of_lt (Int.add_pos ha hb)
    exact Int.mul_nonneg (Int.mul_nonneg hb0 hab0) (int_sq_nonneg B)
  have h2_nonneg : 0 ≤ a * (a + b) * (A * A) := by
    have ha0 : 0 ≤ a := Int.le_of_lt ha
    have hab0 : 0 ≤ a + b := Int.le_of_lt (Int.add_pos ha hb)
    exact Int.mul_nonneg (Int.mul_nonneg ha0 hab0) (int_sq_nonneg A)
  have h3_nonneg : 0 ≤ (b * Ap * B - a * A * Bp) * (b * Ap * B - a * A * Bp) :=
    int_sq_nonneg (b * Ap * B - a * A * Bp)
  have term1 : b * (a + b) * (B * B) * (a * A * App - (a - 1) * (Ap * Ap)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos h1_nonneg hLA
  have term2 : a * (a + b) * (A * A) * (b * B * Bpp - (b - 1) * (Bp * Bp)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos h2_nonneg hLB
  have hrhs :
      b * (a + b) * (B * B) * (a * A * App - (a - 1) * (Ap * Ap)) +
      a * (a + b) * (A * A) * (b * B * Bpp - (b - 1) * (Bp * Bp)) -
      ((b * Ap * B - a * A * Bp) * (b * Ap * B - a * A * Bp)) ≤ 0 := by
    omega
  have hlhs :
      a * b * ((a + b) * (A * B) * (App * B + 2 * Ap * Bp + A * Bpp) -
        (a + b - 1) * ((Ap * B + A * Bp) * (Ap * B + A * Bp))) ≤ 0 := by
    rw [product_laguerre_identity a b A Ap App B Bp Bpp]
    exact hrhs
  by_cases hgt : 0 < (a + b) * (A * B) * (App * B + 2 * Ap * Bp + A * Bpp) -
      (a + b - 1) * ((Ap * B + A * Bp) * (Ap * B + A * Bp))
  · have hmul_pos := Int.mul_pos hab_pos hgt
    omega
  · omega

/--
5. Quartic witness P_4(t) = t^4 + 8*t^3 + 6*t^2 + 8*t + 1 (Theorems 2(b) and 3):
Exact Laguerre factorization 4*P_4(t)*P_4''(t) - 3*(P_4'(t))^2 = -144*(t^2 - 1)^2 <= 0.
-/
def P4 (t : Int) : Int := t * t * t * t + 8 * t * t * t + 6 * t * t + 8 * t + 1
def P4' (t : Int) : Int := 4 * t * t * t + 24 * t * t + 12 * t + 8
def P4'' (t : Int) : Int := 12 * t * t + 48 * t + 12

theorem quartic_P4_laguerre_identity (t : Int) :
    4 * P4 t * P4'' t - 3 * (P4' t * P4' t) = -144 * ((t * t - 1) * (t * t - 1)) := by
  unfold P4 P4' P4''
  let env : Nat → Int := fun _ => t
  let vt := PExpr.v 0
  let eP := PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul vt vt) vt) vt)
              (PExpr.mul (PExpr.mul (PExpr.mul (.c 8) vt) vt) vt))
              (PExpr.mul (PExpr.mul (.c 6) vt) vt))
              (PExpr.mul (.c 8) vt)) (.c 1)
  let eP1 := PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul (.c 4) vt) vt) vt)
               (PExpr.mul (PExpr.mul (.c 24) vt) vt))
               (PExpr.mul (.c 12) vt)) (.c 8)
  let eP2 := PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (.c 12) vt) vt) (PExpr.mul (.c 48) vt)) (.c 12)
  let lhs := PExpr.sub (PExpr.mul (PExpr.mul (.c 4) eP) eP2) (PExpr.mul (.c 3) (PExpr.mul eP1 eP1))
  let t2m1 := PExpr.sub (PExpr.mul vt vt) (.c 1)
  let rhs := PExpr.mul (.c (-144)) (PExpr.mul t2m1 t2m1)
  exact poly_eq_of_norm env lhs rhs (by decide)

theorem quartic_P4_laguerre_nonpos (t : Int) :
    4 * P4 t * P4'' t - 3 * (P4' t * P4' t) ≤ 0 := by
  rw [quartic_P4_laguerre_identity t]
  have hsq : 0 ≤ (t * t - 1) * (t * t - 1) := int_sq_nonneg (t * t - 1)
  omega

/--
6. Exact difference-of-squares factorization of P_4 and negative discriminant certificate
for its complex-root quadratic factor t^2 + (4 - 2*sqrt(3))*t + 1:
  (4 - 2*sqrt(3))^2 - 4 = 24 - 16*sqrt(3) < 0  <=>  24^2 < 16^2 * 3 (576 < 768).
-/
theorem quartic_P4_diff_of_squares (t : Int) :
    P4 t = (t * t + 4 * t + 1) * (t * t + 4 * t + 1) - 12 * t * t := by
  unfold P4
  let env : Nat → Int := fun _ => t
  let vt := PExpr.v 0
  let lhs := PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul vt vt) vt) vt)
              (PExpr.mul (PExpr.mul (PExpr.mul (.c 8) vt) vt) vt))
              (PExpr.mul (PExpr.mul (.c 6) vt) vt))
              (PExpr.mul (.c 8) vt)) (.c 1)
  let qf := PExpr.add (PExpr.add (PExpr.mul vt vt) (PExpr.mul (.c 4) vt)) (.c 1)
  let rhs := PExpr.sub (PExpr.mul qf qf) (PExpr.mul (PExpr.mul (.c 12) vt) vt)
  exact poly_eq_of_norm env lhs rhs (by decide)

theorem quartic_P4_second_factor_disc_neg : (24 : Int) * 24 < 16 * 16 * 3 := by
  decide

/--
7. Universal ULC violation numerator N(p) for P_p(t) = (p + t)^(p - 4) * P_4(t) (Theorem 2(b)):
For all p = q + 4 (q >= 0),
  N(q + 4) = 35*q^5 + 981*q^4 + 8931*q^3 + 36925*q^2 + 72432*q + 55296 > 0,
certifying c_2^2 - c_1*c_3 = -4*N(p) / (p^6*(p-2)*(p-1)^2) < 0 for every p >= 4.
-/
def ulcNumerator (p : Int) : Int :=
  35 * (p * p * p * p * p) + 281 * (p * p * p * p) - 1165 * (p * p * p) +
    1529 * (p * p) - 616 * p + 80

theorem universal_ulc_numerator_shift (q : Int) :
    ulcNumerator (q + 4) =
      35 * (q * q * q * q * q) + 981 * (q * q * q * q) + 8931 * (q * q * q) +
      36925 * (q * q) + 72432 * q + 55296 := by
  unfold ulcNumerator
  let env : Nat → Int := fun _ => q
  let vq := PExpr.v 0
  let vp := PExpr.add vq (.c 4)
  let p2 := PExpr.mul vp vp
  let p3 := PExpr.mul p2 vp
  let p4 := PExpr.mul p3 vp
  let p5 := PExpr.mul p4 vp
  let lhs := PExpr.add (PExpr.sub (PExpr.add (PExpr.sub (PExpr.add (PExpr.mul (.c 35) p5)
              (PExpr.mul (.c 281) p4)) (PExpr.mul (.c 1165) p3))
              (PExpr.mul (.c 1529) p2)) (PExpr.mul (.c 616) vp)) (.c 80)
  let q2 := PExpr.mul vq vq
  let q3 := PExpr.mul q2 vq
  let q4 := PExpr.mul q3 vq
  let q5 := PExpr.mul q4 vq
  let rhs := PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (.c 35) q5)
              (PExpr.mul (.c 981) q4)) (PExpr.mul (.c 8931) q3))
              (PExpr.mul (.c 36925) q2)) (PExpr.mul (.c 72432) vq)) (.c 55296)
  exact poly_eq_of_norm env lhs rhs (by decide)

theorem universal_ulc_numerator_pos {q : Int} (hq : 0 ≤ q) :
    0 < ulcNumerator (q + 4) := by
  rw [universal_ulc_numerator_shift q]
  have hq2 : 0 ≤ q * q := Int.mul_nonneg hq hq
  have hq3 : 0 ≤ q * q * q := Int.mul_nonneg hq2 hq
  have hq4 : 0 ≤ q * q * q * q := Int.mul_nonneg hq3 hq
  have hq5 : 0 ≤ q * q * q * q * q := Int.mul_nonneg hq4 hq
  omega

/--
8. Explicit interior concavity violation for n = p = 4, a = (1, 2, 1, 2, 1) (Theorem 2(b)):
At x = (4, 1/5, 1/5, 1/5) in Gamma_4 and direction v = (0, 1, 1, 1), clearing denominators
by scaling (x, 1) -> (X, y) = (20, 1, 1, 1, 5) in the degree-4 homogenization F_a(X, y):
  h(e) = F_a(20, 1+e, 1+e, 1+e, 5) = 8580 + 3690*e + 765*e^2 + 30*e^3,
giving h(0) = 8580, h'(0) = 3690, h''(0) = 1530, and
  4 * h(0) * h''(0) - 3 * (h'(0))^2 = 11661300 > 0
(dividing by 5^6 = 15625 recovers 466452/625 > 0).
-/
def F4_hom (x1 x2 x3 x4 y : Int) : Int :=
  let s1 := x1 + x2 + x3 + x4
  let s2 := x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4
  let s3 := x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4
  let s4 := x1 * x2 * x3 * x4
  y * y * y * y + 2 * y * y * y * s1 + y * y * s2 + 2 * y * s3 + s4

theorem interior_slice_expansion_n4_p4 (e : Int) :
    F4_hom 20 (1 + e) (1 + e) (1 + e) 5 =
      8580 + 3690 * e + 765 * (e * e) + 30 * (e * e * e) := by
  unfold F4_hom
  let env : Nat → Int := fun _ => e
  let ve := PExpr.v 0
  let x1 := PExpr.c 20
  let x2 := PExpr.add (.c 1) ve
  let y := PExpr.c 5
  let s1 := PExpr.add (PExpr.add (PExpr.add x1 x2) x2) x2
  let s2 := PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul x1 x2) (PExpr.mul x1 x2))
              (PExpr.mul x1 x2)) (PExpr.mul x2 x2)) (PExpr.mul x2 x2)) (PExpr.mul x2 x2)
  let s3 := PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul x1 x2) x2) (PExpr.mul (PExpr.mul x1 x2) x2))
              (PExpr.mul (PExpr.mul x1 x2) x2)) (PExpr.mul (PExpr.mul x2 x2) x2)
  let s4 := PExpr.mul (PExpr.mul (PExpr.mul x1 x2) x2) x2
  let lhs := PExpr.add (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.mul y y) y) y)
              (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (.c 2) y) y) y) s1))
              (PExpr.mul (PExpr.mul y y) s2))
              (PExpr.mul (PExpr.mul (.c 2) y) s3)) s4
  let rhs := PExpr.add (PExpr.add (PExpr.add (.c 8580) (PExpr.mul (.c 3690) ve))
              (PExpr.mul (.c 765) (PExpr.mul ve ve)))
              (PExpr.mul (.c 30) (PExpr.mul (PExpr.mul ve ve) ve))
  exact poly_eq_of_norm env lhs rhs (by decide)

theorem interior_concavity_laguerre_n4_p4_exact :
    4 * (8580 : Int) * (2 * 765) - 3 * (3690 * 3690) = 11661300 ∧ (0 : Int) < 11661300 := by
  decide

/--
9. Exact Grace-Apolarity Taylor bilinear identities for p = 2 and p = 3 (Theorem 4):
With P(z) = sum_{k=0}^p C(p,k) c_k (z - z0)^k and Q(z) = sum_{j=0}^p (-1)^j C(p,j) d_j (z - z0)^j
(so A_{z0}(w) = Q(2*z0 - w) = sum C(p,j) d_j (w - z0)^j),
  R_{P,Q}(z0) = sum_{k=0}^p P^(k)(z0) * Q^(p-k)(z0)
              = (-1)^p * p! * sum_{k=0}^p (-1)^k C(p,k) c_k d_{p-k}.
-/
theorem apolarity_bilinear_deg2 (c0 c1 c2 d0 d1 d2 : Int) :
    let P0 := c0; let P1 := 2 * c1; let P2 := 2 * c2
    let Q0 := d0; let Q1 := -2 * d1; let Q2 := 2 * d2
    P0 * Q2 + P1 * Q1 + P2 * Q0 = 2 * (c0 * d2 - 2 * c1 * d1 + c2 * d0) := by
  let env : Nat → Int := fun | 0 => c0 | 1 => c1 | 2 => c2 | 3 => d0 | 4 => d1 | _ => d2
  let vc0 := PExpr.v 0; let vc1 := PExpr.v 1; let vc2 := PExpr.v 2
  let vd0 := PExpr.v 3; let vd1 := PExpr.v 4; let vd2 := PExpr.v 5
  let lhs := PExpr.add (PExpr.add (PExpr.mul vc0 (PExpr.mul (.c 2) vd2))
              (PExpr.mul (PExpr.mul (.c 2) vc1) (PExpr.mul (.c (-2)) vd1)))
              (PExpr.mul (PExpr.mul (.c 2) vc2) vd0)
  let rhs := PExpr.mul (.c 2) (PExpr.add (PExpr.sub (PExpr.mul vc0 vd2)
              (PExpr.mul (PExpr.mul (.c 2) vc1) vd1)) (PExpr.mul vc2 vd0))
  exact poly_eq_of_norm env lhs rhs (by decide)

theorem apolarity_bilinear_deg3 (c0 c1 c2 c3 d0 d1 d2 d3 : Int) :
    let P0 := c0; let P1 := 3 * c1; let P2 := 6 * c2; let P3 := 6 * c3
    let Q0 := d0; let Q1 := -3 * d1; let Q2 := 6 * d2; let Q3 := -6 * d3
    P0 * Q3 + P1 * Q2 + P2 * Q1 + P3 * Q0 =
      -6 * (c0 * d3 - 3 * c1 * d2 + 3 * c2 * d1 - c3 * d0) := by
  let env : Nat → Int := fun
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => d0 | 5 => d1 | 6 => d2 | _ => d3
  let vc0 := PExpr.v 0; let vc1 := PExpr.v 1; let vc2 := PExpr.v 2; let vc3 := PExpr.v 3
  let vd0 := PExpr.v 4; let vd1 := PExpr.v 5; let vd2 := PExpr.v 6; let vd3 := PExpr.v 7
  let lhs := PExpr.add (PExpr.add (PExpr.add
              (PExpr.mul vc0 (PExpr.mul (.c (-6)) vd3))
              (PExpr.mul (PExpr.mul (.c 3) vc1) (PExpr.mul (.c 6) vd2)))
              (PExpr.mul (PExpr.mul (.c 6) vc2) (PExpr.mul (.c (-3)) vd1)))
              (PExpr.mul (PExpr.mul (.c 6) vc3) vd0)
  let rhs := PExpr.mul (.c (-6)) (PExpr.sub (PExpr.add (PExpr.sub (PExpr.mul vc0 vd3)
              (PExpr.mul (PExpr.mul (.c 3) vc1) vd2))
              (PExpr.mul (PExpr.mul (.c 3) vc2) vd1)) (PExpr.mul vc3 vd0))
  exact poly_eq_of_norm env lhs rhs (by decide)

end LachaumeConcavity
