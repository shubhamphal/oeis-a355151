module

public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Mobius-Jacobi Reversion Series and Hanna's Conjectures on OEIS A355151

Proofs of Paul D. Hanna's conjectures on OEIS A355151 and A354651 via the odd-`u` Mobius-Jacobi
family `(1 + u X) theta_4(A_u(X)) = 1 + (u - 2) X`, `2`-adic/`3`-adic congruences, and Lambert laws.
-/

@[expose] public section

namespace OeisA355151

open Finset PowerSeries
open Nat (choose choose_eq_zero_of_lt choose_succ_succ choose_zero_right choose_self
  choose_one_right even_or_odd mul_div_cancel_left card_Icc strong_induction_on succ_pos
  add_one_ne_zero eq_of_mul_eq_mul_left eq_of_mul_eq_mul_right dvd_of_mod_eq_zero mul_mod
  add_mod mod_mod zero_mod mul_succ
  le_of_dvd mul_div_cancel zero_lt_succ add_sub_of_le succ_mul
  pred_succ div_add_mod testBit_zero testBit_add_one succ_le_succ choose_symm)
open Int (modEq_iff_dvd natCast_dvd_natCast)
private abbrev PS := PowerSeries ℤ
private theorem y6 {a b : ℕ} (h : a - b = 0) : a ≤ b := Nat.le_of_sub_eq_zero h
private theorem y9 {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := Nat.ne_of_beq_eq_false h
private theorem vE (n m : ℕ) : n + m - m = n := Nat.add_sub_cancel n m
private def rI (a b : ℕ) : Finset ℕ := Icc a b
private theorem rP (a b : ℕ) : Icc a b = rI a b := rfl
private theorem rX : ¬(1 ≤ 0) := Nat.not_succ_le_zero 0
private def rQ : Finset ℕ := {1, 2, 3, 5, 6, 7}
private theorem rU {x : ℕ} : x ∈ rQ ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  simp only [rQ, mem_insert, mem_singleton]
private def rR : Finset ℕ := {1, 2, 3, 5, 6, 9, 11, 14, 15}
private theorem rV {x : ℕ} :
    x ∈ rR ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 9 ∨ x = 11 ∨ x = 14 ∨ x = 15 := by
  simp only [rR, mem_insert, mem_singleton]
private theorem vF {i : ℕ} (h : i ∈ rQ) : i < 8 := by
  simp only [rU] at h
  rcases h with h | h | h | h | h | h <;> (rw [h]; exact y6 rfl)
private noncomputable abbrev sH : PS := X
private noncomputable def sB (A F : PS) : PS := subst A F
private noncomputable def sZ (k : ℕ) (F : PS) : ℤ := coeff k F
private noncomputable abbrev sY (f : ℕ → ℤ) : PS := mk f
private theorem s5 (n : ℕ) : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
private theorem s6 {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  by_contra g; rcases lt_or_gt_of_ne g with c | c
  · have := Nat.mul_lt_mul_of_le_of_lt (le_of_lt c) c (by omega); rw [← sq, ← sq] at this; omega
  · have := Nat.mul_lt_mul_of_le_of_lt (le_of_lt c) c (by omega); rw [← sq, ← sq] at this; omega
private theorem s7 (m q : ℕ) : (2 * m + 1) ^ 2 = 8 * q + 1 ↔ m * (m + 1) = 2 * q := by
  have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
  omega
private theorem sK : (-1 : ℤ) ^ 2 = 1 := rfl
private theorem sG (k : ℕ) (F : PS) : coeff k F = sZ k F := rfl
private theorem sQ {F G : PS} (h : ∀ k : ℕ, sZ k F = sZ k G) : F = G := PowerSeries.ext h
private theorem vK (k : ℕ) (f : ℕ → ℤ) : sZ k (sY f) = f k := coeff_mk k f
private theorem vL (k : ℕ) (F G : PS) :
    sZ k (F * G) = ∑ p ∈ antidiagonal k, sZ p.1 F * sZ p.2 G := coeff_mul k F G
private noncomputable def uH (a : ℤ) : PS := C a
private theorem uI (a : ℤ) : (C a : PS) = uH a := rfl
private theorem uJ : (Int.castRingHom PS : ℤ → PS) = uH :=
  congr_arg DFunLike.coe (RingHom.ext_int (Int.castRingHom PS) C)
private theorem t0 : uH 0 = 0 := map_zero C
private theorem t1 : uH 1 = 1 := map_one C
private theorem t2 (a : ℤ) : uH (-a) = -uH a := map_neg C a
private theorem t3 (a b : ℤ) : uH (a + b) = uH a + uH b := map_add C a b
private theorem t4 (a b : ℤ) : uH (a - b) = uH a - uH b := map_sub C a b
private theorem t5 (a b : ℤ) : uH (a * b) = uH a * uH b := map_mul C a b
private theorem t6 (a : ℤ) (n : ℕ) : uH (a ^ n) = uH a ^ n := map_pow C a n
private theorem t7 (n : ℕ) : uH (n : ℤ) = (n : PS) := map_natCast C n
private theorem t8 (n : ℕ) [n.AtLeastTwo] : uH (ofNat(n) : ℤ) = (ofNat(n) : PS) := map_ofNat C n
private theorem t9 {α : Type*} (f : α → ℤ) (s : Finset α) :
    uH (∑ i ∈ s, f i) = ∑ i ∈ s, uH (f i) := map_sum C f s
private theorem u0 (m : ℤ) : uH m = (m : PS) := map_intCast C m
private theorem vM (k : ℕ) (F : PS) (a : ℤ) : sZ k (uH a * F) = a * sZ k F := coeff_C_mul k F a
private theorem vN (k n : ℕ) : sZ k (sH ^ n) = if k = n then 1 else 0 := coeff_X_pow k n
private theorem rW {n : ℕ} (h : Nat.beq 0 n = false) : sZ 0 (sH ^ n) = 0 := by
  rw [vN, if_neg (y9 h)]
private theorem vO (k : ℕ) : sZ k sH = if k = 1 then 1 else 0 := coeff_X k
private theorem vP (k : ℕ) : sZ k 1 = if k = 0 then 1 else 0 := coeff_one k
private theorem vU (k : ℕ) : sZ k 0 = 0 := map_zero (coeff k)
private theorem vZ (k : ℕ) (F : PS) : sZ k (-F) = -sZ k F := map_neg (coeff k) F
private theorem vY (k : ℕ) (a : ℤ) : sZ k (uH a) = if k = 0 then a else 0 := coeff_C k a
private theorem sL (F : PS) : constantCoeff F = sZ 0 F :=
  congr_fun coeff_zero_eq_constantCoeff.symm F
private theorem vT (k : ℕ) (F G : PS) : sZ k (F + G) = sZ k F + sZ k G := map_add (coeff k) F G
private theorem vS (k : ℕ) (F G : PS) : sZ k (F - G) = sZ k F - sZ k G := map_sub (coeff k) F G
private theorem vW (F : PS) (n k : ℕ) :
    sZ k (sH ^ n * F) = if n ≤ k then sZ (k - n) F else 0 := coeff_X_pow_mul' F n k
private theorem sR (F : PS) (n k : ℕ) : sZ (k + n) (sH ^ n * F) = sZ k F := coeff_X_pow_mul F n k
private theorem sJ (k : ℕ) (F : PS) : sZ (k + 1) (sH * F) = sZ k F := coeff_succ_X_mul k F
private theorem sN (F : PS) : sZ 0 (sH * F) = 0 := coeff_zero_X_mul F
private theorem sE (k : ℕ) {ι : Type*} (f : ι → PS) (s : Finset ι) :
    sZ k (∑ i ∈ s, f i) = ∑ i ∈ s, sZ k (f i) := map_sum (coeff k) f s
private theorem sX {A : PS} (hA : HasSubst A) : sB A sH = A := subst_X hA
private theorem sI (F : PS) : sB sH F = F := X_subst F
private theorem sP {A : PS} (hA : HasSubst A) (F : PS) (e : ℕ) :
    sB A (F ^ e) = sB A F ^ e := subst_pow hA F e
private theorem sC {A B : PS} (hA : HasSubst A) (hB : HasSubst B) (F : PS) :
    sB B (sB A F) = sB (sB B A) F := subst_comp_subst_apply hA hB F
private theorem sA {A : PS} (hA : HasSubst A) (F G : PS) :
    sB A (F + G) = sB A F + sB A G := subst_add hA F G
private theorem sM {A : PS} (hA : HasSubst A) (F G : PS) :
    sB A (F * G) = sB A F * sB A G := subst_mul hA F G
private theorem sS {A : PS} (hA : HasSubst A) (F G : PS) :
    sB A (F - G) = sB A F - sB A G := subst_sub hA F G
private theorem sO {A : PS} (hA : HasSubst A) {ι : Type*} (f : ι → PS) (s : Finset ι) :
    sB A (∑ i ∈ s, f i) = ∑ i ∈ s, sB A (f i) := by
  simp_rw [sB, ← coe_substAlgHom hA]; exact map_sum _ _ _
private theorem sF : (1 : ℕ) ∈ rQ ∧
    (2 : ℕ) ∈ rQ ∧ (3 : ℕ) ∈ rQ ∧
    (5 : ℕ) ∈ rQ ∧ (6 : ℕ) ∈ rQ ∧
    (7 : ℕ) ∈ rQ := by
  simp only [rU, true_or, or_true, and_self]

/-- Jacobi theta series `theta_4(X) = 1 + 2 sum_{n >= 1} (-1)^n X^(n^2)`. -/
noncomputable def thetaFour : PowerSeries ℤ := mk fun k => (if k = 0 then (1 : ℤ) else 0) +
      2 * ∑ n ∈ Icc 1 k, (-1 : ℤ) ^ n * (if n ^ 2 = k then 1 else 0)

/-- Alternating half-theta series `T(X) = (1 - theta_4(X)) / 2`. -/
noncomputable def halfTheta : PowerSeries ℤ := mk fun k =>
    ∑ n ∈ Icc 1 k, (-1 : ℤ) ^ (n - 1) * (if n ^ 2 = k then 1 else 0)

/-- Unsigned half-theta series `sum_{n >= 1} X^(n^2) = (theta_3(X) - 1) / 2`. -/
noncomputable def unsignedHalfTheta : PowerSeries ℤ := mk fun k =>
    ∑ n ∈ Icc 1 k, if n ^ 2 = k then (1 : ℤ) else 0

/-- The odd-square theta series `S(X) = sum_{m >= 0} X^((2 * m + 1)^2)`. -/
noncomputable def oddSquareTheta : PowerSeries ℤ := mk fun k =>
    ∑ m ∈ range k, if (2 * m + 1) ^ 2 = k then (1 : ℤ) else 0

/-- Ramanujan triangular-number series `psi(X) = sum_{m >= 0} X^(m(m+1)/2)`. -/
noncomputable def ramanujanPsi : PowerSeries ℤ := mk fun k =>
    ∑ m ∈ range (k + 1), if m * (m + 1) = 2 * k then (1 : ℤ) else 0

/-- Formal alternating-square theta evaluation `1 + 2 sum_{n >= 1} (-1)^n A^(n^2)`. -/
noncomputable def thetaSumSeries (A : PowerSeries ℤ) : PowerSeries ℤ := mk fun k =>
    (if k = 0 then (1 : ℤ) else 0) + 2 * ∑ n ∈ Icc 1 k, (-1 : ℤ) ^ n * coeff k (A ^ (n ^ 2))

/-- Formal Jacobi triple product `prod_{n >= 1} (1 - X^(2n))(1 - X^(2n-1))^2`. -/
noncomputable def jacobiThetaFourProd : PowerSeries ℤ := mk fun k => coeff k
      (∏ n ∈ Icc 1 k, (1 - X ^ (2 * n)) * (1 - X ^ (2 * n - 1)) ^ 2)

/-- Formal Euler cube product `prod_{n >= 1} (1 - X^n)^3`. -/
noncomputable def eulerCubeProd : PowerSeries ℤ := mk fun k =>
    coeff k (∏ n ∈ Icc 1 k, (1 - X ^ n : PowerSeries ℤ) ^ 3)

/-- Formal two-square Lambert series `1 + 4 sum_{n >= 1} (-1)^n X^n / (1 + X^(2n))`. -/
noncomputable def lambertTwoSq : PowerSeries ℤ := mk fun k => (if k = 0 then (1 : ℤ) else 0) +
      4 * ∑ n ∈ Icc 1 k, if (2 * n - 1) ∣ k then (-1 : ℤ) ^ (n + k / (2 * n - 1) - 1) else 0

/-- Formal four-square Lambert series `1 + 8 sum_{n >= 1} (-1)^n n X^n / (1 + X^n)`. -/
noncomputable def lambertFourSq : PowerSeries ℤ := mk fun k => (if k = 0 then (1 : ℤ) else 0) +
      8 * ∑ n ∈ Icc 1 k, if n ∣ k then (-1 : ℤ) ^ (n + k / n - 1) * (n : ℤ) else 0

/-- OEIS A355151 predicate (`theta_4(A(X)) = (1 - X) / (1 + X)`, `a 0 = 0`). -/
def IsA355151Seq (a : ℕ → ℤ) : Prop := a 0 = 0 ∧ (1 - X : PowerSeries ℤ) =
      (1 + X) * thetaSumSeries (mk a)

/-- OEIS A354651 predicate (`theta_4(A(X)) = (1 + X) / (1 - X)`, `a 0 = 0`). -/
def IsA354651Seq (b : ℕ → ℤ) : Prop := b 0 = 0 ∧ (1 - 3 * X : PowerSeries ℤ) =
      (1 - X) * thetaSumSeries (mk b)

private noncomputable def qO (F : PS) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | d + 1, k => if k ≤ d then qO F d k else if k = d + 1 then if d = 0 then 1
      else -∑ m ∈ rI 2 (d + 1), sZ m F * sZ (d + 1) (sY (qO F d) ^ m)
    else 0
private noncomputable def p4 (F : PS) : PS := sY fun k => qO F k k

private noncomputable def qQ (F : PS) : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | d + 1, k => if k ≤ d then qQ F d k else if k = d + 1 then
      -∑ j ∈ range (d + 1), qQ F d j * sZ (d + 1 - j) F
    else 0

/-- Multiplicative inverse `psi(t)^(-1)` of `ramanujanPsi` in `PowerSeries Int`. -/
noncomputable def ramanujanPsiInv : PowerSeries ℤ := mk fun k =>
    (Nat.rec (motive := fun _ => ℕ → ℤ) (fun j => if j = 0 then 1 else 0) (fun d go j =>
        if j ≤ d then go j
        else if j = d + 1 then -∑ i ∈ range (d + 1), go i * coeff (d + 1 - i) ramanujanPsi
        else 0) k) k

/-- Coefficient sequence `c_r = [X^r] C(X)` of the reversion of `halfTheta`. -/
noncomputable def halfThetaRevCoeff (r : ℕ) : ℤ := (Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun d go j => if j ≤ d then go j else if j = d + 1 then if d = 0 then 1
        else -∑ m ∈ Icc 2 (d + 1), coeff m halfTheta * coeff (d + 1) (mk go ^ m)
      else 0) r) r

/-- Compositional inverse `C(z) = sum_{r >= 1} c_r * z^r` of `halfTheta`. -/
noncomputable def halfThetaRev : PowerSeries ℤ := mk halfThetaRevCoeff

/-- Coefficient sequence of OEIS A259938 (compositional inverse of `unsignedHalfTheta`). -/
noncomputable def a259938Coeff (r : ℕ) : ℤ :=
  if r = 0 then 0 else (-1 : ℤ) ^ (r + 1) * halfThetaRevCoeff r

/-- Coefficient sequence `gamma_m = [w^(8m+1)] G_Z(w)` of `oddSquareRev`. -/
noncomputable def oddSquareRevCoeff (m : ℕ) : ℤ := (Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun d go j => if j ≤ d then go j else if j = d + 1 then if d = 0 then 1
        else -∑ n ∈ Icc 2 (d + 1), coeff n oddSquareTheta * coeff (d + 1) (mk go ^ n)
      else 0) (8 * m + 1)) (8 * m + 1)

/-- Compositional inverse `G_Z(w)` of the odd-square sum `sum_{k >= 0} X^((2k+1)^2)`. -/
noncomputable def oddSquareRev : PowerSeries ℤ :=
  mk fun r => if r % 8 = 1 then oddSquareRevCoeff (r / 8) else 0

/-- Even-square lifted argument `w(z) = z + sum_{k >= 1} C(z)^(4k^2)`. -/
noncomputable def evenLiftSeries : PowerSeries ℤ := X + mk fun r =>
      ∑ k ∈ Icc 1 r, coeff r (halfThetaRev ^ (4 * k ^ 2))

/-- Coefficients `a^{(u)}_n` of `mobiusThetaSeries u`. -/
noncomputable def mobiusThetaCoeff (u : ℤ) (n : ℕ) : ℤ := if n = 0 then 0
  else ∑ r ∈ Icc 1 n, (-u) ^ (n - r) * (Nat.choose (n - 1) (r - 1) : ℤ) * halfThetaRevCoeff r

/-- Generating series `A^{(u)}(X) = sum_{n >= 1} a^{(u)}(n) * X^n = C(X / (1 + u * X))` in
`PowerSeries Int`. -/
noncomputable def mobiusThetaSeries (u : ℤ) : PowerSeries ℤ := mk (mobiusThetaCoeff u)

/-- The OEIS A355151 coefficient sequence `a(n) = a^{(1)}(n)` (with `a(0) = 0`). -/
noncomputable def a355151 (n : ℕ) : ℤ := mobiusThetaCoeff 1 n

/-- The OEIS A355151 formal power series `A(X) = sum_{n >= 1} a(n) * X^n`. -/
noncomputable def seriesA : PowerSeries ℤ := mobiusThetaSeries 1

/-- The companion OEIS A354651 coefficient sequence `b(n) = a^{(-1)}(n)` (with `b(0) = 0`). -/
noncomputable def a354651 (n : ℕ) : ℤ := mobiusThetaCoeff (-1) n

/-- The companion OEIS A354651 formal power series `B(X) = sum_{n >= 1} b(n) * X^n`. -/
noncomputable def seriesB : PowerSeries ℤ := mobiusThetaSeries (-1)

/-- Octic parity indicator `h_m = a(8m+1) mod 2` for `mobiusThetaCoeff u`. -/
noncomputable def parityBlock (m : ℕ) : ℤ := a355151 (8 * m + 1) % 2

/-- Sharp `8`-periodic `2`-adic valuation lower bound `(1, 0, 1, 2, 0, 1, 3, 2)`. -/
def valBound8 (j : ℕ) : ℕ := match j % 8 with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 1
  | 6 => 3
  | _ => 2

/-- Mod-`8` `16`-periodic valuation bound refining `valBound8` at `3, 6 (mod 16)`. -/
def valBound16Mod8 (j : ℕ) : ℕ := match j % 16 with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 0
  | 5 => 1
  | 6 => 3
  | 7 => 2
  | 8 => 1
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 0
  | 13 => 2
  | 14 => 3
  | _ => 3
private theorem uU {n : ℕ} {x : ℕ × ℕ} : x ∈ antidiagonal n ↔ x.1 + x.2 = n := mem_antidiagonal
private theorem uV {α : Type*} [CommSemiring α] {a b : α} (h : a ∣ b) (c : α) : a ∣ c * b :=
  dvd_mul_of_dvd_right h c
private theorem uW {α : Type*} [CommSemiring α] {a b : α} (h : a ∣ b) (c : α) : a ∣ b * c :=
  dvd_mul_of_dvd_left h c
private theorem uX {n a b : ℤ} : a ≡ b [ZMOD n] ↔ n ∣ b - a := Int.modEq_iff_dvd
private theorem r1 {m n : ℕ} : m ∈ range n ↔ m < n := mem_range
private theorem rL {a b : ℕ} (h : ¬a ≤ b) : rI a b = ∅ := Icc_eq_empty h
private theorem rM (a : ℕ) : rI a a = {a} := Icc_self a
private theorem rN {a b c : ℕ} (h : b ≤ c) : rI a b ⊆ rI a c := Icc_subset_Icc_right h
private theorem rO (a b : ℕ) : (rI a b).card = b + 1 - a := Nat.card_Icc a b
private theorem r2 {a b x : ℕ} : x ∈ rI a b ↔ a ≤ x ∧ x ≤ b := mem_Icc
private theorem r4 {α β : Type*} [AddCommMonoid β] {s : Finset α} {f g : α → β}
    (h : ∀ x ∈ s, f x = g x) : ∑ x ∈ s, f x = ∑ x ∈ s, g x := sum_congr rfl h
private theorem r5 {α β : Type*} [AddCommMonoid β] {s : Finset α} {f : α → β}
    (h : ∀ x ∈ s, f x = 0) : ∑ x ∈ s, f x = 0 := sum_eq_zero h
private theorem rA : antidiagonal 0 = {(0, 0)} := Nat.antidiagonal_zero
private theorem rB {α β : Type*} [CommMonoid β] {s : Finset α} {f g : α → β} :
    ∏ x ∈ s, (f x * g x) = (∏ x ∈ s, f x) * ∏ x ∈ s, g x := prod_mul_distrib
private theorem rD : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
private theorem rG (n : ℕ) : Even n ∨ Odd n := Nat.even_or_odd n
private theorem rH {β : Type*} [CommMonoid β] {a b : ℕ} (h : a ≤ b + 1) (f : ℕ → β) :
    (∏ k ∈ rI a (b + 1), f k) = (∏ k ∈ rI a b, f k) * f (b + 1) := prod_Icc_succ_top h f
private theorem rK (a : ℤ) (b : ℤ) : a ∣ a * b := dvd_mul_right a b
private theorem qg {n k : ℕ} (F : PS) (h : n ≤ k) : sZ k (sH ^ n * F) = sZ (k - n) F := by
  conv_lhs => rw [show k = (k - n) + n by omega]
  exact sR F n (k - n)
private theorem q9 {A : PS}
    (hA : sZ 0 A = 0) : HasSubst A :=
  HasSubst.of_constantCoeff_zero'
    (by rwa [sL])
private theorem qE {A : PS}
    (hA : sZ 0 A = 0) :
    ∀ {m k : ℕ}, k < m → sZ k (A ^ m) = 0
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, k, hk => by
    rw [pow_succ, vL]; apply r5; intro p hp; rw [uU] at hp
    by_cases jA : p.2 = 0
    · rw [jA, hA, mul_zero]
    · have j8 : p.1 < m := (by omega); rw [qE hA j8, zero_mul]
private theorem zH {A B : PS}
    (hA : sZ 0 A = 0) (hB : sZ 0 B = 0) :
    ∀ {m d : ℕ}, 2 ≤ m → (∀ j : ℕ, j < d → sZ j A = sZ j B) →
      sZ d (A ^ m) = sZ d (B ^ m) := by
  have f4 : ∀ {m k : ℕ}, 1 ≤ m → (∀ j : ℕ, j ≤ k → sZ j A = sZ j B) →
      sZ k (A ^ m) = sZ k (B ^ m) := by
    intro m; induction m with
    | zero => intro k hm; omega
    | succ m ih =>
      intro k _ hfg; cases m with
      | zero => rw [pow_one, pow_one]; exact hfg k le_rfl
      | succ m' =>
        rw [pow_succ A (m' + 1), pow_succ B (m' + 1), vL, vL]; apply r4
        intro p hp; rw [uU] at hp
        have h1 : sZ p.1 (A ^ (m' + 1)) = sZ p.1 (B ^ (m' + 1)) :=
          ih (succ_pos m') (fun j hj => hfg j (by omega))
        have h2 : sZ p.2 A = sZ p.2 B := hfg p.2 (by omega); rw [h1, h2]
  intro m d hm hfg; obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rw [pow_succ A (m' + 1), pow_succ B (m' + 1), vL, vL]; apply r4
  intro p hp; rw [uU] at hp; by_cases j2 : p.1 = 0
  · rw [j2, qE hA (succ_pos m'), qE hB (succ_pos m'), zero_mul, zero_mul]
  · by_cases jA : p.2 = 0
    · rw [jA, hA, hB, mul_zero, mul_zero]
    · have h1 : sZ p.1 (A ^ (m' + 1)) = sZ p.1 (B ^ (m' + 1)) :=
        f4 (succ_pos m') (fun j hj => hfg j (by omega))
      have h2 : sZ p.2 A = sZ p.2 B := hfg p.2 (by omega); rw [h1, h2]
private theorem q0 {A B : PS} :
    ∀ (m k : ℕ), (∀ j : ℕ, j ≤ k → sZ j A = sZ j B) → sZ k (A ^ m) = sZ k (B ^ m)
  | 0, k, _ => by rw [pow_zero, pow_zero]
  | m + 1, k, hfg => by
    rw [pow_succ, pow_succ, vL, vL]; apply r4; intro p hp
    rw [uU] at hp; rw [q0 m p.1 (fun j hj => hfg j (by omega)), hfg p.2 (by omega)]
private theorem zQ {A : PS}
    (hA : sZ 0 A = 0) :
    ∀ m : ℕ, sZ m (A ^ m) = sZ 1 A ^ m
  | 0 => by simp only [pow_zero, vP, if_true]
  | m + 1 => by
    rw [pow_succ, vL, sum_eq_single (m, 1)]
    · rw [zQ hA m, pow_succ]
    · intro p hp j1; rw [uU] at hp; by_cases jA : p.2 = 0
      · rw [jA, hA, mul_zero]
      · have hne1 : p.1 ≠ m := fun h1 => j1 (Prod.ext h1 (by omega))
        rw [qE hA (by omega : p.1 < m), zero_mul]
    · intro hE; exact absurd (uU.mpr (rfl : m + 1 = m + 1)) hE
private theorem qB {A : PS}
    (hA : sZ 0 A = 0) (F : PS) (k : ℕ) :
    sZ k (sB A F) = ∑ m ∈ range (k + 1), sZ m F * sZ k (A ^ m) := by
  rw [sZ, sB, coeff_subst' (q9 hA), finsum_eq_sum_of_support_subset _ (s := range (k + 1))]
  · apply r4; intro m _; rw [smul_eq_mul]; rfl
  · intro m hm; rw [Function.mem_support, smul_eq_mul] at hm; rw [mem_coe, r1]; by_contra hle
    have j8 : k < m := (by omega); exact hm (by rw [sG k, qE hA j8, mul_zero])
private theorem qn {A : PS} (hA : sZ 0 A = 0) (c : ℤ) : sB A (uH c) = uH c := by
  apply sQ; intro k; rw [qB hA, sum_eq_single 0]
  · simp only [pow_zero, vP, vY]; split_ifs <;> ring
  · intro m _ j1; simp only [vY, j1, if_false, zero_mul]
  · intro hE; exact absurd (r1.mpr (succ_pos k)) hE
private theorem qa {A : PS} (hA : sZ 0 A = 0) : sB A (1 : PS) = 1 := by
  rw [show (1 : PS) = uH 1 from (t1).symm, qn hA, t1]
private theorem pd {A : PS} (hA : sZ 0 A = 0)
    (F : PS) :
    sB A (-F) = -sB A F := by
  have hS : HasSubst A := q9 hA
  trans sB A (uH (-1 : ℤ) * F)
  · rw [t2, t1, neg_one_mul]
  trans uH (-1 : ℤ) * sB A F
  · rw [sM hS, qn hA]
  · rw [t2, t1, neg_one_mul]
private theorem zF (F : PS) : ∀ d : ℕ, qO F d =
      Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
        (fun t go j => if j ≤ t then go j else if j = t + 1 then if t = 0 then 1
            else -∑ m ∈ rI 2 (t + 1), sZ m F * sZ (t + 1) (sY go ^ m)
          else 0) d
  | 0 => rfl
  | d + 1 => by funext j; simp only [qO, zF F d]
private theorem zJ (F : PS) : ∀ d : ℕ, qQ F d =
      Nat.rec (motive := fun _ => ℕ → ℤ) (fun j => if j = 0 then 1 else 0)
        (fun t go j => if j ≤ t then go j else if j = t + 1 then
            -∑ i ∈ range (t + 1), go i * sZ (t + 1 - i) F
          else 0) d
  | 0 => rfl
  | d + 1 => by funext j; simp only [qQ, zJ F d]
private theorem pJ {A P Q : PS}
    (hA : sZ 0 A = 1) (h : A * P = A * Q) : P = Q := by
  have hH : A * (P - Q) = 0 := by rw [mul_sub, h, sub_self]
  have g9 : ∀ k : ℕ, sZ k (P - Q) = 0 := by
    intro k; induction k using strong_induction_on with
    | h k ih =>
      have hk : sZ k (A * (P - Q)) = 0 := by rw [hH, vU]
      rw [vL, sum_eq_single (0, k)] at hk
      · rwa [hA, one_mul] at hk
      · intro p hp j1; rw [uU] at hp
        have hne1 : p.1 ≠ 0 := fun h0 => j1 (Prod.ext h0 (by omega))
        rw [ih p.2 (by omega), mul_zero]
      · intro hE
        exact absurd (show (0, k) ∈ antidiagonal k from uU.mpr (Nat.zero_add k)) hE
  apply sQ; intro k; have hk := g9 k; rw [vS, sub_eq_zero] at hk; exact hk
private theorem zS (F : PS) {k d : ℕ} (hk : k ≤ d) : qQ F d k = qQ F k k := by
  induction d with
  | zero =>
    have jD : k = 0 := by omega
    subst jD
    rfl
  | succ d ih =>
    by_cases hkd : k ≤ d
    · simp only [qQ, hkd, ↓reduceIte]; exact ih hkd
    · have g9 : k = d + 1 := by omega
      subst g9; rfl
private theorem zW (F : PS) (hF : sZ 0 F = 1) :
    sY (fun k => qQ F k k) * F = 1 := by
  apply sQ; intro k; rw [vL, vP]; cases k with
  | zero =>
    simp only [rA, sum_singleton, vK, qQ, if_true, hF, mul_one, if_true]
  | succ d =>
    simp only [add_one_ne_zero, ↓reduceIte]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      sZ i (sY fun n => qQ F n n) * sZ j F)]
    rw [sum_range_succ]; simp only [vK, Nat.sub_self, hF, mul_one]
    have f4 : qQ F (d + 1) (d + 1) = -∑ j ∈ range (d + 1), qQ F j j * sZ (d + 1 - j) F := by
      simp only [qQ, show ¬(d + 1 ≤ d) by omega, ↓reduceIte]; congr 1; apply r4
      intro j hj; rw [r1] at hj; rw [zS F (by omega : j ≤ d)]
    rw [f4, add_neg_cancel]
private theorem pA : sZ 0 ramanujanPsi = 1 := by
  simp only [ramanujanPsi, vK, zero_add, range_one, sum_singleton, zero_mul,
    mul_zero, if_true]
private theorem zG : ramanujanPsi * ramanujanPsiInv = 1 := by
  have j3 : ramanujanPsiInv = sY fun k => qQ ramanujanPsi k k := by
    apply sQ; intro k; simp only [ramanujanPsiInv, vK, sG, ← zJ]
  rw [j3, mul_comm]; exact zW ramanujanPsi pA
private theorem zL (F : PS) : ∀ d : ℕ, qO F d 0 = 0
  | 0 => rfl
  | d + 1 => by simp only [qO, Nat.zero_le, ↓reduceIte]; exact zL F d
private theorem zU (F : PS) {k d : ℕ} (hk : k ≤ d) : qO F d k = qO F k k := by
  induction d with
  | zero =>
    have jD : k = 0 := by omega
    subst jD
    rfl
  | succ d ih =>
    by_cases hkd : k ≤ d
    · simp only [qO, hkd, ↓reduceIte]; exact ih hkd
    · have g9 : k = d + 1 := by omega
      subst g9; rfl
private theorem qk (F : PS) : sZ 0 (p4 F) = 0 := by simp only [p4, vK, qO]
private theorem pR (F : PS) : sZ 1 (p4 F) = 1 := by
  simp only [p4, vK, qO, rX, ↓reduceIte]
private theorem z6 {F : PS}
    (hF0 : sZ 0 F = 0) (hF1 : sZ 1 F = 1) :
    sB (p4 F) F = sH := by
  have g9 : sZ 0 (p4 F) = 0 := qk F; apply sQ; intro k; rw [qB g9, vO]; cases k with
  | zero => simp only [zero_add, range_one, sum_singleton, hF0, zero_mul, rD, if_false]
  | succ d =>
    cases d with
    | zero =>
      simp only [sum_range_succ, range_zero, sum_empty, hF0, zero_mul, add_zero, zero_add, hF1,
        one_mul, pow_one, pR, if_true]
    | succ d' =>
      have j1 : d' + 1 + 1 ≠ 1 := (by omega); simp only [j1, ↓reduceIte]
      have hX : ∑ m ∈ range (d' + 2 + 1), sZ m F * sZ (d' + 2) (p4 F ^ m) =
          sZ (d' + 2) (p4 F) + ∑ m ∈ rI 2 (d' + 2), sZ m F * sZ (d' + 2) (p4 F ^ m) := by
        have ga : range (d' + 2 + 1) = insert 0 (insert 1 (rI 2 (d' + 2))) := by
          ext m; simp only [r1, mem_insert, r2]; omega
        rw [ga, sum_insert (by simp only [mem_insert, r2]; omega),
          sum_insert (by simp only [r2]; omega), hF0, zero_mul, zero_add, hF1, one_mul,
          pow_one]
      rw [hX]; have jF : sZ (d' + 2) (p4 F) = -∑ m ∈ rI 2 (d' + 2), sZ m F *
              sZ (d' + 2) (sY (qO F (d' + 1)) ^ m) := by
        simp only [p4, vK, qO,
          show ¬(d' + 1 + 1 ≤ d' + 1) by omega, add_one_ne_zero, ↓reduceIte]
      have hN : ∑ m ∈ rI 2 (d' + 2), sZ m F * sZ (d' + 2) (sY (qO F (d' + 1)) ^ m) =
          ∑ m ∈ rI 2 (d' + 2), sZ m F * sZ (d' + 2) (p4 F ^ m) := by
        apply r4; intro m hm; rw [r2] at hm; congr 1; apply zH
        · simp only [vK, zL]
        · exact g9
        · exact hm.1
        · intro j hj; simp only [p4, vK]; exact zU F (by omega : j ≤ d' + 1)
      rw [jF, hN, neg_add_cancel]
private theorem qu {F : PS}
    (hF0 : sZ 0 F = 0) (hF1 : sZ 1 F = 1) :
    sB F (p4 F) = sH := by
  set G := p4 F; have g9 : sZ 0 G = 0 := qk F; have f4 : sZ 1 G = 1 := pR F
  set H := p4 G; have f6 : sZ 0 H = 0 := qk G; have f8 : sB H G = sH := z6 g9 f4
  have f5 : sB G F = sH := z6 hF0 hF1; have f7 : H = F := by
    calc H = sB H sH :=
          (sX (q9 f6)).symm
      _ = sB H (sB G F) := by rw [f5]
      _ = sB (sB H G) F := sC
            (q9 g9) (q9 f6) F
      _ = sB sH F := by rw [f8]
      _ = F := sI F
  rw [← f7]; exact f8
private theorem zP {F B : PS}
    (hF0 : sZ 0 F = 0) (hF1 : sZ 1 F = 1)
    (hB0 : sZ 0 B = 0) (hBF : sB B F = sH) :
    B = p4 F := by
  calc B = sB B sH :=
        (sX (q9 hB0)).symm
    _ = sB B (sB F (p4 F)) := by rw [qu hF0 hF1]
    _ = sB (sB B F) (p4 F) := sC
          (q9 hF0) (q9 hB0) (p4 F)
    _ = sB sH (p4 F) := by rw [hBF]
    _ = p4 F := sI (p4 F)
private theorem zR {M : ℕ} {A : PS}
    (hsupp : ∀ j : ℕ, j % M ≠ 1 → sZ j A = 0) :
    ∀ {m k : ℕ}, k % M ≠ m % M → sZ k (A ^ m) = 0
  | 0, k, hk => by
    rw [pow_zero, vP]; have jD : k ≠ 0 := by intro h0; subst h0; exact hk rfl
    simp only [jD, ↓reduceIte]
  | m + 1, k, hk => by
    rw [pow_succ, vL]; apply r5; intro p hp; rw [uU] at hp
    by_cases jA : p.2 % M = 1
    · have j2 : p.1 % M ≠ m % M := by
        intro h1; apply hk; rw [← hp, add_mod, h1, jA, Nat.mod_add_mod]
      rw [zR hsupp j2, zero_mul]
    · rw [hsupp p.2 jA, mul_zero]
private theorem pe {M : ℕ} (hM : 2 ≤ M) {F : PS}
    (hF0 : sZ 0 F = 0) (hF1 : sZ 1 F = 1)
    (hsupp : ∀ j : ℕ, j % M ≠ 1 → sZ j F = 0) :
    ∀ k : ℕ, k % M ≠ 1 → sZ k (p4 F) = 0 := by
  have f4 : 1 % M = 1 := Nat.mod_eq_of_lt (by omega); intro k
  induction k using strong_induction_on with
  | h k ih =>
    intro hk; cases k with
    | zero => exact qk F
    | succ d =>
      cases d with
      | zero => exact absurd f4 hk
      | succ d' =>
        have j3 : sZ (d' + 2) (sB (p4 F) F) = 0 := by
          rw [z6 hF0 hF1, vO]; simp only [show d' + 2 ≠ 1 by omega, ↓reduceIte]
        rw [qB (qk F)] at j3
        have g9 : range (d' + 2 + 1) = insert 0 (insert 1 (rI 2 (d' + 2))) := by
          ext m; simp only [r1, mem_insert, r2]; omega
        rw [g9, sum_insert (by simp only [mem_insert, r2]; omega),
          sum_insert (by simp only [r2]; omega), hF0, zero_mul, zero_add, hF1, one_mul,
          pow_one] at j3
        have ga : ∑ m ∈ rI 2 (d' + 2), sZ m F * sZ (d' + 2) (p4 F ^ m) = 0 := by
          apply r5; intro m hm; rw [r2] at hm; by_cases j9 : m % M = 1
          · let B : PS := sY fun j => if j < d' + 2 then sZ j (p4 F) else 0
            have hB0 : sZ 0 B = 0 := by
              simp only [B, vK, show 0 < d' + 2 by omega, ↓reduceIte, qk]
            have f6 : sZ (d' + 2) (p4 F ^ m) = sZ (d' + 2) (B ^ m) :=
              zH (qk F) hB0 hm.1 (fun j hj => by
                simp only [B, vK, hj, ↓reduceIte])
            have f5 : ∀ j : ℕ, j % M ≠ 1 → sZ j B = 0 := by
              intro j hj; simp only [B, vK]; split_ifs with j8
              · exact ih j j8 hj
              · rfl
            rw [f6, zR f5 (by rw [j9]; exact hk), mul_zero]
          · rw [hsupp m j9, zero_mul]
        rw [ga, add_zero] at j3; exact j3
private theorem zK {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n ^ 2 = k) : n ∈ rI 1 k := by
  rw [r2]; refine ⟨?_, ?_⟩
  · by_contra h0; have hn0 : n = 0 := by omega
    rw [hn0] at hn; omega
  · have := s5 n; omega
private theorem qY : sZ 0 halfTheta = 0 := by
  simp only [halfTheta, rP, vK, show rI 1 0 = ∅ by rfl, sum_empty]
private theorem pO : sZ 1 halfTheta = 1 := by
  simp only [halfTheta, rP, vK, rM, sum_singleton, Nat.sub_self, pow_zero,
    one_pow, ↓reduceIte, mul_one]
private theorem qX (n : ℕ) (hn : 1 ≤ n) : sZ (n ^ 2) halfTheta = (-1 : ℤ) ^ (n - 1) := by
  simp only [halfTheta, rP, vK]; rw [sum_eq_single n]
  · simp only [↓reduceIte, mul_one]
  · intro m _ j1; have g9 : m ^ 2 ≠ n ^ 2 := fun h => j1 (s6 h)
    simp only [g9, ↓reduceIte, mul_zero]
  · intro hE; exact absurd (zK (by have := s5 n; omega) rfl) hE
private theorem qs {k : ℕ} (hk : ∀ n : ℕ, 1 ≤ n → n ^ 2 ≠ k) : sZ k halfTheta = 0 := by
  simp only [halfTheta, rP, vK]; apply r5; intro n hn; rw [r2] at hn
  simp only [hk n hn.1, ↓reduceIte, mul_zero]
private theorem po : sZ 0 unsignedHalfTheta = 0 := by
  simp only [unsignedHalfTheta, rP, vK, show rI 1 0 = ∅ by rfl, sum_empty]
private theorem zI : sZ 1 unsignedHalfTheta = 1 := by
  simp only [unsignedHalfTheta, rP, vK, rM, sum_singleton, one_pow, ↓reduceIte]
private theorem zT : sB (-sH) halfTheta = -unsignedHalfTheta := by
  have kI : sZ 0 (-sH) = 0 := by
    simp only [vZ, vO, rD, ↓reduceIte, neg_zero]
  apply sQ; intro k; rw [qB kI, vZ]; simp only [halfTheta, rP, unsignedHalfTheta, vK]
  have jG : ∀ m : ℕ, sZ k ((-sH) ^ m) = if m = k then (-1 : ℤ) ^ m else 0 := by
    intro m; have j3 : (-sH) ^ m = uH ((-1 : ℤ) ^ m) * sH ^ m := by
      rw [t6, t2, t1, ← mul_pow, neg_one_mul]
    rw [j3, vM, vN]; split_ifs with h1 h2
    · rw [mul_one]
    · omega
    · omega
    · rw [mul_zero]
  simp_rw [jG]
  rw [sum_eq_single k]
  · simp only [↓reduceIte, sum_mul]; rw [← sum_neg_distrib]; apply r4; intro n hn
    rw [r2] at hn; split_ifs with j6
    · subst j6
      have f4 : (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n ^ 2) = -1 := by
        rcases rG n with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have g9 : t + t = 2 * t := by omega
          rw [g9]; have hn1 : 2 * t - 1 = 2 * (t - 1) + 1 := by omega
          have f5 : (2 * t) ^ 2 = 2 * (2 * t ^ 2) := by ring
          rw [hn1, f5, pow_add, pow_one, pow_mul, pow_mul, sK, one_pow]; ring
        · have hn1 : 2 * t + 1 - 1 = 2 * t := by omega
          have f5 : (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 := by ring
          rw [hn1, f5, pow_add, pow_one, pow_mul, pow_mul, sK, one_pow]; ring
      simp only [mul_one, f4]
    · ring
  · intro m _ j1; simp only [j1, ↓reduceIte, mul_zero]
  · intro hE; exact absurd (r1.mpr (Nat.lt_succ_self k)) hE

/-- Relation `theta_4 = 1 - 2 T` and substitution identities for `thetaFour` and `halfTheta`. -/
theorem thetaFour_eq_and_subst : thetaFour = 1 - 2 * halfTheta ∧
      ∀ A : PowerSeries ℤ, coeff 0 A = 0 → subst A halfTheta = (mk fun k =>
              ∑ n ∈ Icc 1 k, (-1 : ℤ) ^ (n - 1) * coeff k (A ^ (n ^ 2))) ∧
          subst A thetaFour = thetaSumSeries A ∧
          thetaSumSeries A = 1 - 2 * subst A halfTheta := by
  simp_rw [rP]
  have gc : thetaFour = 1 - 2 * halfTheta := by
    apply sQ; intro k; simp only [thetaFour, rP, halfTheta, vS, vP,
      show (2 : PS) = uH 2 from (t8 2).symm, vM, vK]
    have hN : ∑ n ∈ rI 1 k, (-1 : ℤ) ^ n * (if n ^ 2 = k then (1 : ℤ) else 0) =
        -∑ n ∈ rI 1 k, (-1 : ℤ) ^ (n - 1) * (if n ^ 2 = k then (1 : ℤ) else 0) := by
      rw [← sum_neg_distrib]; apply r4; intro n hn; rw [r2] at hn
      have f4 : (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      rw [f4]; ring
    rw [hN]; ring
  refine ⟨gc, fun A hA => ?_⟩; have gb : sB A halfTheta = sY fun k =>
        ∑ n ∈ rI 1 k, (-1 : ℤ) ^ (n - 1) * sZ k (A ^ (n ^ 2)) := by
    apply sQ; intro k; rw [qB hA, vK]; cases k with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, qY, zero_mul,
        show rI 1 0 = ∅ by rfl, sum_empty]
    | succ d =>
      have jF : ∑ m ∈ range (d + 1 + 1), sZ m halfTheta * sZ (d + 1) (A ^ m) =
          ∑ m ∈ rI 1 (d + 1), ∑ n ∈ rI 1 (d + 1),
              (if n ^ 2 = m then (-1 : ℤ) ^ (n - 1) * sZ (d + 1) (A ^ m) else 0) := by
        rw [sum_range_eq_add_Ico _ (succ_pos (d + 1)), qY, zero_mul, zero_add]
        have g9 : Ico 1 (d + 1 + 1) = rI 1 (d + 1) := rfl; rw [g9]; apply r4
        intro m hm; rw [r2] at hm; simp only [halfTheta, rP, vK, sum_mul]
        have hH : rI 1 m ⊆ rI 1 (d + 1) := rN hm.2; rw [← sum_subset hH]
        · apply r4; intro n _; split_ifs <;> ring
        · intro n hn hnm; rw [r2] at hn hnm; have kB : m < n := by omega
          have ga : n ^ 2 ≠ m := by have := s5 n; omega
          simp only [ga, ↓reduceIte]
      rw [jF, sum_comm]; apply r4; intro n hn; rw [r2] at hn
      by_cases hle : n ^ 2 ≤ d + 1
      · rw [sum_eq_single (n ^ 2)]
        · simp only [↓reduceIte]
        · intro m _ j1; simp only [j1.symm, ↓reduceIte]
        · intro hE; exact absurd (r2.mpr ⟨by have := s5 n; omega, hle⟩) hE
      · rw [r5]
        · rw [qE hA (by omega : d + 1 < n ^ 2), mul_zero]
        · intro m hm; rw [r2] at hm; have j1 : n ^ 2 ≠ m := by omega
          simp only [j1, ↓reduceIte]
  have f5 : thetaSumSeries A = 1 - 2 * sB A halfTheta := by
    rw [gb]; apply sQ; intro k
    simp only [thetaSumSeries, rP, vS, vP, show (2 : PS) = uH 2 from (t8 2).symm,
      vM, vK, sG]
    have hN : ∑ n ∈ rI 1 k, (-1 : ℤ) ^ n * sZ k (A ^ (n ^ 2)) =
        -∑ n ∈ rI 1 k, (-1 : ℤ) ^ (n - 1) * sZ k (A ^ (n ^ 2)) := by
      rw [← sum_neg_distrib]; apply r4; intro n hn; rw [r2] at hn
      have f4 : (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      rw [f4]; ring
    rw [hN]; ring
  have f6 : sB A thetaFour = thetaSumSeries A := by
    have hS : HasSubst A := q9 hA
    rw [gc, sS hS, qa hA, show (2 : PS) = uH 2 from (t8 2).symm,
      sM hS, qn hA, t8, f5]
  exact ⟨gb, f6, f5⟩
private theorem z8 : halfThetaRev = p4 halfTheta := by
  apply sQ; intro r; simp only [halfThetaRev, halfThetaRevCoeff, p4, vK, sG, rP, ← zF]
private theorem qJ : sZ 0 halfThetaRev = 0 := by rw [z8]; exact qk halfTheta

/-- Two-sided compositional inversion and uniqueness for `halfThetaRev`. -/
theorem halfThetaRev_spec : halfThetaRevCoeff 0 = 0 ∧ halfThetaRevCoeff 1 = 1 ∧
      subst halfThetaRev halfTheta = X ∧
      subst halfTheta halfThetaRev = X ∧
      (∀ B : PowerSeries ℤ, coeff 0 B = 0 → subst B halfTheta = X → B = halfThetaRev) ∧
      subst (mk a259938Coeff) unsignedHalfTheta = X ∧
      subst unsignedHalfTheta (mk a259938Coeff) = X := by
  have ga : halfThetaRevCoeff 0 = 0 := by simpa only [halfThetaRev, vK] using qJ
  have gb : halfThetaRevCoeff 1 = 1 := by
    have h := congr_arg (sZ 1) z8; simpa only [halfThetaRev, vK, pR] using h
  have ff : sB halfThetaRev halfTheta = sH := by rw [z8]; exact z6 qY pO
  have fb : sB halfTheta halfThetaRev = sH := by rw [z8]; exact qu qY pO
  have gc : ∀ B : PS, sZ 0 B = 0 → sB B halfTheta = sH → B = halfThetaRev := by
    intro B hB0 hB; rw [z8]; exact zP qY pO hB0 hB
  set R : PS := sY a259938Coeff; have k6 : sZ 0 (-sH) = 0 := by
    simp only [vZ, vO, rD, ↓reduceIte, neg_zero]
  have g9 : sZ 0 R = 0 := by simp only [R, a259938Coeff, vK, ↓reduceIte]
  have f5 : R = -sB (-sH) halfThetaRev := by
    apply sQ; intro k; rw [vZ, qB k6]; simp only [R, a259938Coeff, halfThetaRev, vK]
    have jG : ∀ m : ℕ, sZ k ((-sH) ^ m) = if m = k then (-1 : ℤ) ^ m else 0 := by
      intro m; have j3 : (-sH) ^ m = uH ((-1 : ℤ) ^ m) * sH ^ m := by
        rw [neg_eq_neg_one_mul, mul_pow, t6, t2, t1]
      rw [j3, vM, vN]; split_ifs with h1 h2
      · rw [mul_one]
      · omega
      · omega
      · rw [mul_zero]
    simp_rw [jG]
    rw [sum_eq_single k]
    · simp only [↓reduceIte]; split_ifs with jD
      · subst jD
        simp only [ga, zero_mul, neg_zero]
      · rw [pow_succ]; ring
    · intro m _ j1; simp only [j1, ↓reduceIte, mul_zero]
    · intro hE; exact absurd (r1.mpr (Nat.lt_succ_self k)) hE
  have fc : -R = sB (-sH) halfThetaRev := by rw [f5, neg_neg]
  have f9 : unsignedHalfTheta = -sB (-sH) halfTheta := by rw [zT, neg_neg]
  have f4 : sB R unsignedHalfTheta = sH := by
    have fd : sZ 0 (-R) = 0 := by rw [vZ, g9, neg_zero]
    have fa : sB R
        (sB (-sH) halfTheta) =
        sB (-R) halfTheta := by
      rw [sC (q9 k6) (q9 g9) halfTheta]
      have hH : sB R (-sH) = -R := (by rw [pd g9, sX (q9 g9)]); rw [hH]
    rw [f9, pd g9, fa, fc, ← sC (q9 qJ) (q9 k6) halfTheta,
      ff, sX (q9 k6), neg_neg]
  have f8 : sB unsignedHalfTheta R = sH := by
    have f7 : sZ 0 unsignedHalfTheta = 0 := po; have f6 : R = p4 unsignedHalfTheta :=
      zP f7 zI g9 f4
    rw [f6]; exact qu f7 zI
  exact ⟨ga, gb, ff, fb, gc, f4, f8⟩
private noncomputable def p3 (u : ℤ) : PS := sY fun k => if k = 0 then 0 else (-u) ^ (k - 1)
private theorem qM (u : ℤ) : sZ 0 (p3 u) = 0 := by simp only [p3, vK, ↓reduceIte]
private theorem sT : sB halfThetaRev halfTheta = sH := halfThetaRev_spec.2.2.1
private theorem sU : sB halfTheta halfThetaRev = sH := halfThetaRev_spec.2.2.2.1
private theorem qS (u : ℤ) : (1 + uH u * sH) * p3 u = sH := by
  apply sQ; intro k; simp only [add_mul, one_mul, mul_assoc, vM, vT, vO]; cases k with
  | zero => simp only [qM, sN, mul_zero, add_zero, rD, ↓reduceIte]
  | succ d =>
    rw [sJ]
    simp only [p3, vK, add_one_ne_zero, ↓reduceIte, vE]; cases d with
    | zero => simp only [pow_zero, ↓reduceIte, mul_zero, add_zero]
    | succ d' =>
      simp only [add_one_ne_zero, ↓reduceIte, vE,
        show d' + 1 + 1 ≠ 1 by omega, pow_succ]
      ring
private theorem pa (u : ℤ) : ∀ (r n : ℕ), 1 ≤ r → sZ n (p3 u ^ r) =
        if r ≤ n then (-u) ^ (n - r) * (choose (n - 1) (r - 1) : ℤ) else 0
  | 0, _, hr => absurd hr (by omega)
  | 1, n, _ => by
    rw [pow_one]; simp only [p3, vK]; cases n with
    | zero => simp only [↓reduceIte, rX]
    | succ d =>
      simp only [add_one_ne_zero, show 1 ≤ d + 1 by omega, ↓reduceIte,
        vE, Nat.sub_self, choose_zero_right, Nat.cast_one, mul_one]
  | r + 2, n, _ => by
    rw [pow_succ, vL]; by_cases hle : r + 2 ≤ n
    · simp only [hle, ↓reduceIte]; rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        sZ i (p3 u ^ (r + 1)) * sZ j (p3 u))]
      have hN : ∑ i ∈ range (n + 1), sZ i (p3 u ^ (r + 1)) * sZ (n - i) (p3 u) =
          ∑ i ∈ rI (r + 1) (n - 1), (-u) ^ (n - (r + 2)) * (choose (i - 1) r : ℤ) := by
        have hH : rI (r + 1) (n - 1) ⊆ range (n + 1) := by
          intro i hi; rw [r2] at hi; rw [r1]; omega
        rw [← sum_subset hH]
        · apply r4; intro i hi; rw [r2] at hi; rw [pa u (r + 1) i (by omega)]
          simp only [p3, vK, hi.1, show n - i ≠ 0 by omega, ↓reduceIte, vE]
          have hV : (i - (r + 1)) + (n - i - 1) = n - (r + 2) := by omega
          calc (-u) ^ (i - (r + 1)) * (choose (i - 1) r : ℤ) * (-u) ^ (n - i - 1)
              = ((-u) ^ (i - (r + 1)) * (-u) ^ (n - i - 1)) * (choose (i - 1) r : ℤ) := by ring
            _ = (-u) ^ (n - (r + 2)) * (choose (i - 1) r : ℤ) := by rw [← pow_add, hV]
        · intro i hi hni; rw [r1] at hi; rw [r2] at hni; by_cases f5 : i < r + 1
          · rw [pa u (r + 1) i (by omega)]
            simp only [show ¬(r + 1 ≤ i) by omega, ↓reduceIte, zero_mul]
          · have f4 : i = n := by omega
            subst f4; rw [Nat.sub_self, qM, mul_zero]
      rw [hN, ← mul_sum]; congr 1; have f7 : ∀ m : ℕ, r + 1 ≤ m →
          ∑ i ∈ rI (r + 1) m, (choose (i - 1) r : ℤ) = (choose m (r + 1) : ℤ) := by
        intro m hm; induction m with
        | zero => omega
        | succ m' ih =>
          by_cases f6 : r + 1 ≤ m'
          · have g9 : rI (r + 1) (m' + 1) = insert (m' + 1) (rI (r + 1) m') := by
              ext i; simp only [r2, mem_insert]; omega
            rw [g9, sum_insert (by simp only [r2]; omega), ih f6, vE,
              ← Nat.cast_add, ← choose_succ_succ m' r]
          · have hmeq : m' = r := by omega
            subst hmeq
            simp only [rM, sum_singleton, vE, choose_self, Nat.cast_one]
      exact f7 (n - 1) (by omega)
    · simp only [hle, ↓reduceIte, ← vL, ← pow_succ]
      exact qE (qM u) (by omega : n < r + 2)
private theorem pQ (u v : ℤ) : sB (p3 u) (p3 v) = p3 (u + v) := by
  have g9 : sZ 0 (p3 u) = 0 := qM u; have f4 : HasSubst (p3 u) := q9 g9
  have h1 := congr_arg (sB (p3 u)) (qS v)
  rw [sM f4, sA f4, qa g9, sM f4, qn g9, sX f4] at h1
  have hO := congr_arg ((1 + uH u * sH) * ·) h1
  have f5 : (1 + uH u * sH) * (1 + uH v * p3 u) = 1 + uH (u + v) * sH := by
    calc (1 + uH u * sH) * (1 + uH v * p3 u)
        = (1 + uH u * sH) + uH v * ((1 + uH u * sH) * p3 u) := by ring
      _ = 1 + uH u * sH + uH v * sH := by rw [qS]
      _ = 1 + uH (u + v) * sH := by rw [t3]; ring
  rw [← mul_assoc, f5, qS] at hO; apply pJ (A := 1 + uH (u + v) * sH)
  · rw [vT, vP, if_pos rfl, vM, vO,
      if_neg rD, mul_zero, add_zero]
  · rw [hO, qS]
private theorem qc (u : ℤ) : mobiusThetaSeries u = sB (p3 u) halfThetaRev := by
  apply sQ; intro n; rw [qB (qM u)]
  simp only [mobiusThetaSeries, mobiusThetaCoeff, rP, halfThetaRev, vK]; cases n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, halfThetaRev_spec.1, zero_mul, ↓reduceIte]
  | succ d =>
    simp only [add_one_ne_zero, ↓reduceIte]
    rw [sum_range_eq_add_Ico _ (succ_pos (d + 1)), halfThetaRev_spec.1, zero_mul, zero_add]
    have g9 : Ico 1 (d + 1 + 1) = rI 1 (d + 1) := rfl; rw [g9]; apply r4; intro r hr
    rw [r2] at hr; rw [pa u r (d + 1) hr.1]; simp only [hr.2, ↓reduceIte]; ring
private theorem pI (u : ℤ) : sZ 0 (mobiusThetaSeries u) = 0 := by
  simp only [mobiusThetaSeries, mobiusThetaCoeff, vK, ↓reduceIte]

/-- Functional equations, uniqueness, and sign duality for `a355151` and `a354651`. -/
theorem mobiusTheta_functional_equation (u : ℤ) : ((1 + C u * X) *
        subst (mobiusThetaSeries u) halfTheta = X) ∧
      ((1 + C u * X) * thetaSumSeries (mobiusThetaSeries u) = 1 + C (u - 2) * X) ∧
      (∀ B : PowerSeries ℤ, coeff 0 B = 0 → (1 + C u * X) * thetaSumSeries B = 1 + C (u - 2) * X →
        B = mobiusThetaSeries u) ∧
      (∀ n : ℕ, 1 ≤ n → halfThetaRevCoeff n =
          ∑ k ∈ Icc 1 n, u ^ (n - k) * (Nat.choose (n - 1) (k - 1) : ℤ) * mobiusThetaCoeff u k) ∧
      (∀ v : ℤ, ∀ W : PowerSeries ℤ, (1 + C (v - u) * X) * W = X →
        subst W (mobiusThetaSeries u) = mobiusThetaSeries v) := by
  simp_rw [rP]
  have gd : sB (mobiusThetaSeries u) halfTheta = p3 u := by
    rw [qc u, ← sC (q9 qJ) (q9 (qM u)) halfTheta, sT,
      sX (q9 (qM u))]
  have f6 : (1 + C u * sH) * sB (mobiusThetaSeries u) halfTheta = sH := by rw [gd, uI, qS]
  have f7 : (1 + C u * sH) * thetaSumSeries (mobiusThetaSeries u) = 1 + C (u - 2) * sH := by
    rw [(thetaFour_eq_and_subst.2 (mobiusThetaSeries u) (pI u)).2.2]
    have h2 : (2 : PS) = C 2 := (map_ofNat C 2).symm
    calc (1 + C u * sH) *
            (1 - 2 * sB (mobiusThetaSeries u) halfTheta)
        = (1 + C u * sH) - 2 * ((1 + C u * sH) * sB (mobiusThetaSeries u) halfTheta) := by ring
      _ = 1 + C u * sH - C 2 * sH := by rw [f6, h2]
      _ = 1 + C (u - 2) * sH := by rw [map_sub]; ring
  have jY : ∀ w : ℤ, sZ 0 (1 + C w * sH) = 1 := by
    intro w; simp only [uI, vT, vP, vM, vO,
      rD, ↓reduceIte, mul_zero, add_zero]
  have ge : ∀ B : PS, sZ 0 B = 0 → (1 + C u * sH) * thetaSumSeries B = 1 + C (u - 2) * sH →
      B = mobiusThetaSeries u := by
    intro B hB0 hB; rw [(thetaFour_eq_and_subst.2 B hB0).2.2] at hB
    have g9 : (1 + C u * sH) * (2 * sB B halfTheta) = 2 * sH := by
      have h2 : C (2 : ℤ) = (2 : PS) := map_ofNat C 2
      have kD : (1 + C u * sH) - (1 + C u * sH) * (1 - 2 * sB B halfTheta) = (1 + C u * sH) -
            (1 + C (u - 2) * sH) := by rw [sB, hB]
      have hY : (1 + C u * sH) - (1 + C (u - 2) * sH) = 2 * sH := by rw [map_sub, h2]; ring
      calc (1 + C u * sH) * (2 * sB B halfTheta)
          = (1 + C u * sH) - (1 + C u * sH) * (1 - 2 * sB B halfTheta) := by ring
        _ = 2 * sH := by rw [kD, hY]
    have f4 : sB B halfTheta = p3 u := by
      apply pJ (jY u); rw [uI, qS]; apply sQ; intro k; have hk := congr_arg (sZ k) g9
      have h2 : (2 : PS) = C 2 := (map_ofNat C 2).symm
      have f9 : (1 + C u * sH) * (2 * sB B halfTheta) = C 2 *
            ((1 + C u * sH) * sB B halfTheta) := by
        rw [← h2]; ring
      rw [f9, show 2 * sH = C 2 * sH by
        rw [← h2], uI, vM, vM, uI] at hk
      omega
    calc B = sB B sH :=
          (sX (q9 hB0)).symm
      _ = sB B (sB halfTheta halfThetaRev) := by rw [sU]
      _ = sB (sB B halfTheta) halfThetaRev := sC
            (q9 qY) (q9 hB0)
            halfThetaRev
      _ = sB (p3 u) halfThetaRev := by rw [f4]
      _ = mobiusThetaSeries u := (qc u).symm
  have gc : ∀ n : ℕ, 1 ≤ n → halfThetaRevCoeff n =
        ∑ k ∈ rI 1 n, u ^ (n - k) * (choose (n - 1) (k - 1) : ℤ) * mobiusThetaCoeff u k := by
    have f8 : halfThetaRev = sB (p3 (-u)) (mobiusThetaSeries u) := by
      rw [qc u, sC (q9 (qM u)) (q9 (qM (-u))), pQ, neg_add_cancel]
      have gb : p3 0 = sH := by
        have h := qS 0; simp only [t0, zero_mul, add_zero, one_mul] at h; exact h
      rw [gb, sI]
    intro n hn; have hk := congr_arg (sZ n) f8; rw [halfThetaRev, vK, qB (qM (-u))] at hk
    rw [hk, sum_range_eq_add_Ico _ (by omega : 0 < n + 1), pI, zero_mul, zero_add]
    have ga : Ico 1 (n + 1) = rI 1 n := rfl; rw [ga]; apply r4; intro k hkmem
    rw [r2] at hkmem; rw [pa (-u) k n hkmem.1]
    simp only [hkmem.2, ↓reduceIte, neg_neg, mobiusThetaSeries, vK]; ring
  have fa : ∀ v : ℤ, ∀ W : PS, (1 + C (v - u) * sH) * W = sH →
      sB W (mobiusThetaSeries u) = mobiusThetaSeries v := by
    intro v W hW; have f5 : W = p3 (v - u) := pJ (jY (v - u)) (by rw [hW, uI, qS])
    rw [f5, qc u, qc v, sC (q9 (qM u))
        (q9 (qM (v - u))), pQ, sub_add_cancel]
  exact ⟨f6, f7, ge, gc, fa⟩

/-- Functional equation, inversion, uniqueness, and `C`-expansion of `mobiusThetaSeries u`. -/
theorem a355151_and_a354651_spec : IsA355151Seq a355151 ∧
      (∀ a : ℕ → ℤ, IsA355151Seq a → a = a355151) ∧
      IsA354651Seq a354651 ∧
      (∀ b : ℕ → ℤ, IsA354651Seq b → b = a354651) ∧
      ((1 - X) * (1 + subst seriesB halfTheta) = 1) ∧
      (∃ Q : PowerSeries ℤ, coeff 0 Q = 0 ∧
        (1 + thetaFour) * Q = 1 - thetaFour ∧ subst Q seriesA = X) ∧
      thetaSumSeries seriesA * thetaSumSeries (subst (-X) seriesA) = 1 ∧
      (∀ W : PowerSeries ℤ, (1 - 2 * X) * W = X → subst W seriesA = seriesB) := by
  have h1 := mobiusTheta_functional_equation 1; have j9 := mobiusTheta_functional_equation (-1)
  have f9 : C (1 : ℤ) = 1 := map_one C
  have fa : C (1 - 2 : ℤ) = -1 := by rw [show (1 - 2 : ℤ) = -1 by omega, map_neg, map_one]
  have fb : C (-1 - 2 : ℤ) = -3 := by rw [show (-1 - 2 : ℤ) = -3 by omega, map_neg, map_ofNat]
  have hA : IsA355151Seq a355151 := by
    refine ⟨rfl, ?_⟩; have e0 := h1.2.1
    rw [f9, one_mul, fa, neg_one_mul, ← sub_eq_add_neg] at e0; exact e0.symm
  have f5 : ∀ a : ℕ → ℤ, IsA355151Seq a → a = a355151 := by
    intro a ⟨ha0, ha⟩; have hB : sY a = mobiusThetaSeries 1 := by
      apply h1.2.2.1
      · rw [sG, vK, ha0]
      · rw [f9, one_mul, fa, neg_one_mul, ← sub_eq_add_neg]; exact ha.symm
    funext n; have hn := congr_arg (sZ n) hB
    simpa only [vK, mobiusThetaSeries, a355151] using hn
  have hB : IsA354651Seq a354651 := by
    refine ⟨rfl, ?_⟩; have e0 := j9.2.1
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, fb,
      show (-3 : PS) * sH = -(3 * sH) by ring,
      ← sub_eq_add_neg] at e0
    exact e0.symm
  have f8 : ∀ b : ℕ → ℤ, IsA354651Seq b → b = a354651 := by
    intro b ⟨hb0, hb⟩; have f6 : sY b = mobiusThetaSeries (-1) := by
      apply j9.2.2.1
      · rw [sG, vK, hb0]
      · rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, fb,
          show (-3 : PS) * sH = -(3 * sH) by ring, ← sub_eq_add_neg]
        exact hb.symm
    funext n; have hn := congr_arg (sZ n) f6
    simpa only [vK, mobiusThetaSeries, a354651] using hn
  have f7 : (1 - sH) * (1 + sB seriesB halfTheta) = 1 := by
    have e0 := j9.1; rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at e0
    calc (1 - sH) * (1 + sB seriesB halfTheta)
        = (1 - sH) + (1 - sH) * sB seriesB halfTheta := by ring
      _ = (1 - sH) + sH := by rw [seriesB, sB, e0]
      _ = 1 := by ring
  have fg : ∃ Q : PS, sZ 0 Q = 0 ∧
      (1 + thetaFour) * Q = 1 - thetaFour ∧ sB Q seriesA = sH := by
    let Q : PS := sB halfTheta (p3 (-1)); have g9 : sZ 0 halfTheta = 0 := qY
    have ga : HasSubst halfTheta := q9 g9; have hQ0 : sZ 0 Q = 0 := by
      rw [qB g9]; simp only [zero_add, range_one, sum_singleton, qM, zero_mul]
    have fc : (1 - halfTheta) * Q = halfTheta := by
      have hm := congr_arg (sB halfTheta)
        (by rw [uI]; exact qS (-1) : (1 + C (-1) * sH) * p3 (-1) = sH)
      rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, sM ga,
        sS ga, qa g9, sX ga] at hm
      exact hm
    have ff : (1 + thetaFour) * Q = 1 - thetaFour := by
      rw [thetaFour_eq_and_subst.1]
      calc (1 + (1 - 2 * halfTheta)) * Q = 2 * ((1 - halfTheta) * Q) := by ring
        _ = 2 * halfTheta := by rw [fc]
        _ = 1 - (1 - 2 * halfTheta) := by ring
    have hQA : sB Q seriesA = sH := by
      rw [seriesA, qc 1, sC (q9 (qM 1)) (q9 hQ0)]
      have fd : sB Q (p3 1) = halfTheta := by
        rw [← sC (q9 (qM (-1))) ga, pQ, neg_add_cancel]
        have gc : p3 0 = sH := by
          have h := qS 0; simp only [t0, zero_mul, add_zero, one_mul] at h; exact h
        rw [gc, sX ga]
      rw [fd, sU]
    exact ⟨Q, hQ0, ff, hQA⟩
  have fm : thetaSumSeries seriesA * thetaSumSeries (sB (-sH) seriesA) = 1 := by
    have kI : sZ 0 (-sH) = 0 := by
      simp only [vZ, vO, rD, ↓reduceIte, neg_zero]
    have kH : HasSubst (-sH) := q9 kI; have hA0 : sZ 0 seriesA = 0 := pI 1
    have f4 : sZ 0
        (sB (-sH) seriesA) = 0 := by
      rw [qB kI]; simp only [zero_add, range_one, sum_singleton, hA0, zero_mul]
    have fh : (1 + sH) * thetaSumSeries seriesA = 1 - sH := hA.2.symm
    have fk : (1 - sH) * thetaSumSeries (sB (-sH) seriesA) = 1 + sH := by
      have hs := congr_arg (sB (-sH)) fh
      rw [← show sB seriesA thetaFour = thetaSumSeries seriesA from
        (thetaFour_eq_and_subst.2 seriesA hA0).2.1, sM kH,
        sA kH, sS kH, qa kI, sX kH,
        sC (q9 hA0) kH] at hs; simp only [sB] at hs f4
      rw [(thetaFour_eq_and_subst.2 _ f4).2.1] at hs
      calc (1 - sH) * thetaSumSeries (sB (-sH) seriesA)
          = (1 + -sH) * thetaSumSeries (sB (-sH) seriesA) := by ring
        _ = 1 - -sH := hs
        _ = 1 + sH := by ring
    refine pJ
      (A := (1 + sH) * (1 - sH)) ?_ ?_
    · simp only [vL, rA, sum_singleton, vT, vS,
        vP, vO, rD, if_true, if_false, add_zero, sub_zero, mul_one]
    · calc (1 + sH) * (1 - sH) *
              (thetaSumSeries seriesA * thetaSumSeries (sB (-sH) seriesA))
          = ((1 + sH) * thetaSumSeries seriesA) * ((1 - sH) *
                thetaSumSeries (sB (-sH) seriesA)) := by ring
        _ = (1 - sH) * (1 + sH) := by rw [fh, fk]
        _ = (1 + sH) * (1 - sH) * 1 := by ring
  have gb : ∀ W : PS, (1 - 2 * sH) * W = sH → sB W seriesA = seriesB := by
    intro W hW; apply h1.2.2.2.2 (-1) W; rw [show (-1 - 1 : ℤ) = -2 by omega, map_neg, map_ofNat]
    convert hW using 2; ring
  exact ⟨hA, f5, hB, f8, f7, fg, fm, gb⟩
private theorem qW : sZ 0 oddSquareTheta = 0 := by
  simp only [oddSquareTheta, vK, range_zero, sum_empty]
private theorem qy : sZ 1 oddSquareTheta = 1 := by
  simp only [oddSquareTheta, vK, range_one, sum_singleton, mul_zero, zero_add,
    one_pow, ↓reduceIte]
private theorem pg {k : ℕ} (hk : k % 8 ≠ 1) : sZ k oddSquareTheta = 0 := by
  simp only [oddSquareTheta, vK]; apply r5; intro m _
  have j1 : (2 * m + 1) ^ 2 ≠ k := by
    intro j3; apply hk; rw [← j3]; have h4 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    have k7 : 2 ∣ m * (m + 1) := by
      rcases rG m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    rcases k7 with ⟨s, hs⟩; rw [h4, hs]; omega
  simp only [j1, ↓reduceIte]
private theorem pG : oddSquareRev = p4 oddSquareTheta := by
  apply sQ; intro r; rw [oddSquareRev, vK]; split_ifs with hr
  · have g9 : 8 * (r / 8) + 1 = r := by omega
    rw [oddSquareRevCoeff, g9, p4, vK, zF]; simp only [sG, rP]
  · exact (pe (y6 rfl : 2 ≤ 8) qW
      qy (fun _ hj => pg hj) r hr).symm
private theorem q5 : sZ 0 oddSquareRev = 0 := by rw [pG]; exact qk oddSquareTheta
private theorem zO :
    oddSquareTheta = sH * sB (sH ^ 8) ramanujanPsi := by
  have jO : sZ 0 (sH ^ 8) = 0 := qE
      (by simp only [vO, rD, ↓reduceIte]) (by omega)
  apply sQ; intro k; cases k with
  | zero => rw [qW, sN]
  | succ d =>
    rw [sJ, qB jO]
    have f4 : ∀ j : ℕ, sZ d ((sH ^ 8) ^ j) = if 8 * j = d then 1 else 0 := by
      intro j; rw [← pow_mul, vN]; split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    simp_rw [f4]
    by_cases hd8 : d % 8 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, d = 8 * q := ⟨d / 8, by omega⟩; rw [sum_eq_single q]
      · simp only [↓reduceIte, mul_one, oddSquareTheta, ramanujanPsi, vK]
        have hH : range (q + 1) ⊆ range (8 * q + 1) := range_subset_range.mpr (by omega)
        rw [← sum_subset hH]
        · apply r4; intro m _
          have hh := s7 m q
          simp only [hh]
        · intro m hm hmq; rw [r1] at hm hmq
          have j1 : (2 * m + 1) ^ 2 ≠ 8 * q + 1 := by
            have : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
            have := s5 m; omega
          simp only [j1, ↓reduceIte]
      · intro j _ j1; have f5 : 8 * j ≠ 8 * q := by omega
        simp only [f5, ↓reduceIte, mul_zero]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    · rw [pg (by omega), r5]; intro j _; have j1 : 8 * j ≠ d := by omega
      simp only [j1, ↓reduceIte, mul_zero]
private theorem ph : halfTheta = oddSquareTheta -
      sY fun k => ∑ m ∈ rI 1 k, if 4 * m ^ 2 = k then (1 : ℤ) else 0 := by
  have hsq : ∀ {a b : ℕ}, a ^ 2 = b ^ 2 → a = b := fun {a b} h => by
    by_contra hne; rw [sq, sq] at h
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact absurd h (ne_of_lt (Nat.mul_lt_mul'' hl hl))
    · exact absurd h (ne_of_gt (Nat.mul_lt_mul'' hl hl))
  have s4 : ∀ m : ℕ, 4 * m ^ 2 = (2 * m) ^ 2 := fun m => by ring
  have hle : ∀ {m k : ℕ}, m ^ 2 = k → m ≤ k := fun {m k} h => by
    rw [← h, sq]; cases m with | zero => omega | succ d => exact Nat.le_mul_of_pos_left _ (by omega)
  apply sQ; intro k; simp only [halfTheta, rP, oddSquareTheta, vS, vK]; cases k with
  | zero => simp only [show rI 1 0 = ∅ by rfl, range_zero, sum_empty, sub_zero]
  | succ d =>
    by_cases j6 : ∃ n : ℕ, 1 ≤ n ∧ n ^ 2 = d + 1
    · rcases j6 with ⟨n, hn1, hnsq⟩
      have hZ : ∑ m ∈ rI 1 (d + 1),
          (-1 : ℤ) ^ (m - 1) * (if m ^ 2 = d + 1 then 1 else 0) = (-1 : ℤ) ^ (n - 1) := by
        rw [sum_eq_single n]
        · simp only [hnsq, ↓reduceIte, mul_one]
        · intro m _ j1; rw [if_neg (fun h => j1 (hsq (h.trans hnsq.symm))), mul_zero]
        · intro hE; exact absurd (zK (by omega) hnsq) hE
      rw [hZ]; rcases rG n with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [(Nat.two_mul t).symm] at hn1 hnsq ⊢
        have gb : (-1 : ℤ) ^ (2 * t - 1) = -1 := by
          rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega, pow_add, pow_one, pow_mul, sK, one_pow]
          ring
        have ge : ∑ m ∈ range (d + 1), (if (2 * m + 1) ^ 2 = d + 1 then (1 : ℤ) else 0) = 0 :=
          r5 fun m _ => if_neg fun h => by have := hsq (h.trans hnsq.symm); omega
        have g9 : ∑ m ∈ rI 1 (d + 1), (if 4 * m ^ 2 = d + 1 then (1 : ℤ) else 0) = 1 := by
          rw [sum_eq_single t]
          · rw [if_pos ((s4 t).trans hnsq)]
          · intro m _ j1
            rw [if_neg fun h => j1 (by have := hsq (((s4 m).symm.trans h).trans hnsq.symm); omega)]
          · intro hE; have := hle hnsq; exact absurd (r2.mpr ⟨by omega, by omega⟩) hE
        rw [gb, ge, g9, zero_sub]
      · have gb : (-1 : ℤ) ^ (2 * t + 1 - 1) = 1 := by
          simp only [vE, pow_mul, sK, one_pow]
        have gf : ∑ m ∈ range (d + 1), (if (2 * m + 1) ^ 2 = d + 1 then (1 : ℤ) else 0) = 1 := by
          rw [sum_eq_single t]
          · rw [if_pos hnsq]
          · intro m _ j1
            rw [if_neg fun h => j1 (by have := hsq (h.trans hnsq.symm); omega)]
          · intro hE; have := hle hnsq; exact absurd (r1.mpr (by omega)) hE
        have f5 : ∑ m ∈ rI 1 (d + 1), (if 4 * m ^ 2 = d + 1 then (1 : ℤ) else 0) = 0 :=
          r5 fun m _ => if_neg fun h => by
            have := hsq (((s4 m).symm.trans h).trans hnsq.symm); omega
        rw [gb, gf, f5, sub_zero]
    · have ga : ∑ m ∈ rI 1 (d + 1), (-1 : ℤ) ^ (m - 1) * (if m ^ 2 = d + 1 then 1 else 0) = 0 :=
        r5 fun m hm => by rw [if_neg fun h => j6 ⟨m, (r2.mp hm).1, h⟩, mul_zero]
      have f8 : ∑ m ∈ range (d + 1), (if (2 * m + 1) ^ 2 = d + 1 then (1 : ℤ) else 0) = 0 :=
        r5 fun m _ => if_neg fun h => j6 ⟨2 * m + 1, by omega, h⟩
      have f4 : ∑ m ∈ rI 1 (d + 1), (if 4 * m ^ 2 = d + 1 then (1 : ℤ) else 0) = 0 :=
        r5 fun m hm => if_neg fun h =>
          j6 ⟨2 * m, by have := (r2.mp hm).1; omega, (s4 m).symm.trans h⟩
      rw [ga, f8, f4, sub_zero]
private theorem pP : sB halfThetaRev oddSquareTheta = evenLiftSeries := by
  have ga : sZ 0 halfThetaRev = 0 := qJ; have gb : HasSubst halfThetaRev := q9 ga
  have hT := sT; rw [ph, sS gb] at hT; have k7 : sB halfThetaRev
      (sY fun k => ∑ m ∈ rI 1 k, if 4 * m ^ 2 = k then (1 : ℤ) else 0) =
      sY fun r => ∑ k ∈ rI 1 r, sZ r (halfThetaRev ^ (4 * k ^ 2)) := by
    apply sQ; intro r; rw [qB ga, vK]; cases r with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, vK, show rI 1 0 = ∅ by rfl,
        sum_empty, zero_mul]
    | succ d =>
      rw [sum_range_eq_add_Ico _ (succ_pos (d + 1))]
      simp only [vK, show rI 1 0 = ∅ by rfl, sum_empty, zero_mul, zero_add]
      have g9 : Ico 1 (d + 1 + 1) = rI 1 (d + 1) := rfl; rw [g9]
      have hV : ∑ m ∈ rI 1 (d + 1), (∑ k ∈ rI 1 m, if 4 * k ^ 2 = m then (1 : ℤ) else 0) *
            sZ (d + 1) (halfThetaRev ^ m) =
          ∑ m ∈ rI 1 (d + 1), ∑ k ∈ rI 1 (d + 1),
            if 4 * k ^ 2 = m then sZ (d + 1) (halfThetaRev ^ m) else 0 := by
        apply r4; intro m hm; rw [r2] at hm
        rw [sum_mul, ← sum_subset (rN hm.2)]
        · apply r4; intro k _; split_ifs <;> ring
        · intro k hk hkm; rw [r2] at hk hkm; have kB : m < k := by omega
          have j1 : 4 * k ^ 2 ≠ m := by have := s5 k; omega
          simp only [j1, ↓reduceIte]
      rw [hV, sum_comm]; apply r4; intro k hk; rw [r2] at hk
      by_cases hle : 4 * k ^ 2 ≤ d + 1
      · rw [sum_eq_single (4 * k ^ 2)]
        · simp only [↓reduceIte]
        · intro m _ j1; simp only [j1.symm, ↓reduceIte]
        · intro hE; exact absurd (r2.mpr ⟨by have := s5 k; omega, hle⟩) hE
      · rw [r5]
        · exact (qE ga (by omega)).symm
        · intro m hm; rw [r2] at hm; have j1 : 4 * k ^ 2 ≠ m := by omega
          simp only [j1, ↓reduceIte]
  rw [k7] at hT; rw [evenLiftSeries, show X = sH from rfl, ← hT]; simp only [sG, rP]; ring
private theorem zA : sZ 0 evenLiftSeries = 0 := by
  simp only [evenLiftSeries, rP, vT, vO, rD, if_false,
    vK, show rI 1 0 = ∅ by rfl, sum_empty, add_zero]
private theorem z9 : halfThetaRev = sB evenLiftSeries oddSquareRev := by
  rw [← pP, ← sC (q9 qW) (q9 qJ), pG, qu qW qy, sX (q9 qJ)]
private noncomputable def p0 (F : PS) : PS := sY fun k => ((k + 1 : ℕ) : ℤ) * sZ (k + 1) F
private theorem qI (F : PS) (k : ℕ) : sZ k (p0 F) = ((k + 1 : ℕ) : ℤ) * sZ (k + 1) F := by
  rw [p0, vK]
private theorem pS : p0 sH = 1 := by
  apply sQ; intro k; rw [qI, vO, vP]; cases k with
  | zero => simp only [Nat.zero_add, Nat.cast_one, if_true, mul_one]
  | succ d => rw [if_neg (by omega), if_neg (by omega), mul_zero]
private theorem qv (F G : PS) : p0 (F * G) = p0 F * G + F * p0 G := by
  apply sQ; intro k; rw [vT, qI, vL, vL, vL,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => sZ i F * sZ j G),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => sZ i (p0 F) * sZ j G),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => sZ i F * sZ j (p0 G))]
  simp_rw [qI]
  have h1 : ∑ i ∈ range (k + 1), ((i + 1 : ℕ) : ℤ) * sZ (i + 1) F * sZ (k - i) G =
      ∑ i ∈ range (k + 1 + 1), (i : ℤ) * sZ i F * sZ (k + 1 - i) G := by
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact r4 fun i _ => by rw [Nat.succ_sub_succ]
  have h2 : ∑ i ∈ range (k + 1), sZ i F * (((k - i + 1 : ℕ) : ℤ) * sZ (k - i + 1) G) =
      ∑ i ∈ range (k + 1 + 1), ((k + 1 - i : ℕ) : ℤ) * sZ i F * sZ (k + 1 - i) G := by
    conv_rhs => rw [sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]; exact r4 fun i hi => by
      rw [show k - i + 1 = k + 1 - i by have := r1.mp hi; omega]; ring
  rw [h1, h2, ← sum_add_distrib, mul_sum]; apply r4; intro i hi; rw [r1] at hi
  have f4 : ((k + 1 : ℕ) : ℤ) = (i : ℤ) + ((k + 1 - i : ℕ) : ℤ) := (by omega); rw [f4]; ring
private theorem pE (F : PS) : ∀ m : ℕ, p0 (F ^ m) = uH (m : ℤ) * F ^ (m - 1) * p0 F
  | 0 => by
    apply sQ; intro k; simp only [pow_zero, Nat.cast_zero, t0, zero_mul, qI, vP, vU,
      add_one_ne_zero, ↓reduceIte, mul_zero]
  | m + 1 => by
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, Nat.cast_one, t1, one_mul]
    | succ m' =>
      rw [pow_succ, qv, pE F (m' + 1)]
      simp only [vE, Nat.cast_add, Nat.cast_one, t3, t1]
      have hpm : F ^ m' * F = F ^ (m' + 1) := (pow_succ F m').symm
      calc (uH (m' : ℤ) + 1) * F ^ m' * p0 F * F + F ^ (m' + 1) * p0 F
          = (uH (m' : ℤ) + 1) * (F ^ m' * F) * p0 F + F ^ (m' + 1) * p0 F := by ring
        _ = (uH (m' : ℤ) + 1 + 1) * F ^ (m' + 1) * p0 F := by rw [hpm]; ring
private theorem ps {A : PS} (hA : sZ 0 A = 0)
    (F : PS) :
    p0 (sB A F) = sB A (p0 F) * p0 A := by
  apply sQ; intro k; rw [qI, qB hA, vL]
  have hZ : ((k + 1 : ℕ) : ℤ) * ∑ m ∈ range (k + 1 + 1), sZ m F * sZ (k + 1) (A ^ m) =
      ∑ m ∈ range (k + 1), sZ (m + 1) F * sZ k (p0 (A ^ (m + 1))) := by
    rw [mul_sum, sum_range_succ']
    simp only [pow_zero, vP, add_one_ne_zero, ↓reduceIte, mul_zero, add_zero]
    apply r4; intro m _; rw [qI]; ring
  rw [hZ]; have g9 : ∀ m ∈ range (k + 1), sZ (m + 1) F * sZ k (p0 (A ^ (m + 1))) =
      (((m + 1 : ℕ) : ℤ) * sZ (m + 1) F) * sZ k (A ^ m * p0 A) := by
    intro m _; rw [pE, vE, mul_assoc, vM]; ring
  rw [r4 g9]
  simp_rw [vL, mul_sum]
  rw [sum_comm]; apply r4; intro p hp; rw [uU] at hp
  rw [qB hA, sum_mul]
  have hH : range (p.1 + 1) ⊆ range (k + 1) := range_subset_range.mpr (by omega)
  rw [sum_subset hH]
  · refine r4 fun m _ => ?_; rw [qI A p.2, qI F m]; ring
  · intro m _ hmp; rw [r1] at hmp; rw [qE hA (by omega : p.1 < m), mul_zero, zero_mul]

private theorem rS (m : ℕ) (P Q : PS) (hPQ : P * Q = 1)
    (fb : oddSquareTheta = sH * P) : ∀ r : ℕ, r < m →
    sZ (8 * m) (oddSquareTheta ^ (8 * r) * p0 oddSquareTheta * Q ^ (8 * m + 1)) = 0 := by
  intro r hr; set d : ℕ := 8 * (m - r); have fm : 1 ≤ d := by omega
  have hmeq : 8 * m = 8 * r + d := by omega
  have ff : p0 P * Q + P * p0 Q = 0 := by
    have hd := congr_arg p0 hPQ; rw [qv, show p0 1 = 0 by
        apply sQ; intro j
        simp only [qI, vP, add_one_ne_zero, ↓reduceIte, mul_zero, vU]] at hd
    exact hd
  have f6 : Q * p0 P = -(P * p0 Q) := by
    rw [mul_comm Q (p0 P)]; exact eq_neg_of_add_eq_zero_left ff
  have fx : oddSquareTheta ^ (8 * r) * p0 oddSquareTheta * Q ^ (8 * m + 1) =
      sH ^ (8 * r) * (Q ^ d - sH * (Q ^ (d - 1) * p0 Q)) := by
    have hS' : p0 oddSquareTheta = P + sH * p0 P := by rw [fb, qv, pS, one_mul]
    have f8 : Q ^ (8 * m + 1) = Q ^ (8 * r) * Q ^ (d + 1) := by
      rw [← pow_add, show 8 * r + (d + 1) = 8 * m + 1 by omega]
    have f4 : P ^ (8 * r) * Q ^ (8 * r) = 1 := by rw [← mul_pow, hPQ, one_pow]
    have f5 : Q ^ (d + 1) = Q ^ d * Q := pow_succ Q d
    have g9 : Q ^ d = Q ^ (d - 1) * Q := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have fy : Q ^ (d + 1) * P = Q ^ d := by rw [f5, mul_assoc, mul_comm Q P, hPQ, mul_one]
    have fz : Q ^ (d + 1) * p0 P = -(Q ^ (d - 1) * p0 Q) := by
      trans Q ^ d * (Q * p0 P)
      · rw [f5, mul_assoc]
      trans Q ^ d * -(P * p0 Q)
      · rw [f6]
      trans -(Q ^ (d - 1) * ((P * Q) * p0 Q))
      · rw [g9]; ring
      · rw [hPQ, one_mul]
    rw [hS', fb, mul_pow, f8]
    calc sH ^ (8 * r) * P ^ (8 * r) * (P + sH * p0 P) *
            (Q ^ (8 * r) * Q ^ (d + 1))
        = sH ^ (8 * r) * (P ^ (8 * r) * Q ^ (8 * r)) *
            (Q ^ (d + 1) * P + sH * (Q ^ (d + 1) * p0 P)) := by ring
      _ = sH ^ (8 * r) * (Q ^ d - sH * (Q ^ (d - 1) * p0 Q)) := by
          rw [f4, mul_one, fy, fz]; ring
  have ft : (d : ℤ) * sZ (8 * m)
        (sH ^ (8 * r) * (Q ^ d - sH * (Q ^ (d - 1) * p0 Q))) = 0 := by
    have fv : ∀ G : PS, ∀ a b : ℕ, sZ (a + b) (sH ^ a * G) = sZ b G := by
      intro G a b; induction a with
      | zero => simp only [pow_zero, one_mul, Nat.zero_add]
      | succ a' ih =>
        rw [pow_succ', mul_assoc, show a' + 1 + b = (a' + b) + 1 by omega, sJ, ih]
    have fw : sZ d (sH * (Q ^ (d - 1) * p0 Q)) =
        sZ (d - 1) (Q ^ (d - 1) * p0 Q) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      exact sJ (d - 1) _
    rw [hmeq, fv, vS, fw, mul_sub]
    have fg : (d : ℤ) * sZ (d - 1) (Q ^ (d - 1) * p0 Q) =
        ((d : ℕ) : ℤ) * sZ d (Q ^ d) := by
      have hp := congr_arg (sZ (d - 1)) (pE Q d)
      rw [qI, show d - 1 + 1 = d by omega, mul_assoc, vM] at hp; exact hp.symm
    rw [fg, sub_self]
  rw [fx]; exact (mul_eq_zero.mp ft).resolve_left (by omega)
private theorem tB (f9 : sB oddSquareTheta oddSquareRev = sH) : ∀ m : ℕ,
    ((8 * m + 1 : ℕ) : ℤ) * oddSquareRevCoeff m = sZ m (ramanujanPsiInv ^ (8 * m + 1)) := by
  intro m; have fc : sZ 0 (sH ^ 8) = 0 := qE
      (by simp only [vO, rD, ↓reduceIte]) (by omega)
  have ga : HasSubst (sH ^ 8) := q9 fc; set P : PS := sB (sH ^ 8) ramanujanPsi
  set Q : PS := sB (sH ^ 8) ramanujanPsiInv
  have hPQ : P * Q = 1 := by rw [← sM ga, zG, qa fc]
  have hQ0 : sZ 0 Q = 1 := by
    have h0 := congr_arg (sZ 0) zG
    simp only [vL, rA, sum_singleton, pA, one_mul, vP,
      if_true] at h0
    rw [qB fc]
    simp only [zero_add, range_one, sum_singleton, h0, pow_zero, vP, if_true, mul_one]
  have fb : oddSquareTheta = sH * P := zO
  have fh : sB oddSquareTheta (p0 oddSquareRev) * p0 oddSquareTheta = 1 := by
    have hd := congr_arg p0 f9; rw [ps qW, pS] at hd; exact hd
  have hZ : sZ (8 * m) (Q ^ (8 * m + 1)) = sZ m (ramanujanPsiInv ^ (8 * m + 1)) := by
    rw [← sP ga, qB fc, sum_eq_single m]
    · rw [← pow_mul, vN, if_pos rfl, mul_one]
    · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega : 8 * m ≠ 8 * j), mul_zero]
    · intro hE; exact absurd (r1.mpr (by omega)) hE
  have fu : Q ^ (8 * m + 1) = sB oddSquareTheta (p0 oddSquareRev) *
        (p0 oddSquareTheta * Q ^ (8 * m + 1)) := by
    trans 1 * Q ^ (8 * m + 1)
    · exact (one_mul _).symm
    trans (sB oddSquareTheta (p0 oddSquareRev) *
        p0 oddSquareTheta) * Q ^ (8 * m + 1)
    · rw [fh]
    · ring
  have fd : sZ (8 * m)
      (sB oddSquareTheta (p0 oddSquareRev) * (p0 oddSquareTheta * Q ^ (8 * m + 1))) =
      ∑ r ∈ range (m + 1), ((8 * r + 1 : ℕ) : ℤ) * oddSquareRevCoeff r * sZ (8 * m)
            (oddSquareTheta ^ (8 * r) * p0 oddSquareTheta * Q ^ (8 * m + 1)) := by
    have fA : sZ (8 * m)
        (sB oddSquareTheta (p0 oddSquareRev) * (p0 oddSquareTheta * Q ^ (8 * m + 1))) =
        sZ (8 * m)
          ((∑ k ∈ range (8 * m + 1), uH (sZ k (p0 oddSquareRev)) * oddSquareTheta ^ k) *
            (p0 oddSquareTheta * Q ^ (8 * m + 1))) := by
      rw [vL, vL]; apply r4; intro p hp; rw [uU] at hp
      congr 1; rw [qB qW, sE]
      have hH : range (p.1 + 1) ⊆ range (8 * m + 1) := range_subset_range.mpr (by omega)
      rw [sum_subset hH]
      · apply r4; intro k _; rw [vM]
      · intro k _ hkp; rw [r1] at hkp; rw [qE qW (by omega : p.1 < k), mul_zero]
    rw [fA, sum_mul, sE]; have gb : range (m + 1) = (range (m + 1)) := rfl
    have jC : ∀ r ∈ range (m + 1), 8 * r ∈ range (8 * m + 1) := by
      intro r hr; rw [r1] at hr ⊢; omega
    have hH : (range (m + 1)).image (fun r => 8 * r) ⊆ range (8 * m + 1) := by
      intro k hk; rw [mem_image] at hk; rcases hk with ⟨r, hr, rfl⟩; exact jC r hr
    rw [← sum_subset hH]
    · rw [sum_image (fun a _ b _ jN => by omega)]; apply r4; intro r _
      rw [mul_assoc, vM, qI]
      simp only [oddSquareRev, vK, show (8 * r + 1) % 8 = 1 by omega, if_true,
        show (8 * r + 1) / 8 = r by omega]
      rw [← mul_assoc]
    · intro k hk hni; rw [r1] at hk; have fq : (k + 1) % 8 ≠ 1 := by
        intro h1; apply hni; rw [mem_image]; exact ⟨k / 8, r1.mpr (by omega), by omega⟩
      rw [mul_assoc, vM, qI]
      simp only [oddSquareRev, vK, fq, ↓reduceIte, mul_zero, zero_mul]
  have fB := rS m P Q hPQ fb
  rw [← hZ, fu, fd, sum_eq_single m]
  · have kK : sZ (8 * m)
        (oddSquareTheta ^ (8 * m) * p0 oddSquareTheta * Q ^ (8 * m + 1)) = 1 := by
      rw [mul_assoc, show oddSquareTheta ^ (8 * m) * (p0 oddSquareTheta * Q ^ (8 * m + 1)) =
          oddSquareTheta ^ (8 * m) * (p0 oddSquareTheta * Q ^ (8 * m + 1)) from rfl,
        vL, sum_eq_single (8 * m, 0)]
      · rw [zQ qW, qy, one_pow, one_mul, vL, rA, sum_singleton, qI,
          Nat.zero_add, Nat.cast_one, one_mul, qy, one_mul]
        have f7 : ∀ e : ℕ, sZ 0 (Q ^ e) = 1 := by
          intro e; induction e with
          | zero => simp only [pow_zero, vP, ↓reduceIte]
          | succ e' ih =>
            rw [pow_succ, vL, rA, sum_singleton, ih, hQ0, mul_one]
        exact f7 (8 * m + 1)
      · intro p hp j1; rw [uU] at hp
        have gc : p.2 ≠ 0 := fun h0 => j1 (Prod.ext (by omega) h0)
        rw [qE qW (by omega : p.1 < 8 * m), zero_mul]
      · intro hE; exact absurd (uU.mpr (Nat.add_zero (8 * m))) hE
    rw [kK, mul_one]
  · intro r hr j1; rw [r1] at hr; rw [fB r (by omega), mul_zero]
  · intro hE; exact absurd (r1.mpr (Nat.lt_succ_self m)) hE

/-- Odd-square reversion `G_Z`, Ramanujan `psi` inverse, and Lagrange-Burmann identity. -/
theorem oddSquareRev_and_lagrange : oddSquareTheta =
        X * subst (X ^ 8 : PowerSeries ℤ) ramanujanPsi ∧
      ramanujanPsi * ramanujanPsiInv = 1 ∧
      subst oddSquareRev oddSquareTheta = X ∧
      subst oddSquareTheta oddSquareRev = X ∧
      halfThetaRev = subst evenLiftSeries oddSquareRev ∧
      (∀ m : ℕ, ((8 * m + 1 : ℕ) : ℤ) * oddSquareRevCoeff m =
          coeff m (ramanujanPsiInv ^ (8 * m + 1))) ∧
      (∀ m : ℕ, oddSquareRevCoeff m ≡ coeff m (ramanujanPsiInv ^ (8 * m + 1)) [ZMOD 2]) := by
  have fa : sB oddSquareRev oddSquareTheta = sH := by rw [pG]; exact z6 qW qy
  have f9 : sB oddSquareTheta oddSquareRev = sH := by rw [pG]; exact qu qW qy
  have fr := tB f9
  have fs : ∀ m : ℕ, oddSquareRevCoeff m ≡ sZ m (ramanujanPsiInv ^ (8 * m + 1)) [ZMOD 2] := by
    intro m; rw [uX, ← fr m]
    exact ⟨4 * (m : ℤ) * oddSquareRevCoeff m, by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring⟩
  exact ⟨zO, zG, fa, f9, z9, fr, fs⟩

private def q6 (m : ℤ) (F G : PS) : Prop := ∀ k : ℕ, m ∣ sZ k (F - G)
private theorem qF (m : ℤ) (F : PS) : q6 m F F :=
  fun k => by simp only [sub_self, vU, dvd_zero]
private theorem qH {m : ℤ} {F G : PS} (h : q6 m F G) : q6 m G F := by
  intro k; have hk := h k; rw [vS] at hk ⊢
  rw [show sZ k G - sZ k F = -(sZ k F - sZ k G) by ring]; exact dvd_neg.mpr hk
private theorem qC {m : ℤ} {F G H : PS}
    (h1 : q6 m F G) (h2 : q6 m G H) : q6 m F H := by
  intro k; have ha := h1 k; have hb := h2 k; rw [vS] at ha hb ⊢
  rw [show sZ k F - sZ k H = (sZ k F - sZ k G) + (sZ k G - sZ k H) by ring]
  exact dvd_add ha hb
private theorem zM {m n : ℤ} (hmn : m ∣ n) {F G : PS}
    (h : q6 n F G) : q6 m F G :=
  fun k => dvd_trans hmn (h k)
private theorem ql {m : ℤ} {F1 F2 G1 G2 : PS}
    (h1 : q6 m F1 G1) (h2 : q6 m F2 G2) : q6 m (F1 + F2) (G1 + G2) := by
  intro k; rw [show F1 + F2 - (G1 + G2) = (F1 - G1) + (F2 - G2) by ring, vT]
  exact dvd_add (h1 k) (h2 k)
private theorem q3 {m : ℤ} {F1 F2 G1 G2 : PS}
    (h1 : q6 m F1 G1) (h2 : q6 m F2 G2) : q6 m (F1 - F2) (G1 - G2) := by
  intro k; rw [show F1 - F2 - (G1 - G2) = (F1 - G1) - (F2 - G2) by ring, vS]
  exact dvd_sub (h1 k) (h2 k)
private theorem zD {m n : ℤ} {F G : PS}
    (hF : q6 m F 0) (hG : q6 n G 0) : q6 (m * n) (F * G) 0 := by
  intro k; rw [sub_zero, vL]; apply dvd_sum; intro p _; have h1 := hF p.1; have h2 := hG p.2
  rw [sub_zero] at h1 h2; exact mul_dvd_mul h1 h2
private theorem qG {m : ℤ} {F1 F2 G1 G2 : PS}
    (h1 : q6 m F1 G1) (h2 : q6 m F2 G2) : q6 m (F1 * F2) (G1 * G2) := by
  intro k; rw [show F1 * F2 - G1 * G2 = (F1 - G1) * F2 + G1 * (F2 - G2) by ring, vT]
  apply dvd_add
  · rw [vL]; exact dvd_sum fun p _ => uW (h1 p.1) _
  · rw [vL]; exact dvd_sum fun p _ => uV (h2 p.2) _
private theorem qL {m : ℤ} {F G : PS} (h : q6 m F G) : ∀ e : ℕ, q6 m (F ^ e) (G ^ e)
  | 0 => by simp only [pow_zero]; exact qF m 1
  | e + 1 => by rw [pow_succ, pow_succ]; exact qG (qL h e) h
private theorem qw {m : ℤ} {A B : PS}
    (hA0 : sZ 0 A = 0) (hB0 : sZ 0 B = 0)
    (hAB : q6 m A B) (F : PS) :
    q6 m (sB A F) (sB B F) := by
  intro k; rw [vS, qB hA0, qB hB0, ← sum_sub_distrib]; apply dvd_sum; intro j _
  rw [← mul_sub, ← vS]; exact uV (qL hAB j k) _
private theorem pF {m : ℤ} {U F G : PS}
    (hU : sZ 0 U = 1) (h : q6 m (U * F) (U * G)) : q6 m F G := by
  intro k; induction k using strong_induction_on with
  | h k ih =>
    have hk := h k; rw [← mul_sub, vL] at hk
    have hX : ∑ p ∈ antidiagonal k, sZ p.1 U * sZ p.2 (F - G) = sZ k (F - G) +
          ∑ p ∈ (antidiagonal k).erase (0, k), sZ p.1 U * sZ p.2 (F - G) := by
      have hE : (0, k) ∈ antidiagonal k := uU.mpr (Nat.zero_add k)
      rw [← add_sum_erase _ _ hE, hU, one_mul]
    rw [hX] at hk
    have g9 : m ∣ ∑ p ∈ (antidiagonal k).erase (0, k), sZ p.1 U * sZ p.2 (F - G) := by
      apply dvd_sum; intro p hp; rw [mem_erase, uU] at hp
      have j8 : p.2 < k := by have j1 : p.1 ≠ 0 := fun h0 => hp.1 (Prod.ext h0 (by omega)); omega
      exact uV (ih p.2 j8) _
    exact (dvd_add_left g9).mp hk
private theorem qb (F : PS) : q6 2 (F ^ 2) (sB (sH ^ 2) F) := by
  have kO : sZ 0 (sH ^ 2) = 0 := qE
      (by simp only [vO, rD, ↓reduceIte]) (by omega)
  intro k; rw [vS, sq, vL, qB kO]
  have g9 : ∀ i j : ℕ, i + j = k → i ≠ j → sZ i F * sZ j F + sZ j F * sZ i F =
        2 * (sZ i F * sZ j F) := fun _ _ _ _ => by ring
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => sZ i F * sZ j F)]
  have f5 : ∀ s : ℕ, 2 ∣ ∑ i ∈ (range (k + 1)).filter (fun i => 2 * i ≠ k),
        sZ i F * sZ (k - i) F := by
    intro _; set S := (range (k + 1)).filter (fun i => 2 * i ≠ k)
    set S1 := S.filter (fun i => 2 * i < k); set S2 := S.filter (fun i => ¬(2 * i < k))
    have f4 : Disjoint S1 S2 := disjoint_filter_filter_not S S (fun i => 2 * i < k)
    have ga : S1 ∪ S2 = S := filter_union_filter_not_eq (fun i => 2 * i < k) S
    rw [← ga, sum_union f4]
    have jK : ∑ i ∈ S2, sZ i F * sZ (k - i) F = ∑ i ∈ S1, sZ i F * sZ (k - i) F := by
      apply sum_bij (fun i _ => k - i)
      · intro i hi; simp only [S2, S, S1, mem_filter, r1] at hi ⊢; omega
      · intro a ha b hb jN; simp only [S2, S, mem_filter, r1] at ha hb; omega
      · intro j hj; refine ⟨k - j, ?_, ?_⟩
        · simp only [S2, S, S1, mem_filter, r1] at hj ⊢; omega
        · simp only [S1, S, mem_filter, r1] at hj; omega
      · intro i hi; simp only [S2, S, mem_filter, r1] at hi
        rw [show k - (k - i) = i by omega, mul_comm]
    rw [jK, ← two_mul]; exact rK 2 _
  have hX := (sum_filter_add_sum_filter_not (range (k + 1)) (fun i => 2 * i = k)
    (fun i => sZ i F * sZ (k - i) F)).symm
  rw [hX]; rcases rG k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have kK : ∑ i ∈ (range (q + q + 1)).filter (fun i => 2 * i = q + q),
        sZ i F * sZ (q + q - i) F = sZ q F ^ 2 := by
      rw [sum_eq_single q]
      · rw [show q + q - q = q by omega, sq]
      · intro i hi j1; simp only [mem_filter] at hi; omega
      · intro hE; exfalso; apply hE; simp only [mem_filter, r1]; omega
    have hY : ∑ m ∈ range (q + q + 1), sZ m F * sZ (q + q) ((sH ^ 2) ^ m) =
        sZ q F := by
      rw [sum_eq_single q]
      · rw [← pow_mul, vN, if_pos (by omega), mul_one]
      · intro m _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    rw [kK, hY, add_sub_right_comm]; apply dvd_add
    · set c := sZ q F; rcases Int.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨2 * t ^ 2 - t, by rw [ht]; ring⟩
      · exact ⟨2 * t ^ 2 + t, by rw [ht]; ring⟩
    · exact f5 0
  · have kK : ∑ i ∈ (range (2 * q + 1 + 1)).filter (fun i => 2 * i = 2 * q + 1),
        sZ i F * sZ (2 * q + 1 - i) F = 0 := by
      apply r5; intro i hi; simp only [mem_filter] at hi; omega
    have hY : ∑ m ∈ range (2 * q + 1 + 1), sZ m F *
          sZ (2 * q + 1) ((sH ^ 2) ^ m) = 0 := by
      apply r5; intro m _; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
    rw [kK, zero_add, hY, sub_zero]; exact f5 0
private theorem qV (F : PS) : q6 2 (F ^ 4) (sB (sH ^ 4) F) := by
  have kO : sZ 0 (sH ^ 2) = 0 := qE
      (by simp only [vO, rD, ↓reduceIte]) (by omega)
  have h1 : q6 2 (F ^ 4) ((sB (sH ^ 2) F) ^ 2) := by
    rw [show F ^ 4 = (F ^ 2) ^ 2 by ring]; exact qL (qb F) 2
  have h2 : q6 2 ((sB (sH ^ 2) F) ^ 2)
      (sB (sH ^ 2) (sB (sH ^ 2) F)) :=
    qb _
  have h3 : sB (sH ^ 2)
      (sB (sH ^ 2) F) = sB (sH ^ 4) F := by
    rw [sC (q9 kO) (q9 kO), sP (q9 kO), sX (q9 kO)]; rw [← pow_mul]
  rw [h3] at h2; exact qC h1 h2
private theorem pu {U V : PS} (h : q6 2 U V) :
    q6 8 (U ^ 4) (V ^ 4) := by
  set D := U - V; have hU : U = V + D := by simp only [D, add_sub_cancel]
  have hD : q6 2 D 0 := fun k => by rw [sub_zero]; exact h k
  have g9 : q6 4 (D ^ 2) 0 := by
    rw [sq, show (4 : ℤ) = 2 * 2 from rfl]; exact zD hD hD
  have f4 : q6 8 (D ^ 3) 0 := by
    rw [show D ^ 3 = D ^ 2 * D by ring, show (8 : ℤ) = 4 * 2 from rfl]; exact zD g9 hD
  have f5 : q6 8 (D ^ 4) 0 := zM (n := 16) ⟨2, rfl⟩ (by
      rw [show D ^ 4 = D ^ 2 * D ^ 2 by ring, show (16 : ℤ) = 4 * 4 from rfl]; exact zD g9 g9)
  intro k
  have hV : U ^ 4 - V ^ 4 = 4 * (V ^ 3 * D) + 6 * (V ^ 2 * D ^ 2) + 4 * (V * D ^ 3) + D ^ 4 := by
    rw [hU]; ring
  rw [hV, vT, vT, vT]
  have hC : ∀ c : ℤ, ∀ P : PS, sZ k (uH c * P) = c * sZ k P := fun c P => vM k P c
  have h4 : (4 : PS) = uH 4 := (t8 4).symm; have h6 : (6 : PS) = uH 6 := (t8 6).symm
  refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
  · rw [h4, hC, vL]
    have hd : (2 : ℤ) ∣ ∑ p ∈ antidiagonal k, sZ p.1 (V ^ 3) * sZ p.2 D :=
      dvd_sum fun p _ => uV (by simpa only [sub_zero] using hD p.2) _
    rcases hd with ⟨t, ht⟩; exact ⟨t, by rw [ht]; ring⟩
  · rw [h6, hC, vL]
    have hd : (4 : ℤ) ∣ ∑ p ∈ antidiagonal k, sZ p.1 (V ^ 2) * sZ p.2 (D ^ 2) :=
      dvd_sum fun p _ => uV (by simpa only [sub_zero] using g9 p.2) _
    rcases hd with ⟨t, ht⟩; exact ⟨3 * t, by rw [ht]; ring⟩
  · rw [h4, hC, vL]; exact uV
      (dvd_sum fun p _ => uV (by simpa only [sub_zero] using f4 p.2) _) 4
  · simpa only [sub_zero] using f5 k
private theorem qq : q6 2 evenLiftSeries (sH + sH ^ 4) := by
  have g9 : sZ 0 (sH ^ 4) = 0 := qE
      (by simp only [vO, rD, ↓reduceIte]) (by omega)
  have f4 : q6 2 (sB (sH ^ 4) halfTheta)
      (sY fun k => ∑ m ∈ rI 1 k, if 4 * m ^ 2 = k then (1 : ℤ) else 0) := by
    intro k; rw [vS, qB g9, vK]; by_cases hk4 : ∃ m : ℕ, 1 ≤ m ∧ 4 * m ^ 2 = k
    · rcases hk4 with ⟨m, j9, rfl⟩; have hl : ∑ j ∈ range (4 * m ^ 2 + 1), sZ j halfTheta *
            sZ (4 * m ^ 2) ((sH ^ 4) ^ j) =
          (-1 : ℤ) ^ (m - 1) := by
        rw [sum_eq_single (m ^ 2)]
        · rw [← pow_mul, vN, qX m j9]; simp only [↓reduceIte, mul_one]
        · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
        · intro hE; exact absurd (r1.mpr (by have := s5 m; omega)) hE
      have hr : ∑ j ∈ rI 1 (4 * m ^ 2), (if 4 * j ^ 2 = 4 * m ^ 2 then (1 : ℤ) else 0) = 1 := by
        rw [sum_eq_single m]
        · simp only [↓reduceIte]
        · intro j _ j1
          simp only [show 4 * j ^ 2 ≠ 4 * m ^ 2 from fun h => j1 (s6 (by omega)), ↓reduceIte]
        · intro hE; exact absurd (r2.mpr ⟨j9, by have := s5 m; omega⟩) hE
      rw [hl, hr]; rcases rG (m - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, (Nat.two_mul t).symm, pow_mul, sK, one_pow]; exact ⟨0, rfl⟩
      · rw [ht, pow_add, pow_one, pow_mul, sK, one_pow]; exact ⟨-1, rfl⟩
    · have hl : ∑ j ∈ range (k + 1), sZ j halfTheta * sZ k ((sH ^ 4) ^ j) = 0 := by
        apply r5; intro j _; rw [← pow_mul, vN]; split_ifs with h4j
        · subst h4j
          rw [qs (fun m hm j6 => hk4 ⟨m, hm, by rw [j6]⟩), mul_one]
        · rw [mul_zero]
      have hr : ∑ j ∈ rI 1 k, (if 4 * j ^ 2 = k then (1 : ℤ) else 0) = 0 := by
        apply r5; intro j hj; rw [r2] at hj
        simp only [show 4 * j ^ 2 ≠ k from fun h => hk4 ⟨j, hj.1, h⟩, ↓reduceIte]
      rw [hl, hr, sub_zero]; exact dvd_zero 2
  have f5 : q6 2 oddSquareTheta (halfTheta + halfTheta ^ 4) := by
    have j3 : oddSquareTheta = halfTheta +
        sY fun k => ∑ m ∈ rI 1 k, if 4 * m ^ 2 = k then (1 : ℤ) else 0 := by
      rw [ph]; ring
    rw [j3]; exact ql (qF 2 halfTheta)
      (qC (qH f4) (qH (qV halfTheta)))
  have ga : sZ 0 halfThetaRev = 0 := qJ; have gb : HasSubst halfThetaRev := q9 ga
  intro k; have hH : q6 2 (sB halfThetaRev oddSquareTheta)
      (sB halfThetaRev (halfTheta + halfTheta ^ 4)) := by
    intro r; rw [vS, qB ga, qB ga, ← sum_sub_distrib]
    exact dvd_sum fun j _ => by rw [← sub_mul, ← vS]; exact uW (f5 j) _
  rw [pP, sA gb, sP gb, sT] at hH; exact hH k
private theorem zC (a e k : ℕ) : sZ k ((sH + sH ^ 4 : PS) ^ e) =
      ∑ j ∈ range (e + 1), if e + 3 * j = k then (choose e j : ℤ) else 0 := by
  let _ := a; have j5 : (sH + sH ^ 4 : PS) ^ e = ∑ j ∈ range (e + 1),
        uH (choose e j : ℤ) * sH ^ (e + 3 * j) := by
    rw [add_comm, add_pow]; apply r4; intro j hj; rw [r1] at hj
    rw [← pow_mul, ← pow_add, show 4 * j + (e - j) = e + 3 * j by omega,
      show (choose e j : PS) = uH (choose e j : ℤ) from (t7 _).symm]
    ring
  rw [j5, sE]; apply r4; intro j _; rw [vM, vN]
  split_ifs with h1 h2
  · ring
  · omega
  · omega
  · ring
private theorem z0 : ∀ n k : ℕ, choose (2 * n) (2 * k) % 2 = choose n k % 2 ∧
        choose (2 * n) (2 * k + 1) % 2 = 0 ∧ choose (2 * n + 1) (2 * k) % 2 = choose n k % 2 ∧
        choose (2 * n + 1) (2 * k + 1) % 2 = choose n k % 2
  | 0, 0 => by
    simp only [mul_zero, zero_add, choose_self, choose_zero_right, Nat.choose_zero_succ, and_self]
  | 0, k + 1 => by
    simp only [mul_zero, zero_add, Nat.choose_zero_succ,
      choose_eq_zero_of_lt (by omega : 0 < 2 * (k + 1)),
      choose_eq_zero_of_lt (by omega : 1 < 2 * (k + 1)),
      choose_eq_zero_of_lt (by omega : 1 < 2 * (k + 1) + 1), and_self]
  | n + 1, 0 => by
    refine ⟨by simp only [mul_zero, choose_zero_right], ?_,
      by simp only [mul_zero, choose_zero_right], ?_⟩
    · rw [mul_zero, zero_add, choose_one_right]; omega
    · rw [mul_zero, zero_add, choose_one_right, choose_zero_right]; omega
  | n + 1, k + 1 => by
    have h0 := z0 n k; have h1 := z0 n (k + 1)
    have hev_ev : choose (2 * (n + 1)) (2 * (k + 1)) % 2 = choose (n + 1) (k + 1) % 2 := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        choose_succ_succ, add_mod, h0.2.2.2,
        show (2 * k + 1).succ = 2 * (k + 1) by omega, h1.2.2.1, ← add_mod, ← choose_succ_succ]
    have f4 : choose (2 * (n + 1)) (2 * (k + 1) + 1) % 2 = 0 := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by omega,
        choose_succ_succ, add_mod, h1.2.2.1, h1.2.2.2]
      omega
    have f6 : choose (2 * (n + 1) + 1) (2 * (k + 1)) % 2 = choose (n + 1) (k + 1) % 2 := by
      have f5 : choose (2 * (n + 1)) (2 * k + 1) % 2 = 0 := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          choose_succ_succ, add_mod, h0.2.2.1, h0.2.2.2]
        omega
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        choose_succ_succ, add_mod, f5, zero_add, mod_mod,
        show (2 * k + 1).succ = 2 * (k + 1) by omega, hev_ev]
    have f7 : choose (2 * (n + 1) + 1) (2 * (k + 1) + 1) % 2 = choose (n + 1) (k + 1) % 2 := by
      rw [choose_succ_succ, add_mod, hev_ev, f4, add_zero, mod_mod]
    exact ⟨hev_ev, f4, f6, f7⟩
private theorem pY (n k : ℕ) : choose (2 * n) (2 * k) % 2 = choose n k % 2 :=
  (z0 n k).1
private theorem pZ (n k : ℕ) : choose (2 * n) (2 * k + 1) % 2 = 0 := (z0 n k).2.1
private theorem qZ (n k : ℕ) : choose (2 * n + 1) (2 * k) % 2 = choose n k % 2 :=
  (z0 n k).2.2.1
private theorem qt (n k : ℕ) : choose (2 * n + 1) (2 * k + 1) % 2 = choose n k % 2 :=
  (z0 n k).2.2.2
private theorem pN (n k : ℕ) (hn : 1 ≤ n) :
    (k + 1) * choose n (k + 1) = n * choose (n - 1) k := by
  have h := (Nat.add_one_mul_choose_eq (n - 1) k).symm
  rw [show n - 1 + 1 = n by omega, mul_comm] at h; exact h
private theorem pT {a b c d : ℕ} (ha : a % 2 = 1) (hc : c % 2 = 1)
    (h : a * b = c * d) : b % 2 = d % 2 := by
  have hm := congr_arg (· % 2) h
  rw [mul_mod, ha, one_mul, mod_mod, mul_mod c d, hc, one_mul, mod_mod] at hm; exact hm
private theorem qe : ∀ (e n k : ℕ), choose (2 ^ e * n) (2 ^ e * k) % 2 = choose n k % 2
  | 0, n, k => by simp only [pow_zero, one_mul]
  | e + 1, n, k => by rw [pow_succ', mul_assoc, mul_assoc, pY, qe e]
private theorem z5 : ∀ (e n j : ℕ), j % 2 ^ e ≠ 0 → choose (2 ^ e * n) j % 2 = 0
  | 0, _, _, hj => absurd (Nat.mod_one _) hj
  | e + 1, n, j, hj => by
    rw [pow_succ', mul_assoc]; rcases rG j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [(Nat.two_mul k).symm, pY]; refine z5 e n k (fun jD => hj ?_)
      rcases dvd_of_mod_eq_zero jD with ⟨q, hq⟩
      rw [(Nat.two_mul k).symm, hq, pow_succ', ← mul_assoc]; exact Nat.mul_mod_right _ _
    · exact pZ _ k
private theorem qr {e a b : ℕ} (hb : b % 2 = 1)
    (h : 2 ^ e ∣ b * a) : 2 ^ e ∣ a := by
  have f4 : Nat.Coprime (2 ^ e) b :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).pow_left e
  exact f4.dvd_of_dvd_mul_left h
private theorem qR {e n j : ℕ} (hn : 2 ^ e ∣ n) (hj : 1 ≤ j) :
    ∀ {f : ℕ}, f ≤ e → ¬(2 ^ (e - f + 1) ∣ j) → 2 ^ f ∣ choose n j := by
  intro f e0 hnj; have j4 : j * choose n j = n * choose (n - 1) (j - 1) := by
    by_cases hn0 : n = 0
    · subst hn0
      rw [choose_eq_zero_of_lt (by omega : 0 < j), mul_zero, zero_mul]
    · simpa only [show j - 1 + 1 = j by omega] using pN n (j - 1) (by omega)
  have f5 : ∃ t : ℕ, t ≤ e - f ∧ 2 ^ t ∣ j ∧ (j / 2 ^ t) % 2 = 1 := by
    suffices ∀ M : ℕ, ¬(2 ^ (M + 1) ∣ j) → ∃ t ≤ M, 2 ^ t ∣ j ∧ (j / 2 ^ t) % 2 = 1 from
      this (e - f) hnj
    intro M; induction M with
    | zero =>
      intro hnd; exact ⟨0, le_rfl, one_dvd j, by simp only [pow_zero, Nat.div_one] at hnd ⊢; omega⟩
    | succ M' ih =>
      intro hnd; by_cases hM : 2 ^ (M' + 1) ∣ j
      · refine ⟨M' + 1, le_rfl, hM, ?_⟩; rcases hM with ⟨q, hq⟩
        have g9 : 0 < 2 ^ (M' + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
        rw [hq, mul_div_cancel_left q g9]; by_contra f6; have hq2 : 2 ∣ q := by omega
        rcases hq2 with ⟨u, rfl⟩; exact hnd ⟨u, by rw [hq, pow_succ]; ring⟩
      · rcases ih hM with ⟨t, ht, hd, ho⟩; exact ⟨t, by omega, hd, ho⟩
  rcases f5 with ⟨t, hte, htd, hto⟩; rcases htd with ⟨q, hq⟩
  have g9 : 0 < 2 ^ t := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  rw [hq, mul_div_cancel_left q g9] at hto; rcases hn with ⟨u, hu⟩
  have hX : 2 ^ e = 2 ^ t * 2 ^ (e - t) := by rw [← pow_add, show t + (e - t) = e by omega]
  have f4 : q * choose n j = 2 ^ (e - t) * (u * choose (n - 1) (j - 1)) := by
    apply eq_of_mul_eq_mul_left g9
    trans j * choose n j
    · rw [hq]; ring
    trans n * choose (n - 1) (j - 1)
    · exact j4
    · rw [hu, hX]; ring
  have hdvd : 2 ^ (e - t) ∣ choose n j := qr hto ⟨u * choose (n - 1) (j - 1), f4⟩
  exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : f ≤ e - t)) hdvd
private theorem qT (m j : ℕ) : (j % 2 = 1 → 8 ∣ choose (8 * m) j) ∧
      (j % 4 = 2 → 4 ∣ choose (8 * m) j) ∧ (j % 8 = 4 → 2 ∣ choose (8 * m) j) := by
  have hn : 2 ^ 3 ∣ 8 * m := ⟨m, by ring⟩; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact qR hn (by omega) (f := 3) (by omega) (fun ⟨t, ht⟩ => by omega)
  · exact qR hn (by omega) (f := 2) (by omega) (fun ⟨t, ht⟩ => by omega)
  · exact qR hn (by omega) (f := 1) (by omega) (fun ⟨t, ht⟩ => by omega)
private theorem qd (m j : ℕ) : (j % 2 = 1 → 16 ∣ choose (16 * m) j) ∧
      (j % 4 = 2 → 8 ∣ choose (16 * m) j) ∧ (j % 8 = 4 → 4 ∣ choose (16 * m) j) ∧
      (j % 16 = 8 → 2 ∣ choose (16 * m) j) := by
  have hn : 2 ^ 4 ∣ 16 * m := ⟨m, by ring⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact qR hn (by omega) (f := 4) (by omega) (fun ⟨t, ht⟩ => by omega)
  · exact qR hn (by omega) (f := 3) (by omega) (fun ⟨t, ht⟩ => by omega)
  · exact qR hn (by omega) (f := 2) (by omega) (fun ⟨t, ht⟩ => by omega)
  · exact qR hn (by omega) (f := 1) (by omega) (fun ⟨t, ht⟩ => by omega)
private theorem qm (m j : ℕ) : (j % 2 = 1 → 4 ∣ choose (4 * m) j) ∧
      (j % 4 = 2 → 2 ∣ choose (4 * m) j) := by
  have hn : 2 ^ 2 ∣ 4 * m := ⟨m, by ring⟩; refine ⟨fun h => ?_, fun h => ?_⟩
  · exact qR hn (by omega) (f := 2) (by omega) (fun ⟨t, ht⟩ => by omega)
  · exact qR hn (by omega) (f := 1) (by omega) (fun ⟨t, ht⟩ => by omega)
private theorem v5 (T k d f2 : ℕ) (hk : 4 ≤ k) (hd16 : d ∣ 16) (hd6 : d ∣ 6 * 2 ^ f2)
    (hf2 : 2 ^ f2 ∣ choose (32 * T) (k - 2))
    (hcs : k % 8 = 6 ∨ k % 16 = 10 ∨ (d = 4 ∧ k % 16 = 8)) : d ∣ choose (32 * T + 4) k := by
  have jN : ∀ (j f : ℕ), 1 ≤ j → f ≤ 5 → j % 2 ^ (5 - f + 1) ≠ 0 → 2 ^ f ∣ choose (32 * T) j :=
    fun j f hj hf hm => qR (e := 5) ⟨T, by ring⟩ hj hf fun ⟨z, hz⟩ =>
      hm (by rw [hz, Nat.mul_mod_right])
  have gc : choose (32 * T + 4) k = choose (32 * T) k + 4 * choose (32 * T) (k - 1) +
      6 * choose (32 * T) (k - 2) + 4 * choose (32 * T) (k - 3) + choose (32 * T) (k - 4) := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 4 := ⟨k - 4, by omega⟩
    simp only [choose_succ_succ, show r + 4 - 1 = r + 3 by omega,
      show r + 4 - 2 = r + 2 by omega, show r + 4 - 3 = r + 1 by omega, vE]; ring
  have fb : ∀ m : ℕ, 1 ≤ m → (m % 8 = 2 ∨ m % 8 = 6 ∨ (d = 4 ∧ m % 16 = 4) ∨
      (d = 4 ∧ m % 16 = 8)) → d ∣ choose (32 * T) m := fun m hm hc => by
    rcases hc with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact dvd_trans hd16 (jN m 4 hm (y6 rfl) (by change m % 4 ≠ 0; omega))
    · exact dvd_trans hd16 (jN m 4 hm (y6 rfl) (by change m % 4 ≠ 0; omega))
    · exact jN m 2 hm (y6 rfl) (by change m % 16 ≠ 0; omega)
    · exact jN m 2 hm (y6 rfl) (by change m % 16 ≠ 0; omega)
  have fc : ∀ i : ℕ, 1 ≤ i → i % 2 = 1 → d ∣ 4 * choose (32 * T) i := fun i hi ho =>
    dvd_trans hd16 (dvd_trans ⟨4, rfl⟩
      (Nat.mul_dvd_mul_left 4 (jN i 4 hi (y6 rfl) (by change i % 4 ≠ 0; omega))))
  rw [gc]; exact dvd_add (dvd_add (dvd_add (dvd_add
    (fb k (by omega) (by clear * - hcs; rcases hcs with h | h | ⟨rfl, h⟩ <;> omega))
    (fc (k - 1) (by omega) (by omega))) (dvd_trans hd6 (Nat.mul_dvd_mul_left 6 hf2)))
    (fc (k - 3) (by omega) (by omega)))
    (fb (k - 4) (by omega) (by clear * - hk hcs; rcases hcs with h | h | ⟨rfl, h⟩ <;> omega))
private theorem v6 (r : ℕ) (hr : r < 16) : let d := (4 + 3 * r) % 16
    (d = 12 → r = 8) ∧ (d = 10 → r = 2) ∧ (d = 7 → r = 1) ∧ (d = 13 → r = 3) ∧
    (d ≠ 0 → d ≠ 4 → d ≠ 7 → d ≠ 8 → d ≠ 10 → d ≠ 12 → d ≠ 13 →
      r % 4 ≠ 1 → r % 4 ≠ 3 → r % 8 ≠ 6 → r = 10) := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => dsimp only; omega
  | _ + 16 => omega
private theorem pX (T j : ℕ) : let M := 32 * T + 4
    let d := (4 + 3 * j) % 16
    (d ∈ rR → 8 ∣ choose M j) ∧ (d = 12 → 4 ∣ choose M j) ∧
      (d = 10 → choose M j % 4 = if j % 32 = 2 then 2 * (choose T (j / 32) % 2) else 0) ∧
      (d = 7 → choose M j % 8 = if j % 32 = 1 then 4 * (choose T (j / 32) % 2) else 0) ∧
      (d = 13 → choose M j % 8 = if j % 32 = 3 then 4 * (choose T (j / 32) % 2) else 0) := by
  intro M d; have hM : M = 4 * (8 * T + 1) := by omega
  have f4 : M - 1 = 2 * (16 * T + 1) + 1 := by omega
  have ff : ∀ q : ℕ, choose (M - 1) (4 * q) % 2 =
        if q % 8 = 0 then choose T (q / 8) % 2 else 0 := by
    intro q; rw [f4, show 4 * q = 2 * (2 * q) by omega, qZ,
      show 16 * T + 1 = 2 * (8 * T) + 1 by omega, qZ, show 8 * T = 2 ^ 3 * T by ring]
    by_cases kA : q % 8 = 0
    · simp only [kA, ↓reduceIte]; have fg : q = 2 ^ 3 * (q / 8) := by omega
      conv_lhs => rw [fg]
      exact qe 3 T (q / 8)
    · simp only [kA, ↓reduceIte]; exact z5 3 T q kA
  have go : ∀ a q : ℕ, a = 0 ∨ a = 2 →
      (choose (M - 1) (4 * q + a) % 2 = if q % 8 = 0 then choose T (q / 8) % 2 else 0) →
      choose M (4 * q + a + 1) % 8 = if q % 8 = 0 then 4 * (choose T (q / 8) % 2) else 0 := by
    intro a q ha hc; have j4 : (4 * q + a + 1) * choose M (4 * q + a + 1) =
        4 * ((8 * T + 1) * choose (M - 1) (4 * q + a)) := by
      have h := pN ((M - 1) + 1) (4 * q + a) (by omega); rw [show M - 1 + 1 = M by omega] at h
      rw [h, hM]; ring
    have h4 : 4 ∣ choose M (4 * q + a + 1) := qr (e := 2) (by omega) ⟨_, j4⟩
    rcases h4 with ⟨u, hu⟩
    have jE : (4 * q + a + 1) * u = (8 * T + 1) * choose (M - 1) (4 * q + a) :=
      eq_of_mul_eq_mul_left (y6 rfl : 0 < 4) (by rw [← mul_left_comm, ← hu, j4])
    rw [hu, show (4 * u) % 8 = 4 * (u % 2) by omega, pT (by omega) (by omega) jE, hc]
    split_ifs <;> omega
  have ga : ∀ q : ℕ, choose M (4 * q + 1) % 8 =
      if q % 8 = 0 then 4 * (choose T (q / 8) % 2) else 0 := fun q => go 0 q (Or.inl rfl) (ff q)
  have fd : ∀ q : ℕ, choose M (4 * q + 3) % 8 =
      if q % 8 = 0 then 4 * (choose T (q / 8) % 2) else 0 := fun q => go 2 q (Or.inr rfl) (by
      rw [f4, show 4 * q + 2 = 2 * (2 * q + 1) by omega, qZ,
        show 16 * T + 1 = 2 * (8 * T) + 1 by omega, qt, show 8 * T = 2 ^ 3 * T by ring]
      by_cases kA : q % 8 = 0
      · simp only [kA, ↓reduceIte]; have fg : q = 2 ^ 3 * (q / 8) := by omega
        conv_lhs => rw [fg]
        exact qe 3 T (q / 8)
      · simp only [kA, ↓reduceIte]; exact z5 3 T q kA)
  have f8 : ∀ q : ℕ, choose M (4 * q + 2) % 4 =
        if q % 8 = 0 then 2 * (choose T (q / 8) % 2) else 0 := by
    intro q; have j4 : (2 * q + 1) * choose M (4 * q + 2) =
        2 * ((8 * T + 1) * choose (M - 1) (4 * q + 1)) := by
      have h := pN M (4 * q + 1) (by omega); exact eq_of_mul_eq_mul_left (y6 rfl : 0 < 2) (by
        trans (4 * q + 1 + 1) * choose M (4 * q + 1 + 1)
        · ring
        trans M * choose (M - 1) (4 * q + 1)
        · exact h
        · rw [hM]; ring)
    have h2 : 2 ∣ choose M (4 * q + 2) := qr (e := 1) (by omega) ⟨_, j4⟩; rcases h2 with ⟨u, hu⟩
    have jE : (2 * q + 1) * u = (8 * T + 1) * choose (M - 1) (4 * q + 1) :=
      eq_of_mul_eq_mul_left (y6 rfl : 0 < 2) (by rw [← mul_left_comm, ← hu, j4])
    have fh : u % 2 = choose (M - 1) (4 * q + 1) % 2 := pT (by omega) (by omega) jE
    have j2 : choose (M - 1) (4 * q + 1) % 2 =
        if q % 8 = 0 then choose T (q / 8) % 2 else 0 := by
      rw [f4, show 4 * q + 1 = 2 * (2 * q) + 1 by omega, qt,
        show 16 * T + 1 = 2 * (8 * T) + 1 by omega, qZ, show 8 * T = 2 ^ 3 * T by ring]
      by_cases kA : q % 8 = 0
      · simp only [kA, ↓reduceIte]; have fg : q = 2 ^ 3 * (q / 8) := by omega
        conv_lhs => rw [fg]
        exact qe 3 T (q / 8)
      · simp only [kA, ↓reduceIte]; exact z5 3 T q kA
    rw [hu, show (2 * u) % 4 = 2 * (u % 2) by omega, fh, j2]; split_ifs <;> omega
  have f9 : ∀ s : ℕ, 8 ∣ choose M (8 * s + 6) := fun s =>
    v5 T _ 8 3 (by omega) ⟨2, rfl⟩ ⟨6, rfl⟩
      (qR (e := 5) ⟨T, by ring⟩ (by omega) (f := 3) (y6 rfl) fun ⟨z, hz⟩ => by omega)
      (Or.inl (by omega))
  have f7 : ∀ s : ℕ, s % 4 = 2 → 8 ∣ choose M (4 * s + 2) := fun s hs =>
    v5 T _ 8 2 (by omega) ⟨2, rfl⟩ ⟨3, rfl⟩
      (qR (e := 5) ⟨T, by ring⟩ (by omega) (f := 2) (y6 rfl) fun ⟨z, hz⟩ => by omega)
      (Or.inr (Or.inl (by omega)))
  have fa : ∀ a : ℕ, 4 ∣ choose M (16 * a + 8) := fun a =>
    v5 T _ 4 2 (by omega) ⟨4, rfl⟩ ⟨6, rfl⟩
      (qR (e := 5) ⟨T, by ring⟩ (by omega) (f := 2) (y6 rfl) fun ⟨z, hz⟩ => by omega)
      (Or.inr (Or.inr ⟨rfl, by omega⟩))
  have hfb := v6 (j % 16) (by omega)
  have hdq : (4 + 3 * (j % 16)) % 16 = d := by dsimp only [d]; omega
  dsimp only at hfb; rw [hdq] at hfb
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · have hn : d ≠ 0 ∧ d ≠ 4 ∧ d ≠ 7 ∧ d ≠ 8 ∧ d ≠ 10 ∧ d ≠ 12 ∧ d ≠ 13 := by
      simp only [rV] at hd
      rcases hd with h | h | h | h | h | h | h | h | h <;>
        (rw [h]; exact ⟨y9 rfl, y9 rfl, y9 rfl, y9 rfl, y9 rfl, y9 rfl, y9 rfl⟩)
    by_cases h1 : j % 4 = 1
    · obtain ⟨q, rfl⟩ : ∃ q, j = 4 * q + 1 := ⟨j / 4, by omega⟩; have kA : q % 8 ≠ 0 := by omega
      have hm := ga q; simp only [kA, ↓reduceIte] at hm; exact dvd_of_mod_eq_zero hm
    · by_cases h3 : j % 4 = 3
      · obtain ⟨q, rfl⟩ : ∃ q, j = 4 * q + 3 := ⟨j / 4, by omega⟩; have kA : q % 8 ≠ 0 := by omega
        have hm := fd q; simp only [kA, ↓reduceIte] at hm; exact dvd_of_mod_eq_zero hm
      · by_cases h6 : j % 8 = 6
        · obtain ⟨s, rfl⟩ : ∃ s, j = 8 * s + 6 := ⟨j / 8, by omega⟩; exact f9 s
        · have h10 : j % 16 = 10 := hfb.2.2.2.2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1
            hn.2.2.2.2.2.1 hn.2.2.2.2.2.2 (by omega) (by omega) (by omega)
          obtain ⟨a, rfl⟩ : ∃ a, j = 4 * (4 * a + 2) + 2 := ⟨j / 16, by omega⟩
          exact f7 (4 * a + 2) (by omega)
  · have fb : j % 16 = 8 := hfb.1 hd
    obtain ⟨a, rfl⟩ : ∃ a, j = 16 * a + 8 := ⟨j / 16, by omega⟩; exact fa a
  · have fb : j % 16 = 2 := hfb.2.1 hd
    obtain ⟨q, rfl⟩ : ∃ q, j = 4 * q + 2 := ⟨j / 4, by omega⟩; rw [f8 q]
    have hh : (4 * q + 2) % 32 = 2 ↔ q % 8 = 0 := by omega
    have g9 : (4 * q + 2) / 32 = q / 8 := (by omega); simp only [hh, g9]
  · have fb : j % 16 = 1 := hfb.2.2.1 hd
    obtain ⟨q, rfl⟩ : ∃ q, j = 4 * q + 1 := ⟨j / 4, by omega⟩; rw [ga q]
    have hh : (4 * q + 1) % 32 = 1 ↔ q % 8 = 0 := by omega
    have g9 : (4 * q + 1) / 32 = q / 8 := (by omega); simp only [hh, g9]
  · have fb : j % 16 = 3 := hfb.2.2.2.1 hd
    obtain ⟨q, rfl⟩ : ∃ q, j = 4 * q + 3 := ⟨j / 4, by omega⟩; rw [fd q]
    have hh : (4 * q + 3) % 32 = 3 ↔ q % 8 = 0 := by omega
    have g9 : (4 * q + 3) / 32 = q / 8 := (by omega); simp only [hh, g9]
private noncomputable def qP : PS := sY fun m => halfThetaRevCoeff (8 * m + 1) % 2
private noncomputable def qD : PS := (sH + sH ^ 4) * sB (sH ^ 8) qP
private theorem qi : sZ 0 qD = 0 := by
  rw [qD, vL, rA, sum_singleton, vT,
    vO, if_neg rD, @rW 4 rfl, add_zero, zero_mul]
private theorem tC (G8 : PS) (hG8 : G8 = sY fun m => ∑ j ∈ range (m + 1),
      if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j) else 0)
    (fg : ∀ m, q6 2 ((sH + sH ^ 4 : PS) ^ (8 * m + 1)) ((sH + sH ^ 4) * (sH ^ 8 + sH ^ 32) ^ m)) :
    q6 2 (sB (sH + sH ^ 4) oddSquareRev) ((sH + sH ^ 4) * sB (sH ^ 8) G8) := by
  have jO : sZ 0 (sH ^ 8) = 0 := rW rfl
  have k8 : sZ 0 (sH + sH ^ 4 : PS) = 0 := by
    rw [vT, vO, if_neg rD, @rW 4 rfl, add_zero]
  have j3 : (sH + sH ^ 4) * sB (sH ^ 8) G8 = sY fun k =>
        ∑ m ∈ range (k + 1), oddSquareRevCoeff m * sZ k
            ((sH + sH ^ 4) * (sH ^ 8 + sH ^ 32) ^ m) := by
    have fa : ∀ (r q : ℕ), sZ (8 * q)
          ((sH ^ 8 + sH ^ 32 : PS) ^ r) =
          if r ≤ q ∧ (q - r) % 3 = 0 then (choose r ((q - r) / 3) : ℤ) else 0 := by
      intro r q; have hb : (sH ^ 8 + sH ^ 32 : PS) ^ r = ∑ j ∈ range (r + 1),
            uH (choose r j : ℤ) * sH ^ (8 * (r + 3 * j)) := by
        rw [add_comm, add_pow]; apply r4; intro j hj; rw [r1] at hj
        rw [← pow_mul, ← pow_mul, ← pow_add, show 32 * j + 8 * (r - j) = 8 * (r + 3 * j) by omega,
          show (choose r j : PS) = uH (choose r j : ℤ) from (t7 _).symm]
        ring
      rw [hb, sE]; by_cases hcond : r ≤ q ∧ (q - r) % 3 = 0
      · simp only [hcond, and_self, ↓reduceIte]; by_cases ff : (q - r) / 3 ≤ r
        · rw [sum_eq_single ((q - r) / 3)]
          · rw [vM, vN, if_pos (by omega), mul_one]
          · intro j _ j1; rw [vM, vN, if_neg (by omega), mul_zero]
          · intro hE; exact absurd (r1.mpr (by omega)) hE
        · rw [choose_eq_zero_of_lt (by omega), Nat.cast_zero]; apply r5; intro j hj
          rw [r1] at hj; rw [vM, vN, if_neg (by omega), mul_zero]
      · simp only [hcond, ↓reduceIte]; apply r5; intro j _
        rw [vM, vN, if_neg (by omega), mul_zero]
    have fb : ∀ (r s : ℕ), s % 8 ≠ 0 → sZ s
          ((sH ^ 8 + sH ^ 32 : PS) ^ r) = 0 := by
      intro r s hs; have hb : (sH ^ 8 + sH ^ 32 : PS) ^ r = ∑ j ∈ range (r + 1),
            uH (choose r j : ℤ) * sH ^ (8 * (r + 3 * j)) := by
        rw [add_comm, add_pow]; apply r4; intro j hj; rw [r1] at hj
        rw [← pow_mul, ← pow_mul, ← pow_add, show 32 * j + 8 * (r - j) = 8 * (r + 3 * j) by omega,
          show (choose r j : PS) = uH (choose r j : ℤ) from (t7 _).symm]
        ring
      rw [hb, sE]; apply r5; intro j _
      rw [vM, vN, if_neg (by omega), mul_zero]
    have f6 : ∀ (s K : ℕ), s ≤ K → sZ s (sB (sH ^ 8) G8) =
          ∑ r ∈ range (K + 1), oddSquareRevCoeff r * sZ s
              ((sH ^ 8 + sH ^ 32 : PS) ^ r) := by
      intro s K hsK; rw [qB jO]; by_cases hs8 : s % 8 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, s = 8 * q := ⟨s / 8, by omega⟩; rw [sum_eq_single q]
        · rw [← pow_mul, vN, if_pos rfl, mul_one]; simp only [hG8, vK]
          simp_rw [fa]
          have hH : range (q + 1) ⊆ range (K + 1) := range_subset_range.mpr (by omega)
          rw [← sum_subset hH]
          · symm; have fc : ∑ r ∈ range (q + 1), oddSquareRevCoeff r *
                (if r ≤ q ∧ (q - r) % 3 = 0 then (choose r ((q - r) / 3) : ℤ) else 0) =
                ∑ r ∈ (range (q + 1)).filter (fun r => (q - r) % 3 = 0),
                  (choose r ((q - r) / 3) : ℤ) * oddSquareRevCoeff r := by
              rw [sum_filter]; apply r4; intro r hr; rw [r1] at hr
              by_cases h1 : (q - r) % 3 = 0
              · simp only [show r ≤ q by omega, h1, and_self, ↓reduceIte]; ring
              · simp only [h1, and_false, ↓reduceIte, mul_zero]
            have fd : ∑ j ∈ range (q + 1),
                (if 3 * j ≤ q then (choose (q - 3 * j) j : ℤ) * oddSquareRevCoeff (q - 3 * j)
                 else 0) =
                ∑ j ∈ (range (q + 1)).filter (fun j => 3 * j ≤ q),
                  (choose (q - 3 * j) j : ℤ) * oddSquareRevCoeff (q - 3 * j) := by
              rw [sum_filter]
            rw [fc, fd]; apply sum_bij (fun r _ => (q - r) / 3)
            · intro r hr; simp only [mem_filter, r1] at hr ⊢; omega
            · intro a ha b hb jN; simp only [mem_filter, r1] at ha hb; omega
            · intro j hj; simp only [mem_filter, r1] at hj
              exact ⟨q - 3 * j, by simp only [mem_filter, r1]; omega, by omega⟩
            · intro r hr; simp only [mem_filter, r1] at hr
              rw [show q - 3 * ((q - r) / 3) = r by omega]
          · intro r _ hrq; rw [r1] at hrq
            simp only [show ¬(r ≤ q) by omega, false_and, ↓reduceIte, mul_zero]
        · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
        · intro hE; exact absurd (r1.mpr (by omega)) hE
      · rw [r5, r5]
        · intro r _; rw [fb r s hs8, mul_zero]
        · intro j _; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
    apply sQ; intro k; rw [vK, vL]
    have gc : ∀ p ∈ antidiagonal k, sZ p.1 (sH + sH ^ 4 : PS) * sZ p.2 (sB (sH ^ 8) G8) =
        ∑ r ∈ range (k + 1), oddSquareRevCoeff r * (sZ p.1 (sH + sH ^ 4 : PS) * sZ p.2
              ((sH ^ 8 + sH ^ 32 : PS) ^ r)) := by
      intro p hp; rw [uU] at hp; rw [f6 p.2 k (by omega), mul_sum]
      apply r4; intro r _; ring
    rw [r4 gc, sum_comm]; apply r4; intro r _; rw [← mul_sum, vL]
  rw [j3]; intro k; rw [vS, qB k8, vK]
  have hZ : ∑ n ∈ range (k + 1), sZ n oddSquareRev * sZ k ((sH + sH ^ 4 : PS) ^ n) =
      ∑ m ∈ range (k + 1), oddSquareRevCoeff m * sZ k
            ((sH + sH ^ 4 : PS) ^ (8 * m + 1)) := by
    have jC : ∀ a ∈ (range (k + 1)).filter (fun m => 8 * m + 1 ≤ k),
        ∀ b ∈ (range (k + 1)).filter (fun m => 8 * m + 1 ≤ k),
        8 * a + 1 = 8 * b + 1 → a = b := fun _ _ _ _ h => by omega
    have jR : ((range (k + 1)).filter (fun m => 8 * m + 1 ≤ k)).image
        (fun m => 8 * m + 1) ⊆ range (k + 1) := by
      intro n hn; simp only [mem_image, mem_filter, r1] at hn ⊢
      rcases hn with ⟨m, ⟨_, hm⟩, rfl⟩; omega
    rw [← sum_subset jR]
    · rw [sum_image jC]; symm
      rw [← sum_subset (filter_subset (fun m => 8 * m + 1 ≤ k) (range (k + 1)))]
      · apply r4; intro m _
        simp only [oddSquareRev, vK, show (8 * m + 1) % 8 = 1 by omega, ↓reduceIte,
          show (8 * m + 1) / 8 = m by omega]
      · intro m _ hnm; simp only [mem_filter, r1] at hnm; have kB : k < 8 * m + 1 := by
          by_contra hle; have hm : m < k + 1 := by omega
          exact hnm ⟨hm, by omega⟩
        rw [qE k8 kB, mul_zero]
    · intro n hn hni; rw [r1] at hn; have gb : n % 8 ≠ 1 := by
        intro h1; apply hni; simp only [mem_image, mem_filter, r1]
        exact ⟨n / 8, ⟨by omega, by omega⟩, by omega⟩
      simp only [oddSquareRev, vK, gb, ↓reduceIte, zero_mul]
  rw [hZ, ← sum_sub_distrib]; apply dvd_sum; intro m _; rw [← mul_sub, ← vS]
  exact uV (fg m k) _
private theorem pK : q6 2 halfThetaRev qD := by
  have jO : sZ 0 (sH ^ 8) = 0 := qE
      (by simp only [vO, rD, ↓reduceIte]) (by omega)
  have k8 : sZ 0 (sH + sH ^ 4 : PS) = 0 := by
    rw [vT, vO, if_neg rD, @rW 4 rfl, add_zero]
  have h1 : q6 2 halfThetaRev
      (sB (sH + sH ^ 4) oddSquareRev) := by
    rw [z9]; exact qw zA k8 qq oddSquareRev
  obtain ⟨G8, hG8⟩ : ∃ p : PS, p = sY fun m => ∑ j ∈ range (m + 1),
    if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j) else 0 :=
    ⟨_, rfl⟩
  have fg : ∀ m : ℕ, q6 2 ((sH + sH ^ 4 : PS) ^ (8 * m + 1))
        ((sH + sH ^ 4) * (sH ^ 8 + sH ^ 32) ^ m) := by
    intro m; have h8 : q6 2 ((sH + sH ^ 4 : PS) ^ 8)
        (sH ^ 8 + sH ^ 32) := by
      have h4 := qV (sH + sH ^ 4); have jL : HasSubst (sH ^ 4) := q9 (qE
          (by simp only [vO, rD, ↓reduceIte]) (by omega))
      rw [sA jL, sP jL, sX jL, ← pow_mul] at h4
      have f4 : q6 2 ((sH + sH ^ 4 : PS) ^ 8)
          ((sH ^ 4 + sH ^ 16) ^ 2) := by
        rw [show (sH + sH ^ 4 : PS) ^ 8 = ((sH + sH ^ 4) ^ 4) ^ 2 by ring]; exact qL h4 2
      have f5 := qb (sH ^ 4 + sH ^ 16); have f9 : HasSubst (sH ^ 2) := q9 (qE
          (by simp only [vO, rD, ↓reduceIte]) (by omega))
      rw [sA f9, sP f9, sP f9, sX f9, ← pow_mul, ← pow_mul] at f5
      exact qC f4 f5
    rw [pow_add, pow_one, pow_mul, mul_comm]; exact qG (qF 2 _) (qL h8 m)
  have ga := tC G8 hG8 fg
  have g9 : q6 2 halfThetaRev
      ((sH + sH ^ 4) * sB (sH ^ 8) G8) :=
    qC h1 ga
  have f8 : q6 2 qP G8 := by
    intro m; have hm := g9 (8 * m + 1); have hY : sZ (8 * m + 1)
        ((sH + sH ^ 4) * sB (sH ^ 8) G8) = sZ m G8 := by
      rw [add_mul, vT, sJ, qB jO]; have h40 : sZ (8 * m + 1)
          (sH ^ 4 * sB (sH ^ 8) G8) = 0 := by
        rw [vL]; apply r5; intro p hp; rw [uU] at hp; rw [vN]
        split_ifs with j2
        · rw [one_mul, qB jO]; apply r5; intro j _
          rw [← pow_mul, vN, if_neg (by omega), mul_zero]
        · rw [zero_mul]
      rw [h40, add_zero, sum_eq_single m]
      · rw [← pow_mul, vN, if_pos rfl, mul_one]
      · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    rw [vS, hY] at hm; rw [vS, qP, vK]
    have hrem : (2 : ℤ) ∣ halfThetaRevCoeff (8 * m + 1) % 2 - halfThetaRevCoeff (8 * m + 1) :=
      ⟨-(halfThetaRevCoeff (8 * m + 1) / 2), by omega⟩
    have hc : sZ (8 * m + 1) halfThetaRev = halfThetaRevCoeff (8 * m + 1) := vK _ _
    rw [hc] at hm; rw [show halfThetaRevCoeff (8 * m + 1) % 2 - sZ m G8 =
      (halfThetaRevCoeff (8 * m + 1) % 2 - halfThetaRevCoeff (8 * m + 1)) +
        (halfThetaRevCoeff (8 * m + 1) - sZ m G8) by ring]
    exact dvd_add hrem hm
  have f7 : q6 2 (sB (sH ^ 8) G8)
      (sB (sH ^ 8) qP) := by
    intro k; rw [vS, qB jO, qB jO, ← sum_sub_distrib]
    exact dvd_sum fun j _ => by rw [← sub_mul, ← vS]; exact uW (qH f8 j) _
  exact qC g9 (qG (qF 2 _) f7)
private theorem tD : ∀ m : ℕ, halfThetaRevCoeff (8 * m + 1) ≡ ∑ j ∈ range (m + 1),
    (if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
     else 0) [ZMOD 2] := by
  intro m; have k8 : sZ 0 (sH + sH ^ 4 : PS) = 0 := by
    rw [vT, vO, if_neg rD, @rW 4 rfl, add_zero]
  have hH := (qw zA k8 qq oddSquareRev) (8 * m + 1)
  rw [← z9, vS, show sZ (8 * m + 1) halfThetaRev = halfThetaRevCoeff (8 * m + 1) from
      vK _ _, qB k8] at hH
  rw [uX]; have jF : (2 : ℤ) ∣ (∑ n ∈ range (8 * m + 1 + 1), sZ n oddSquareRev *
          sZ (8 * m + 1) ((sH + sH ^ 4) ^ n)) -
      ∑ j ∈ range (m + 1),
        (if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
         else 0) := by
    have h1 : ∑ n ∈ range (8 * m + 1 + 1), sZ n oddSquareRev *
          sZ (8 * m + 1) ((sH + sH ^ 4) ^ n) =
        ∑ r ∈ range (m + 1), oddSquareRevCoeff r * sZ (8 * m + 1)
              ((sH + sH ^ 4) ^ (8 * r + 1)) := by
      have jC : ∀ a ∈ range (m + 1), ∀ b ∈ range (m + 1), 8 * a + 1 = 8 * b + 1 → a = b :=
        fun _ _ _ _ h => by omega
      have jR : (range (m + 1)).image (fun r => 8 * r + 1) ⊆ range (8 * m + 1 + 1) := by
        intro n hn; simp only [mem_image, r1] at hn ⊢; rcases hn with ⟨r, hr, rfl⟩; omega
      rw [← sum_subset jR, sum_image jC]
      · apply r4; intro r _; simp only [oddSquareRev, vK,
          show (8 * r + 1) % 8 = 1 by omega, ↓reduceIte, show (8 * r + 1) / 8 = r by omega]
      · intro n hn hni; rw [r1] at hn; have gb : n % 8 ≠ 1 := by
          intro h1; apply hni; simp only [mem_image, r1]; exact ⟨n / 8, by omega, by omega⟩
        simp only [oddSquareRev, vK, gb, ↓reduceIte, zero_mul]
    have h2 : ∑ j ∈ range (m + 1),
        (if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
         else 0) =
        ∑ r ∈ range (m + 1), oddSquareRevCoeff r *
            (if (m - r) % 3 = 0 then (choose r ((m - r) / 3) : ℤ) else 0) := by
      have ha : ∑ j ∈ range (m + 1),
          (if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
           else 0) =
          ∑ j ∈ (range (m + 1)).filter (fun j => 3 * j ≤ m),
            (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j) := by
        rw [sum_filter]
      have hb : ∑ r ∈ range (m + 1), oddSquareRevCoeff r *
            (if (m - r) % 3 = 0 then (choose r ((m - r) / 3) : ℤ) else 0) =
          ∑ r ∈ (range (m + 1)).filter (fun r => (m - r) % 3 = 0),
            oddSquareRevCoeff r * (choose r ((m - r) / 3) : ℤ) := by
        rw [sum_filter]; apply r4; intro r _; split_ifs <;> ring
      rw [ha, hb]; apply sum_bij (fun j _ => m - 3 * j)
      · intro j hj; simp only [mem_filter, r1] at hj ⊢; omega
      · intro a ha' b hb' jN; simp only [mem_filter, r1] at ha' hb'; omega
      · intro r hr; simp only [mem_filter, r1] at hr
        exact ⟨(m - r) / 3, by simp only [mem_filter, r1]; omega, by omega⟩
      · intro j hj; simp only [mem_filter, r1] at hj
        rw [show (m - (m - 3 * j)) / 3 = j by omega, mul_comm]
    rw [h1, h2, ← sum_sub_distrib]; apply dvd_sum; intro r hr; rw [r1] at hr
    rw [← mul_sub]; apply uV; rw [zC 0]; by_cases h3 : (m - r) % 3 = 0
    · simp only [h3, ↓reduceIte]; set q := (m - r) / 3
      have kE : ∑ j ∈ range (8 * r + 1 + 1),
          (if 8 * r + 1 + 3 * j = 8 * m + 1 then (choose (8 * r + 1) j : ℤ) else 0) =
          (choose (8 * r + 1) (8 * q) : ℤ) := by
        by_cases fa : q ≤ r
        · rw [sum_eq_single (8 * q)]
          · simp only [show 8 * r + 1 + 3 * (8 * q) = 8 * m + 1 by omega, ↓reduceIte]
          · intro j _ j1; simp only [show 8 * r + 1 + 3 * j ≠ 8 * m + 1 by omega, ↓reduceIte]
          · intro hE; exact absurd (r1.mpr (by omega)) hE
        · rw [choose_eq_zero_of_lt (by omega : 8 * r + 1 < 8 * q), Nat.cast_zero]
          apply r5; intro j hj; rw [r1] at hj
          simp only [show 8 * r + 1 + 3 * j ≠ 8 * m + 1 by omega, ↓reduceIte]
      rw [kE]; have g9 : choose (8 * r + 1) (8 * q) % 2 = choose r q % 2 := by
        rw [show 8 * r + 1 = 2 * (4 * r) + 1 by omega, show 8 * q = 2 * (4 * q) by omega, qZ,
          show 4 * r = 2 ^ 2 * r by ring, show 4 * q = 2 ^ 2 * q by ring, qe 2]
      omega
    · simp only [h3, ↓reduceIte, sub_zero]; rw [r5]
      · exact dvd_zero 2
      · intro j _; simp only [show 8 * r + 1 + 3 * j ≠ 8 * m + 1 by omega, ↓reduceIte]
  have kJ := dvd_add hH jF
  rw [show halfThetaRevCoeff (8 * m + 1) - (∑ n ∈ range (8 * m + 1 + 1), sZ n oddSquareRev *
          sZ (8 * m + 1) ((sH + sH ^ 4) ^ n)) +
      ((∑ n ∈ range (8 * m + 1 + 1),
        sZ n oddSquareRev * sZ (8 * m + 1) ((sH + sH ^ 4) ^ n)) -
      ∑ j ∈ range (m + 1),
        (if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
         else 0)) =
      halfThetaRevCoeff (8 * m + 1) - ∑ j ∈ range (m + 1),
          (if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
           else 0) by ring] at kJ
  exact dvd_neg.mp (by
    convert kJ using 1
    ring)
private theorem qp : (∀ m : ℕ, halfThetaRevCoeff (8 * m + 1) ≡ ∑ j ∈ range (m + 1),
          (if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
           else 0) [ZMOD 2]) ∧
      (∀ m : ℕ, halfThetaRevCoeff (8 * m + 4) ≡ halfThetaRevCoeff (8 * m + 1) [ZMOD 2]) ∧
      (∀ r : ℕ, r % 8 ≠ 1 → r % 8 ≠ 4 → (2 : ℤ) ∣ halfThetaRevCoeff r) := by
  have jO : sZ 0 (sH ^ 8) = 0 := qE
      (by simp only [vO, rD, ↓reduceIte]) (by omega)
  have f4 : ∀ s : ℕ, sZ s (sB (sH ^ 8) qP) =
        if s % 8 = 0 then halfThetaRevCoeff (8 * (s / 8) + 1) % 2 else 0 := by
    intro s; rw [qB jO]; split_ifs with hs8
    · rw [sum_eq_single (s / 8)]
      · rw [← pow_mul, vN, if_pos (by omega), mul_one, qP, vK]
      · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    · apply r5; intro j _; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
  have f5 : ∀ r : ℕ, sZ r qD = if r % 8 = 1 then halfThetaRevCoeff (8 * (r / 8) + 1) % 2
      else if r % 8 = 4 then halfThetaRevCoeff (8 * (r / 8) + 1) % 2
      else 0 := by
    intro r; rw [qD, vL]; by_cases hr1 : r % 8 = 1
    · simp only [hr1, ↓reduceIte]; rw [sum_eq_single (1, r - 1)]
      · rw [vT, vO, vN, f4]
        simp only [↓reduceIte, show (1 : ℕ) ≠ 4 from y9 rfl, add_zero, one_mul,
          show (r - 1) % 8 = 0 by omega, show (r - 1) / 8 = r / 8 by omega]
      · intro p hp j1; rw [uU] at hp; rw [vT, vO, vN, f4]
        by_cases j2 : p.1 = 1
        · exact absurd (Prod.ext j2 (by omega)) j1
        · by_cases f9 : p.1 = 4
          · simp only [f9, ↓reduceIte, show p.2 % 8 ≠ 0 by omega, mul_zero]
          · simp only [j2, f9, if_false, add_zero, zero_mul]
      · intro hE; exact absurd (uU.mpr (by omega)) hE
    · by_cases fb : r % 8 = 4
      · simp only [fb, ↓reduceIte]; rw [sum_eq_single (4, r - 4)]
        · rw [vT, vO, vN, f4]
          simp only [show (4 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, zero_add, one_mul,
            show (r - 4) % 8 = 0 by omega, show (r - 4) / 8 = r / 8 by omega]
        · intro p hp j1; rw [uU] at hp; rw [vT, vO, vN, f4]
          by_cases f9 : p.1 = 4
          · exact absurd (Prod.ext f9 (by omega)) j1
          · by_cases j2 : p.1 = 1
            · simp only [j2, ↓reduceIte, show p.2 % 8 ≠ 0 by omega, mul_zero]
            · simp only [j2, f9, if_false, add_zero, zero_mul]
        · intro hE; exact absurd (uU.mpr (by omega)) hE
      · simp only [hr1, fb, ↓reduceIte]; apply r5; intro p hp; rw [uU] at hp
        rw [vT, vO, vN, f4]; by_cases j2 : p.1 = 1
        · simp only [j2, show (1 : ℕ) ≠ 4 from y9 rfl, ↓reduceIte, add_zero,
            show p.2 % 8 ≠ 0 by omega, mul_zero]
        · by_cases f9 : p.1 = 4
          · simp only [f9, ↓reduceIte, show p.2 % 8 ≠ 0 by omega, mul_zero]
          · simp only [j2, f9, if_false, add_zero, zero_mul]
  have f7 : ∀ m : ℕ, halfThetaRevCoeff (8 * m + 4) ≡ halfThetaRevCoeff (8 * m + 1) [ZMOD 2] := by
    intro m; rw [uX]; have hm := pK (8 * m + 4); rw [vS, f5 (8 * m + 4)] at hm
    simp only [show (8 * m + 4) % 8 = 4 by omega, show (4 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte,
      show (8 * m + 4) / 8 = m by omega,
      show sZ (8 * m + 4) halfThetaRev = halfThetaRevCoeff (8 * m + 4) from vK _ _]
      at hm
    rcases hm with ⟨t, ht⟩; have ga : halfThetaRevCoeff (8 * m + 1) =
        2 * (halfThetaRevCoeff (8 * m + 1) / 2) + halfThetaRevCoeff (8 * m + 1) % 2 :=
      (Int.mul_ediv_add_emod _ 2).symm
    refine ⟨halfThetaRevCoeff (8 * m + 1) / 2 - t, ?_⟩; omega
  have f8 : ∀ r : ℕ, r % 8 ≠ 1 → r % 8 ≠ 4 → (2 : ℤ) ∣ halfThetaRevCoeff r := by
    intro r hr1 fb; have hr := pK r; rw [vS, f5 r] at hr
    simp only [hr1, fb, ↓reduceIte, sub_zero, halfThetaRev, vK] at hr; exact hr
  exact ⟨tD, f7, f8⟩
private theorem p8 (k : ℕ) (hk : 1 ≤ k) : let K8 := sB (sH ^ 8) qP
    (∀ s : ℕ, s % 8 ≠ 0 → sZ s (K8 ^ (4 * k ^ 2)) = 0) ∧
      (∀ q : ℕ, (4 : ℤ) ∣ sZ (16 * q + 8) (K8 ^ (4 * k ^ 2))) ∧
      (Even k → ∀ q : ℕ, (8 : ℤ) ∣ sZ (16 * q + 8) (K8 ^ (4 * k ^ 2))) ∧
      (∀ t : ℕ, k = 2 * t + 1 → ∀ q : ℕ, (2 : ℤ) ∣ sZ (16 * q) (K8 ^ (4 * k ^ 2)) -
            sZ (16 * q) (K8 ^ 4 * K8 ^ (32 * (t * (t + 1) / 2)))) := by
  let _ := hk; intro K8; have jO : sZ 0 (sH ^ 8) = 0 := qE
      (by simp only [vO, rD, ↓reduceIte]) (by omega)
  have ga : HasSubst (sH ^ 8) := q9 jO
  let A : PS := sY fun s => if s % 16 = 0 then sZ (s / 8) qP else 0
  let B : PS := sY fun s => if s % 16 = 0 then sZ (s / 8 + 1) qP else 0
  have hX : K8 = A + sH ^ 8 * B := by
    apply sQ; intro s; rw [qB jO, vT, vL]; simp only [A, vK]
    by_cases fa : s % 16 = 0
    · simp only [fa, ↓reduceIte]
      have hB0 : ∑ p ∈ antidiagonal s, sZ p.1 (sH ^ 8) * sZ p.2 B = 0 := by
        apply r5; intro p hp; rw [uU] at hp; rw [vN]
        split_ifs with j2
        · simp only [B, vK, show p.2 % 16 ≠ 0 by omega, ↓reduceIte, mul_zero]
        · rw [zero_mul]
      rw [hB0, add_zero, sum_eq_single (s / 8)]
      · rw [← pow_mul, vN, if_pos (by omega), mul_one]
      · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    · simp only [fa, ↓reduceIte, zero_add]; by_cases hs8 : s % 16 = 8
      · rw [sum_eq_single (s / 8), sum_eq_single (8, s - 8)]
        · rw [← pow_mul, vN, if_pos (by omega), vN, if_pos rfl]
          simp only [B, vK, show (s - 8) % 16 = 0 by omega, ↓reduceIte, mul_one, one_mul,
            show (s - 8) / 8 + 1 = s / 8 by omega]
        · intro p hp j1; rw [uU] at hp; rw [vN]; split_ifs with j2
          · exact absurd (Prod.ext j2 (by omega)) j1
          · rw [zero_mul]
        · intro hE; exact absurd (uU.mpr (by omega)) hE
        · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
        · intro hE; exact absurd (r1.mpr (by omega)) hE
      · rw [r5, r5]
        · intro p hp; rw [uU] at hp; rw [vN]; split_ifs with j2
          · simp only [B, vK, show p.2 % 16 ≠ 0 by omega, ↓reduceIte, mul_zero]
          · rw [zero_mul]
        · intro j _; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
  have f5 : ∀ {P : PS}, (∀ s : ℕ, s % 16 ≠ 0 → sZ s P = 0) →
      ∀ (e s : ℕ), s % 16 ≠ 0 → sZ s (P ^ e) = 0 := by
    intro P hP e; induction e with
    | zero => intro s hs; rw [pow_zero, vP]; simp only [show s ≠ 0 by omega, ↓reduceIte]
    | succ e' ih =>
      intro s hs; rw [pow_succ, vL]; apply r5; intro p hp
      rw [uU] at hp; by_cases j2 : p.1 % 16 = 0
      · rw [hP p.2 (by omega), mul_zero]
      · rw [ih p.1 j2, zero_mul]
  have f6 : ∀ s : ℕ, s % 16 ≠ 0 → sZ s A = 0 := by
    intro s hs; simp only [A, vK, hs, ↓reduceIte]
  have f7 : ∀ s : ℕ, s % 16 ≠ 0 → sZ s B = 0 := by
    intro s hs; simp only [B, vK, hs, ↓reduceIte]
  have f9 : ∀ (q j : ℕ), j % 2 = 0 → sZ (16 * q + 8)
        (sH ^ (8 * j) * (A ^ (4 * k ^ 2 - j) * B ^ j)) = 0 := by
    intro q j hj; rw [vL]; apply r5; intro p hp; rw [uU] at hp
    rw [vN]; split_ifs with j2
    · rw [one_mul, vL]; apply r5; intro r hr; rw [uU] at hr
      by_cases hr1 : r.1 % 16 = 0
      · rw [f5 f7 j r.2 (by omega), mul_zero]
      · rw [f5 f6 _ r.1 hr1, zero_mul]
    · rw [zero_mul]
  have f8 : ∀ q : ℕ, sZ (16 * q + 8) (K8 ^ (4 * k ^ 2)) = ∑ j ∈ range (4 * k ^ 2 + 1),
        if j % 2 = 1 then (choose (4 * k ^ 2) j : ℤ) * sZ (16 * q + 8)
              (sH ^ (8 * j) * (A ^ (4 * k ^ 2 - j) * B ^ j))
        else 0 := by
    intro q; rw [hX, add_comm A, add_pow, sE]; apply r4; intro j _
    have gb : sZ (16 * q + 8)
        ((sH ^ 8 * B) ^ j * A ^ (4 * k ^ 2 - j) * (choose (4 * k ^ 2) j : PS)) =
        (choose (4 * k ^ 2) j : ℤ) * sZ (16 * q + 8)
            (sH ^ (8 * j) * (A ^ (4 * k ^ 2 - j) * B ^ j)) := by
      rw [← vM]; congr 1; rw [mul_pow, ← pow_mul, show (choose (4 * k ^ 2) j : PS) =
          uH (choose (4 * k ^ 2) j : ℤ) from (t7 _).symm]
      ring
    rw [gb]; by_cases hj : j % 2 = 1
    · simp only [hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte, f9 q j (by omega), mul_zero]
  refine ⟨fun s hs => ?_, fun q => ?_, fun k7 q => ?_, fun t hkt q => ?_⟩
  · rw [← sP ga, qB jO]; apply r5; intro j _
    rw [← pow_mul, vN, if_neg (by omega), mul_zero]
  · rw [f8 q]; apply dvd_sum; intro j _; split_ifs with hj
    · exact uW (natCast_dvd_natCast.mpr ((qm (k ^ 2) j).1 hj)) _
    · exact dvd_zero 4
  · rcases k7 with ⟨m, rfl⟩; rw [f8 q]; apply dvd_sum; intro j _; split_ifs with hj
    · have f4 : 4 * (m + m) ^ 2 = 16 * m ^ 2 := by ring
      rw [f4]; have hd16 := (qd (m ^ 2) j).1 hj; exact uW
        (natCast_dvd_natCast.mpr (dvd_trans (⟨2, rfl⟩ : 8 ∣ 16) hd16)) _
    · exact dvd_zero 8
  · subst hkt
    have g9 : 4 * (2 * t + 1) ^ 2 = 4 + 32 * (t * (t + 1) / 2) := by
      have k7 : 2 ∣ t * (t + 1) := by
        rcases rG t with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨a * (2 * a + 1), by ring⟩
        · exact ⟨(2 * a + 1) * (a + 1), by ring⟩
      rcases k7 with ⟨u, hu⟩; rw [hu, mul_div_cancel_left u (y6 rfl : 0 < 2)]
      have : 4 * (2 * t + 1) ^ 2 = 4 + 16 * (t * (t + 1)) := (by ring); rw [this, hu]; ring
    rw [g9, pow_add, sub_self]; exact dvd_zero 2
private noncomputable def qh : PS := sH + sY fun r => ∑ k ∈ rI 1 r, sZ r (qD ^ (4 * k ^ 2))
private noncomputable def qz : PS := sY fun r => ∑ t ∈ range (r + 1), sZ r
        (sH ^ 4 * (sB (sH ^ 8) qP) ^ 4 * qD ^ (32 * (t * (t + 1) / 2)))
private theorem yV (t : ℕ) : 4 * (2 * t + 1) ^ 2 = 32 * (t * (t + 1) / 2) + 4 := by
  rcases rG t with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show (a + a) * (a + a + 1) = 2 * (a * (2 * a + 1)) by ring,
      mul_div_cancel_left (a * (2 * a + 1)) (y6 rfl : 0 < 2)]; ring
  · rw [show (2 * a + 1) * (2 * a + 1 + 1) = 2 * ((2 * a + 1) * (a + 1)) by ring,
      mul_div_cancel_left ((2 * a + 1) * (a + 1)) (y6 rfl : 0 < 2)]; ring
private theorem tE (K8 : PS) (hK8 : K8 = sB (sH ^ 8) qP)
    (hUpw : ∀ k r, sZ r (qD ^ (4 * k ^ 2)) = ∑ p ∈ antidiagonal r, (∑ j ∈ range (4 * k ^ 2 + 1),
      if 4 * k ^ 2 + 3 * j = p.1 then (choose (4 * k ^ 2) j : ℤ) else 0) *
      sZ p.2 (K8 ^ (4 * k ^ 2)))
    (hsmk : ∀ t q, let T := t * (t + 1) / 2
      (2 : ℤ) ∣ (∑ p ∈ antidiagonal (16 * q), (∑ u ∈ range (T + 1),
        if 32 * T + 96 * u = p.1 then ((choose T u % 2 : ℕ) : ℤ) else 0) *
        sZ p.2 (K8 ^ (32 * T + 4))) - sZ (16 * q + 4) (sH ^ 4 * K8 ^ 4 * qD ^ (32 * T)))
    (d r0 j0 : ℕ) (hcs : (d = 2 ∧ r0 = 10 ∧ j0 = 2) ∨ (d = 4 ∧ r0 = 7 ∧ j0 = 1) ∨
      (d = 4 ∧ r0 = 13 ∧ j0 = 3)) (gc : 4 + 3 * j0 = r0 ∧ r0 ≤ 13 ∧ 2 ≤ r0 ∧ j0 < 32) (q t : ℕ) :
    (2 * (d : ℤ)) ∣ sZ (16 * q + r0) (qD ^ (4 * (2 * t + 1) ^ 2)) -
      (d : ℤ) * sZ (16 * q + 4) (sH ^ 4 * K8 ^ 4 * qD ^ (32 * (t * (t + 1) / 2))) := by
  set T := t * (t + 1) / 2; have hM : 4 * (2 * t + 1) ^ 2 = 32 * T + 4 := yV t
  have hK := p8 (2 * t + 1) (by omega); rw [← hK8] at hK
  have gb : (2 * (d : ℤ)) ∣ sZ (16 * q + r0)
        (qD ^ (4 * (2 * t + 1) ^ 2)) -
      ∑ p ∈ antidiagonal (16 * q), (∑ j ∈ range (32 * T + 4 + 1),
        if 32 * T + 4 + 3 * j = p.1 + r0 then
          (d : ℤ) * ((if j % 32 = j0 then choose T (j / 32) % 2 else 0 : ℕ) : ℤ)
        else 0) * sZ p.2 (K8 ^ (32 * T + 4)) := by
    rw [hUpw, ← filter_union_filter_not_eq (fun p => p.2 % 16 = 0)
      (antidiagonal (16 * q + r0)), sum_union (disjoint_filter_filter_not _ _ _),
      add_comm, add_sub_assoc]
    refine dvd_add (dvd_sum fun p hp => ?_) ?_
    · rw [mem_filter, uU] at hp; by_cases hp8 : p.2 % 8 = 0
      · obtain ⟨b, hb⟩ : ∃ b, p.2 = 16 * b + 8 := ⟨p.2 / 16, by omega⟩
        have f4 : (4 : ℤ) ∣ sZ p.2 (K8 ^ (4 * (2 * t + 1) ^ 2)) := hb ▸ hK.2.1 b
        rcases hcs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hr0, hj⟩ | ⟨rfl, hr0, hj⟩
        · simpa only [show (2 : ℤ) * (2 : ℕ) = 4 from rfl] using uV f4 _
        · refine (show (2 : ℤ) * 4 = 2 * (4 : ℕ) from rfl) ▸ mul_dvd_mul (dvd_sum fun j _ =>
          ?_) f4
          split_ifs with hj1
          · rw [hM, show 32 * T + 4 = 4 * (8 * T + 1) by omega] at hj1 ⊢
            exact natCast_dvd_natCast.mpr
              (dvd_trans ⟨2, rfl⟩ ((qm (8 * T + 1) j).1 (by omega)))
          · exact dvd_zero 2
        · refine (show (2 : ℤ) * 4 = 2 * (4 : ℕ) from rfl) ▸ mul_dvd_mul (dvd_sum fun j _ =>
          ?_) f4
          split_ifs with hj1
          · rw [hM, show 32 * T + 4 = 4 * (8 * T + 1) by omega] at hj1 ⊢
            exact natCast_dvd_natCast.mpr
              (dvd_trans ⟨2, rfl⟩ ((qm (8 * T + 1) j).1 (by omega)))
          · exact dvd_zero 2
      · rw [hK.1 p.2 hp8, mul_zero]; exact dvd_zero _
    · set B1 := (antidiagonal (16 * q)).filter fun p => p.2 % 16 = 0
      have jK : ∑ p ∈ antidiagonal (16 * q), (∑ j ∈ range (32 * T + 4 + 1),
          if 32 * T + 4 + 3 * j = p.1 + r0 then
            (d : ℤ) * ((if j % 32 = j0 then choose T (j / 32) % 2 else 0 : ℕ) : ℤ)
          else 0) * sZ p.2 (K8 ^ (32 * T + 4)) =
          ∑ p ∈ (antidiagonal (16 * q + r0)).filter (fun p => p.2 % 16 = 0),
            (∑ j ∈ range (32 * T + 4 + 1), if 32 * T + 4 + 3 * j = p.1 then
              (d : ℤ) * ((if j % 32 = j0 then choose T (j / 32) % 2 else 0 : ℕ) : ℤ)
            else 0) * sZ p.2 (K8 ^ (32 * T + 4)) := by
        rw [← sum_subset (show B1 ⊆ _ from filter_subset _ _)]
        · exact sum_bij (fun p _ => (p.1 + r0, p.2))
            (fun p hp => by rw [mem_filter, uU] at hp ⊢; exact ⟨by omega, hp.2⟩)
            (fun a _ b _ jN => by
              simp only [Prod.mk.injEq] at jN; exact Prod.ext (by omega) jN.2)
            (fun p hp => by
              simp only [B1, mem_filter, uU] at hp ⊢
              exact ⟨(p.1 - r0, p.2), ⟨by omega, hp.2⟩, Prod.ext (by omega) rfl⟩)
            (fun _ _ => rfl)
        · intro p hp hnp; rw [mem_filter] at hnp; have : p.2 % 16 ≠ 0 := fun h => hnp ⟨hp, h⟩
          rw [uU] at hp; by_cases hp8 : p.2 % 8 = 0
          · refine mul_eq_zero_of_left (r5 fun j _ => ?_) _
            split_ifs
            · omega
            · rfl
            · rfl
          · rw [← hM, hK.1 p.2 hp8, mul_zero]
      rw [jK, hM, ← sum_sub_distrib]; refine dvd_sum fun p hp => ?_
      rw [mem_filter, uU] at hp; rw [← sub_mul, ← sum_sub_distrib]
      refine uW (dvd_sum fun j _ => ?_) _
      by_cases hj : 32 * T + 4 + 3 * j = p.1
      · rw [if_pos hj, if_pos hj]; have gd : choose (32 * T + 4) j % (2 * d) =
            d * (if j % 32 = j0 then choose T (j / 32) % 2 else 0) := by
          have ga := pX T j
          rcases hcs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rw [ga.2.2.1 (by clear ga; omega)]; clear ga; split_ifs <;> omega
          · rw [ga.2.2.2.1 (by clear ga; omega)]; clear ga; split_ifs <;> omega
          · rw [ga.2.2.2.2 (by clear ga; omega)]; clear ga; split_ifs <;> omega
        have f6 := (div_add_mod (choose (32 * T + 4) j) (2 * d)).symm; rw [gd] at f6
        refine ⟨((choose (32 * T + 4) j / (2 * d) : ℕ) : ℤ), ?_⟩
        have hz := congr_arg (Nat.cast : ℕ → ℤ) f6
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hz
        omega
      · rw [if_neg hj, if_neg hj, sub_self]; exact dvd_zero _
  have f8 : ∑ p ∈ antidiagonal (16 * q), (∑ j ∈ range (32 * T + 4 + 1),
        if 32 * T + 4 + 3 * j = p.1 + r0 then
          (d : ℤ) * ((if j % 32 = j0 then choose T (j / 32) % 2 else 0 : ℕ) : ℤ)
        else 0) * sZ p.2 (K8 ^ (32 * T + 4)) =
      (d : ℤ) * ∑ p ∈ antidiagonal (16 * q), (∑ u ∈ range (T + 1),
        if 32 * T + 96 * u = p.1 then ((choose T u % 2 : ℕ) : ℤ) else 0) *
        sZ p.2 (K8 ^ (32 * T + 4)) := by
    rw [mul_sum]; refine r4 fun p _ => ?_; rw [← mul_assoc]; congr 1; rw [mul_sum]
    have hH : (range (T + 1)).image (fun u => 32 * u + j0) ⊆ range (32 * T + 4 + 1) := by
      intro j hj; rcases mem_image.mp hj with ⟨u, hu, rfl⟩; rw [r1] at hu ⊢; omega
    rw [← sum_subset hH (fun j hj hni => by
      rw [r1] at hj
      have j1 : j % 32 ≠ j0 := fun h => hni (mem_image.mpr ⟨j / 32, r1.mpr (by omega),
        by omega⟩)
      simp only [j1, ↓reduceIte, Nat.cast_zero, mul_zero, ite_self]),
      sum_image (fun _ _ _ _ h => by omega)]
    refine r4 fun u _ => ?_
    simp only [show (32 * u + j0) % 32 = j0 by omega, ↓reduceIte,
      show (32 * u + j0) / 32 = u by omega,
      show (32 * T + 4 + 3 * (32 * u + j0) = p.1 + r0) ↔ (32 * T + 96 * u = p.1) by omega]
    split_ifs <;> ring
  rw [f8] at gb
  have h2 : (2 * (d : ℤ)) ∣ (d : ℤ) * (∑ p ∈ antidiagonal (16 * q), (∑ u ∈ range (T + 1),
        if 32 * T + 96 * u = p.1 then ((choose T u % 2 : ℕ) : ℤ) else 0) *
        sZ p.2 (K8 ^ (32 * T + 4))) -
      (d : ℤ) * sZ (16 * q + 4)
        (sH ^ 4 * K8 ^ 4 * qD ^ (32 * T)) := by
    rw [← mul_sub, mul_comm (2 : ℤ)]; exact mul_dvd_mul_left (d : ℤ) (hsmk t q)
  simpa only [sub_add_sub_cancel] using dvd_add gb h2
private theorem pm
    (hUpw : ∀ (k r : ℕ), sZ r (qD ^ (4 * k ^ 2)) =
      ∑ p ∈ antidiagonal r, (∑ j ∈ range (4 * k ^ 2 + 1),
        if 4 * k ^ 2 + 3 * j = p.1 then (choose (4 * k ^ 2) j : ℤ) else 0) *
        sZ p.2 ((sB (sH ^ 8) qP) ^ (4 * k ^ 2)))
    (hsmk : ∀ (t q : ℕ), let T := t * (t + 1) / 2
      (2 : ℤ) ∣ (∑ p ∈ antidiagonal (16 * q), (∑ u ∈ range (T + 1),
        if 32 * T + 96 * u = p.1 then ((choose T u % 2 : ℕ) : ℤ) else 0) *
        sZ p.2 ((sB (sH ^ 8) qP) ^ (32 * T + 4))) -
      sZ (16 * q + 4) (sH ^ 4 * (sB (sH ^ 8) qP) ^ 4 * qD ^ (32 * T)))
    (hve : ∀ (m r : ℕ), 1 ≤ m → (r % 16 ∈ ({1, 2, 3, 5, 6, 7, 9, 11, 13, 14, 15} : Finset ℕ) →
        (8 : ℤ) ∣ sZ r (qD ^ (4 * (2 * m) ^ 2))) ∧
      (r % 16 = 10 ∨ r % 16 = 12 → (4 : ℤ) ∣ sZ r (qD ^ (4 * (2 * m) ^ 2))))
    (hcf2 : q6 2 qz (sH ^ 4)) :
    (∀ q : ℕ, (4 : ℤ) ∣ sZ (16 * q + 10) qh - (if q = 0 then 2 else 0)) ∧
      (∀ (r0 : ℕ), (r0 = 7 ∨ r0 = 13) → ∀ q : ℕ,
        (8 : ℤ) ∣ sZ (16 * q + r0) qh - (if q = 0 then 4 else 0)) := by
  obtain ⟨K8, hK8⟩ : ∃ K8 : PS, K8 = sB (sH ^ 8) qP := ⟨_, rfl⟩
  rw [← hK8] at hUpw hsmk; have f9 : ∀ (d r0 j0 : ℕ),
      ((d = 2 ∧ r0 = 10 ∧ j0 = 2) ∨ (d = 4 ∧ r0 = 7 ∧ j0 = 1) ∨ (d = 4 ∧ r0 = 13 ∧ j0 = 3)) →
      ∀ q : ℕ, (2 * (d : ℤ)) ∣ sZ (16 * q + r0) qh -
        (if q = 0 then (d : ℤ) else 0) := fun d r0 j0 hcs q => by
    have gc : 4 + 3 * j0 = r0 ∧ r0 ≤ 13 ∧ 2 ≤ r0 ∧ j0 < 32 := by
      rcases hcs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    have g9 : sZ (16 * q + r0) sH = 0 := by rw [vO, if_neg (by omega)]
    have fa : (2 * (d : ℤ)) ∣ sZ (16 * q + r0) qh - ∑ t ∈ range (16 * q + 4 + 1),
          sZ (16 * q + r0) (qD ^ (4 * (2 * t + 1) ^ 2)) := by
      simp only [qh, vT, g9, zero_add, vK]
      rw [← filter_union_filter_not_eq (fun k => k % 2 = 1) (rI 1 (16 * q + r0)),
        sum_union (disjoint_filter_filter_not _ _ _), add_comm, add_sub_assoc]
      refine dvd_add (dvd_sum fun k hk => ?_) ?_
      · simp only [mem_filter, r2] at hk; obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
        rcases hcs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simpa only [show (2 : ℤ) * (2 : ℕ) = 4 from rfl] using (hve m _ (by omega)).2
            (Or.inl (by omega))
        · simpa only [show (2 : ℤ) * (4 : ℕ) = 8 from rfl] using (hve m _ (by omega)).1
            (by rw [show (16 * q + 7) % 16 = 7 by omega]
                simp only [mem_insert, mem_singleton, true_or, or_true])
        · simpa only [show (2 : ℤ) * (4 : ℕ) = 8 from rfl] using (hve m _ (by omega)).1
            (by rw [show (16 * q + 13) % 16 = 13 by omega]
                simp only [mem_insert, mem_singleton, true_or, or_true])
      · have jH : ∑ t ∈ range (16 * q + 4 + 1), sZ (16 * q + r0) (qD ^ (4 * (2 * t + 1) ^ 2)) =
            ∑ k ∈ (rI 1 (16 * q + r0)).filter (fun k => k % 2 = 1),
              sZ (16 * q + r0) (qD ^ (4 * k ^ 2)) := by
          rw [← sum_subset (filter_subset (fun t => 2 * t + 1 ≤ 16 * q + min r0 9) _),
            ← sum_subset (s₁ := ((rI 1 (16 * q + r0)).filter fun k => k % 2 = 1).filter
              fun k => k ≤ 16 * q + min r0 9) (filter_subset _ _)]
          · exact sum_bij (fun t _ => 2 * t + 1)
              (fun t ht => by simp only [mem_filter, r1, r2] at ht ⊢; omega)
              (fun _ _ _ _ _ => by omega)
              (fun k hk => by
                simp only [mem_filter, r2, r1] at hk ⊢
                exact ⟨k / 2, ⟨by omega, by omega⟩, by omega⟩) (fun _ _ => rfl)
          · intro k hk hnk; simp only [mem_filter, r2] at hk hnk
            have kB : 16 * q + 9 < k := by omega
            exact qE qi (by have := s5 k; omega)
          · intro t ht hnt; rw [mem_filter] at hnt
            have : ¬(2 * t + 1 ≤ 16 * q + min r0 9) := fun h => hnt ⟨ht, h⟩
            have kB : 16 * q + min r0 9 < 2 * t + 1 := by omega
            have h7 : 7 ≤ min r0 9 := by rcases hcs with h | h | h <;> omega
            exact qE qi (by have := s5 (2 * t + 1); omega)
        rw [jH, sub_self]; exact dvd_zero _
    have f7 := tE K8 hK8 hUpw hsmk d r0 j0 hcs gc q
    have hs1 := dvd_add fa (show (2 * (d : ℤ)) ∣ (∑ t ∈ range (16 * q + 4 + 1),
        sZ (16 * q + r0) (qD ^ (4 * (2 * t + 1) ^ 2))) - (d : ℤ) * sZ (16 * q + 4) qz by
      simp only [qz, ← hK8, vK, mul_sum, ← sum_sub_distrib]; exact dvd_sum fun t _ => f7 t)
    rw [sub_add_sub_cancel] at hs1; have f5 : (2 * (d : ℤ)) ∣ (d : ℤ) * sZ (16 * q + 4) qz -
        (if q = 0 then (d : ℤ) else 0) := by
      rcases hcf2 (16 * q + 4) with ⟨z, hz⟩; rw [vS, vN] at hz
      simp only [show (16 * q + 4 = 4) ↔ (q = 0) by omega] at hz
      refine ⟨z, ?_⟩; split_ifs at hz ⊢
      · rw [show sZ (16 * q + 4) qz = 2 * z + 1 by omega]; ring
      · rw [show sZ (16 * q + 4) qz = 2 * z by omega]; ring
    simpa only [sub_add_sub_cancel] using dvd_add hs1 f5
  refine ⟨fun q => by
      simpa only [Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 from rfl] using
        f9 2 10 2 (Or.inl ⟨rfl, rfl, rfl⟩) q, fun r0 hr0 q => ?_⟩
  rcases hr0 with rfl | rfl
  · simpa only [Nat.cast_ofNat, show (2 : ℤ) * 4 = 8 from rfl] using
      f9 4 7 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) q
  · simpa only [Nat.cast_ofNat, show (2 : ℤ) * 4 = 8 from rfl] using
      f9 4 13 3 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) q
private theorem tF (odS4 : PS)
    (ho4 : odS4 = sY fun r => ∑ t ∈ range (r + 1), sZ r (qD ^ (4 * (2 * t + 1) ^ 2))) :
    q6 2 odS4 (sH ^ 4 + sH ^ 16) := by
  have f8 : q6 2 (sB qD oddSquareTheta)
      (sH + sH ^ 4) := by
    have h1 := qw qi qJ
      (qH pK) oddSquareTheta
    rw [pP] at h1; exact qC h1 qq
  have f9 : q6 2 ((sB qD oddSquareTheta) ^ 4)
      (sH ^ 4 + sH ^ 16) := by
    have ha := qL f8 4; have hb := qV (sH + sH ^ 4); have jL : HasSubst (sH ^ 4) := q9 (qE
        (by simp only [vO, rD, ↓reduceIte]) (by omega))
    rw [sA jL, sP jL, sX jL, ← pow_mul] at hb; exact qC ha hb
  have fa : q6 2 odS4 ((sB qD oddSquareTheta) ^ 4) := by
    have fm := qV (sB qD oddSquareTheta); have fg : sZ 0 (sH ^ 4) = 0 := qE
        (by simp only [vO, rD, ↓reduceIte]) (by omega)
    have gh : q6 2
        (sB (sH ^ 4) (sB qD oddSquareTheta))
        ((sB qD oddSquareTheta) ^ 4) := qH fm
    have fq : q6 2 odS4
        (sB (qD ^ 4) oddSquareTheta) := by
      have fc : sZ 0 (qD ^ 4) = 0 := qE qi (by omega)
      have j3 : odS4 = sB (qD ^ 4) oddSquareTheta := by
        apply sQ; intro r; rw [qB fc]; simp only [ho4, vK]
        have hV : ∑ n ∈ range (r + 1), sZ n oddSquareTheta * sZ r ((qD ^ 4) ^ n) =
            ∑ n ∈ range (r + 1), ∑ t ∈ range (r + 1), if (2 * t + 1) ^ 2 = n then
                sZ r (qD ^ (4 * (2 * t + 1) ^ 2))
              else 0 := by
          apply r4; intro n hn; rw [r1] at hn
          simp only [oddSquareTheta, vK, sum_mul]
          rw [← sum_subset (range_subset_range.mpr (by omega : n ≤ r + 1))]
          · apply r4; intro t _; split_ifs with j6
            · rw [← j6, ← pow_mul, one_mul]
            · rw [zero_mul]
          · intro t _ htn; rw [r1] at htn
            simp only [show (2 * t + 1) ^ 2 ≠ n by have := s5 (2 * t + 1); omega, ↓reduceIte]
        rw [hV, sum_comm]; apply r4; intro t _; by_cases hle : (2 * t + 1) ^ 2 ≤ r
        · rw [sum_eq_single ((2 * t + 1) ^ 2)]
          · simp only [↓reduceIte]
          · intro n _ j1; simp only [j1.symm, ↓reduceIte]
          · intro hE; exact absurd (r1.mpr (by omega)) hE
        · rw [r5]
          · exact qE qi (by omega)
          · intro n hn; rw [r1] at hn
            simp only [show (2 * t + 1) ^ 2 ≠ n by omega, ↓reduceIte]
      rw [j3]; exact qF 2 _
    have fk : q6 2 (sB (qD ^ 4) oddSquareTheta)
        ((sB qD oddSquareTheta) ^ 4) := by
      have fc : sZ 0 (qD ^ 4) = 0 := qE qi (by omega); have fd := qV qD
      have jR := qw fc
        (by rw [qB fg]; simp only [zero_add, range_one, sum_singleton, qi, zero_mul])
        fd oddSquareTheta
      have ge : sB (sB (sH ^ 4) qD)
          oddSquareTheta = sB (sH ^ 4)
            (sB qD oddSquareTheta) :=
        (sC (q9 qi) (q9 fg) oddSquareTheta).symm
      rw [ge] at jR; exact qC jR gh
    exact qC fq fk
  exact qC fa f9
private theorem tG (K8 : PS) (hK8 : K8 = sB (sH ^ 8) qP) : ∀ (t q : ℕ),
    let T := t * (t + 1) / 2
    (2 : ℤ) ∣ (∑ p ∈ antidiagonal (16 * q), (∑ u ∈ range (T + 1),
      if 32 * T + 96 * u = p.1 then ((choose T u % 2 : ℕ) : ℤ) else 0) *
      sZ p.2 (K8 ^ (32 * T + 4))) - sZ (16 * q + 4) (sH ^ 4 * K8 ^ 4 * qD ^ (32 * T)) := by
  intro t q T; have f5 : q6 2 ((sH + sH ^ 4 : PS) ^ 32) (sH ^ 32 + sH ^ 128) := by
    have h4 := qV (sH + sH ^ 4); have jX := qV (sH ^ 4 + sH ^ 16)
    have f5' := qb (sH ^ 16 + sH ^ 64); have gc : HasSubst (sH ^ 4) := q9 (qE
        (by simp only [vO, rD, ↓reduceIte]) (by omega))
    have gb : HasSubst (sH ^ 2) := q9 (qE
        (by simp only [vO, rD, ↓reduceIte]) (by omega))
    rw [sA gc, sP gc, sX gc, ← pow_mul] at h4
    rw [sA gc, sP gc, sP gc, sX gc, ← pow_mul, ← pow_mul] at jX
    rw [sA gb, sP gb, sP gb, sX gb, ← pow_mul, ← pow_mul] at f5'
    have ha : q6 2 ((sH + sH ^ 4 : PS) ^ 16)
        (sH ^ 16 + sH ^ 64) := by
      rw [show (sH + sH ^ 4 : PS) ^ 16 = ((sH + sH ^ 4) ^ 4) ^ 4 by ring]; exact qC (qL h4 4) jX
    rw [show (sH + sH ^ 4 : PS) ^ 32 = ((sH + sH ^ 4) ^ 16) ^ 2 by ring]; exact qC (qL ha 2) f5'
  have fx : sZ (16 * q + 4)
      (sH ^ 4 * K8 ^ 4 * qD ^ (32 * T)) = sZ (16 * q)
        ((sH + sH ^ 4) ^ (32 * T) * (K8 ^ (32 * T + 4))) := by
    have j3 : sH ^ 4 * K8 ^ 4 * qD ^ (32 * T) = sH ^ 4 *
          ((sH + sH ^ 4) ^ (32 * T) * K8 ^ (32 * T + 4)) := by
      rw [qD, ← hK8, mul_pow, pow_add]; ring
    rw [j3, vL, sum_eq_single (4, 16 * q)]
    · rw [vN]; simp only [↓reduceIte, one_mul]
    · intro p hp j1; rw [uU] at hp; rw [vN]; split_ifs with j2
      · exact absurd (Prod.ext j2 (by omega)) j1
      · rw [zero_mul]
    · intro hE; exact absurd (uU.mpr (by omega)) hE
  have fv : (2 : ℤ) ∣ sZ (16 * q)
        ((sH ^ 32 + sH ^ 128) ^ T * K8 ^ (32 * T + 4)) -
      sZ (16 * q)
        ((sH + sH ^ 4) ^ (32 * T) * K8 ^ (32 * T + 4)) := by
    rw [← vS, pow_mul]; exact qG (qH (qL f5 T)) (qF 2 _) (16 * q)
  have fh : ∀ s : ℕ, sZ s ((sH ^ 32 + sH ^ 128 : PS) ^ T) = ∑ u ∈ range (T + 1),
          if 32 * T + 96 * u = s then (choose T u : ℤ) else 0 := by
    intro s; rw [add_comm, add_pow, sE]; apply r4; intro u hu
    rw [r1] at hu; have fw : (sH ^ 128) ^ u * (sH ^ 32) ^ (T - u) * (choose T u : PS) =
        uH (choose T u : ℤ) * sH ^ (32 * T + 96 * u) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, show 128 * u + 32 * (T - u) = 32 * T + 96 * u by omega,
        show (choose T u : PS) = uH (choose T u : ℤ) from (t7 _).symm]
      ring
    rw [fw, vM, vN]; split_ifs with h1 h2
    · ring
    · omega
    · omega
    · ring
  have fs : (2 : ℤ) ∣ (∑ p ∈ antidiagonal (16 * q), (∑ u ∈ range (T + 1),
          if 32 * T + 96 * u = p.1 then ((choose T u % 2 : ℕ) : ℤ) else 0) *
          sZ p.2 (K8 ^ (32 * T + 4))) -
      sZ (16 * q)
        ((sH ^ 32 + sH ^ 128) ^ T * K8 ^ (32 * T + 4)) := by
    rw [vL, ← sum_sub_distrib]; apply dvd_sum; intro p _
    rw [fh, ← sub_mul, ← sum_sub_distrib]; apply uW; apply dvd_sum; intro u _
    split_ifs
    · exact ⟨-((choose T u / 2 : ℕ) : ℤ), by omega⟩
    · simp only [sub_zero, dvd_zero]
  rw [fx]; have jP := dvd_add fs fv; simpa only [sub_add_sub_cancel] using jP
private theorem yQ : q6 2 qz (sH ^ 4) ∧ ∀ t q : ℕ, let T := t * (t + 1) / 2
    (2 : ℤ) ∣ (∑ p ∈ antidiagonal (16 * q), (∑ u ∈ range (T + 1),
      if 32 * T + 96 * u = p.1 then ((choose T u % 2 : ℕ) : ℤ) else 0) *
      sZ p.2 ((sB (sH ^ 8) qP) ^ (32 * T + 4))) -
    sZ (16 * q + 4) (sH ^ 4 * (sB (sH ^ 8) qP) ^ 4 * qD ^ (32 * T)) := by
  obtain ⟨K8, hK8⟩ : ∃ K8 : PS, K8 = sB (sH ^ 8) qP := ⟨_, rfl⟩
  obtain ⟨odS4, ho4⟩ : ∃ p : PS,
    p = sY fun r => ∑ t ∈ range (r + 1), sZ r (qD ^ (4 * (2 * t + 1) ^ 2)) := ⟨_, rfl⟩
  have fu := tF odS4 ho4
  let f4 : PS := qz; have hcf2 : q6 2 f4 (sH ^ 4) := by
    apply pF (U := 1 + sH ^ 12)
    · rw [vT, vP, if_pos rfl, vN, if_neg (by omega), add_zero]
    · have ft : q6 2 ((1 + sH ^ 12) * f4) odS4 := by
        have g9 : q6 2 ((sH + sH ^ 4 : PS) ^ 4)
            (sH ^ 4 * (1 + sH ^ 12)) := by
          have hf := qV (sH + sH ^ 4); have jL : HasSubst (sH ^ 4) := q9 (qE
              (by simp only [vO, rD, ↓reduceIte]) (by omega))
          rw [sA jL, sP jL, sX jL, ← pow_mul, show sH ^ 4 + sH ^ 16 =
              sH ^ 4 * (1 + sH ^ 12) by ring] at hf
          exact hf
        have jF : ∀ t : ℕ, q6 2
            ((1 + sH ^ 12) * (sH ^ 4 * K8 ^ 4 * qD ^ (32 * (t * (t + 1) / 2))))
            (qD ^ (4 * (2 * t + 1) ^ 2)) := by
          intro t; rw [yV t, add_comm (32 * _), pow_add,
            show qD ^ 4 = (sH + sH ^ 4) ^ 4 * K8 ^ 4 by rw [qD, ← hK8, mul_pow],
            show (1 + sH ^ 12) * (sH ^ 4 * K8 ^ 4 * qD ^ (32 * (t * (t + 1) / 2))) =
              (sH ^ 4 * (1 + sH ^ 12)) * K8 ^ 4 * qD ^ (32 * (t * (t + 1) / 2)) by ring]
          exact qG (qG (qH g9) (qF 2 _))
            (qF 2 _)
        intro r; have hZ : sZ r ((1 + sH ^ 12) * f4) = ∑ t ∈ range (r + 1), sZ r
              ((1 + sH ^ 12) * (sH ^ 4 * K8 ^ 4 * qD ^ (32 * (t * (t + 1) / 2)))) := by
          rw [vL]
          have gg : ∀ p ∈ antidiagonal r, sZ p.1 (1 + sH ^ 12 : PS) * sZ p.2 f4 =
              ∑ t ∈ range (r + 1), sZ p.1 (1 + sH ^ 12 : PS) * sZ p.2
                    (sH ^ 4 * K8 ^ 4 * qD ^ (32 * (t * (t + 1) / 2))) := by
            intro p hp; rw [uU] at hp; simp only [f4, qz, ← hK8, vK, mul_sum]
            rw [← sum_subset (range_subset_range.mpr (by omega : p.2 + 1 ≤ r + 1))]; intro t _ htp
            rw [r1] at htp; have fb : p.2 < 32 * (t * (t + 1) / 2) := by
              have ht1 : 1 ≤ t := by omega
              have gf : t ≤ t * (t + 1) / 2 := by
                have : t + t ^ 2 = t * (t + 1) := by ring
                have := s5 t; omega
              omega
            rw [vL, r5, mul_zero]; intro s hs; rw [uU] at hs
            rw [qE qi (by omega : s.2 < _), mul_zero]
          rw [r4 gg, sum_comm]; apply r4; intro t _; rw [vL]
        rw [vS, hZ]; simp only [ho4, vK, ← sum_sub_distrib]
        exact dvd_sum fun t _ => by rw [← vS]; exact jF t r
      have hY : (1 + sH ^ 12) * sH ^ 4 = sH ^ 4 + sH ^ 16 := by ring
      rw [hY]; exact qC ft fu
  have fy := tG K8 hK8; rw [hK8] at fy; exact ⟨hcf2, fy⟩

private theorem tH (wU : PS) (hwU : wU = qh) :
    (∀ r : ℕ, r % 16 ∈ rR → (8 : ℤ) ∣ sZ r (wU - sH)) ∧
    (∀ q : ℕ, (4 : ℤ) ∣ sZ (16 * q + 12) wU) ∧
    (∀ q : ℕ, (4 : ℤ) ∣ sZ (16 * q + 10) wU - if q = 0 then 2 else 0) ∧
    (∀ r : ℕ, r = 7 ∨ r = 13 → ∀ q : ℕ, (8 : ℤ) ∣ sZ (16 * q + r) wU - if q = 0 then 4 else 0) := by
  obtain ⟨K8, hK8⟩ : ∃ K8 : PS, K8 = sB (sH ^ 8) qP := ⟨_, rfl⟩
  have hUpw : ∀ (k r : ℕ), sZ r (qD ^ (4 * k ^ 2)) = ∑ p ∈ antidiagonal r,
          (∑ j ∈ range (4 * k ^ 2 + 1),
            if 4 * k ^ 2 + 3 * j = p.1 then (choose (4 * k ^ 2) j : ℤ) else 0) *
            sZ p.2 (K8 ^ (4 * k ^ 2)) := by
    intro k r; rw [qD, ← hK8, mul_pow, vL]; apply r4; intro p _; rw [zC 0]
  have ff : ∀ (k r d : ℕ), 1 ≤ k →
      (∀ p : ℕ × ℕ, p.1 + p.2 = r → p.2 % 16 = 0 → ∀ j : ℕ, 4 * k ^ 2 + 3 * j = p.1 →
        d ∣ choose (4 * k ^ 2) j) →
      (∀ p : ℕ × ℕ, p.1 + p.2 = r → p.2 % 16 = 8 → (d : ℤ) ∣ (∑ j ∈ range (4 * k ^ 2 + 1),
          if 4 * k ^ 2 + 3 * j = p.1 then (choose (4 * k ^ 2) j : ℤ) else 0) *
          sZ p.2 (K8 ^ (4 * k ^ 2))) →
      (d : ℤ) ∣ sZ r (qD ^ (4 * k ^ 2)) := fun k r d hk h0 h8 => by
    have hK := p8 k hk; rw [← hK8] at hK; rw [hUpw]; refine dvd_sum fun p hp => ?_
    have kF := uU.mp hp; by_cases hp8 : p.2 % 8 = 0
    · by_cases hp16 : p.2 % 16 = 0
      · refine uW (dvd_sum fun j _ => ?_) _; split_ifs with hj
        · exact natCast_dvd_natCast.mpr (h0 p kF hp16 j hj)
        · exact dvd_zero _
      · exact h8 p kF (by omega)
    · rw [hK.1 p.2 hp8, mul_zero]; exact dvd_zero _
  have fC : ∀ (m r : ℕ), 1 ≤ m →
      (r % 16 ∈ ({1, 2, 3, 5, 6, 7, 9, 11, 13, 14, 15} : Finset ℕ) →
        (8 : ℤ) ∣ sZ r (qD ^ (4 * (2 * m) ^ 2))) ∧
      (r % 16 = 10 ∨ r % 16 = 12 →
        (4 : ℤ) ∣ sZ r (qD ^ (4 * (2 * m) ^ 2))) := fun m r hm => by
    have hK := p8 (2 * m) (by omega); rw [← hK8] at hK
    have hM : 4 * (2 * m) ^ 2 = 16 * m ^ 2 := by ring
    refine ⟨fun hr => ff (2 * m) r 8 (by omega) (fun p kF hp16 j hj => ?_) (fun p _ hp8 => by
          rw [show p.2 = 16 * (p.2 / 16) + 8 by omega]
          exact uV (hK.2.2.1 ⟨m, by omega⟩ _) _),
      fun hr => ff (2 * m) r 4 (by omega) (fun p kF hp16 j hj => ?_)
        (fun p _ hp8 => by
          rw [show p.2 = 16 * (p.2 / 16) + 8 by omega]; exact uV (hK.2.1 _) _)⟩
    · rw [hM] at hj ⊢
      have hr' : r % 16 ≠ 0 ∧ r % 16 ≠ 4 ∧ r % 16 ≠ 8 ∧ r % 16 ≠ 10 ∧ r % 16 ≠ 12 := by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h <;>
          (rw [h]; exact ⟨y9 rfl, y9 rfl, y9 rfl, y9 rfl, y9 rfl⟩)
      clear hr; have hd := qd (m ^ 2) j
      by_cases fr : j % 2 = 1
      · exact dvd_trans ⟨2, rfl⟩ (hd.1 fr)
      · have h1 : p.1 % 4 = r % 16 % 4 := by clear * - kF hp16; omega
        have h2 : r % 16 % 4 ≠ 0 := by clear * - hr'; omega
        exact hd.2.1 (by clear * - fr hj h1 h2; omega)
    · rw [hM] at hj ⊢; have hd := qd (m ^ 2) j
      by_cases hj2 : j % 4 = 2
      · exact dvd_trans ⟨2, rfl⟩ (hd.2.1 hj2)
      · have h1 : p.1 % 16 = r % 16 := by clear * - kF hp16; omega
        exact hd.2.2.1 (by clear * - hj hj2 h1 hr; rcases hr with hr | hr <;> omega)
  have fD : ∀ (t r : ℕ), (r % 16 ∈ rR →
        (8 : ℤ) ∣ sZ r (qD ^ (4 * (2 * t + 1) ^ 2))) ∧
      (r % 16 = 12 → (4 : ℤ) ∣ sZ r (qD ^ (4 * (2 * t + 1) ^ 2))) :=
    fun t r => by
      have hK := p8 (2 * t + 1) (by omega); rw [← hK8] at hK; set T := t * (t + 1) / 2
      have hM : 4 * (2 * t + 1) ^ 2 = 32 * T + 4 := yV t
      refine ⟨fun hr => ff (2 * t + 1) r 8 (by omega) (fun p kF hp16 j hj => by
          rw [hM] at hj ⊢; exact (pX T j).1 (by rwa [show (4 + 3 * j) % 16 = r % 16 by omega]))
        (fun p kF hp8 => by
          rw [show p.2 = 16 * (p.2 / 16) + 8 by omega]
          refine (show (2 : ℤ) * 4 = (8 : ℕ) from rfl) ▸ mul_dvd_mul (dvd_sum fun j _ => ?_)
            (hK.2.1 _)
          split_ifs with hj
          · rw [hM, show 32 * T + 4 = 4 * (8 * T + 1) by omega] at hj ⊢
            have f6 := qm (8 * T + 1) j; by_cases fr : j % 2 = 1
            · exact natCast_dvd_natCast.mpr (dvd_trans ⟨2, rfl⟩ (f6.1 fr))
            · have hr' : r % 4 ≠ 0 := by
                rw [show r % 4 = r % 16 % 4 by omega]; simp only [rV] at hr
                rcases hr with h | h | h | h | h | h | h | h | h <;> (rw [h]; exact y9 rfl)
              have hj4 : j % 4 = 2 := by
                have : (3 * j) % 4 = p.1 % 4 := by omega
                have : p.1 % 4 ≠ 0 := by omega
                omega
              exact natCast_dvd_natCast.mpr (f6.2 hj4)
          · exact dvd_zero 2), fun hr => ff (2 * t + 1) r 4 (by omega) (fun p kF hp16 j hj => by
          rw [hM] at hj ⊢; exact (pX T j).2.1 (by omega))
        (fun p _ hp8 => by
          rw [show p.2 = 16 * (p.2 / 16) + 8 by omega]; exact uV (hK.2.1 _) _)⟩
  have fB : ∀ r : ℕ, r % 16 ∈ rR →
      (8 : ℤ) ∣ sZ r (wU - sH) := by
    intro r hr; simp only [hwU, qh, add_sub_cancel_left, vK]; apply dvd_sum; intro k hk
    rw [r2] at hk; rcases rG k with ⟨m, rfl⟩ | ⟨t, rfl⟩
    · rw [(Nat.two_mul m).symm]
      refine (fC m r (by omega)).1 ?_
      rw [rV] at hr; simp only [mem_insert, mem_singleton]
      rcases hr with h | h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
    · exact (fD t r).1 hr
  obtain ⟨h10, f7⟩ : (∀ q : ℕ, (4 : ℤ) ∣ sZ (16 * q + 10) wU - if q = 0 then 2 else 0) ∧
      ∀ r : ℕ, r = 7 ∨ r = 13 → ∀ q : ℕ,
        (8 : ℤ) ∣ sZ (16 * q + r) wU - if q = 0 then 4 else 0 := by
    rw [hwU]; rw [hK8] at hUpw; exact pm hUpw yQ.2 fC yQ.1
  refine ⟨fB, fun q => ?_, h10, f7⟩
  simp only [hwU, qh, vT, vO, show 16 * q + 12 ≠ 1 by omega, ↓reduceIte, zero_add, vK]
  apply dvd_sum; intro k hk; rw [r2] at hk; rcases rG k with ⟨m, rfl⟩ | ⟨t, rfl⟩
  · rw [(Nat.two_mul m).symm]; exact (fC m (16 * q + 12) (by omega)).2 (Or.inr (by omega))
  · exact (fD t (16 * q + 12)).2 (by omega)

/-- Mod-`8` single-monomial localization of `evenLiftSeries`. -/
theorem evenLiftSeries_localization_mod_eight :
    (∀ r : ℕ, r % 16 ∈ ({2, 3, 5, 6, 9, 11, 14, 15} : Finset ℕ) →
        (8 : ℤ) ∣ coeff r evenLiftSeries) ∧
      coeff 1 evenLiftSeries = 1 ∧
      (∀ q : ℕ, 1 ≤ q → (8 : ℤ) ∣ coeff (16 * q + 1) evenLiftSeries) ∧
      (∀ q : ℕ, (4 : ℤ) ∣ coeff (16 * q + 12) evenLiftSeries) ∧
      (∀ q : ℕ, (2 : ℤ) ∣ coeff (8 * q) evenLiftSeries) ∧
      coeff 4 evenLiftSeries ≡ 1 [ZMOD 2] ∧
      (∀ q : ℕ, 1 ≤ q → (2 : ℤ) ∣ coeff (8 * q + 4) evenLiftSeries) ∧
      coeff 10 evenLiftSeries ≡ 2 [ZMOD 4] ∧
      (∀ q : ℕ, 1 ≤ q → (4 : ℤ) ∣ coeff (16 * q + 10) evenLiftSeries) ∧
      coeff 7 evenLiftSeries ≡ 4 [ZMOD 8] ∧
      (∀ q : ℕ, 1 ≤ q → (8 : ℤ) ∣ coeff (16 * q + 7) evenLiftSeries) ∧
      coeff 13 evenLiftSeries ≡ 4 [ZMOD 8] ∧
      (∀ q : ℕ, 1 ≤ q → (8 : ℤ) ∣ coeff (16 * q + 13) evenLiftSeries) := by
  simp_rw [sG]; obtain ⟨K8, hK8⟩ : ∃ K8 : PS, K8 = sB (sH ^ 8) qP := ⟨_, rfl⟩
  obtain ⟨wU, hwU⟩ : ∃ wU : PS, wU = qh := ⟨_, rfl⟩
  have fE : q6 8 evenLiftSeries wU := by
    have h4 : q6 8 (halfThetaRev ^ 4) (qD ^ 4) := pu pK; intro r
    simp only [evenLiftSeries, rP, hwU, qh, add_sub_add_left_eq_sub, vS, vK,
      ← sum_sub_distrib]
    apply dvd_sum; intro k _; rw [sG, pow_mul, pow_mul, ← vS]; exact qL h4 (k ^ 2) r
  rcases tH wU hwU with ⟨fB, h12, h10, f7⟩
  have fA : ∀ r : ℕ, (8 : ℤ) ∣ sZ r wU → (8 : ℤ) ∣ sZ r evenLiftSeries := by
    intro r hd; have hc := fE r; rw [vS] at hc; exact (dvd_sub_left hd).mp hc
  have fz : ∀ r : ℕ, (4 : ℤ) ∣ sZ r wU → (4 : ℤ) ∣ sZ r evenLiftSeries :=
    fun r ⟨t, ht⟩ => by
      rcases fE r with ⟨q, hq⟩; rw [vS] at hq; exact ⟨2 * q + t, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; apply fA; have hv := fB r (mem_insert_of_mem hr)
    have gd : sZ r sH = 0 := by
      rw [vO, if_neg (fun h => by
        subst h; simp only [show 1 % 16 = 1 from rfl, mem_insert, mem_singleton] at hr; omega)]
    simpa only [vS, gd, sub_zero] using hv
  · simp only [evenLiftSeries, rP, vT, vO, ↓reduceIte, vK, rM, sum_singleton,
      sG, qE qJ (y6 rfl : 1 < 4 * 1 ^ 2), add_zero]
  · intro q hq; apply fA; have hv := fB (16 * q + 1) (by
      rw [show (16 * q + 1) % 16 = 1 by omega]; exact rV.mpr (Or.inl rfl))
    have gd : sZ (16 * q + 1) sH = 0 := by
      rw [vO]; simp only [show 16 * q + 1 ≠ 1 by omega, ↓reduceIte]
    simpa only [vS, gd, sub_zero] using hv
  · exact fun q => fz _ (h12 q)
  · intro q; have hc := qq (8 * q); rw [vS, vT, vO, vN] at hc
    simpa only [show 8 * q ≠ 1 by omega, show 8 * q ≠ 4 by omega, ↓reduceIte, add_zero,
      sub_zero] using hc
  · rw [uX]; have hc := qH qq 4; rw [vS, vT, vO, vN] at hc
    simpa only [show (4 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, zero_add] using hc
  · intro q hq; have hc := qq (8 * q + 4); rw [vS, vT, vO, vN] at hc
    simpa only [show 8 * q + 4 ≠ 1 by omega, show 8 * q + 4 ≠ 4 by omega, ↓reduceIte, add_zero,
      sub_zero] using hc
  · rw [uX]; have hc := dvd_trans (⟨2, rfl⟩ : (4 : ℤ) ∣ 8) (fE 10)
    have h0 := h10 0; simp only [mul_zero, zero_add, ↓reduceIte] at h0; rw [vS] at hc
    exact dvd_neg.mp (by
      simpa only [show -(2 - sZ 10 evenLiftSeries) = (sZ 10 evenLiftSeries - sZ 10 wU) +
          (sZ 10 wU - 2) by ring] using dvd_add hc h0)
  · intro q hq; apply fz; have hq' := h10 q
    simpa only [show q ≠ 0 by omega, ↓reduceIte, sub_zero] using hq'
  · rw [uX]; have hc := fE 7; have h0 := f7 7 (Or.inl rfl) 0
    simp only [mul_zero, zero_add, ↓reduceIte] at h0; rw [vS] at hc; exact dvd_neg.mp (by
      simpa only [show -(4 - sZ 7 evenLiftSeries) = (sZ 7 evenLiftSeries - sZ 7 wU) +
          (sZ 7 wU - 4) by ring] using dvd_add hc h0)
  · intro q hq; apply fA; have hq' := f7 7 (Or.inl rfl) q
    simpa only [show q ≠ 0 by omega, ↓reduceIte, sub_zero] using hq'
  · rw [uX]; have hc := fE 13; have h0 := f7 13 (Or.inr rfl) 0
    simp only [mul_zero, zero_add, ↓reduceIte] at h0; rw [vS] at hc; exact dvd_neg.mp (by
      simpa only [show -(4 - sZ 13 evenLiftSeries) = (sZ 13 evenLiftSeries - sZ 13 wU) +
          (sZ 13 wU - 4) by ring] using dvd_add hc h0)
  · intro q hq; apply fA; have hq' := f7 13 (Or.inr rfl) q
    simpa only [show q ≠ 0 by omega, ↓reduceIte, sub_zero] using hq'
private theorem zV (m : ℕ) {A R : PS}
    (hR : q6 2 R 0) :
    q6 8 ((A + R) ^ (8 * m + 1))
      (A ^ (8 * m + 1) + uH ((8 * m + 1 : ℕ) : ℤ) * (A ^ (8 * m) * R)) := by
  have f8 : ∀ j : ℕ, q6 ((2 : ℤ) ^ j) (R ^ j) 0 := by
    intro j; induction j with
    | zero => simp only [pow_zero]; exact fun _ => one_dvd _
    | succ j' ih => rw [pow_succ, pow_succ]; exact zD ih hR
  have f7 : ∀ j : ℕ, 2 ≤ j → q6 8 (uH (choose (8 * m + 1) j : ℤ) * (A ^ (8 * m + 1 - j) * R ^ j))
        0 := by
    intro j hj; by_cases hj2 : j = 2
    · subst hj2
      have g9 : (4 : ℤ) ∣ (choose (8 * m + 1) 2 : ℤ) := by
        have ga : choose (8 * m + 1) 2 = 4 * (m * (8 * m + 1)) := by
          rw [Nat.choose_two_right, vE,
            show (8 * m + 1) * (8 * m) = 2 * (4 * (m * (8 * m + 1))) by ring,
            mul_div_cancel_left (4 * (m * (8 * m + 1))) (y6 rfl : 0 < 2)]
        exact natCast_dvd_natCast.mpr ⟨m * (8 * m + 1), ga⟩
      have f4 : q6 4 (R ^ 2) 0 := by simpa only [show (2 : ℤ) ^ 2 = 4 from rfl] using f8 2
      intro k; rw [sub_zero, vM, vL]; have f5 : (4 : ℤ) ∣ ∑ p ∈ antidiagonal k,
          sZ p.1 (A ^ (8 * m + 1 - 2)) * sZ p.2 (R ^ 2) :=
        dvd_sum fun p _ => uV (by simpa only [sub_zero] using f4 p.2) _
      exact dvd_trans (⟨2, rfl⟩ : (8 : ℤ) ∣ 4 * 4) (mul_dvd_mul g9 f5)
    · have gb : 3 ≤ j := by omega
      have f6 : q6 8 (R ^ j) 0 := zM ⟨(2 : ℤ) ^ (j - 3), by
          rw [show (8 : ℤ) = 2 ^ 3 from rfl, ← pow_add, show 3 + (j - 3) = j by omega]⟩
          (f8 j)
      intro k; rw [sub_zero, vM, vL]; exact uV
        (dvd_sum fun p _ => uV (by simpa only [sub_zero] using f6 p.2) _) _
  intro k; have j5 : (A + R) ^ (8 * m + 1) -
      (A ^ (8 * m + 1) + uH ((8 * m + 1 : ℕ) : ℤ) * (A ^ (8 * m) * R)) =
      ∑ j ∈ rI 2 (8 * m + 1), uH (choose (8 * m + 1) j : ℤ) * (A ^ (8 * m + 1 - j) * R ^ j) := by
    rw [add_comm A R, add_pow]
    have hX : range (8 * m + 1 + 1) = insert 0 (insert 1 (rI 2 (8 * m + 1))) := by
      ext j; simp only [r1, mem_insert, r2]; omega
    rw [hX, sum_insert (by simp only [mem_insert, r2]; omega),
      sum_insert (by simp only [r2]; omega)]
    simp only [pow_zero, one_mul, Nat.sub_zero, choose_zero_right, Nat.cast_one, mul_one,
      pow_one, vE, choose_one_right,
      show ((8 * m + 1 : ℕ) : PS) = uH ((8 * m + 1 : ℕ) : ℤ) from (t7 _).symm]
    have hN : ∑ j ∈ rI 2 (8 * m + 1), R ^ j * A ^ (8 * m + 1 - j) * (choose (8 * m + 1) j : PS) =
        ∑ j ∈ rI 2 (8 * m + 1), uH (choose (8 * m + 1) j : ℤ) * (A ^ (8 * m + 1 - j) * R ^ j) := by
      apply r4; intro j _; rw [show (choose (8 * m + 1) j : PS) =
        uH (choose (8 * m + 1) j : ℤ) from (t7 _).symm]
      ring
    rw [hN]; ring
  rw [j5, sE]
  exact dvd_sum fun j hj => by simpa only [sub_zero] using f7 j (r2.mp hj).1 k
private theorem pM (m s : ℕ) : choose (8 * m + 1) (8 * s + 6) % 8 =
        (if (m + 3 * s) % 2 = 1 then 4 * (choose (8 * m + 1) (8 * s) % 2) else 0) ∧
      choose (8 * m + 1) (8 * s + 4) % 4 =
        (if (m + 3 * s) % 2 = 1 then 2 * (choose (8 * m + 1) (8 * s) % 2) else 0) ∧
      (choose (8 * m + 1) (8 * s + 7) + 2 * choose (8 * m) (8 * s + 4)) % 8 = 0 ∧
      (choose (8 * m + 1) (8 * s + 2) + 4 * choose (8 * m) (8 * s)) % 8 =
        (if (m + 3 * s) % 2 = 0 then 4 * (choose (8 * m + 1) (8 * s) % 2) else 0) ∧
      choose (8 * m) (8 * s) % 2 = choose (8 * m + 1) (8 * s) % 2 := by
  have g9 : choose (8 * m + 1) (8 * s) % 2 = choose m s % 2 := by
    rw [show 8 * m + 1 = 2 * (4 * m) + 1 by omega, show 8 * s = 2 * (4 * s) by omega,
      qZ, show 4 * m = 2 ^ 2 * m by ring, show 4 * s = 2 ^ 2 * s by ring, qe 2]
  have fb : choose (8 * m) (8 * s) % 2 = choose m s % 2 := by
    rw [show 8 * m = 2 ^ 3 * m by ring, show 8 * s = 2 ^ 3 * s by ring, qe 3]
  have fd : ∀ k : ℕ, (k = 1 → (m + 3 * s) % 2 = 1) →
      (m % 2 = 0 ∧ s % 2 = 1 → choose m s % 2 = 0) := by
    intro _ _ ⟨hm0, hs1⟩; obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a := ⟨m / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, s = 2 * b + 1 := ⟨s / 2, by omega⟩; exact pZ a b
  have ff : ∀ (hm : 1 ≤ m), (m * choose (m - 1) s) % 2 =
        if (m + 3 * s) % 2 = 1 then choose m s % 2 else 0 := by
    intro hm; rcases rG m with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hm0 : m % 2 = 0 := (by omega); rw [mul_mod, hm0, zero_mul, zero_mod]; split_ifs with hp
      · have hs1 : s % 2 = 1 := (by omega); rw [fd 1 (fun _ => hp) ⟨hm0, hs1⟩]
      · rfl
    · have j9 : m % 2 = 1 := by omega
      rw [mul_mod, j9, one_mul, mod_mod, ha, vE]
      rcases rG s with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rw [(Nat.two_mul b).symm, show (2 * a + 1 + 3 * (2 * b)) % 2 = 1 by omega]
        simp only [↓reduceIte]; rw [pY, qZ]
      · rw [show (2 * a + 1 + 3 * (2 * b + 1)) % 2 = 0 by omega]
        simp only [rD, ↓reduceIte]; rw [pZ]
  have fa : ∀ (r e g : ℕ),
      ((r = 4 ∧ e = 1 ∧ g = 4) ∨ (r = 6 ∧ e = 2 ∧ g = 2) ∨ (r = 2 ∧ e = 2 ∧ g = 2)) →
      choose (8 * m) (8 * s + r) % (2 * 2 ^ e) =
        (if (m + 3 * s) % 2 = 1 then 2 ^ e * (choose m s % 2) else 0) ∧
      choose (8 * m + 1) (8 * s + r) % (2 * 2 ^ e) =
        (if (m + 3 * s) % 2 = 1 then 2 ^ e * (choose m s % 2) else 0) := fun r e g jS => by
    have h0 : choose (8 * m) (8 * s + r) % (2 * 2 ^ e) =
        if (m + 3 * s) % 2 = 1 then 2 ^ e * (choose m s % 2) else 0 := by
      cases m with
      | zero =>
        rw [mul_zero, choose_eq_zero_of_lt (by rcases jS with h | h | h <;> omega), zero_mod]
        split_ifs with hp
        · rw [choose_eq_zero_of_lt (by omega : 0 < s), zero_mod, mul_zero]
        · rfl
      | succ m' =>
        obtain ⟨q, fg⟩ : ∃ q, g * q = 8 * s + r ∧ q % 2 = 1 ∧ g * 2 ^ e = 8 := by
          rcases jS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨2 * s + 1, by omega, by omega, rfl⟩
          · exact ⟨4 * s + 3, by omega, by omega, rfl⟩
          · exact ⟨4 * s + 1, by omega, by omega, rfl⟩
        have j4 : q * choose (8 * (m' + 1)) (8 * s + r) =
            2 ^ e * ((m' + 1) * choose (8 * (m' + 1) - 1) (8 * s + (r - 1))) := by
          have h := pN (8 * (m' + 1)) (8 * s + (r - 1)) (by omega)
          rw [show 8 * s + (r - 1) + 1 = 8 * s + r by rcases jS with h | h | h <;> omega] at h
          exact eq_of_mul_eq_mul_left (by omega : 0 < g) (by
            calc g * (q * choose (8 * (m' + 1)) (8 * s + r))
                = (8 * s + r) * choose (8 * (m' + 1)) (8 * s + r) := by rw [← mul_assoc, fg.1]
              _ = g * 2 ^ e * (m' + 1) * choose (8 * (m' + 1) - 1) (8 * s + (r - 1)) := by
                  rw [fg.2.2, h]
              _ = g * (2 ^ e * ((m' + 1) * choose (8 * (m' + 1) - 1) (8 * s + (r - 1)))) :=
                by ring)
        rcases qr (e := e) fg.2.1 ⟨_, j4⟩ with ⟨u, hu⟩
        have jE : q * u = (m' + 1) * choose (8 * (m' + 1) - 1) (8 * s + (r - 1)) :=
          eq_of_mul_eq_mul_left (by rcases jS with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl,
            _⟩ <;> omega : 0 < 2 ^ e) (by rw [← mul_left_comm, ← hu, j4])
        have jT : choose (8 * (m' + 1) - 1) (8 * s + (r - 1)) % 2 = choose m' s % 2 := by
          rcases jS with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · rw [show 8 * (m' + 1) - 1 = 2 * (2 * (2 * m' + 1) + 1) + 1 by omega,
              show 8 * s + (4 - 1) = 2 * (2 * (2 * s) + 1) + 1 by omega, qt, qt, qZ]
          · rw [show 8 * (m' + 1) - 1 = 2 * (2 * (2 * m' + 1) + 1) + 1 by omega,
              show 8 * s + (6 - 1) = 2 * (2 * (2 * s + 1)) + 1 by omega, qt, qZ, qt]
          · rw [show 8 * (m' + 1) - 1 = 2 * (2 * (2 * m' + 1) + 1) + 1 by omega,
              show 8 * s + (2 - 1) = 2 * (2 * (2 * s)) + 1 by omega, qt, qZ, qZ]
        have hm := congr_arg (· % 2) jE
        rw [mul_mod, fg.2.1, one_mul, mod_mod, mul_mod (m' + 1), jT, ← mul_mod] at hm
        have hpm := ff (succ_pos m'); rw [vE] at hpm
        rcases jS with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
          (rw [hu]; split_ifs at hpm ⊢ <;> omega)
    refine ⟨h0, ?_⟩
    rw [show 8 * s + r = (8 * s + (r - 1)) + 1 by rcases jS with h | h | h <;> omega,
      choose_succ_succ]
    rcases (qT m (8 * s + (r - 1))).1 (by rcases jS with h | h | h <;> omega) with ⟨w, hw⟩
    rw [hw, show (8 * s + (r - 1)).succ = 8 * s + r by rcases jS with h | h | h <;> omega,
      show (8 * w + choose (8 * m) (8 * s + r)) % (2 * 2 ^ e) =
        choose (8 * m) (8 * s + r) % (2 * 2 ^ e) by
        rcases jS with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega, h0]
  obtain ⟨m9, f7⟩ := fa 4 1 4 (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨h8m_6, f8⟩ := fa 6 2 2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  obtain ⟨h8m_2, f6⟩ := fa 2 2 2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  norm_num at m9 f7 h8m_6 f8 h8m_2 f6; have f9 : choose (8 * m + 1) (8 * s + 7) % 8 =
      if (m + 3 * s) % 2 = 1 then 4 * (choose m s % 2) else 0 := by
    rw [show 8 * s + 7 = (8 * s + 6) + 1 by omega, choose_succ_succ]
    rcases (qT m (8 * s + 7)).1 (by omega) with ⟨w, hw⟩
    rw [show (8 * s + 6).succ = 8 * s + 7 by omega, hw,
      show (choose (8 * m) (8 * s + 6) + 8 * w) % 8 =
        choose (8 * m) (8 * s + 6) % 8 by omega, h8m_6]
  rw [g9, fb]; refine ⟨f8, f7, ?_, ?_, rfl⟩
  · have f4 : (2 * choose (8 * m) (8 * s + 4)) % 8 =
        2 * (choose (8 * m) (8 * s + 4) % 4) := by omega
    rw [add_mod, f9, f4, m9]; split_ifs <;> omega
  · have f5 : (4 * choose (8 * m) (8 * s)) % 8 = 4 * (choose m s % 2) := by
      rw [← fb]; omega
    rw [add_mod, f6, f5]; by_cases hp : (m + 3 * s) % 2 = 1
    · simp only [hp, ↓reduceIte, one_ne_zero]
      have ga : choose m s % 2 = 0 ∨ choose m s % 2 = 1 := by omega
      rcases ga with h0 | h1
      · rw [h0]
      · rw [h1]
    · have fc : (m + 3 * s) % 2 = 0 := by omega
      rw [if_neg hp, if_pos fc, zero_add, Nat.mod_eq_of_lt (by omega)]
private theorem m16 (d : ℕ) (hd : d < 16) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
    d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by
  rcases (show d < 8 ∨ 8 ≤ d by omega) with _ | _ <;> omega
private theorem pn (r : ℕ) : valBound8 r ≤ valBound16Mod8 r := by
  unfold valBound8 valBound16Mod8; rw [show r % 8 = r % 16 % 8 by omega]
  rcases m16 (r % 16) (by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; exact y6 rfl)

private theorem tJ (A R : PS) (hA : A = sH + sH ^ 4) (hR : R = evenLiftSeries - A) :
    (∀ k : ℕ, k % 16 ∈ rR →
        (8 : ℤ) ∣ sZ k R) ∧
      (∀ q : ℕ, (4 : ℤ) ∣ sZ (16 * q + 12) R) ∧
      (∀ q : ℕ, (2 : ℤ) ∣ sZ (8 * q) R) ∧
      (∀ q : ℕ, (2 : ℤ) ∣ sZ (16 * q + 4) R) ∧
      (4 : ℤ) ∣ sZ 10 R - 2 ∧
      (∀ q : ℕ, 1 ≤ q → (4 : ℤ) ∣ sZ (16 * q + 10) R) ∧
      (8 : ℤ) ∣ sZ 7 R - 4 ∧
      (∀ q : ℕ, 1 ≤ q → (8 : ℤ) ∣ sZ (16 * q + 7) R) ∧
      (8 : ℤ) ∣ sZ 13 R - 4 ∧
      (∀ q : ℕ, 1 ≤ q → (8 : ℤ) ∣ sZ (16 * q + 13) R) := by
  have fa : q6 2 R 0 := fun k => by simpa only [hR, hA, sub_zero] using qq k
  have jI := evenLiftSeries_localization_mod_eight
  have f9 : ∀ k : ℕ, k ≠ 1 → k ≠ 4 → sZ k R = sZ k evenLiftSeries := fun k hk1 hk4 => by
    simp only [hR, hA, vS, vT, vO, vN, hk1, hk4, ↓reduceIte, add_zero,
      sub_zero]
  refine ⟨?_, fun q => (f9 (16 * q + 12) (by omega) (by omega)).symm ▸ jI.2.2.2.1 q,
    fun q => (f9 (8 * q) (by omega) (by omega)).symm ▸ jI.2.2.2.2.1 q,
    fun q => by simpa only [sub_zero] using fa (16 * q + 4),
    by rw [f9 10 (by omega) (by omega)]; exact dvd_sub_comm.mp
        (uX.mp jI.2.2.2.2.2.2.2.1),
    fun q hq => (f9 (16 * q + 10) (by omega) (by omega)).symm ▸ jI.2.2.2.2.2.2.2.2.1 q hq,
    by rw [f9 7 (by omega) (by omega)]; exact dvd_sub_comm.mp
        (uX.mp jI.2.2.2.2.2.2.2.2.2.1),
    fun q hq => (f9 (16 * q + 7) (by omega) (by omega)).symm ▸ jI.2.2.2.2.2.2.2.2.2.2.1 q hq,
    by rw [f9 13 (by omega) (by omega)]; exact dvd_sub_comm.mp
        (uX.mp jI.2.2.2.2.2.2.2.2.2.2.2.1),
    fun q hq => (f9 (16 * q + 13) (by omega) (by omega)).symm ▸ jI.2.2.2.2.2.2.2.2.2.2.2.2 q hq⟩
  intro k hk; by_cases hk1 : k = 1
  · subst hk1; simp only [hR, vS, show sZ 1 evenLiftSeries = 1 from jI.2.1, hA, vT, vO, vN,
      ↓reduceIte, show (1 : ℕ) ≠ 4 from y9 rfl, add_zero, sub_self, dvd_zero]
  · rw [f9 k hk1 (fun h4 => by
      subst h4; simp only [show 4 % 16 = 4 from rfl, rV] at hk; omega)]
    by_cases fq : k % 16 = 1
    · rw [show k = 16 * (k / 16) + 1 by omega]; exact jI.2.2.1 _ (by omega)
    · rw [rR] at hk; exact jI.1 k ((mem_insert.mp hk).resolve_left fq)
private theorem tI (A R : PS) (hA : A = sH + sH ^ 4) (hR : R = evenLiftSeries - A) : ∀ m r,
    (r % 8 = 2 → (4 : ℤ) ∣ sZ r (A ^ (8 * m) * R) -
      (if 10 ≤ r then 2 * sZ (r - 10) (A ^ (8 * m)) else 0)) ∧
    (r % 8 = 5 → (4 : ℤ) ∣ sZ r (A ^ (8 * m) * R)) ∧
    (r % 8 = 3 → (8 : ℤ) ∣ sZ r (A ^ (8 * m) * R)) ∧
    (r % 8 = 6 → (8 : ℤ) ∣ sZ r (A ^ (8 * m) * R) -
      (if 10 ≤ r then 2 * sZ (r - 10) (A ^ (8 * m)) else 0)) ∧
    (r % 8 = 7 → (8 : ℤ) ∣ sZ r (A ^ (8 * m) * R) -
      (if 7 ≤ r then 4 * sZ (r - 7) (A ^ (8 * m)) else 0)) := fun m r => by
  have fa : q6 2 R 0 := fun k => by simpa only [hR, hA, sub_zero] using qq k
  have fb := tJ A R hA hR
  let vA : ℕ → ℕ := fun s =>
    if s % 2 = 1 then 3 else if s % 4 = 2 then 2 else if s % 8 = 4 then 1 else 0
  let wR : ℕ → ℕ → ℕ := fun d k => match d with
    | 0 | 4 | 8 => 1
    | 12 => 2
    | 10 => if k = 10 then 1 else 2
    | 7 => if k = 7 then 2 else 3
    | 13 => if k = 13 then 2 else 3
    | _ => 3
  let vR : ℕ → ℕ := fun k => wR (k % 16) k
  have fF : ∀ s : ℕ, (2 : ℤ) ^ vA s ∣ sZ s (A ^ (8 * m)) := fun s => by
    rw [hA, zC 0]; refine dvd_sum fun j _ => ?_; split_ifs with hj
    · have hd := qT m j; dsimp only [vA]; split_ifs with h1 h2 h3
      · exact natCast_dvd_natCast.mpr (hd.1 (by omega))
      · exact natCast_dvd_natCast.mpr (hd.2.1 (by omega))
      · exact natCast_dvd_natCast.mpr (hd.2.2 (by omega))
      · exact one_dvd _
    · exact dvd_zero _
  have fG : ∀ k : ℕ, (2 : ℤ) ^ vR k ∣ sZ k R := fun k => by
    have h1k : (2 : ℤ) ^ 1 ∣ sZ k R := by simpa only [pow_one, sub_zero] using fa k
    have e9 := m16 (k % 16) (by omega); dsimp only [vR]
    rcases e9 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (rw [h]; first | exact h1k |
        exact fb.1 k (by rw [h]; simp only [rV, true_or, or_true]) |
        simp only [wR])
    · split_ifs with hk
      · rw [hk]; rcases fb.2.2.2.2.2.2.1 with ⟨z, hz⟩
        exact ⟨2 * z + 1, by change _ = 4 * _; omega⟩
      · rw [show k = 16 * (k / 16) + 7 by rw [← h, Nat.div_add_mod]]
        exact fb.2.2.2.2.2.2.2.1 _ (by clear * - h hk; omega)
    · split_ifs with hk
      · exact h1k
      · rw [show k = 16 * (k / 16) + 10 by rw [← h, Nat.div_add_mod]]
        exact fb.2.2.2.2.2.1 _ (by clear * - h hk; omega)
    · rw [show k = 16 * (k / 16) + 12 by rw [← h, Nat.div_add_mod]]; exact fb.2.1 _
    · split_ifs with hk
      · rw [hk]; rcases fb.2.2.2.2.2.2.2.2.1 with ⟨z, hz⟩
        exact ⟨2 * z + 1, by change _ = 4 * _; omega⟩
      · rw [show k = 16 * (k / 16) + 13 by rw [← h, Nat.div_add_mod]]
        exact fb.2.2.2.2.2.2.2.2.2 _ (by clear * - h hk; omega)
  have fy : ∀ {e : ℕ} {p : ℕ × ℕ}, e ≤ vA p.1 + vR p.2 →
      (2 : ℤ) ^ e ∣ sZ p.1 (A ^ (8 * m)) * sZ p.2 R := fun h =>
    dvd_trans (pow_dvd_pow 2 h) (pow_add (2 : ℤ) _ _ ▸ mul_dvd_mul (fF _) (fG _))
  have k3 : ∀ (e j0 : ℕ) (c : ℤ), (∀ p : ℕ × ℕ, p.1 + p.2 = r → p.2 ≠ j0 → e ≤ vA p.1 + vR p.2) →
      (j0 ≤ r → (2 : ℤ) ^ e ∣ sZ (r - j0) (A ^ (8 * m)) * (sZ j0 R - c)) →
      (2 : ℤ) ^ e ∣ sZ r (A ^ (8 * m) * R) -
        if j0 ≤ r then c * sZ (r - j0) (A ^ (8 * m)) else 0 :=
    fun e j0 c ho hc => by
      rw [vL]; by_cases hj : j0 ≤ r
      · rw [if_pos hj, ← add_sum_erase _ _ (show (r - j0,
          j0) ∈ antidiagonal r from uU.mpr (by omega)),
          add_sub_right_comm, mul_comm c, ← mul_sub]
        exact dvd_add (hc hj) (dvd_sum fun p hp => by
          have kF := uU.mp (mem_of_mem_erase hp)
          exact fy (ho p kF fun h => (mem_erase.mp hp).1 (Prod.ext (by omega) h)))
      · rw [if_neg hj, sub_zero]; exact dvd_sum fun p hp => by
          have kF := uU.mp hp; exact fy (ho p kF (by omega))
  have fH : ∀ (e : ℕ) (p : ℕ × ℕ),
      (e = 2 ∧ p.1 + p.2 = r ∧ (r % 8 = 5 ∨ (r % 8 = 2 ∧ p.2 ≠ 10))) ∨
      (e = 3 ∧ p.1 + p.2 = r ∧ (r % 8 = 3 ∨ (r % 8 = 6 ∧ p.2 ≠ 10) ∨ (r % 8 = 7 ∧ p.2 ≠ 7))) →
      e ≤ vA p.1 + vR p.2 := fun e ⟨a, b⟩ hc => by
    clear * - vA vR wR hc; dsimp only at hc ⊢
    by_cases ha1 : a % 2 = 1
    · dsimp only [vA]; rw [if_pos ha1]; omega
    · have hR1 : ∀ d k, 1 ≤ wR d k := fun d k => by
        match d with
        | 0 | 4 | 8 | 12 | 1 | 2 | 3 | 5 | 6 | 9 | 11 | 14 | 15 | _ + 16 => exact y6 rfl
        | 7 | 10 | 13 => dsimp only [wR]; split_ifs <;> exact y6 rfl
      by_cases ha2 : a % 4 = 2
      · have := hR1 (b % 16) b; dsimp only [vA, vR]; rw [if_neg ha1, if_pos ha2]; omega
      · dsimp only [vA, vR]; rw [if_neg ha1, if_neg ha2]
        by_cases hsp : b = 7 ∨ b = 10 ∨ b = 13
        · rcases hsp with rfl | rfl | rfl
          · rw [show wR (7 % 16) 7 = 2 from rfl]; split_ifs <;> omega
          · rw [show wR (10 % 16) 10 = 1 from rfl]; split_ifs <;> omega
          · rw [show wR (13 % 16) 13 = 2 from rfl]; split_ifs <;> omega
        · have h3 : ∀ d < 16, d ≠ 0 → d ≠ 4 → d ≠ 8 → d ≠ 10 → d ≠ 12 → wR d b = 3 :=
            fun d hd h0 h4 h8 h10 h12 => by
              match d with
              | 0 | 4 | 8 | 10 | 12 | _ + 16 => omega
              | 7 | 13 => exact if_neg (by omega)
              | 1 | 2 | 3 | 5 | 6 | 9 | 11 | 14 | 15 => rfl
          by_cases hd : b % 16 = 0 ∨ b % 16 = 4 ∨ b % 16 = 8 ∨ b % 16 = 10 ∨ b % 16 = 12
          · rcases hd with h | h | h | h | h
            · have : b % 8 = 0 := by clear * - h; omega
              rw [h]; dsimp only [wR]; split_ifs <;> omega
            · have : b % 8 = 4 := by clear * - h; omega
              rw [h]; dsimp only [wR]; split_ifs <;> omega
            · have : b % 8 = 0 := by clear * - h; omega
              rw [h]; dsimp only [wR]; split_ifs <;> omega
            · have : b % 8 = 2 := (by omega)
              rw [h, show wR 10 b = 2 from if_neg (by omega)]; split_ifs <;> omega
            · have : b % 8 = 4 := by clear * - h; omega
              rw [h]; dsimp only [wR]; split_ifs <;> omega
          · rw [h3 (b % 16) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            omega
  refine ⟨fun hr => k3 2 10 2 (fun p hp j1 => fH 2 p (Or.inl ⟨rfl, hp, Or.inr ⟨hr, j1⟩⟩))
      (fun _ => uV fb.2.2.2.2.1 _), fun hr => by
      rw [vL]; exact dvd_sum fun p hp =>
        fy (e := 2) (fH 2 p (Or.inl ⟨rfl, uU.mp hp, Or.inl hr⟩)), fun hr => by
      rw [vL]; exact dvd_sum fun p hp =>
        fy (e := 3) (fH 3 p (Or.inr ⟨rfl, uU.mp hp, Or.inl hr⟩)),
    fun hr => k3 3 10 2 (fun p hp j1 => fH 3 p (Or.inr ⟨rfl, hp, Or.inr (Or.inl ⟨hr, j1⟩)⟩))
      (fun _ => by
        have h1 : (2 : ℤ) ^ 1 ∣ sZ (r - 10) (A ^ (8 * m)) := by
          have := fF (r - 10); rwa [show vA (r - 10) = 1 by dsimp only [vA]; split_ifs <;>
            omega] at this
        simpa only [show (2 : ℤ) ^ 1 * 4 = 2 ^ 3 from rfl] using mul_dvd_mul h1 fb.2.2.2.2.1),
    fun hr => k3 3 7 4
      (fun p hp j1 => fH 3 p (Or.inr ⟨rfl, hp, Or.inr (Or.inr ⟨hr, j1⟩)⟩))
      (fun _ => uV fb.2.2.2.2.2.2.1 _)⟩
private theorem v4 : ∃ A R : PS, (∀ (m r : ℕ), (r % 8 = 2 → (4 : ℤ) ∣ sZ r (A ^ (8 * m) * R) -
          (if 10 ≤ r then 2 * sZ (r - 10) (A ^ (8 * m)) else 0)) ∧
        (r % 8 = 5 → (4 : ℤ) ∣ sZ r (A ^ (8 * m) * R)) ∧
        (r % 8 = 3 → (8 : ℤ) ∣ sZ r (A ^ (8 * m) * R)) ∧
        (r % 8 = 6 → (8 : ℤ) ∣ sZ r (A ^ (8 * m) * R) -
          (if 10 ≤ r then 2 * sZ (r - 10) (A ^ (8 * m)) else 0)) ∧
        (r % 8 = 7 → (8 : ℤ) ∣ sZ r (A ^ (8 * m) * R) -
          (if 7 ≤ r then 4 * sZ (r - 7) (A ^ (8 * m)) else 0))) ∧
    (∀ (e k j0 : ℕ), e + 3 * j0 = k → sZ k (A ^ e) = (choose e j0 : ℤ)) ∧
    (∀ (e k : ℕ), (k < e ∨ (k - e) % 3 ≠ 0) → sZ k (A ^ e) = 0) ∧
    (∀ (d r sh : ℕ), (d = 2 ∨ d = 4) → (sh = 0 ∨ (sh ≤ r ∧ (r - sh) % 8 = 1)) →
      (∀ m : ℕ, (2 * (d : ℤ)) ∣ sZ r (A ^ (8 * m + 1)) +
        ((8 * m + 1 : ℕ) : ℤ) * sZ r (A ^ (8 * m) * R) -
        if sh = 0 then 0 else (d : ℤ) * sZ (r - sh) (A ^ (8 * m + 1))) →
      (2 * (d : ℤ)) ∣ halfThetaRevCoeff r -
        if sh = 0 then 0 else (d : ℤ) * halfThetaRevCoeff (r - sh)) := by
  obtain ⟨A, hA⟩ : ∃ A : PS, A = sH + sH ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : PS, R = evenLiftSeries - A := ⟨_, rfl⟩
  have fJ : evenLiftSeries = A + R := by simp only [hR, add_sub_cancel]
  have fa : q6 2 R 0 := fun k => by simpa only [hR, hA, sub_zero] using qq k
  have f8 := tI A R hA hR
  have fg : ∀ r : ℕ, (8 : ℤ) ∣ halfThetaRevCoeff r -
        ∑ m ∈ range (r + 1), oddSquareRevCoeff m * (sZ r (A ^ (8 * m + 1)) +
            ((8 * m + 1 : ℕ) : ℤ) * sZ r (A ^ (8 * m) * R)) := by
    intro r; have ff : halfThetaRevCoeff r = ∑ m ∈ range (r + 1), oddSquareRevCoeff m *
          sZ r (evenLiftSeries ^ (8 * m + 1)) := by
      have h := congr_arg (sZ r) z9
      rw [show sZ r halfThetaRev = halfThetaRevCoeff r from vK _ _, qB zA] at h
      rw [h]; set g9 := (range (r + 1)).filter (fun m => 8 * m + 1 ≤ r)
      have jC : ∀ a ∈ g9, ∀ b ∈ g9, 8 * a + 1 = 8 * b + 1 → a = b :=
        fun _ _ _ _ j3 => by omega
      have hH : g9.image (fun m => 8 * m + 1) ⊆ range (r + 1) := by
        intro n hn; simp only [g9, mem_image, mem_filter, r1] at hn ⊢
        rcases hn with ⟨m, ⟨_, hm⟩, rfl⟩; omega
      rw [← sum_subset hH, sum_image jC]
      · symm; rw [← sum_subset (show g9 ⊆ _ from filter_subset _ _)]
        · apply r4; intro m _; simp only [oddSquareRev, vK,
            show (8 * m + 1) % 8 = 1 by omega, ↓reduceIte, show (8 * m + 1) / 8 = m by omega]
        · intro m hm hnm; rw [mem_filter] at hnm
          have kB : r < 8 * m + 1 := by by_contra hle; exact hnm ⟨hm, by omega⟩
          rw [qE zA kB, mul_zero]
      · intro n hn hni; rw [r1] at hn; have gg : n % 8 ≠ 1 := by
          intro h1; apply hni; simp only [g9, mem_image, mem_filter, r1]
          exact ⟨n / 8, ⟨by omega, by omega⟩, by omega⟩
        simp only [oddSquareRev, vK, gg, ↓reduceIte, zero_mul]
    rw [ff, ← sum_sub_distrib]; apply dvd_sum; intro m _; rw [← mul_sub, fJ]
    apply uV; have gd := zV (A := A) m fa r
    simpa only [vS, vT, vM] using gd
  have fd : ∀ (q K : ℕ), q ≤ K → (2 : ℤ) ∣ halfThetaRevCoeff (8 * q + 1) -
        ∑ m ∈ range (K + 1), oddSquareRevCoeff m * sZ (8 * q + 1) (A ^ (8 * m + 1)) := by
    intro q K hqK; have hc := dvd_trans (⟨4, rfl⟩ : (2 : ℤ) ∣ 8) (fg (8 * q + 1))
    have gb : ∀ m : ℕ, (2 : ℤ) ∣ sZ (8 * q + 1) (A ^ (8 * m) * R) := by
      intro m; rw [vL]
      exact dvd_sum fun p _ => uV (by simpa only [sub_zero] using fa p.2) _
    have gc : (2 : ℤ) ∣ (∑ m ∈ range (8 * q + 1 + 1), oddSquareRevCoeff m *
          (sZ (8 * q + 1) (A ^ (8 * m + 1)) +
            ((8 * m + 1 : ℕ) : ℤ) * sZ (8 * q + 1) (A ^ (8 * m) * R))) -
        ∑ m ∈ range (8 * q + 1 + 1), oddSquareRevCoeff m * sZ (8 * q + 1) (A ^ (8 * m + 1)) := by
      rw [← sum_sub_distrib]; apply dvd_sum; intro m _
      rw [show oddSquareRevCoeff m * (sZ (8 * q + 1) (A ^ (8 * m + 1)) +
            ((8 * m + 1 : ℕ) : ℤ) * sZ (8 * q + 1) (A ^ (8 * m) * R)) -
        oddSquareRevCoeff m * sZ (8 * q + 1) (A ^ (8 * m + 1)) =
        oddSquareRevCoeff m * ((8 * m + 1 : ℕ) : ℤ) * sZ (8 * q + 1) (A ^ (8 * m) * R) by ring]
      exact uV (gb m) _
    have fD : ∑ m ∈ range (8 * q + 1 + 1), oddSquareRevCoeff m *
        sZ (8 * q + 1) (A ^ (8 * m + 1)) =
        ∑ m ∈ range (K + 1), oddSquareRevCoeff m * sZ (8 * q + 1) (A ^ (8 * m + 1)) := by
      have hA0 : sZ 0 A = 0 := by
        simp only [hA, vT, vO, vN, rD,
          show (0 : ℕ) ≠ 4 from y9 rfl, ↓reduceIte, add_zero]
      have fk : ∀ L : ℕ, q ≤ L → ∑ m ∈ range (L + 1), oddSquareRevCoeff m *
            sZ (8 * q + 1) (A ^ (8 * m + 1)) =
          ∑ m ∈ range (q + 1), oddSquareRevCoeff m * sZ (8 * q + 1) (A ^ (8 * m + 1)) := by
        intro L hqL; symm; apply sum_subset (range_subset_range.mpr (by omega)); intro m _ hmq
        rw [r1] at hmq; rw [qE hA0 (by omega : 8 * q + 1 < 8 * m + 1), mul_zero]
      rw [fk (8 * q + 1) (by omega), fk K hqK]
    rw [← fD]; simpa only [sub_add_sub_cancel] using dvd_add hc gc
  have fB : ∀ (e k j0 : ℕ), e + 3 * j0 = k → sZ k (A ^ e) = (choose e j0 : ℤ) := by
    intro e k j0 j3; rw [hA, zC 0]; by_cases hj : j0 ≤ e
    · rw [sum_eq_single j0]
      · simp only [j3, ↓reduceIte]
      · intro j _ j1; simp only [show e + 3 * j ≠ k by omega, ↓reduceIte]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    · rw [choose_eq_zero_of_lt (by omega), Nat.cast_zero]; apply r5; intro j hjm
      rw [r1] at hjm; simp only [show e + 3 * j ≠ k by omega, ↓reduceIte]
  have fK : ∀ (e k : ℕ), (k < e ∨ (k - e) % 3 ≠ 0) → sZ k (A ^ e) = 0 := by
    intro e k hcond; rw [hA, zC 0]; apply r5; intro j _
    simp only [show e + 3 * j ≠ k by omega, ↓reduceIte]
  have fw : ∀ (d r sh : ℕ), (d = 2 ∨ d = 4) → (sh = 0 ∨ (sh ≤ r ∧ (r - sh) % 8 = 1)) →
      (∀ m : ℕ, (2 * (d : ℤ)) ∣ sZ r (A ^ (8 * m + 1)) +
        ((8 * m + 1 : ℕ) : ℤ) * sZ r (A ^ (8 * m) * R) -
        if sh = 0 then 0 else (d : ℤ) * sZ (r - sh) (A ^ (8 * m + 1))) →
      (2 * (d : ℤ)) ∣ halfThetaRevCoeff r -
        if sh = 0 then 0 else (d : ℤ) * halfThetaRevCoeff (r - sh) := fun d r sh hd hsh hm => by
    have hc : (2 * (d : ℤ)) ∣ halfThetaRevCoeff r - ∑ m ∈ range (r + 1), oddSquareRevCoeff m *
        (sZ r (A ^ (8 * m + 1)) + ((8 * m + 1 : ℕ) : ℤ) * sZ r (A ^ (8 * m) * R)) :=
      dvd_trans (hd.elim (fun h => h ▸ ⟨2, rfl⟩) (fun h => h ▸ ⟨1, rfl⟩)) (fg r)
    have gf : (2 * (d : ℤ)) ∣ (∑ m ∈ range (r + 1), oddSquareRevCoeff m *
        (sZ r (A ^ (8 * m + 1)) + ((8 * m + 1 : ℕ) : ℤ) * sZ r (A ^ (8 * m) * R))) -
        if sh = 0 then 0 else (d : ℤ) * ∑ m ∈ range (r + 1),
          oddSquareRevCoeff m * sZ (r - sh) (A ^ (8 * m + 1)) := by
      by_cases h0 : sh = 0
      · simp only [h0, ↓reduceIte, sub_zero]
        exact dvd_sum fun m _ => uV (by
          simpa only [h0, ↓reduceIte, sub_zero] using hm m) _
      · simp only [h0, ↓reduceIte, mul_sum, ← sum_sub_distrib]; exact dvd_sum fun m _ => by
          have := uW (hm m) (oddSquareRevCoeff m)
          simp only [h0, ↓reduceIte] at this; convert this using 1; ring
    have gh : (2 * (d : ℤ)) ∣ (if sh = 0 then 0 else (d : ℤ) * ∑ m ∈ range (r + 1),
          oddSquareRevCoeff m * sZ (r - sh) (A ^ (8 * m + 1))) -
        if sh = 0 then 0 else (d : ℤ) * halfThetaRevCoeff (r - sh) := by
      by_cases h0 : sh = 0
      · simp only [h0, ↓reduceIte, sub_self, dvd_zero]
      · rcases hsh with rfl | ⟨hle, h1⟩
        · exact absurd rfl h0
        · simp only [h0, ↓reduceIte, ← mul_sub, mul_comm (2 : ℤ)]
          have hq := dvd_sub_comm.mp (fd ((r - sh) / 8) r (by omega))
          rw [show 8 * ((r - sh) / 8) + 1 = r - sh by omega] at hq
          exact mul_dvd_mul_left (d : ℤ) hq
    simpa only [sub_add_sub_cancel] using dvd_add (dvd_add hc gf) gh
  exact ⟨A, R, f8, fB, fK, fw⟩

private def uN (A R : PS) : Prop := ∀ (d r sh : ℕ), (d = 2 ∨ d = 4) →
  (sh = 0 ∨ (sh ≤ r ∧ (r - sh) % 8 = 1)) → (∀ m : ℕ, (2 * (d : ℤ)) ∣ sZ r (A ^ (8 * m + 1)) +
    ((8 * m + 1 : ℕ) : ℤ) * sZ r (A ^ (8 * m) * R) -
    if sh = 0 then 0 else (d : ℤ) * sZ (r - sh) (A ^ (8 * m + 1))) →
  (2 * (d : ℤ)) ∣ halfThetaRevCoeff r - if sh = 0 then 0 else (d : ℤ) * halfThetaRevCoeff (r - sh)
private theorem tL (A R : PS)
    (f8 : ∀ m r, (r % 8 = 2 → (4 : ℤ) ∣ sZ r (A ^ (8 * m) * R) -
        (if 10 ≤ r then 2 * sZ (r - 10) (A ^ (8 * m)) else 0)) ∧
      (r % 8 = 5 → (4 : ℤ) ∣ sZ r (A ^ (8 * m) * R)) ∧
      (r % 8 = 3 → (8 : ℤ) ∣ sZ r (A ^ (8 * m) * R)))
    (fB : ∀ e k j0, e + 3 * j0 = k → sZ k (A ^ e) = (choose e j0 : ℤ))
    (fK : ∀ e k, (k < e ∨ (k - e) % 3 ≠ 0) → sZ k (A ^ e) = 0) (fw : uN A R) :
    ((4 : ℤ) ∣ halfThetaRevCoeff 2 ∧ ∀ q : ℕ,
      halfThetaRevCoeff (8 * q + 10) ≡ 2 * halfThetaRevCoeff (8 * q + 1) [ZMOD 4]) ∧
    (∀ (d r sh a j0 : ℕ),
      ((d = 4 ∧ r % 8 = 3 ∧ a = 19 ∧ j0 = 6 ∧ sh = (if r % 16 = 11 ∧ 27 ≤ r then 18 else 0)) ∨
       (d = 2 ∧ r % 8 = 5 ∧ a = 13 ∧ j0 = 4 ∧ sh = (if r % 16 = 5 ∧ 21 ≤ r then 12 else 0))) →
      (2 * (d : ℤ)) ∣ halfThetaRevCoeff r -
        if sh = 0 then 0 else (d : ℤ) * halfThetaRevCoeff (r - sh)) := by
  have fx : ∀ {a b n : ℤ}, n ∣ a - b → a ≡ b [ZMOD n] := fun h =>
    uX.mpr (by simpa only [neg_sub] using h.neg_right)
  have f7 : ∀ (m r : ℕ), r % 8 = 2 → (4 : ℤ) ∣ sZ r (A ^ (8 * m + 1)) := fun m r hr => by
      by_cases hc : r < 8 * m + 1 ∨ (r - (8 * m + 1)) % 3 ≠ 0
      · rw [fK _ _ hc]; exact dvd_zero 4
      · set j := (r - (8 * m + 1)) / 3
        rw [fB (8 * m + 1) r j (by omega), show j = j - 1 + 1 by omega,
          choose_succ_succ, Nat.cast_add]
        exact dvd_add (natCast_dvd_natCast.mpr ((qT m (j - 1)).2.1 (by omega)))
          (natCast_dvd_natCast.mpr (dvd_trans ⟨2, rfl⟩ ((qT m (j - 1 + 1)).1 (by omega))))
  have fr : (4 : ℤ) ∣ halfThetaRevCoeff 2 ∧
      ∀ q : ℕ, halfThetaRevCoeff (8 * q + 10) ≡ 2 * halfThetaRevCoeff (8 * q + 1) [ZMOD 4] :=
    ⟨by
      simpa using fw 2 2 0 (Or.inl rfl) (Or.inl rfl) fun m => by
        simpa only [↓reduceIte, sub_zero, Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 from rfl] using
          dvd_add (f7 m 2 (by omega))
            (uV (by simpa using (f8 m 2).1 (by omega)) _), fun q => fx (by
        simpa only [Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 from rfl,
          show (9 : ℕ) ≠ 0 from y9 rfl, ↓reduceIte, show 8 * q + 10 - 9 = 8 * q + 1 from rfl] using
          fw 2 (8 * q + 10) 9 (Or.inl rfl) (Or.inr ⟨by omega, by omega⟩) fun m => by
            simp only [show (9 : ℕ) ≠ 0 from y9 rfl, ↓reduceIte, Nat.cast_ofNat,
              show (2 : ℤ) * 2 = 4 from rfl, show 8 * q + 10 - 9 = 8 * q + 1 from rfl]
            rw [show sZ (8 * q + 10) (A ^ (8 * m + 1)) + ((8 * m + 1 : ℕ) : ℤ) *
                sZ (8 * q + 10) (A ^ (8 * m) * R) -
                2 * sZ (8 * q + 1) (A ^ (8 * m + 1)) =
                sZ (8 * q + 10) (A ^ (8 * m + 1)) + ((8 * m + 1 : ℕ) : ℤ) *
                (sZ (8 * q + 10) (A ^ (8 * m) * R) - 2 * sZ (8 * q) (A ^ (8 * m))) +
                4 * (4 * (m : ℤ) * sZ (8 * q) (A ^ (8 * m))) +
                2 * (sZ (8 * q) (A ^ (8 * m)) -
                  sZ (8 * q + 1) (A ^ (8 * m + 1))) by
                simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring]
            refine dvd_add (dvd_add (dvd_add (f7 m _ (by omega))
              (uV (by
                simpa only [show 10 ≤ 8 * q + 10 by omega, ↓reduceIte,
                  show 8 * q + 10 - 10 = 8 * q by omega] using
                  (f8 m (8 * q + 10)).1 (by omega)) _)) (rK 4 _)) ?_
            refine (show (2 : ℤ) * 2 = 4 from rfl) ▸ mul_dvd_mul_left (2 : ℤ) ?_
            by_cases hc : q < m ∨ (q - m) % 3 ≠ 0
            · rw [fK _ _ (by omega), fK _ _ (by omega), sub_zero]; exact dvd_zero 2
            · rw [fB (8 * m) (8 * q) (8 * ((q - m) / 3)) (by omega),
                fB (8 * m + 1) (8 * q + 1) (8 * ((q - m) / 3)) (by omega)]
              have := (pM m ((q - m) / 3)).2.2.2.2; omega)⟩
  have f5 : ∀ (d r sh a j0 : ℕ),
      ((d = 4 ∧ r % 8 = 3 ∧ a = 19 ∧ j0 = 6 ∧ sh = (if r % 16 = 11 ∧ 27 ≤ r then 18 else 0)) ∨
       (d = 2 ∧ r % 8 = 5 ∧ a = 13 ∧ j0 = 4 ∧ sh = (if r % 16 = 5 ∧ 21 ≤ r then 12 else 0))) →
      (2 * (d : ℤ)) ∣ halfThetaRevCoeff r -
        if sh = 0 then 0 else (d : ℤ) * halfThetaRevCoeff (r - sh) := fun d r sh a j0 hcs =>
    fw d r sh (by rcases hcs with h | h <;> omega)
      (by rcases hcs with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> split_ifs <;> omega) fun m => by
        have fc : (2 * (d : ℤ)) ∣ sZ r (A ^ (8 * m) * R) := by
          rcases hcs with ⟨rfl, hr, _, _, _⟩ | ⟨rfl, hr, _, _, _⟩
          · simpa using (f8 m r).2.2 hr
          · simpa using (f8 m r).2.1 hr
        rw [add_sub_right_comm]; refine dvd_add ?_ (uV fc _)
        by_cases j8 : r < 8 * m + a ∨ (r - (8 * m + a)) % 24 ≠ 0
        · rw [fK _ _ (by rcases hcs with h | h <;> omega)]
          by_cases hs0 : sh = 0
          · simp only [hs0, ↓reduceIte, sub_zero, dvd_zero]
          · rw [if_neg hs0, fK _ _ (by
              rcases hcs with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
                split_ifs at hs0 ⊢ <;> omega), mul_zero, sub_zero]; exact dvd_zero _
        · set s := (r - (8 * m + a)) / 24; have fC := pM m s
          rcases hcs with ⟨rfl, hr, rfl, rfl, rfl⟩ | ⟨rfl, hr, rfl, rfl, rfl⟩
          · rw [fB (8 * m + 1) r (8 * s + 6) (by omega)]; have j4 := fC.1
            by_cases f4 : r % 16 = 11 ∧ 27 ≤ r
            · simp only [f4, and_self, ↓reduceIte, show (18 : ℕ) ≠ 0 from y9 rfl,
                show (m + 3 * s) % 2 = 1 by omega] at j4 ⊢
              rw [fB (8 * m + 1) (r - 18) (8 * s) (by omega)]; omega
            · simp only [f4, ↓reduceIte, sub_zero, show (m + 3 * s) % 2 ≠ 1 by omega] at j4 ⊢
              omega
          · rw [fB (8 * m + 1) r (8 * s + 4) (by omega)]; have j4 := fC.2.1
            by_cases h5 : r % 16 = 5 ∧ 21 ≤ r
            · simp only [h5, and_self, ↓reduceIte, show (12 : ℕ) ≠ 0 from y9 rfl,
                show (m + 3 * s) % 2 = 1 by omega] at j4 ⊢
              rw [fB (8 * m + 1) (r - 12) (8 * s) (by omega)]; omega
            · simp only [h5, ↓reduceIte, sub_zero, show (m + 3 * s) % 2 ≠ 1 by omega] at j4 ⊢
              omega
  exact ⟨fr, f5⟩
private theorem tM (A R : PS)
    (f8 : ∀ m r, r % 8 = 7 → (8 : ℤ) ∣ sZ r (A ^ (8 * m) * R) -
      (if 7 ≤ r then 4 * sZ (r - 7) (A ^ (8 * m)) else 0))
    (fB : ∀ e k j0, e + 3 * j0 = k → sZ k (A ^ e) = (choose e j0 : ℤ))
    (fK : ∀ e k, (k < e ∨ (k - e) % 3 ≠ 0) → sZ k (A ^ e) = 0) (fw : uN A R) :
    (∀ q : ℕ, halfThetaRevCoeff (16 * q + 7) ≡ 4 * halfThetaRevCoeff (16 * q + 1) [ZMOD 8]) ∧
    ∀ q : ℕ, (8 : ℤ) ∣ halfThetaRevCoeff (16 * q + 15) := by
  have fx : ∀ {a b n : ℤ}, n ∣ a - b → a ≡ b [ZMOD n] := fun h =>
    uX.mpr (by simpa only [neg_sub] using h.neg_right)
  have h7 : ∀ r : ℕ, r % 8 = 7 → (8 : ℤ) ∣ halfThetaRevCoeff r -
      if (if r % 16 = 7 then 6 else 0) = 0 then 0
      else 4 * halfThetaRevCoeff (r - if r % 16 = 7 then 6 else 0) := fun r hr => by
    simpa only [Nat.cast_ofNat, show (2 : ℤ) * 4 = 8 from rfl] using
      fw 4 r (if r % 16 = 7 then 6 else 0) (Or.inr rfl) (by split_ifs <;> omega) fun m => by
        have fc := (f8 m r) hr; rw [if_pos (by omega : 7 ≤ r)] at fc
        set sh := if r % 16 = 7 then 6 else 0
        simp only [Nat.cast_ofNat, show (2 : ℤ) * 4 = 8 from rfl]
        rw [show sZ r (A ^ (8 * m + 1)) + ((8 * m + 1 : ℕ) : ℤ) * sZ r (A ^ (8 * m) * R) -
            (if sh = 0 then 0 else 4 * sZ (r - sh) (A ^ (8 * m + 1))) =
            (sZ r (A ^ (8 * m + 1)) + 4 * sZ (r - 7) (A ^ (8 * m)) -
              if sh = 0 then 0 else 4 * sZ (r - sh) (A ^ (8 * m + 1))) +
            ((8 * m + 1 : ℕ) : ℤ) * (sZ r (A ^ (8 * m) * R) -
              4 * sZ (r - 7) (A ^ (8 * m))) +
            8 * (4 * (m : ℤ) * sZ (r - 7) (A ^ (8 * m))) by
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring]
        refine dvd_add (dvd_add ?_ (uV fc _)) (rK 8 _)
        by_cases j8 : r < 8 * m + 7 ∨ (r - (8 * m + 7)) % 24 ≠ 0
        · rw [fK _ _ (by omega), fK _ _ (by omega), mul_zero, add_zero]
          by_cases jX : r % 16 = 7
          · simp only [sh, jX, ↓reduceIte, show (6 : ℕ) ≠ 0 from y9 rfl,
              fK (8 * m + 1) (r - 6) (by omega), mul_zero, sub_zero, dvd_zero]
          · simp only [sh, jX, ↓reduceIte, sub_zero, dvd_zero]
        · set s := (r - (8 * m + 7)) / 24; rw [fB (8 * m + 1) r (8 * s + 2) (by omega),
            fB (8 * m) (r - 7) (8 * s) (by omega)]
          have j4 := (pM m s).2.2.2.1; by_cases jX : r % 16 = 7
          · simp only [sh, jX, ↓reduceIte, show (6 : ℕ) ≠ 0 from y9 rfl,
              show (m + 3 * s) % 2 = 0 by omega] at j4 ⊢
            rw [fB (8 * m + 1) (r - 6) (8 * s) (by omega)]; omega
          · simp only [sh, jX, ↓reduceIte, sub_zero, show (m + 3 * s) % 2 ≠ 0 by omega] at j4 ⊢
            omega
  exact ⟨fun q => fx (by
      simpa only [show (16 * q + 7) % 16 = 7 by omega, ↓reduceIte, show (6 : ℕ) ≠ 0 from y9 rfl,
        show 16 * q + 7 - 6 = 16 * q + 1 from rfl] using h7 (16 * q + 7) (by omega)), fun q => by
      simpa only [show (16 * q + 15) % 16 ≠ 7 by omega, ↓reduceIte, sub_zero] using
      h7 (16 * q + 15) (by omega)⟩

/-- Shift congruences mod `2, 4, 8` and `2`-adic bounds for `halfThetaRevCoeff`. -/
theorem halfThetaRev_shift_congruences : (∀ q : ℕ, (2 : ℤ) ∣ halfThetaRevCoeff (8 * q)) ∧
      (∀ q : ℕ, halfThetaRevCoeff (8 * q + 4) ≡ halfThetaRevCoeff (8 * q + 1) [ZMOD 2]) ∧
      (4 : ℤ) ∣ halfThetaRevCoeff 2 ∧
      (∀ q : ℕ, halfThetaRevCoeff (8 * q + 10) ≡ 2 * halfThetaRevCoeff (8 * q + 1) [ZMOD 4]) ∧
      (∀ q : ℕ, (8 : ℤ) ∣ halfThetaRevCoeff (16 * q + 3)) ∧
      (8 : ℤ) ∣ halfThetaRevCoeff 11 ∧
      (∀ q : ℕ, halfThetaRevCoeff (16 * q + 27) ≡ 4 * halfThetaRevCoeff (16 * q + 9) [ZMOD 8]) ∧
      (4 : ℤ) ∣ halfThetaRevCoeff 5 ∧
      (∀ q : ℕ, (4 : ℤ) ∣ halfThetaRevCoeff (16 * q + 13)) ∧
      (∀ q : ℕ, halfThetaRevCoeff (16 * q + 21) ≡ 2 * halfThetaRevCoeff (16 * q + 9) [ZMOD 4]) ∧
      (∀ q : ℕ, (8 : ℤ) ∣ halfThetaRevCoeff (8 * q + 6)) ∧
      (∀ q : ℕ, halfThetaRevCoeff (16 * q + 7) ≡ 4 * halfThetaRevCoeff (16 * q + 1) [ZMOD 8]) ∧
      (∀ q : ℕ, (8 : ℤ) ∣ halfThetaRevCoeff (16 * q + 15)) ∧
      (∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ valBound8 r ∣ halfThetaRevCoeff r) ∧
      (∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ valBound16Mod8 r ∣ halfThetaRevCoeff r) := by
  rcases v4 with ⟨A, R, f8, fB, fK, fw⟩
  have fx : ∀ {a b n : ℤ}, n ∣ a - b → a ≡ b [ZMOD n] := fun h =>
    uX.mpr (by simpa only [neg_sub] using h.neg_right)
  rcases tL A R (fun m r => ⟨(f8 m r).1, (f8 m r).2.1, (f8 m r).2.2.1⟩) fB fK fw with ⟨fr, f5⟩
  have fs : (∀ q : ℕ, (8 : ℤ) ∣ halfThetaRevCoeff (16 * q + 3)) ∧ (8 : ℤ) ∣ halfThetaRevCoeff 11 ∧
      ∀ q : ℕ, halfThetaRevCoeff (16 * q + 27) ≡ 4 * halfThetaRevCoeff (16 * q + 9) [ZMOD 8] :=
    ⟨fun q => by
        simpa [show (16 * q + 3) % 16 ≠ 11 by omega] using
        f5 4 (16 * q + 3) 0 19 6 (Or.inl ⟨rfl, by omega, rfl, rfl, by rw [if_neg (by omega)]⟩),
     by simpa using f5 4 11 0 19 6 (Or.inl ⟨rfl, by omega, rfl, rfl, by rw [if_neg (by omega)]⟩),
     fun q => fx (by
        simpa only [Nat.cast_ofNat, show (2 : ℤ) * 4 = 8 from rfl,
          show (18 : ℕ) ≠ 0 from y9 rfl, ↓reduceIte,
          show 16 * q + 27 - 18 = 16 * q + 9 from rfl] using
          f5 4 (16 * q + 27) 18 19 6
            (Or.inl ⟨rfl, by omega, rfl, rfl, by rw [if_pos ⟨by omega, by omega⟩]⟩))⟩
  have ft : (4 : ℤ) ∣ halfThetaRevCoeff 5 ∧ (∀ q : ℕ, (4 : ℤ) ∣ halfThetaRevCoeff (16 * q + 13)) ∧
      ∀ q : ℕ, halfThetaRevCoeff (16 * q + 21) ≡ 2 * halfThetaRevCoeff (16 * q + 9) [ZMOD 4] :=
    ⟨by simpa using f5 2 5 0 13 4 (Or.inr ⟨rfl, by omega, rfl, rfl, by rw [if_neg (by omega)]⟩),
     fun q => by
       simpa using f5 2 (16 * q + 13) 0 13 4
         (Or.inr ⟨rfl, by omega, rfl, rfl, by rw [if_neg (by omega)]⟩), fun q => fx (by
        simpa only [Nat.cast_ofNat, show (2 : ℤ) * 2 = 4 from rfl,
          show (12 : ℕ) ≠ 0 from y9 rfl, ↓reduceIte,
          show 16 * q + 21 - 12 = 16 * q + 9 from rfl] using
          f5 2 (16 * q + 21) 12 13 4
            (Or.inr ⟨rfl, by omega, rfl, rfl, by rw [if_pos ⟨by omega, by omega⟩]⟩))⟩
  have fu : ∀ q : ℕ, (8 : ℤ) ∣ halfThetaRevCoeff (8 * q + 6) := fun q => by
    set r := 8 * q + 6; simpa using fw 4 r 0 (Or.inr rfl) (Or.inl rfl) fun m => by
      simp only [↓reduceIte, sub_zero, Nat.cast_ofNat, show (2 : ℤ) * 4 = 8 from rfl]
      have fc := (f8 m r).2.2.2.1 (by omega); by_cases h10 : 10 ≤ r
      · rw [if_pos h10] at fc; rw [show sZ r (A ^ (8 * m + 1)) + ((8 * m + 1 : ℕ) : ℤ) *
            sZ r (A ^ (8 * m) * R) = (sZ r (A ^ (8 * m + 1)) +
            2 * sZ (r - 10) (A ^ (8 * m))) + ((8 * m + 1 : ℕ) : ℤ) *
            (sZ r (A ^ (8 * m) * R) - 2 * sZ (r - 10) (A ^ (8 * m))) +
            8 * (2 * (m : ℤ) * sZ (r - 10) (A ^ (8 * m))) by
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring]
        refine dvd_add (dvd_add ?_ (uV fc _)) (rK 8 _)
        by_cases j8 : r < 8 * m + 22 ∨ (r - (8 * m + 22)) % 24 ≠ 0
        · rw [fK _ _ (by omega), fK _ _ (by omega), mul_zero, add_zero]; exact dvd_zero 8
        · rw [fB (8 * m + 1) r (8 * ((r - (8 * m + 22)) / 24) + 7) (by omega),
            fB (8 * m) (r - 10) (8 * ((r - (8 * m + 22)) / 24) + 4) (by omega)]
          have := (pM m ((r - (8 * m + 22)) / 24)).2.2.1; omega
      · rw [if_neg h10, sub_zero] at fc
        have fA : r = 6 := by omega
        rw [fA, fK (8 * m + 1) 6 (by omega), zero_add]; rw [fA] at fc
        exact uV fc _
  have fv := tM A R (fun m r => (f8 m r).2.2.2.2) fB fK fw
  have fE : ∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ valBound16Mod8 r ∣ halfThetaRevCoeff r := by
    clear * - fs ft fu fv; intro r _; have h2 : r % 8 ≠ 1 → r % 8 ≠ 4 →
      (2 : ℤ) ^ 1 ∣ halfThetaRevCoeff r := fun a b => (pow_one (2 : ℤ)).symm ▸ qp.2.2 r a b
    have h8 : r % 8 = r % 16 % 8 := by omega
    unfold valBound16Mod8
    rcases m16 (r % 16) (by omega) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; exact h2 (by omega) (by omega)
    · rw [h]; exact one_dvd _
    · rw [h]; exact h2 (by omega) (by omega)
    · rw [h, show r = 16 * (r / 16) + 3 by omega]; exact fs.1 _
    · rw [h]; exact one_dvd _
    · rw [h]; exact h2 (by omega) (by omega)
    · rw [h, show r = 8 * (r / 8) + 6 by omega]; exact fu _
    · rw [h]; set q := r / 16; rcases uX.mp (fv.1 q) with ⟨z, hz⟩
      exact ⟨halfThetaRevCoeff (16 * q + 1) - 2 * z,
        by rw [show r = 16 * q + 7 by omega]; change _ = (4 : ℤ) * _; omega⟩
    · rw [h]; exact h2 (by omega) (by omega)
    · rw [h]; exact one_dvd _
    · rw [h]; exact h2 (by omega) (by omega)
    · rw [h]; by_cases fz : r = 11
      · rw [fz]; exact dvd_trans ⟨2, rfl⟩ fs.2.1
      · set q := (r - 27) / 16; rcases uX.mp (fs.2.2 q) with ⟨z, hz⟩
        exact ⟨halfThetaRevCoeff (16 * q + 9) - 2 * z,
          by rw [show r = 16 * q + 27 by omega]; change _ = (4 : ℤ) * _; omega⟩
    · rw [h]; exact one_dvd _
    · rw [h, show r = 16 * (r / 16) + 13 by omega]; exact ft.2.1 _
    · rw [h, show r = 8 * (r / 8) + 6 by omega]; exact fu _
    · rw [h, show r = 16 * (r / 16) + 15 by omega]; exact fv.2 _
  have gk : ∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ valBound8 r ∣ halfThetaRevCoeff r :=
    fun r hr => dvd_trans (pow_dvd_pow (2 : ℤ) (pn r)) (fE r hr)
  exact ⟨fun q => qp.2.2 (8 * q) (by omega) (by omega), qp.2.1, fr.1, fr.2, fs.1, fs.2.1, fs.2.2,
    ft.1, ft.2.1, ft.2.2, fu, fv.1, fv.2, gk, fE⟩
private theorem zY {u : ℤ} (hu : Odd u) : q6 2 (p3 u) (p3 1) := by
  intro k; rw [vS]; simp only [p3, vK]; cases k with
  | zero => simp only [↓reduceIte, sub_self, dvd_zero]
  | succ d =>
    simp only [add_one_ne_zero, ↓reduceIte, vE]
    have h1 : (2 : ℤ) ∣ (-u) - (-1) := by rcases hu with ⟨t, rfl⟩; exact ⟨-t, by ring⟩
    induction d with
    | zero => simp only [pow_zero, sub_self, dvd_zero]
    | succ d' ih =>
      rw [pow_succ, pow_succ, show (-u) ^ d' * -u - (-1) ^ d' * -1 =
        ((-u) ^ d' - (-1) ^ d') * (-u) + (-1) ^ d' * ((-u) - (-1)) by ring]
      exact dvd_add (uW ih _) (uV h1 _)
private theorem zX {u : ℤ} (hu : Odd u) :
    q6 2 (mobiusThetaSeries u) seriesA := by
  rw [seriesA, qc u, qc 1]; exact qw (qM u) (qM 1)
    (zY hu) halfThetaRev
private noncomputable def p6 : PS := sY parityBlock
private theorem tN (oct : PS) (hoct : oct = sH + sH ^ 2 + sH ^ 3 + sH ^ 5 + sH ^ 6 + sH ^ 7) :
    ∀ (P : PS), (∀ s : ℕ, s % 8 ≠ 0 → sZ s P = 0) → ∀ k : ℕ, sZ k (oct * P) =
      if k % 8 ∈ rQ then sZ (8 * (k / 8)) P else 0 := by
  intro P hP k
  have gm : ∀ i : ℕ, sZ i oct = if i ∈ rQ then 1 else 0 := by
    intro i; rw [hoct]; simp only [vT, vO, vN, rU]
    by_cases h1 : i = 1
    · subst h1; rfl
    · by_cases h2 : i = 2
      · subst h2; rfl
      · by_cases h3 : i = 3
        · subst h3; rfl
        · by_cases h5 : i = 5
          · subst h5; rfl
          · by_cases h6 : i = 6
            · subst h6; rfl
            · by_cases h7 : i = 7
              · subst h7; rfl
              · simp only [h1, h2, h3, h5, h6, h7, ↓reduceIte, add_zero, or_self]
  rw [vL]; by_cases hk : k % 8 ∈ rQ
  · rw [if_pos hk, sum_eq_single (k % 8, 8 * (k / 8))]
    · rw [gm, if_pos hk, one_mul]
    · intro p hp j1; rw [uU] at hp; by_cases jA : p.2 % 8 = 0
      · rw [gm]; split_ifs with j2
        · have := vF j2
          exact absurd (Prod.ext (by omega) (by omega)) j1
        · rw [zero_mul]
      · rw [hP p.2 jA, mul_zero]
    · intro hE; exact absurd (uU.mpr (by omega)) hE
  · rw [if_neg hk]; apply r5; intro p hp; rw [uU] at hp
    by_cases jA : p.2 % 8 = 0
    · rw [gm, if_neg (by
        intro j2; have := vF j2
        exact hk (by rwa [show k % 8 = p.1 by omega])), zero_mul]
    · rw [hP p.2 jA, mul_zero]
private theorem tO (w1 oct U8 B8 : PS) (fm : sZ 0 w1 = 0)
    (hoct : oct = sH + sH ^ 2 + sH ^ 3 + sH ^ 5 + sH ^ 6 + sH ^ 7)
    (fk : ∀ m k, (2 : ℤ) ∣ sZ k (w1 ^ (8 * m + 1)) - sZ k (oct * (U8 * B8 ^ m)))
    (f7 : ∀ m s, s % 8 ≠ 0 → sZ s (U8 * B8 ^ m) = 0) : ∀ k : ℕ,
    (2 : ℤ) ∣ sZ k (sB w1 oddSquareRev) - (if k % 8 ∈ rQ then
      sZ (8 * (k / 8) + 1) (sB w1 oddSquareRev) else 0) := by
  have gn := tN oct hoct
  intro k; set K := 8 * (k / 8) + 8
  have gg : ∀ j : ℕ, j ≤ K → sZ j (sB w1 oddSquareRev) =
        ∑ m ∈ range (K + 1), oddSquareRevCoeff m * sZ j (w1 ^ (8 * m + 1)) := by
    intro j hj; rw [qB fm]; set g9 := (range (K + 1)).filter (fun m => 8 * m + 1 ≤ j)
    have jC : ∀ a ∈ g9, ∀ b ∈ g9, 8 * a + 1 = 8 * b + 1 → a = b := fun _ _ _ _ h => by omega
    have hH : g9.image (fun m => 8 * m + 1) ⊆ range (j + 1) := by
      intro n hn; simp only [g9, mem_image, mem_filter, r1] at hn ⊢
      rcases hn with ⟨m, ⟨_, hm⟩, rfl⟩; omega
    rw [← sum_subset hH, sum_image jC]
    · symm; rw [← sum_subset (show g9 ⊆ _ from filter_subset _ _)]
      · apply r4; intro m _
        simp only [oddSquareRev, vK, show (8 * m + 1) % 8 = 1 by omega,
          if_true, show (8 * m + 1) / 8 = m by omega]
      · intro m hm hnm; rw [mem_filter] at hnm
        have kB : j < 8 * m + 1 := by by_contra hle; exact hnm ⟨hm, by omega⟩
        rw [qE fm kB, mul_zero]
    · intro n hn hni; rw [r1] at hn; have gk : n % 8 ≠ 1 := fun h1 => hni (by
        simp only [g9, mem_image, mem_filter, r1]
        exact ⟨n / 8, ⟨by omega, by omega⟩, by omega⟩)
      simp only [oddSquareRev, vK, gk, ↓reduceIte, zero_mul]
  rw [gg k (by omega)]; by_cases hk : k % 8 ∈ rQ
  · rw [if_pos hk, gg (8 * (k / 8) + 1) (by omega), ← sum_sub_distrib]; apply dvd_sum; intro m _
    rw [← mul_sub]; apply uV; have h1 := fk m k
    have h2 := fk m (8 * (k / 8) + 1); rw [gn _ (f7 m), if_pos hk] at h1
    rw [gn _ (f7 m), if_pos (by simp only [rU]; omega),
      show (8 * (k / 8) + 1) / 8 = k / 8 by omega] at h2
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h1 h2
  · rw [if_neg hk, sub_zero]; apply dvd_sum; intro m _; apply uV
    have h1 := fk m k; rwa [gn _ (f7 m), if_neg hk, sub_zero] at h1
private theorem tP (g : PS) (hg : g = p3 1) (gh : sZ 0 g = 0)
    (fs : q6 2 ((1 + sH ^ 4) * (g + g ^ 4)) (sH + sH ^ 2 + sH ^ 3)) :
    let w1 : PS := g + g ^ 4
    q6 2 seriesA (sB w1 oddSquareRev) ∧ ∃ B8 U8 oct : PS,
      U8 = (sY fun k => if k % 8 = 0 then (1 : ℤ) else 0) ∧
      oct = sH + sH ^ 2 + sH ^ 3 + sH ^ 5 + sH ^ 6 + sH ^ 7 ∧
      (∀ m k, k % 8 ≠ 0 → sZ k (B8 ^ m) = 0) ∧
      (∀ m k, (2 : ℤ) ∣ sZ k (w1 ^ (8 * m + 1)) - sZ k (oct * (U8 * B8 ^ m))) := by
  intro w1; have fm : sZ 0 w1 = 0 := by rw [vT, gh, qE gh (by omega), add_zero]
  have fq : ∃ B8 : PS, (∀ k : ℕ, k % 8 ≠ 0 → sZ k B8 = 0) ∧ q6 2 (w1 ^ 8) B8 := by
    have h2 := qb w1; have h4 := qV (sB (sH ^ 2) w1)
    have kO : sZ 0 (sH ^ 2) = 0 := rW rfl
    have gd : sZ 0 (sH ^ 4) = 0 := rW rfl
    have jO : sZ 0 (sH ^ 8) = 0 := rW rfl
    refine ⟨sB (sH ^ 8) w1, fun k hk => ?_, ?_⟩
    · rw [qB jO]; apply r5; intro j _
      rw [← pow_mul, vN, if_neg (by omega), mul_zero]
    · have ha : q6 2 (w1 ^ 8) ((sB (sH ^ 2) w1) ^ 4) := by
        rw [show w1 ^ 8 = (w1 ^ 2) ^ 4 by ring]; exact qL h2 4
      have ge : sB (sH ^ 4)
          (sB (sH ^ 2) w1) = sB (sH ^ 8) w1 := by
        rw [sC (q9 kO) (q9 gd), sP (q9 gd), sX (q9 gd), ← pow_mul]
      rw [ge] at h4; exact qC ha h4
  rcases fq with ⟨B8, hB8_supp, v3⟩
  have f6 : ∀ (m k : ℕ), k % 8 ≠ 0 → sZ k (B8 ^ m) = 0 := by
    intro m; induction m with
    | zero => intro k hk; rw [pow_zero, vP, if_neg (by omega)]
    | succ m' ih =>
      intro k hk; rw [pow_succ, vL]; apply r5; intro p hp
      rw [uU] at hp; by_cases j2 : p.1 % 8 = 0
      · rw [hB8_supp p.2 (by omega), mul_zero]
      · rw [ih p.1 j2, zero_mul]
  have f5 : q6 2 seriesA (sB w1 oddSquareRev) := by
    have k8 : sZ 0 (sH + sH ^ 4 : PS) = 0 := by
      rw [vT, vO, if_neg rD, @rW 4 rfl, add_zero]
    have hC : q6 2 halfThetaRev
        (sB (sH + sH ^ 4) oddSquareRev) := by
      rw [z9]; exact qw zA k8 qq oddSquareRev
    have hH : q6 2 (sB g halfThetaRev)
        (sB g (sB (sH + sH ^ 4 : PS) oddSquareRev)) := by
      intro k; rw [vS, qB gh, qB gh, ← sum_sub_distrib]
      exact dvd_sum fun j _ => by rw [← sub_mul, ← vS]; exact uW (hC j) _
    have ge : sB g
        (sB (sH + sH ^ 4 : PS) oddSquareRev) = sB w1 oddSquareRev := by
      rw [sC (q9 k8) (q9 gh), sA (q9 gh), sP (q9 gh),
        sX (q9 gh)]
    rw [ge, hg, ← qc 1, ← seriesA] at hH; exact hH
  obtain ⟨U8, hU8⟩ : ∃ p : PS, p = sY fun k => if k % 8 = 0 then (1 : ℤ) else 0 := ⟨_, rfl⟩
  have fa : (1 - sH ^ 8) * U8 = 1 := by
    apply sQ; intro k; rw [sub_mul, one_mul, vS, vP, vL]; simp only [hU8, vK]
    by_cases jD : k = 0
    · subst jD
      simp only [zero_mod, ↓reduceIte, rA, sum_singleton,
        vN, show (0 : ℕ) ≠ 8 from y9 rfl, zero_mul, sub_zero]
    · rw [if_neg jD]; by_cases hk8 : k % 8 = 0
      · rw [if_pos hk8, sum_eq_single (8, k - 8)]
        · rw [vN, if_pos rfl, one_mul, if_pos (by omega), sub_self]
        · intro p hp j1; rw [uU] at hp; rw [vN]; by_cases j2 : p.1 = 8
          · exact absurd (Prod.ext j2 (by omega)) j1
          · rw [if_neg j2, zero_mul]
        · intro hE; exact absurd (uU.mpr (by omega)) hE
      · rw [if_neg hk8, zero_sub, neg_eq_zero]; refine r5 fun p hp => ?_
        rw [uU] at hp; rw [vN]; by_cases j2 : p.1 = 8
        · rw [if_pos j2, if_neg (by omega), mul_zero]
        · rw [if_neg j2, zero_mul]
  have f4 : q6 2 ((1 + sH ^ 4 : PS) ^ 2) (1 + sH ^ 8) := by
    have hf := qb (1 + sH ^ 4)
    have gb : HasSubst (sH ^ 2) := q9 (by rw [vN, if_neg (by omega)])
    rwa [sA gb, qa (by rw [vN, if_neg (by omega)]),
      sP gb, sX gb, ← pow_mul] at hf
  obtain ⟨oct, hoct⟩ : ∃ oct : PS, oct = sH + sH ^ 2 + sH ^ 3 + sH ^ 5 + sH ^ 6 + sH ^ 7 := ⟨_, rfl⟩
  have fr : q6 2 w1 (oct * U8) := by
    apply pF (U := 1 + sH ^ 8)
      (by rw [vT, vP, if_pos rfl, vN, if_neg (by omega), add_zero])
    have hY : q6 2 ((1 + sH ^ 8) * (oct * U8)) oct := fun k => by
      rw [show (1 + sH ^ 8) * (oct * U8) - oct = oct * ((1 - sH ^ 8) * U8 - 1) +
          uH 2 * (sH ^ 8 * oct * U8) by rw [t8]; ring,
        fa, sub_self, mul_zero, zero_add, vM]
      exact rK 2 _
    refine qH (qC hY (qH ?_)); have ff : q6 2 ((1 + sH ^ 8) * w1)
        ((1 + sH ^ 4) * ((1 + sH ^ 4) * w1)) := by
      rw [← mul_assoc, ← sq]; exact qG (qH f4) (qF 2 w1)
    have fg : q6 2 ((1 + sH ^ 4) * ((1 + sH ^ 4) * w1)) oct := by
      have hm := qG (qF 2 (1 + sH ^ 4)) fs
      have j4 : (1 + sH ^ 4) * (sH + sH ^ 2 + sH ^ 3) = oct := by rw [hoct]; ring
      rwa [j4] at hm
    exact qC ff fg
  have fk : ∀ (m k : ℕ), (2 : ℤ) ∣ sZ k (w1 ^ (8 * m + 1)) - sZ k (oct * (U8 * B8 ^ m)) := by
    intro m k; rw [← vS, pow_add, pow_one, mul_comm (w1 ^ (8 * m)) w1, pow_mul, ← mul_assoc]
    exact qG fr (qL v3 m) k
  exact ⟨f5, B8, U8, oct, hU8, hoct, f6, fk⟩
private theorem pp : q6 2 seriesA
      ((sH + sH ^ 2 + sH ^ 3 + sH ^ 5 + sH ^ 6 + sH ^ 7) * sB (sH ^ 8) p6) := by
  obtain ⟨g, hg⟩ : ∃ p : PS, p = p3 1 := ⟨_, rfl⟩; have gh : sZ 0 g = 0 := hg ▸ qM 1
  have fd : (1 + sH) * g = sH := by rw [hg]; simpa only [t1, one_mul] using qS 1
  have fc : q6 2 ((1 + sH ^ 4) * g ^ 4) (sH ^ 4) := by
    have h1 := qL (qF 2 ((1 + sH) * g)) 4; rw [fd] at h1
    have hO : ((1 + sH) * g) ^ 4 = (1 + sH) ^ 4 * g ^ 4 := mul_pow _ _ 4
    have ga : q6 2 ((1 + sH : PS) ^ 4) (1 + sH ^ 4) := by
      have hf := qV (1 + sH)
      have gc : HasSubst (sH ^ 4) := q9 (by rw [vN, if_neg (by omega)])
      rwa [sA gc, qa (by rw [vN, if_neg (by omega)]), sX gc] at hf
    exact qC (qG (qH ga) (qF 2 (g ^ 4)))
      (by rw [← hO, fd]; exact qF 2 _)
  set w1 : PS := g + g ^ 4
  have fm : sZ 0 w1 = 0 := by rw [vT, gh, qE gh (by omega), add_zero]
  have fs : q6 2 ((1 + sH ^ 4) * w1)
      (sH + sH ^ 2 + sH ^ 3) := by
    have gf : q6 2 (1 + sH ^ 4 : PS)
        ((1 + sH + sH ^ 2 + sH ^ 3) * (1 + sH)) := by
      intro k; have j4 : (1 + sH ^ 4 : PS) - (1 + sH + sH ^ 2 + sH ^ 3) * (1 + sH) =
          uH 2 * (-sH - sH ^ 2 - sH ^ 3) := by
        rw [t8]; ring
      rw [j4, vM]; exact rK 2 _
    have h1 : q6 2 ((1 + sH ^ 4) * g)
        (sH + sH ^ 2 + sH ^ 3 + sH ^ 4) := by
      have hm := qG gf (qF 2 g)
      rwa [mul_assoc, fd, show (1 + sH + sH ^ 2 + sH ^ 3 : PS) * sH =
          sH + sH ^ 2 + sH ^ 3 + sH ^ 4 by ring] at hm
    have hN := ql h1 fc; rw [← mul_add] at hN; refine qC hN (fun k => ?_)
    have j4 : sH + sH ^ 2 + sH ^ 3 + sH ^ 4 + sH ^ 4 - (sH + sH ^ 2 + sH ^ 3) = uH 2 * sH ^ 4 := by
      rw [t8]; ring
    rw [j4, vM]; exact rK 2 _
  rcases tP g hg gh fs with ⟨f5, B8, U8, oct, hU8, hoct, f6, fk⟩
  change q6 2 seriesA (sB w1 oddSquareRev) at f5
  have f7 : ∀ (m s : ℕ), s % 8 ≠ 0 → sZ s (U8 * B8 ^ m) = 0 := by
    intro m s hs; rw [vL]; apply r5; intro p hp; rw [uU] at hp
    by_cases j2 : p.1 % 8 = 0
    · rw [f6 m p.2 (by omega), mul_zero]
    · simp only [hU8, vK, j2, ↓reduceIte, zero_mul]
  have gn := tN oct hoct; have fh := tO w1 oct U8 B8 fm hoct fk f7
  have jO : sZ 0 (sH ^ 8) = 0 := rW rfl
  have f9 : ∀ s : ℕ, s % 8 ≠ 0 → sZ s (sB (sH ^ 8) p6) = 0 := by
    intro s hs; rw [qB jO]; apply r5; intro j _
    rw [← pow_mul, vN, if_neg (by omega), mul_zero]
  have f8 : ∀ q : ℕ, sZ (8 * q) (sB (sH ^ 8) p6) = parityBlock q := by
    intro q; rw [qB jO, sum_eq_single q]
    · rw [← pow_mul, vN, if_pos rfl, mul_one, p6, vK]
    · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
    · intro hE; exact absurd (r1.mpr (by omega)) hE
  intro k; rw [vS, ← hoct, gn _ f9]; have ha := f5 k; rw [vS] at ha
  have hb := fh k
  have jN : (2 : ℤ) ∣ sZ k seriesA - (if k % 8 ∈ rQ then
        sZ (8 * (k / 8) + 1) (sB w1 oddSquareRev)
       else 0) := by simpa only [sub_add_sub_cancel] using dvd_add ha hb
  by_cases hk : k % 8 ∈ rQ
  · rw [if_pos hk] at jN ⊢; rw [f8 (k / 8)]; have hc := f5 (8 * (k / 8) + 1)
    rw [vS] at hc
    have hd : (2 : ℤ) ∣ sZ (8 * (k / 8) + 1) seriesA - parityBlock (k / 8) := by
      rw [show sZ (8 * (k / 8) + 1) seriesA = a355151 (8 * (k / 8) + 1) from
        vK _ _, parityBlock]
      exact ⟨a355151 (8 * (k / 8) + 1) / 2, by
        have := Int.mul_ediv_add_emod (a355151 (8 * (k / 8) + 1)) 2; omega⟩
    have fb : (2 : ℤ) ∣ sZ (8 * (k / 8) + 1) (sB w1 oddSquareRev) - parityBlock (k / 8) := by
      simpa only [show sZ (8 * (k / 8) + 1) seriesA - parityBlock (k / 8) -
          (sZ (8 * (k / 8) + 1) seriesA - sZ (8 * (k / 8) + 1) (sB w1 oddSquareRev)) =
          sZ (8 * (k / 8) + 1) (sB w1 oddSquareRev) -
            parityBlock (k / 8) by ring] using dvd_sub hd hc
    simpa only [sub_add_sub_cancel] using dvd_add jN fb
  · rwa [if_neg hk] at jN ⊢
private noncomputable def p5 (F : PS) : PS := sY fun k => sZ (2 * k) F
private theorem pb (F G : PS) : p5 (F + G) = p5 F + p5 G := by
  apply sQ; intro k; simp only [p5, vT, vK]
private theorem pL {F G : PS} (h : q6 2 F G) : q6 2 (p5 F) (p5 G) := by
  intro k; simp only [p5, vS, vK]; simpa only [vS] using h (2 * k)
private theorem pW (F G : PS) : q6 2 (p5 (F ^ 2 * G)) (F * p5 G) := by
  have kO : sZ 0 (sH ^ 2) = 0 := rW rfl
  have h1 : q6 2 (p5 (F ^ 2 * G))
      (p5 (sB (sH ^ 2) F * G)) :=
    pL (qG (qb F) (qF 2 G))
  have j3 : p5 (sB (sH ^ 2) F * G) = F * p5 G := by
    apply sQ; intro k; simp only [p5, vK, vL]
    rw [← sum_subset (filter_subset (fun p : ℕ × ℕ => p.1 % 2 = 0) (antidiagonal (2 * k)))]
    · symm; apply sum_bij (fun p _ => (2 * p.1, 2 * p.2))
      · intro p hp; simp only [mem_filter, uU] at hp ⊢; omega
      · intro a _ b _ jN; simp only [Prod.mk.injEq] at jN; exact Prod.ext (by omega) (by omega)
      · intro p hp; simp only [mem_filter, uU] at hp ⊢
        exact ⟨(p.1 / 2, p.2 / 2), by omega, Prod.ext (by omega) (by omega)⟩
      · intro p _; congr 1; rw [qB kO, sum_eq_single p.1]
        · rw [← pow_mul, vN, if_pos rfl, mul_one]
        · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
        · intro hE; exact absurd (r1.mpr (by omega)) hE
    · intro p hp hnp; rw [mem_filter] at hnp; have j2 : p.1 % 2 ≠ 0 := fun h => hnp ⟨hp, h⟩
      apply mul_eq_zero_of_left; rw [qB kO]; apply r5; intro j _
      rw [← pow_mul, vN, if_neg (by omega), mul_zero]
  rwa [j3] at h1
private theorem pf (F : PS) : q6 2 (p0 (F ^ 2)) 0 := by
  intro k; rw [sub_zero, pE, Nat.cast_ofNat, mul_assoc, vM]; exact rK 2 _
private theorem zB (F : PS) : q6 2 (p5 (F ^ 2)) F := by
  have h1 : p5 1 = 1 := by apply sQ; intro k; rw [p5, vK, vP, vP]; split_ifs <;> omega
  simpa only [mul_one, h1] using pW F 1
private noncomputable def yS (e : ℕ) : PS := sY fun k =>
  (if k = 0 then (1 : ℤ) else 0) +
    ∑ m ∈ rI 1 (k + 1), (if 2 ^ (e + 1) * m ^ 2 + m = k then (1 : ℤ) else 0) +
    ∑ m ∈ rI 1 (k + 1), (if 2 ^ (e + 1) * m ^ 2 = k + m then (1 : ℤ) else 0)
private theorem tQ : q6 2 (p5 ramanujanPsi) (yS 1) := by
  have htr : ∀ {a b : ℕ}, a * (a + 1) = b * (b + 1) → a = b := fun {a b} h => by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact absurd h (ne_of_lt (Nat.mul_lt_mul'' hl (by omega)))
    · exact absurd h (ne_of_gt (Nat.mul_lt_mul'' hl (by omega)))
  have hsq : ∀ {a b : ℕ}, a < b → a ^ 2 < b ^ 2 := fun hl => by
    rw [sq, sq]; exact Nat.mul_lt_mul'' hl hl
  have hge1 : ∀ {m : ℕ}, 1 ≤ m → m ≤ m ^ 2 := fun {m} hm => by
    rw [sq]; exact Nat.le_mul_of_pos_left m (by omega)
  intro k
  rw [vS, p5, vK, ramanujanPsi, yS, vK, vK,
    show (2 : ℕ) ^ (1 + 1) = 4 from rfl]
  by_cases jD : k = 0
  · subst jD; simp only [mul_zero, zero_add, range_one, sum_singleton, if_true, rM]
    norm_num
  · rw [if_neg jD, zero_add]
    suffices jK : (∑ n ∈ range (2 * k + 1), if n * (n + 1) = 2 * (2 * k) then (1 : ℤ) else 0) =
        (∑ m ∈ rI 1 (k + 1), if 4 * m ^ 2 + m = k then (1 : ℤ) else 0) +
          ∑ m ∈ rI 1 (k + 1), if 4 * m ^ 2 = k + m then (1 : ℤ) else 0 by
      rw [jK, sub_self]; exact dvd_zero 2
    by_cases h1 : ∃ m ≥ 1, 4 * m ^ 2 + m = k
    · rcases h1 with ⟨m, j9, rfl⟩
      have hm2 := hge1 j9; have hs1 : (∑ n ∈ range (2 * (4 * m ^ 2 + m) + 1),
          if n * (n + 1) = 2 * (2 * (4 * m ^ 2 + m)) then (1 : ℤ) else 0) = 1 := by
        have heq : 4 * m * (4 * m + 1) = 2 * (2 * (4 * m ^ 2 + m)) := by ring
        rw [sum_eq_single (4 * m), if_pos heq]
        · intro n _ j1; exact if_neg fun h => j1 (htr (h.trans heq.symm))
        · intro hE; exact absurd (r1.mpr (by omega)) hE
      have gq : (∑ a ∈ rI 1 (4 * m ^ 2 + m + 1),
          if 4 * a ^ 2 + a = 4 * m ^ 2 + m then (1 : ℤ) else 0) = 1 := by
        rw [sum_eq_single m, if_pos rfl]
        · intro a _ j1; exact if_neg fun h => j1 (by
            rcases Nat.lt_or_gt_of_ne j1 with hl | hl
            · have := hsq hl; omega
            · have := hsq hl; omega)
        · intro hE; exact absurd (r2.mpr ⟨j9, by omega⟩) hE
      have gr : (∑ a ∈ rI 1 (4 * m ^ 2 + m + 1),
          if 4 * a ^ 2 = 4 * m ^ 2 + m + a then (1 : ℤ) else 0) = 0 :=
        r5 fun a _ => if_neg fun h => by
          rcases lt_trichotomy a m with hl | rfl | hl
          · have := hsq hl; omega
          · omega
          · have ha1 : a * (4 * a - 1) = 4 * m ^ 2 + m := by
              have : 4 * a ^ 2 = a * (4 * a - 1) + a := by
                cases a with | zero => rfl | succ d =>
                  rw [show 4 * (d + 1) - 1 = 4 * d + 3 by omega]; ring
              omega
            have ha2 : (m + 1) * (4 * m + 3) ≤ a * (4 * a - 1) := Nat.mul_le_mul hl (by omega)
            have ha3 : (m + 1) * (4 * m + 3) = 4 * m ^ 2 + 7 * m + 3 := by ring
            omega
      rw [hs1, gq, gr, add_zero]
    · rw [r5 (fun m hm => if_neg fun h => h1 ⟨m, (r2.mp hm).1, h⟩), zero_add]
      by_cases h2 : ∃ m ≥ 1, 4 * m ^ 2 = k + m
      · rcases h2 with ⟨m, j9, hm⟩; have hm2 := hge1 j9
        have fh : (4 * m - 1) * (4 * m - 1 + 1) = 2 * (2 * k) := by
          have : (4 * m - 1) * (4 * m) + 4 * m = 16 * m ^ 2 := by
            cases m with | zero => rfl | succ d =>
              rw [show 4 * (d + 1) - 1 = 4 * d + 3 by omega]; ring
          rw [show 4 * m - 1 + 1 = 4 * m by omega]; omega
        have hs1 : (∑ n ∈ range (2 * k + 1),
            if n * (n + 1) = 2 * (2 * k) then (1 : ℤ) else 0) = 1 := by
          rw [sum_eq_single (4 * m - 1), if_pos fh]
          · intro n _ j1; exact if_neg fun h => j1 (htr (h.trans fh.symm))
          · intro hE; exact absurd (r1.mpr (by omega)) hE
        have gq : (∑ a ∈ rI 1 (k + 1), if 4 * a ^ 2 = k + a then (1 : ℤ) else 0) = 1 := by
          rw [sum_eq_single m, if_pos hm]
          · intro a ha j1; have ha0 := (r2.mp ha).1; exact if_neg fun h => j1 (by
              have ha : a * (4 * a - 1) = k := by
                have : 4 * a ^ 2 = a * (4 * a - 1) + a := by
                  cases a with | zero => rfl | succ d =>
                    rw [show 4 * (d + 1) - 1 = 4 * d + 3 by omega]; ring
                omega
              have hmk : m * (4 * m - 1) = k := by
                have : 4 * m ^ 2 = m * (4 * m - 1) + m := by
                  cases m with | zero => rfl | succ d =>
                    rw [show 4 * (d + 1) - 1 = 4 * d + 3 by omega]; ring
                omega
              rcases Nat.lt_or_gt_of_ne j1 with hl | hl
              · have := Nat.mul_lt_mul'' hl (show 4 * a - 1 < 4 * m - 1 by omega); omega
              · have := Nat.mul_lt_mul'' hl (show 4 * m - 1 < 4 * a - 1 by omega); omega)
          · intro hE; exact absurd (r2.mpr ⟨j9, by omega⟩) hE
        rw [hs1, gq]
      · rw [r5 (fun m hm => if_neg fun h => h2 ⟨m, (r2.mp hm).1, h⟩)]
        refine r5 fun n _ => if_neg fun hn => ?_
        have gb : n % 4 = 0 ∨ n % 4 = 3 := by
          have gk : n % 4 * ((n + 1) % 4) % 4 = 0 := by rw [← mul_mod]; omega
          rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with
            h | h | h | h <;>
            (rw [show (n + 1) % 4 = (n % 4 + 1) % 4 by omega, h] at gk; omega)
        rcases gb with h40 | h43
        · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
          have hm0 : 1 ≤ m := by
            rcases m with _ | m
            · simp only [mul_zero, zero_mul] at hn; omega
            · omega
          have : 4 * m * (4 * m + 1) = 4 * (4 * m ^ 2 + m) := by ring
          exact h1 ⟨m, hm0, by omega⟩
        · obtain ⟨m, hm⟩ : ∃ m, n + 1 = 4 * m := ⟨(n + 1) / 4, by omega⟩
          have : n * (n + 1) + 4 * m = 16 * m ^ 2 := by
            trans (n + 1) * (4 * m)
            · rw [← hm]; ring
            · rw [hm]; ring
          exact h2 ⟨m, by omega, by omega⟩
private theorem yJ : q6 2 (p5 ramanujanPsi) (yS 1) ∧
    (∀ e : ℕ, 1 ≤ e → q6 2 (p5 (yS e)) (yS (e + 1))) ∧
    (∀ {e1 e2 : ℕ}, 1 ≤ e1 → e1 < e2 → ¬q6 2 (yS e1) (yS e2)) := by
  have hsq : ∀ {a b : ℕ}, a < b → a ^ 2 < b ^ 2 := fun hl => by
    rw [sq, sq]; exact Nat.mul_lt_mul'' hl hl
  have hge1 : ∀ {m : ℕ}, 1 ≤ m → m ≤ m ^ 2 := fun {m} hm => by
    rw [sq]; exact Nat.le_mul_of_pos_left m (by omega)
  have hsh : ∀ (e k : ℕ) (P : ℕ → ℕ → ℕ → Prop) [∀ f m r, Decidable (P f m r)],
      k ≠ 0 → ¬P (e + 2) (k + 1) k → (∀ m, P (e + 1) m (2 * k) → m % 2 = 0) →
      (∀ j, P (e + 2) j k ↔ P (e + 1) (2 * j) (2 * k)) →
      (∑ m ∈ rI 1 (2 * k + 1), if P (e + 1) m (2 * k) then (1 : ℤ) else 0) =
        ∑ j ∈ rI 1 (k + 1), if P (e + 2) j k then (1 : ℤ) else 0 :=
    fun e k P _ hk htop hev hiff => by
      rw [show rI 1 (k + 1) = insert (k + 1) (rI 1 k) by
          ext j; simp only [mem_insert, r2]; omega,
        sum_insert (by simp only [r2]; omega), if_neg htop, zero_add,
        ← sum_subset (filter_subset (fun m => m % 2 = 0) (rI 1 (2 * k + 1)))]
      · symm; refine sum_bij (fun j _ => 2 * j)
          (fun j hj => by rw [r2] at hj; rw [mem_filter, r2]; omega)
          (fun _ _ _ _ h => by omega)
          (fun m hm => by rw [mem_filter, r2] at hm; exact ⟨m / 2, r2.mpr (by omega),
            by omega⟩)
          (fun j _ => by simp only [hiff j])
      · intro m hm hnm; exact if_neg fun hp => hnm (mem_filter.mpr ⟨hm, hev m hp⟩)
  refine ⟨tQ, fun e he k => ?_, fun {e1 e2} he1 j8 hcon => ?_⟩
  · rw [vS, p5, vK, yS, yS, vK, vK]
    have h2e : 4 ≤ 2 ^ (e + 1) :=
      show 2 ^ 2 ≤ 2 ^ (e + 1) from Nat.pow_le_pow_right (y6 rfl) (by omega)
    have h2e2 : 8 ≤ 2 ^ (e + 2) := by rw [pow_succ]; omega
    by_cases jD : k = 0
    · subst jD; simp only [mul_zero, ↓reduceIte, rM, sum_singleton, one_pow, mul_one,
        zero_add, if_neg (show 2 ^ (e + 1) + 1 ≠ 0 by omega),
        if_neg (show 2 ^ (e + 1) ≠ 1 by omega), if_neg (show 2 ^ (e + 1 + 1) + 1 ≠ 0 by omega),
        if_neg (show 2 ^ (e + 1 + 1) ≠ 1 by omega), add_zero, sub_self, dvd_zero]
    · rw [if_neg (by omega : 2 * k ≠ 0), if_neg jD, zero_add, zero_add]
      have hk2 := hge1 (show 1 ≤ k + 1 by omega)
      have htop : 2 * (k + 1) < 2 ^ (e + 2) * (k + 1) ^ 2 := by
        have := Nat.mul_le_mul h2e2 hk2; omega
      have hdb : ∀ j : ℕ, 2 ^ (e + 1) * (2 * j) ^ 2 = 2 * (2 ^ (e + 2) * j ^ 2) := fun j => by
        rw [show e + 2 = (e + 1) + 1 from rfl, pow_succ]; ring
      have hev : ∀ m : ℕ, 2 ∣ 2 ^ (e + 1) * m ^ 2 := fun m =>
        uW ⟨2 ^ e, by rw [pow_succ']⟩ _
      rw [hsh e k (fun f m r => 2 ^ f * m ^ 2 + m = r) jD (by omega)
          (fun m h => by rcases hev m with ⟨q, hq⟩; omega) (fun j => by rw [hdb j]; omega),
        hsh e k (fun f m r => 2 ^ f * m ^ 2 = r + m) jD (by omega)
          (fun m h => by rcases hev m with ⟨q, hq⟩; omega) (fun j => by rw [hdb j]; omega),
        sub_self]
      exact dvd_zero 2
  · set k0 := 2 ^ (e1 + 1) - 1
    have h1 : 4 ≤ 2 ^ (e1 + 1) :=
      show 2 ^ 2 ≤ 2 ^ (e1 + 1) from Nat.pow_le_pow_right (y6 rfl) (by omega)
    have h2 : 2 * 2 ^ (e1 + 1) ≤ 2 ^ (e2 + 1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (y6 rfl) (by omega)
    have hc := hcon k0; rw [vS, yS, yS, vK, vK,
      if_neg (by omega : k0 ≠ 0), zero_add, zero_add] at hc
    have hm1 : ∀ {m : ℕ} (f : ℕ), 1 ≤ m → 2 ^ f ≤ 2 ^ f * m ^ 2 := fun f hm =>
      Nat.le_mul_of_pos_right _ (by have := hge1 hm; omega)
    have f7 : (∑ m ∈ rI 1 (k0 + 1), if 2 ^ (e1 + 1) * m ^ 2 + m = k0 then (1 : ℤ) else 0) = 0 :=
      r5 fun m hm => if_neg (by have := hm1 (e1 + 1) (r2.mp hm).1; omega)
    have f8 : (∑ m ∈ rI 1 (k0 + 1), if 2 ^ (e1 + 1) * m ^ 2 = k0 + m then (1 : ℤ) else 0) = 1 := by
      rw [sum_eq_single 1, if_pos (by rw [one_pow, mul_one]; omega)]
      · intro m hm j1; rw [r2] at hm; exact if_neg (by
          have m4 : 4 ≤ m ^ 2 := by
            rw [sq]; exact show 2 * 2 ≤ m * m from Nat.mul_le_mul (by omega) (by omega)
          have := Nat.mul_le_mul_left (2 ^ (e1 + 1)) m4; omega)
      · intro hE; exact absurd (r2.mpr ⟨le_rfl, by omega⟩) hE
    have fb : (∑ m ∈ rI 1 (k0 + 1), if 2 ^ (e2 + 1) * m ^ 2 + m = k0 then (1 : ℤ) else 0) = 0 :=
      r5 fun m hm => if_neg (by have := hm1 (e2 + 1) (r2.mp hm).1; omega)
    have fc : (∑ m ∈ rI 1 (k0 + 1), if 2 ^ (e2 + 1) * m ^ 2 = k0 + m then (1 : ℤ) else 0) = 0 :=
      r5 fun m hm => if_neg (by
        rw [r2] at hm; have := hm1 (e2 + 1) hm.1; omega)
    rw [f7, f8, fb, fc] at hc; norm_num at hc
private theorem tR (c : ℕ → ℤ) (N B : ℕ) (ft : N + 4 ≤ B) (u H1 : PS)
    (hH1 : H1 = ∑ i ∈ range (N + 1), uH (c i) * u ^ i)
    (fr : ∀ j : ℕ, q6 2 (p5 (u ^ j)) (u ^ if j % 2 = 0 then j / 2 else j / 2 + 2)) :
    ∀ (f : ℕ → Fin 2) {G : PS},
      q6 2 (H1 * G) (∑ j ∈ range (B + 1), uH ((f j).1 : ℤ) * u ^ j) → ∃ f' : ℕ → Fin 2,
        q6 2 (H1 * p5 G) (∑ j ∈ range (B + 1), uH ((f' j).1 : ℤ) * u ^ j) := by
  classical
  intro f G hG; have j6 : q6 2 (H1 ^ 2 * G)
      (H1 * ∑ j ∈ range (B + 1), uH ((f j).1 : ℤ) * u ^ j) := by
    rw [sq, mul_assoc]; exact qG (qF 2 H1) hG
  have hL : q6 2 (H1 * p5 G)
      (p5 (H1 * ∑ j ∈ range (B + 1), uH ((f j).1 : ℤ) * u ^ j)) :=
    qC (qH (pW H1 G)) (pL j6)
  have gf : ∀ (S : Finset ℕ) (a : ℕ → ℤ), (∀ t ∈ S, t ≤ N + B) → ∃ g : ℕ → Fin 2,
        q6 2 (p5 (∑ t ∈ S, uH (a t) * u ^ t))
          (∑ j ∈ range (B + 1), uH ((g j).1 : ℤ) * u ^ j) := by
    intro S a hSa; have gh : ∀ t ∈ S, (if t % 2 = 0 then t / 2 else t / 2 + 2) < B + 1 := by
      intro t ht; have := hSa t ht; split_ifs <;> omega
    let f4 : ℕ → ℤ := fun j =>
      ∑ t ∈ S, if (if t % 2 = 0 then t / 2 else t / 2 + 2) = j then a t else 0
    refine ⟨fun j => ⟨(f4 j % 2).toNat, by
      have h0 : 0 ≤ f4 j % 2 := Int.emod_nonneg _ (by omega)
      have h1 : f4 j % 2 < 2 := Int.emod_lt_of_pos _ (by omega)
      omega⟩, ?_⟩
    have h1 : q6 2 (p5 (∑ t ∈ S, uH (a t) * u ^ t))
        (∑ t ∈ S, uH (a t) * u ^ (if t % 2 = 0 then t / 2 else t / 2 + 2)) := by
      intro k; rw [vS, p5, vK, sE, sE, ← sum_sub_distrib]
      exact dvd_sum fun t _ => by
        rw [vM, vM, ← mul_sub]; exact uV (by
          simpa only [vS, p5, vK] using fr t k) _
    have h2 : (∑ t ∈ S, uH (a t) * u ^ (if t % 2 = 0 then t / 2 else t / 2 + 2)) =
        ∑ j ∈ range (B + 1), uH (f4 j) * u ^ j := by
      simp only [f4, t9, sum_mul]; rw [sum_comm]; refine r4 fun t ht => ?_
      rw [sum_eq_single (if t % 2 = 0 then t / 2 else t / 2 + 2)]
      · simp only [↓reduceIte]
      · intro j _ j1; simp only [j1.symm, ↓reduceIte, t0, zero_mul]
      · intro hE; exact absurd (r1.mpr (gh t ht)) hE
    rw [h2] at h1; refine qC h1 (fun k => ?_)
    rw [vS, sE, sE, ← sum_sub_distrib]; refine dvd_sum fun j _ => ?_
    rw [vM, vM, ← sub_mul]; apply uW
    have h0 : 0 ≤ f4 j % 2 := Int.emod_nonneg _ (by omega); rw [Int.toNat_of_nonneg h0]
    exact ⟨f4 j / 2, by have := Int.mul_ediv_add_emod (f4 j) 2; omega⟩
  have fD : H1 * ∑ j ∈ range (B + 1), uH ((f j).1 : ℤ) * u ^ j = ∑ t ∈ range (N + B + 1), uH
          (∑ p ∈ antidiagonal t,
            (if p.1 ≤ N then c p.1 else 0) * (if p.2 ≤ B then ((f p.2).1 : ℤ) else 0)) *
          u ^ t := by
    rw [hH1, sum_mul]
    simp_rw [mul_sum]
    have gm : ∑ i ∈ range (N + 1), ∑ j ∈ range (B + 1),
        uH (c i) * u ^ i * (uH ((f j).1 : ℤ) * u ^ j) =
        ∑ i ∈ range (N + 1), ∑ j ∈ range (B + 1), uH (c i * ((f j).1 : ℤ)) * u ^ (i + j) :=
      r4 fun i _ => r4 fun j _ => by rw [t5, pow_add]; ring
    rw [gm]; symm
    simp_rw [t9, sum_mul]
    have gs : ∀ v : PS, (∑ x ∈ range (N + B + 1), ∑ i ∈ antidiagonal x,
          uH ((if i.1 ≤ N then c i.1 else 0) * if i.2 ≤ B then ((f i.2).1 : ℤ) else 0) * v ^ x) =
        ∑ x ∈ (range (N + B + 1)).sigma antidiagonal,
          uH ((if x.2.1 ≤ N then c x.2.1 else 0) * if x.2.2 ≤ B then ((f x.2.2).1 : ℤ) else 0) *
            v ^ x.1 := fun v => (sum_sigma (range (N + B + 1)) antidiagonal fun x =>
        uH ((if x.2.1 ≤ N then c x.2.1 else 0) * if x.2.2 ≤ B then ((f x.2.2).1 : ℤ) else 0) *
          v ^ x.1).symm
    have kF : ∀ v : PS,
        (∑ i ∈ range (N + 1), ∑ j ∈ range (B + 1), uH (c i * ((f j).1 : ℤ)) * v ^ (i + j)) =
        ∑ p ∈ range (N + 1) ×ˢ range (B + 1), uH (c p.1 * ((f p.2).1 : ℤ)) * v ^ (p.1 + p.2) :=
      fun v => (sum_product (range (N + 1)) (range (B + 1)) fun p =>
        uH (c p.1 * ((f p.2).1 : ℤ)) * v ^ (p.1 + p.2)).symm
    rw [gs u, kF u]
    set S1 := ((range (N + B + 1)).sigma antidiagonal).filter (fun x => x.2.1 ≤ N ∧ x.2.2 ≤ B)
    rw [← sum_subset (show S1 ⊆ _ from filter_subset _ _)]
    · apply sum_bij (fun x _ => (x.2.1, x.2.2))
      · intro x hx
        simp only [S1, mem_filter, mem_sigma, r1, uU, mem_product] at hx ⊢
        omega
      · rintro ⟨xa, x1, x2⟩ hx ⟨ya, y1, y2⟩ hy hxy
        simp only [S1, mem_filter, mem_sigma, uU, Prod.mk.injEq] at hx hy hxy
        rcases hxy with ⟨rfl, rfl⟩; cases hx.1.2.symm.trans hy.1.2; rfl
      · rintro ⟨p1, p2⟩ hp; rw [mem_product, r1, r1] at hp
        exact ⟨⟨p1 + p2, p1, p2⟩, mem_filter.mpr ⟨mem_sigma.mpr
          ⟨r1.mpr (by
            rw [Nat.add_assoc]; exact Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ hp.1) hp.2),
            uU.mpr rfl⟩, Nat.le_of_lt_succ hp.1, Nat.le_of_lt_succ hp.2⟩, rfl⟩
      · intro x hx; simp only [S1, mem_filter, mem_sigma, uU] at hx
        simp only [hx.2.1, hx.2.2, ↓reduceIte, hx.1.2]
    · intro x hx hnx; rw [mem_filter] at hnx; by_cases fa : x.2.1 ≤ N
      · have fg : ¬(x.2.2 ≤ B) := fun h => hnx ⟨hx, fa, h⟩
        simp only [fg, ↓reduceIte, mul_zero, t0, zero_mul]
      · simp only [fa, ↓reduceIte, zero_mul, t0, zero_mul]
  rw [fD] at hL; rcases gf (range (N + B + 1)) (fun x => ∑ i ∈ antidiagonal x,
      (if i.1 ≤ N then c i.1 else 0) * if i.2 ≤ B then ((f i.2).1 : ℤ) else 0)
    (fun t ht => by have := r1.mp ht; omega) with ⟨f', hf'⟩
  exact ⟨f', qC hL hf'⟩
private theorem rT (c : ℕ → ℤ) (N M : ℕ) (u H1 : PS) (hu : u = 1 + halfTheta)
    (hH1 : H1 = ∑ i ∈ range (N + 1), uH (c i) * u ^ i)
    (j3 : q6 2 (H1 * ramanujanPsi) (u ^ M)) :
    (∀ j : ℕ, q6 2 (p5 (u ^ j)) (u ^ if j % 2 = 0 then j / 2 else j / 2 + 2)) ∧
    (∀ {P Q : PS}, q6 2 (H1 * P) (H1 * Q) → q6 2 P Q) := by
  classical
  have gt : sZ 0 u = 1 := by rw [hu, vT, vP, if_pos rfl, qY, add_zero]
  have fH : ∀ k : ℕ, (2 : ℤ) ∣ sZ k u - (if ∃ n : ℕ, n ^ 2 = k then 1 else 0) := by
    intro k; rw [hu, vT, vP]; cases k with
    | zero => rw [if_pos rfl, qY, add_zero, if_pos ⟨0, rfl⟩, sub_self]; exact dvd_zero 2
    | succ d =>
      rw [if_neg (Nat.succ_ne_zero d), zero_add]; by_cases j6 : ∃ n : ℕ, n ^ 2 = d + 1
      · rw [if_pos j6]; rcases j6 with ⟨n, hn⟩
        have hn1 : 1 ≤ n := by by_contra h0; rw [show n = 0 by omega] at hn; omega
        rw [← hn, qX n hn1]; rcases rG (n - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht, (Nat.two_mul t).symm, pow_mul, sK, one_pow]; exact ⟨0, rfl⟩
        · rw [ht, pow_add, pow_one, pow_mul, sK, one_pow]; exact ⟨-1, rfl⟩
      · rw [if_neg j6, sub_zero, qs (fun n _ hn => j6 ⟨n, hn⟩)]; exact dvd_zero 2
  have fq : q6 2 (p5 u) (u ^ 2) := by
    have h1 : q6 2 (p5 u) (sB (sH ^ 2) u) := by
      have kO : sZ 0 (sH ^ 2) = 0 := rW rfl
      intro k; rw [vS, p5, vK, qB kO]; have hl := fH (2 * k)
      have hh : (∃ n : ℕ, n ^ 2 = 2 * k) ↔ (k % 2 = 0 ∧ ∃ m : ℕ, m ^ 2 = k / 2) := by
        constructor
        · rintro ⟨n, hn⟩; rcases rG n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨by have : (m + m) ^ 2 = 4 * m ^ 2 := (by ring); omega,
              ⟨m, by have : (m + m) ^ 2 = 4 * m ^ 2 := (by ring); omega⟩⟩
          · exfalso; have : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := (by ring); omega
        · rintro ⟨hk2, m, hm⟩; exact ⟨2 * m, by
            have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
            rw [this, hm]; omega⟩
      rw [hh] at hl; by_cases hk2 : k % 2 = 0
      · rw [sum_eq_single (k / 2)]
        · rw [← pow_mul, vN, if_pos (by omega), mul_one]; have hr := fH (k / 2)
          simp only [hk2, true_and] at hl; simpa only [sub_sub_sub_cancel_right] using dvd_sub hl hr
        · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
        · intro hE; exact absurd (r1.mpr (by omega)) hE
      · rw [r5, sub_zero]
        · simpa only [hk2, false_and, ↓reduceIte, sub_zero] using hl
        · intro j _; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
    exact qC h1 (qH (qb u))
  have fr : ∀ j : ℕ, q6 2 (p5 (u ^ j))
      (u ^ (if j % 2 = 0 then j / 2 else j / 2 + 2)) := by
    intro j; rcases rG j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [if_pos (by omega), show (t + t) / 2 = t by omega,
        show u ^ (t + t) = (u ^ t) ^ 2 by rw [← pow_mul]; ring]
      exact zB (u ^ t)
    · rw [if_neg (by omega), show (2 * t + 1) / 2 = t by omega,
        show u ^ (2 * t + 1) = (u ^ t) ^ 2 * u by ring, pow_add]
      exact qC (pW (u ^ t) u)
        (qG (qF 2 (u ^ t)) fq)
  have fk : ¬((2 : ℤ) ∣ sZ 0 H1) := by
    rw [hH1]; have fC : ∀ j : ℕ, sZ 0 (u ^ j) = 1 := by
      intro j; induction j with
      | zero => rw [pow_zero, vP, if_pos rfl]
      | succ j' ih =>
        rw [pow_succ, vL, rA, sum_singleton, ih, gt, mul_one]
    have ge := j3 0
    rw [vS, vL, rA, sum_singleton, pA, mul_one, fC M, hH1] at ge
    intro hd2; have f9 : (2 : ℤ) ∣ 1 := (dvd_sub_right hd2).mp ge; omega
  have fm : ∀ {P Q : PS}, q6 2 (H1 * P) (H1 * Q) → q6 2 P Q := by
    intro P Q hPQ k; induction k using strong_induction_on with
    | h k ih =>
      have hk := hPQ k; have hH := hPQ k; rw [← mul_sub, vL,
        ← add_sum_erase (antidiagonal k) _ (show (0,
          k) ∈ antidiagonal k from uU.mpr (Nat.zero_add k))] at hH
      have hk := hH; clear hH; have gn : (2 : ℤ) ∣ ∑ p ∈ (antidiagonal k).erase (0, k),
          sZ p.1 H1 * sZ p.2 (P - Q) :=
        dvd_sum fun p hp => by
          have hE := uU.mp (mem_of_mem_erase hp)
          have hne1 : p.1 ≠ 0 := fun h0 => (mem_erase.mp hp).1 (Prod.ext h0 (by omega))
          exact uV (ih p.2 (by omega)) _
      have f6 : (2 : ℤ) ∣ sZ 0 H1 * sZ k (P - Q) := (dvd_add_left gn).mp hk
      rcases Int.even_or_odd (sZ 0 H1) with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact absurd ⟨a, by omega⟩ fk
      · rcases Int.even_or_odd (sZ k (P - Q)) with ⟨b, hb⟩ | ⟨b, hb⟩
        · exact ⟨b, by omega⟩
        · rcases f6 with ⟨w, hw⟩
          have : sZ 0 H1 * sZ k (P - Q) = 2 * (2 * a * b + a + b) + 1 := by
            rw [ha, hb]; ring
          omega
  exact ⟨fr, fm⟩
private theorem pv (c : ℕ → ℤ) (N M : ℕ)
    (j3 : q6 2 ((∑ i ∈ range (N + 1), uH (c i) * (1 + halfTheta) ^ i) * ramanujanPsi)
      ((1 + halfTheta) ^ M)) : False := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : PS, u = 1 + halfTheta := ⟨_, rfl⟩
  rw [← hu] at j3
  obtain ⟨H1, hH1⟩ : ∃ H1 : PS, H1 = ∑ i ∈ range (N + 1), uH (c i) * u ^ i := ⟨_, rfl⟩
  rcases rT c N M u H1 hu hH1 (by rwa [hH1]) with ⟨fr, fm⟩
  rcases yJ with ⟨fx, fz, fy⟩
  set B := max (N + 4) M; have ft : N + 4 ≤ B := le_max_left _ _
  have fs : M ≤ B := le_max_right _ _; have fG := tR c N B ft u H1 hH1 fr
  have gd : ∃ f1 : ℕ → Fin 2,
      q6 2 (H1 * yS 1) (∑ j ∈ range (B + 1), uH ((f1 j).1 : ℤ) * u ^ j) := by
    let f0 : ℕ → Fin 2 := fun j => if j = M then 1 else 0; have fv : q6 2 (H1 * ramanujanPsi)
        (∑ j ∈ range (B + 1), uH ((f0 j).1 : ℤ) * u ^ j) := by
      have hN : (∑ j ∈ range (B + 1), uH ((f0 j).1 : ℤ) * u ^ j) = u ^ M := by
        rw [sum_eq_single M]
        · simp only [f0, ↓reduceIte, Fin.val_one, Nat.cast_one, t1, one_mul]
        · intro j _ j1
          simp only [f0, j1, ↓reduceIte, Fin.val_zero, Nat.cast_zero, t0, zero_mul]
        · intro hE; exact absurd (r1.mpr (by omega)) hE
      rw [hN, hH1]; exact j3
    rcases fG f0 fv with ⟨f1, hf1⟩; exact ⟨f1, qC (qG (qF 2 H1) (qH fx)) hf1⟩
  rcases gd with ⟨f1, hf1⟩
  have gc : ∀ e : ℕ, ∃ fe : Fin (B + 1) → Fin 2, q6 2 (H1 * yS (e + 1))
        (∑ j : Fin (B + 1), uH ((fe j).1 : ℤ) * u ^ j.1) := by
    intro e; induction e with
    | zero =>
      refine ⟨fun j => f1 j.1, ?_⟩
      rwa [Fin.sum_univ_eq_sum_range (fun j => uH ((f1 j).1 : ℤ) * u ^ j)]
    | succ e' ih =>
      rcases ih with ⟨fe, e0⟩
      let f5 : ℕ → Fin 2 := fun j => if hj : j < B + 1 then fe ⟨j, hj⟩ else 0
      have e0' : q6 2 (H1 * yS (e' + 1))
          (∑ j ∈ range (B + 1), uH ((f5 j).1 : ℤ) * u ^ j) := by
        have gp : (∑ j ∈ range (B + 1), uH ((f5 j).1 : ℤ) * u ^ j) =
            ∑ j : Fin (B + 1), uH ((fe j).1 : ℤ) * u ^ j.1 := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => uH ((f5 j).1 : ℤ) * u ^ j)]
          exact Fintype.sum_congr _ _ fun j => by simp only [f5, dif_pos j.2]
        rwa [gp]
      rcases fG f5 e0' with ⟨fn, fw⟩; refine ⟨fun j => fn j.1, ?_⟩
      rw [Fin.sum_univ_eq_sum_range (fun j => uH ((fn j).1 : ℤ) * u ^ j)]; exact qC
        (qG (qF 2 H1) (qH (fz (e' + 1) (by omega)))) fw
  have fB : ∀ {α : Type} [Fintype α] (R : ℕ → α → Prop), (∀ e, ∃ a, R e a) →
      ∃ e1 e2, e1 < e2 ∧ ∃ a, R e1 a ∧ R e2 a := fun {α} _ R hR => by
    classical
    by_contra hno
    have hi : ∀ a : α, ((range (Fintype.card α + 1)).filter (R · a)).card ≤ 1 := fun a =>
      card_le_one.mpr fun x hx y hy => by
        simp only [mem_filter] at hx hy; by_contra j1
        rcases lt_or_gt_of_ne j1 with h | h
        · exact hno ⟨x, y, h, a, hx.2, hy.2⟩
        · exact hno ⟨y, x, h, a, hy.2, hx.2⟩
    have hc : Fintype.card α + 1 ≤
        ∑ a : α, ((range (Fintype.card α + 1)).filter (R · a)).card := by
      simp_rw [card_filter]; rw [sum_comm]
      refine le_trans (by rw [sum_const, card_range, smul_eq_mul, mul_one])
        (sum_le_sum fun e _ => ?_)
      rcases hR e with ⟨a, ha⟩
      exact le_trans (by simp only [ha, ↓reduceIte, le_refl])
        (single_le_sum (f := fun b => if R e b then 1 else 0) (fun _ _ => Nat.zero_le _)
          (mem_univ a))
    have hu : (∑ a : α, ((range (Fintype.card α + 1)).filter (R · a)).card) ≤ Fintype.card α :=
      le_trans (sum_le_sum fun a _ => hi a) (by rw [sum_const, card_univ, smul_eq_mul, mul_one])
    omega
  rcases fB (fun e (fe : Fin (B + 1) → Fin 2) => q6 2 (H1 * yS (e + 1))
      (∑ j : Fin (B + 1), uH ((fe j).1 : ℤ) * u ^ j.1)) gc with ⟨e1, e2, j8, _, h1, h2⟩
  exact fy (by omega) (by omega : e1 + 1 < e2 + 1) (fm (qC h1 (qH h2)))
private theorem pt {ι : Type*} (s : Finset ι) (f : ι → PS) :
    q6 2 ((∑ i ∈ s, f i) ^ 2) (∑ i ∈ s, f i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, zero_pow (y9 rfl : 2 ≠ 0)]; exact qF 2 0
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]; have kM : (f a + ∑ i ∈ s, f i) ^ 2 =
        f a ^ 2 + (∑ i ∈ s, f i) ^ 2 + 2 * (f a * ∑ i ∈ s, f i) := by ring
    rw [kM]; refine qC (fun k => ?_) (ql (qF 2 (f a ^ 2)) ih); rw [add_sub_cancel_left]
    change (2 : ℤ) ∣ sZ k (uH 2 * (f a * ∑ i ∈ s, f i)); rw [vM]; exact rK 2 _
private theorem pi : q6 2 (p0 (1 + halfTheta)) (ramanujanPsi ^ 8) := by
  set u : PS := 1 + halfTheta
  have jO : sZ 0 (sH ^ 8) = 0 := rW rfl
  have h1 : q6 2 (p0 u) (sB (sH ^ 8) ramanujanPsi) := by
    intro k; rw [vS, qI, vT, vP, if_neg (by omega), zero_add, qB jO]
    rcases rG k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · by_cases hk8 : (q + q) % 8 = 0
      · obtain ⟨m, hm⟩ : ∃ m, q + q = 8 * m := ⟨(q + q) / 8, by omega⟩; rw [hm, sum_eq_single m]
        · rw [← pow_mul, vN, if_pos rfl, mul_one, ramanujanPsi, vK]
          by_cases j7 : ∃ t : ℕ, t * (t + 1) = 2 * m
          · rcases j7 with ⟨t, ht⟩; have j6 : (2 * t + 1) ^ 2 = 8 * m + 1 := (s7 t m).mpr ht
            rw [← j6, qX (2 * t + 1) (by omega),
              show 2 * t + 1 - 1 = 2 * t by omega, pow_mul, neg_one_sq, one_pow, mul_one,
              sum_eq_single t]
            · rw [if_pos ht, j6]; exact ⟨4 * m, by omega⟩
            · intro j _ j1; rw [if_neg (fun hj => j1 (by
                have := s6 (((s7 j m).mpr hj).trans j6.symm); omega))]
            · intro hE; refine absurd (r1.mpr ?_) hE
              have : t + t ^ 2 = t * (t + 1) := by ring
              have := s5 t; omega
          · rw [r5 (fun j _ => if_neg (fun hj => j7 ⟨j, hj⟩)), sub_zero, qs, mul_zero]
            · exact dvd_zero 2
            · intro n _ hn; rcases rG n with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · have : (t + t) ^ 2 = 4 * t ^ 2 := (by ring); omega
              · exact j7 ⟨t, (s7 t m).mp (by omega)⟩
        · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
        · intro hE; exact absurd (r1.mpr (by omega)) hE
      · rw [r5 (fun j _ => by
          rw [← pow_mul, vN, if_neg (by omega), mul_zero]), sub_zero, qs, mul_zero]
        · exact dvd_zero 2
        · intro n _ hn; rcases rG n with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have : (t + t) ^ 2 = 4 * t ^ 2 := (by ring); omega
          · have h8 : 8 ∣ 4 * t * (t + 1) := by
              rcases rG t with ⟨s, rfl⟩ | ⟨s, rfl⟩
              · exact ⟨s * (2 * s + 1), by ring⟩
              · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
            rcases h8 with ⟨w, hw⟩; have : (2 * t + 1) ^ 2 = 4 * t * (t + 1) + 1 := by ring
            omega
    · rw [r5 (fun j _ => by
        rw [← pow_mul, vN, if_neg (by omega), mul_zero]), sub_zero]
      exact uW ⟨(q : ℤ) + 1, by omega⟩ _
  have kO : sZ 0 (sH ^ 2) = 0 := rW rfl
  have gb : sZ 0 (sH ^ 4) = 0 := rW rfl
  have g9 : HasSubst (sH ^ 2) := q9 kO; have ga : HasSubst (sH ^ 4) := q9 gb
  have h8 : q6 2 (ramanujanPsi ^ 8) (sB (sH ^ 8) ramanujanPsi) := by
    rw [show ramanujanPsi ^ 8 = (ramanujanPsi ^ 4) ^ 2 by ring]
    refine qC (qb (ramanujanPsi ^ 4)) ?_; have hH := qV ramanujanPsi
    have gc : q6 2 (sB (sH ^ 2) (ramanujanPsi ^ 4))
        (sB (sH ^ 2) (sB (sH ^ 4) ramanujanPsi)) := by
      intro k; rw [vS, qB kO, qB kO, ← sum_sub_distrib]
      exact dvd_sum fun j _ => by rw [← sub_mul, ← vS]; exact uW (hH j) _
    have f4 : sB (sH ^ 2)
        (sH ^ 4) = sH ^ 8 := by
      rw [sP g9, sX g9, ← pow_mul]
    rw [sC ga g9 ramanujanPsi, f4] at gc; exact gc
  exact qC h1 (qH h8)
private theorem pr : (∀ (a : ℕ → ℤ) (S : ℕ),
      q6 2 (p0 (∑ i ∈ range (2 * S), uH (a i) * (1 + halfTheta) ^ i))
        ((∑ j ∈ range S, uH (a (2 * j + 1)) * (1 + halfTheta) ^ (2 * j)) * p0 (1 + halfTheta))) ∧
    (∀ (b : ℕ → ℤ) (S : ℕ), q6 2 (∑ j ∈ range S, uH (b j) * (1 + halfTheta) ^ (2 * j))
        ((∑ j ∈ range S, uH (b j) * (1 + halfTheta) ^ j) ^ 2)) ∧
    (∀ (a : ℕ → ℤ) (S P R : ℕ), q6 2 ((∑ j ∈ range (2 * S), uH (a j) * (1 + halfTheta) ^ j) *
          ramanujanPsi ^ (2 * P))
        ((1 + halfTheta) ^ (2 * R)) →
      q6 2 ((∑ j ∈ range S, uH (a (2 * j)) * (1 + halfTheta) ^ j) * ramanujanPsi ^ P)
        ((1 + halfTheta) ^ R)) := by
  set u : PS := 1 + halfTheta; have f6 : sZ 0 (p0 u) = 1 := by
    rw [qI, Nat.zero_add, Nat.cast_one, one_mul, vT,
      vP, if_neg (by omega), zero_add, pO]
  have ga : q6 2 (p0 u) (ramanujanPsi ^ 8) := pi
  have g9 : ∀ {F G : PS}, q6 2 F G → q6 2 (p0 F) (p0 G) := by
    intro F G h k; rw [vS, qI, qI, ← mul_sub, ← vS]
    exact uV (h (k + 1)) _
  have jV : ∀ (F : PS) (m : ℕ), q6 2 (p0 (F ^ (2 * m))) 0 := by
    intro F m; rw [mul_comm, pow_mul]; exact pf (F ^ m)
  have fa : ∀ (a : ℕ → ℤ) (S : ℕ), ∑ j ∈ range (2 * S), uH (a j) * u ^ j =
        (∑ j ∈ range S, uH (a (2 * j)) * u ^ (2 * j)) +
          ∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j + 1) := by
    intro a S; induction S with
    | zero => simp only [mul_zero, range_zero, sum_empty, add_zero]
    | succ S' ih =>
      rw [mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring
  have hd_pl : ∀ (a : ℕ → ℤ) (S : ℕ), q6 2 (p0 (∑ j ∈ range (2 * S), uH (a j) * u ^ j))
        ((∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j)) * p0 u) := by
    intro a S; have f5 : ∀ (T : Finset ℕ) (g : ℕ → PS), p0 (∑ j ∈ T, g j) = ∑ j ∈ T, p0 (g j) := by
      intro T g; apply sQ; intro k; simp only [qI, sE, mul_sum]
    have f4 : ∀ (c : ℤ) (F : PS), p0 (uH c * F) = uH c * p0 F := by
      intro c F; apply sQ; intro k; rw [qI, vM, vM, qI, mul_left_comm]
    rw [fa, show ∀ F G : PS, p0 (F + G) = p0 F + p0 G from
      fun F G => by apply sQ; intro k; simp only [qI, vT, mul_add], f5, f5, sum_mul]
    have k7 : q6 2 (∑ j ∈ range S, p0 (uH (a (2 * j)) * u ^ (2 * j))) 0 := by
      intro k; rw [sub_zero, sE]; refine dvd_sum fun j _ => ?_; rw [f4, vM]
      exact uV (by simpa only [sub_zero] using jV u j k) _
    have jH : q6 2
        (∑ j ∈ range S, p0 (uH (a (2 * j + 1)) * u ^ (2 * j + 1)))
        (∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j) * p0 u) := by
      intro k; rw [vS, sE, sE, ← sum_sub_distrib]; refine dvd_sum fun j _ => ?_
      rw [← vS, f4, pow_succ, qv,
        show uH (a (2 * j + 1)) * (p0 (u ^ (2 * j)) * u + u ^ (2 * j) * p0 u) -
            uH (a (2 * j + 1)) * u ^ (2 * j) * p0 u =
          uH (a (2 * j + 1)) * (p0 (u ^ (2 * j)) * u) by ring, vM]
      apply uV
      simpa only [zero_mul, vS, vU, sub_zero] using (qG (jV u j) (qF 2 u)) k
    simpa only [zero_add] using ql k7 jH
  have hev_q : ∀ (b : ℕ → ℤ) (S : ℕ), q6 2 (∑ j ∈ range S, uH (b j) * u ^ (2 * j))
        ((∑ j ∈ range S, uH (b j) * u ^ j) ^ 2) := by
    intro b S; refine qC ?_ (qH (pt (range S) _)); intro k
    rw [vS, sE, sE, ← sum_sub_distrib]; refine dvd_sum fun j _ => ?_
    rw [mul_pow, ← t6, ← pow_mul, mul_comm j 2, vM, vM, ← sub_mul]
    apply uW; rcases Int.even_or_odd (b j) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t - 2 * t ^ 2, by rw [ht]; ring⟩
    · exact ⟨-(2 * t ^ 2 + t), by rw [ht]; ring⟩
  have hred : ∀ (a : ℕ → ℤ) (S P R : ℕ),
      q6 2 ((∑ j ∈ range (2 * S), uH (a j) * u ^ j) * ramanujanPsi ^ (2 * P))
        (u ^ (2 * R)) →
      q6 2 ((∑ j ∈ range S, uH (a (2 * j)) * u ^ j) * ramanujanPsi ^ P)
        (u ^ R) := by
    intro a S P R h; have hd := qC (g9 h) (jV u R); rw [qv] at hd
    have kM : q6 2
        (p0 (∑ j ∈ range (2 * S), uH (a j) * u ^ j) * ramanujanPsi ^ (2 * P) +
          (∑ j ∈ range (2 * S), uH (a j) * u ^ j) * p0 (ramanujanPsi ^ (2 * P)))
        ((p0 u * ramanujanPsi ^ (2 * P)) * ∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j)) := by
      have h1 := qG (hd_pl a S) (qF 2 (ramanujanPsi ^ (2 * P))); have h2 := qG
        (qF 2 (∑ j ∈ range (2 * S), uH (a j) * u ^ j))
        (jV ramanujanPsi P)
      rw [mul_zero] at h2; have h3 := ql h1 h2
      rwa [add_zero, show (∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j)) *
        p0 u * ramanujanPsi ^ (2 * P) = (p0 u * ramanujanPsi ^ (2 * P)) *
          ∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j) by ring] at h3
    have jY : sZ 0 (p0 u * ramanujanPsi ^ (2 * P)) = 1 := by
      have f9 : ∀ n : ℕ, sZ 0 (ramanujanPsi ^ n) = 1 := by
        intro n; induction n with
        | zero => rw [pow_zero, vP, if_pos rfl]
        | succ n' ih =>
          rw [pow_succ, vL, rA, sum_singleton, ih, pA, mul_one]
      rw [vL, rA, sum_singleton, f6, f9, mul_one]
    have gb : q6 2 (∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j)) 0 := pF jY
        (by simpa only [mul_zero] using qC (qH kM) hd)
    have f8 : q6 2 (∑ j ∈ range (2 * S), uH (a j) * u ^ j)
        ((∑ j ∈ range S, uH (a (2 * j)) * u ^ j) ^ 2) := by
      rw [fa]; have f7 : q6 2
          (∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j + 1)) 0 := by
        rw [show (∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j + 1)) =
          u * ∑ j ∈ range S, uH (a (2 * j + 1)) * u ^ (2 * j) by
          rw [mul_sum]; exact r4 fun j _ => by rw [pow_succ]; ring]
        simpa only [mul_zero] using qG (qF 2 u) gb
      simpa only [add_zero] using ql (hev_q (fun j => a (2 * j)) S) f7
    have fb : q6 2
        (((∑ j ∈ range S, uH (a (2 * j)) * u ^ j) * ramanujanPsi ^ P) ^ 2)
        ((u ^ R) ^ 2) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm P 2, mul_comm R 2]; exact qC
        (qG (qH f8) (qF 2 (ramanujanPsi ^ (2 * P)))) h
    exact qC (qH (zB _))
      (qC (pL fb) (zB _))
  exact ⟨hd_pl, hev_q, hred⟩
private theorem pU (L : ℕ → ℤ) (K M : ℕ)
    (j3 : q6 2 (∑ i ∈ range (8 * (K + 1)), uH (L i) * (1 + halfTheta) ^ i)
      (sH * (1 + halfTheta) ^ (8 * M))) : False := by
  set u : PS := 1 + halfTheta; rcases pr with ⟨hd_pl, hev_q, hred⟩
  have ga : q6 2 (p0 u) (ramanujanPsi ^ 8) := pi
  have g9 : ∀ {F G : PS}, q6 2 F G → q6 2 (p0 F) (p0 G) := by
    intro F G h k; rw [vS, qI, qI, ← mul_sub, ← vS]
    exact uV (h (k + 1)) _
  have jV : ∀ (F : PS) (m : ℕ), q6 2 (p0 (F ^ (2 * m))) 0 := fun F m => by
    rw [mul_comm, pow_mul]; exact pf (F ^ m)
  have f4 : q6 2
      ((∑ j ∈ range (2 * (2 * (K + 1))), uH (L (2 * j + 1)) * u ^ j) * ramanujanPsi ^ (2 * 2))
      (u ^ (2 * (2 * M))) := by
    have hd := g9 j3; rw [show 8 * (K + 1) = 2 * (4 * (K + 1)) by omega] at hd
    have hZ : q6 2
        (p0 (∑ i ∈ range (2 * (4 * (K + 1))), uH (L i) * u ^ i))
        (((∑ j ∈ range (4 * (K + 1)), uH (L (2 * j + 1)) * u ^ j) * ramanujanPsi ^ 4) ^ 2) := by
      rw [mul_pow, ← pow_mul, show 4 * 2 = 8 from rfl]; exact qC (hd_pl L (4 * (K + 1)))
        (qG (hev_q (fun j => L (2 * j + 1)) (4 * (K + 1))) ga)
    have hY : q6 2 (p0 (sH * u ^ (8 * M))) ((u ^ (4 * M)) ^ 2) := by
      rw [qv, pS, one_mul, show 8 * M = 2 * (4 * M) by omega,
        show (u ^ (4 * M)) ^ 2 = u ^ (2 * (4 * M)) + sH * 0 by
          rw [mul_zero, add_zero, ← pow_mul, mul_comm]]
      exact ql (qF 2 _) (qG (qF 2 sH) (jV u (4 * M)))
    have j6 := qC (qH hZ) (qC hd hY); have hc := qC (qH (zB _)) (qC (pL j6) (zB _))
    rwa [show 4 * (K + 1) = 2 * (2 * (K + 1)) by omega, show 4 * M = 2 * (2 * M) by omega] at hc
  have f5 := hred (fun j => L (2 * j + 1)) (2 * (K + 1)) 2 (2 * M) f4
  have gb := hred (fun j => L (2 * (2 * j) + 1)) (K + 1) 1 M f5
  rw [pow_one] at gb; exact pv (fun q => L (2 * (2 * (2 * q)) + 1)) K M gb
private theorem pz (a : ℕ → ℤ) (D E : ℕ) (hDE : D ≤ E) : ∃ L : ℕ → ℤ,
      (∑ k ∈ rI 1 D, uH (a k) * (1 + (1 + halfTheta)) ^ k * (1 + halfTheta) ^ (E - k)) =
      ∑ i ∈ range (E + 1), uH (L i) * (1 + halfTheta) ^ i := by
  set u : PS := 1 + halfTheta; refine ⟨fun i => ∑ k ∈ rI 1 D,
    if E - k ≤ i then a k * (choose k (i - (E - k)) : ℤ) else 0, ?_⟩
  simp only [t9, sum_mul]; rw [sum_comm]; refine r4 fun k hk => ?_
  have hkD : k ≤ D := (r2.mp hk).2; have j5 : (1 + u) ^ k * u ^ (E - k) =
      ∑ r ∈ range (k + 1), uH (choose k r : ℤ) * u ^ (E - k + r) := by
    rw [add_comm 1 u, add_pow, sum_mul]; refine r4 fun r _ => ?_
    rw [one_pow, mul_one, mul_comm (u ^ r), (t7 _).symm, mul_assoc,
      ← pow_add, add_comm r]
  rw [mul_assoc, j5, mul_sum]; symm; set f4 := (range (E + 1)).filter (fun i => E - k ≤ i)
  rw [← sum_subset (show f4 ⊆ _ from filter_subset _ _)]
  · apply sum_bij (fun i _ => i - (E - k))
    · intro i hi; simp only [f4, mem_filter, r1] at hi ⊢; omega
    · intro i1 h1 i2 h2 h; simp only [f4, mem_filter, r1] at h1 h2; omega
    · intro r hr; simp only [r1, f4, mem_filter] at hr ⊢
      exact ⟨E - k + r, ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [f4, mem_filter, r1] at hi
      rw [if_pos hi.2, show E - k + (i - (E - k)) = i by omega, t5, mul_assoc]
  · intro i hi hni; rw [mem_filter] at hni; rw [if_neg (fun h => hni ⟨hi, h⟩), t0, zero_mul]
private theorem pV : (∀ (a : ℕ → ℤ) (D : ℕ), ¬q6 2 seriesA (∑ k ∈ rI 1 D, uH (a k) * sH ^ k)) ∧
    (∀ (a : ℕ → ℤ) (D : ℕ), ¬q6 2 ((1 + sH ^ 4) * seriesA) (∑ k ∈ rI 1 D, uH (a k) * sH ^ k)) ∧
    (∀ (a : ℕ → ℤ) (D : ℕ), ¬q6 2 halfThetaRev (∑ k ∈ rI 1 D, uH (a k) * sH ^ k)) := by
  set u : PS := 1 + halfTheta; rcases a355151_and_a354651_spec.2.2.2.2.2.1 with ⟨Q, hQ0, hQmul, hQA⟩
  have f4 : HasSubst Q := q9 hQ0; have fa : q6 2 (u * Q) (1 + u) := by
    have ga : (1 - halfTheta) * Q = halfTheta := by
      apply sQ; intro k; have hk := congr_arg (sZ k) hQmul; rw [thetaFour_eq_and_subst.1,
        show (1 + (1 - 2 * halfTheta)) * Q = uH 2 * ((1 - halfTheta) * Q) by rw [t8]; ring,
        show 1 - (1 - 2 * halfTheta) = uH 2 * halfTheta by rw [t8]; ring,
        vM, vM] at hk
      omega
    have h1 : q6 2 (u * Q) ((1 - halfTheta) * Q) := qG (fun k => by
        rw [show u - (1 - halfTheta) = uH 2 * halfTheta by
          simp only [u]; rw [t8]; ring, vM]
        exact rK 2 _) (qF 2 Q)
    have h2 : q6 2 halfTheta (1 + u) := fun k => by
      rw [show halfTheta - (1 + u) = -uH 2 by simp only [u]; rw [t8]; ring,
        vZ, vY]; split_ifs <;> omega
    rw [ga] at h1; exact qC h1 h2
  have f6 : ∀ {F G : PS} (W : PS), sZ 0 W = 0 → q6 2 F G → q6 2 (sB W F) (sB W G) := by
    intro F G W hW0 hFG k; rw [vS, qB hW0, qB hW0, ← sum_sub_distrib]
    exact dvd_sum fun j _ => by rw [← sub_mul, ← vS]; exact uW (hFG j) _
  have jQ : ∀ (a : ℕ → ℤ) (D E : ℕ), D ≤ E → ∃ L : ℕ → ℤ, q6 2
        (u ^ E * sB Q (∑ k ∈ rI 1 D, uH (a k) * sH ^ k))
        (∑ i ∈ range (E + 1), uH (L i) * u ^ i) := by
    intro a D E hDE; rcases pz a D E hDE with ⟨L, hL⟩; refine ⟨L, ?_⟩
    have f7 : sB Q (∑ k ∈ rI 1 D, uH (a k) * sH ^ k) =
        ∑ k ∈ rI 1 D, sB Q (uH (a k) * sH ^ k) :=
      sO f4 _ _
    rw [← hL, f7, mul_sum]; intro r; rw [vS, sE, sE, ← sum_sub_distrib]
    refine dvd_sum fun k hk => ?_; have hkD : k ≤ D := (r2.mp hk).2
    rw [sM f4, qn hQ0, sP f4, sX f4, show u ^ E * (uH (a k) * Q ^ k) =
        uH (a k) * (u * Q) ^ k * u ^ (E - k) by
        rw [mul_pow, show u ^ E = u ^ k * u ^ (E - k) by rw [← pow_add]; congr 1; omega]; ring]
    exact (qG (qG (qF 2 (uH (a k))) (qL fa k)) (qF 2 (u ^ (E - k)))) r
  have gd : ∀ (L : ℕ → ℤ) (E K : ℕ), E < 8 * (K + 1) → (∑ i ∈ range (E + 1), uH (L i) * u ^ i) =
      ∑ i ∈ range (8 * (K + 1)), uH (if i ≤ E then L i else 0) * u ^ i := by
    intro L E K hEK; symm; rw [← sum_subset (range_mono (by omega : E + 1 ≤ 8 * (K + 1)))]
    · exact r4 fun i hi => by rw [if_pos (by have := r1.mp hi; omega)]
    · intro i _ hni; rw [if_neg (fun h => hni (r1.mpr (by omega))), t0, zero_mul]
  refine ⟨fun a D hA => ?_, fun a D hA4 => ?_, fun a D hC => ?_⟩
  · set M := D + 1; rcases jQ a D (8 * M) (by omega) with ⟨L, hL⟩
    have h1 := qG (qF 2 (u ^ (8 * M))) (f6 Q hQ0 hA)
    rw [show sB Q seriesA = sH from hQA, mul_comm _ sH] at h1
    have h2 := qH (qC h1 hL); rw [gd L (8 * M) M (by omega)] at h2; exact pU _ M M h2
  · set M := D + 1; rcases jQ a D (8 * M + 4) (by omega) with ⟨L, hL⟩
    have h1 := qG (qF 2 (u ^ (8 * M + 4))) (f6 Q hQ0 hA4)
    rw [sM f4, sA f4, qa hQ0, sP f4, sX f4, show sB Q seriesA = sH from hQA] at h1
    have f9 : q6 2 (u ^ 4 * (1 + Q ^ 4)) 1 := by
      rw [mul_add, mul_one, ← mul_pow]; have jG := qL fa 4
      have g9 : q6 2 ((1 + u) ^ 4) (1 + u ^ 4) := by
        have j5 : (1 + u) ^ 4 = 1 + u ^ 4 + uH 2 * (2 * u + 3 * u ^ 2 + 2 * u ^ 3) := by
          rw [t8]; ring
        rw [j5]; intro k; rw [add_sub_cancel_left, vM]; exact rK 2 _
      refine qC (ql (qF 2 (u ^ 4)) (qC jG g9)) ?_; intro k
      rw [show u ^ 4 + (1 + u ^ 4) - 1 = uH 2 * u ^ 4 by rw [t8]; ring, vM]
      exact rK 2 _
    have hZ : q6 2 (u ^ (8 * M + 4) * ((1 + Q ^ 4) * sH))
        (sH * u ^ (8 * M)) := by
      rw [show u ^ (8 * M + 4) * ((1 + Q ^ 4) * sH) =
        sH * u ^ (8 * M) * (u ^ 4 * (1 + Q ^ 4)) by rw [pow_add]; ring]
      simpa only [mul_one] using qG (qF 2 (sH * u ^ (8 * M))) f9
    have h2 := qC (qH hL) (qC (qH h1) hZ); rw [gd L (8 * M + 4) M (by omega)] at h2
    exact pU _ M M h2
  · have gb : sZ 0 halfTheta = 0 := qY; have gc : HasSubst halfTheta := q9 gb
    have f5 : q6 2 halfTheta (1 + u) := fun k => by
      rw [show halfTheta - (1 + u) = -uH 2 by simp only [u]; rw [t8]; ring,
        vZ, vY]; split_ifs <;> omega
    have h1 := f6 halfTheta gb hC; have f7 : sB halfTheta (∑ k ∈ rI 1 D, uH (a k) * sH ^ k) =
        ∑ k ∈ rI 1 D, sB halfTheta (uH (a k) * sH ^ k) :=
      sO gc _ _
    rw [sU, f7] at h1
    let L0 : ℕ → ℤ := fun i => ∑ k ∈ rI 1 D, a k * (choose k i : ℤ); have f8 : q6 2
        (∑ k ∈ rI 1 D, sB halfTheta (uH (a k) * sH ^ k))
        (∑ i ∈ range (D + 1), uH (L0 i) * u ^ i) := by
      have j4 : (∑ k ∈ rI 1 D, uH (a k) * (1 + u) ^ k) =
          ∑ i ∈ range (D + 1), uH (L0 i) * u ^ i := by
        simp only [L0, t9, sum_mul]; rw [sum_comm]; refine r4 fun k hk => ?_
        have hkD : k ≤ D := (r2.mp hk).2; rw [add_comm 1 u, add_pow, mul_sum]; symm
        rw [← sum_subset (range_mono (by omega : k + 1 ≤ D + 1))]
        · refine r4 fun i _ => ?_
          rw [one_pow, mul_one, (t7 _).symm, t5, mul_assoc, mul_comm (u ^ i)]
        · intro i _ hni; rw [r1] at hni; rw [choose_eq_zero_of_lt (by omega), Nat.cast_zero,
            mul_zero, t0, zero_mul]
      rw [← j4]; intro r; rw [vS, sE, sE, ← sum_sub_distrib]
      refine dvd_sum fun k _ => ?_; rw [sM gc, qn gb, sP gc, sX gc]
      exact (qG (qF 2 (uH (a k))) (qL f5 k)) r
    have h2 : q6 2 (∑ i ∈ range (D + 1), uH (L0 i) * u ^ i)
        (sH * u ^ (8 * 0)) := by
      simpa only [mul_zero, pow_zero, mul_one] using qH (qC h1 f8)
    rw [gd L0 D D (by omega)] at h2; exact pU _ D 0 h2

private theorem tT (oct : PS) (hoct : oct = sH + sH ^ 2 + sH ^ 3 + sH ^ 5 + sH ^ 6 + sH ^ 7) :
    ∀ k : ℕ, sZ k (oct * sB (sH ^ 8) p6) =
      if k % 8 ∈ rQ then parityBlock (k / 8) else 0 := by
  have jO : sZ 0 (sH ^ 8) = 0 := rW rfl
  intro k
  have gc : ∀ i : ℕ, sZ i oct = if i ∈ rQ then 1 else 0 := by
    intro i; rw [hoct]; simp only [vT, vO, vN, rU]
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        (i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7) by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h5, h6, h7⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [h1, h2, h3, h5, h6, h7, ↓reduceIte, add_zero, or_self]
  have f5 : ∀ s : ℕ, sZ s
      (sB (sH ^ 8) p6) =
      if s % 8 = 0 then parityBlock (s / 8) else 0 := by
    intro s; rw [qB jO]; by_cases hs : s % 8 = 0
    · rw [if_pos hs, sum_eq_single (s / 8)]
      · rw [← pow_mul, vN, if_pos (by omega), mul_one, p6, vK]
      · intro j _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    · rw [if_neg hs]
      exact r5 fun j _ => by rw [← pow_mul, vN, if_neg (by omega), mul_zero]
  rw [vL]; by_cases hk : k % 8 ∈ rQ
  · rw [if_pos hk, sum_eq_single (k % 8, 8 * (k / 8))]
    · rw [gc, if_pos hk, one_mul, f5, if_pos (by omega), show 8 * (k / 8) / 8 = k / 8 by omega]
    · intro p hp j1; rw [uU] at hp; rw [f5]; split_ifs with jA
      · rw [gc, if_neg (fun j2 => by
          have := vF j2
          exact j1 (Prod.ext (by omega) (by omega))), zero_mul]
      · rw [mul_zero]
    · intro hE; exact absurd (uU.mpr (by omega)) hE
  · rw [if_neg hk]; refine r5 fun p hp => ?_; rw [uU] at hp; rw [f5]
    split_ifs with jA
    · rw [gc, if_neg (fun j2 => hk (by
        have := vF j2
        rwa [show k % 8 = p.1 by omega])), zero_mul]
    · rw [mul_zero]
private theorem tU (fk : ∀ m : ℕ, parityBlock m = 0 ∨ parityBlock m = 1)
    (fu : ∀ u : ℤ, Odd u → ∀ k : ℕ, (2 : ℤ) ∣ mobiusThetaCoeff u k -
      if k % 8 ∈ rQ then parityBlock (k / 8) else 0) :
    (∀ (f : ℕ → ℤ) (D k : ℕ), sZ k (∑ j ∈ rI 1 D, uH (f j) * sH ^ j) =
      if 1 ≤ k ∧ k ≤ D then f k else 0) ∧
    {m : ℕ | parityBlock m = 1}.Infinite ∧ {m : ℕ | parityBlock m = 0}.Infinite := by
  have fg : ∀ (f : ℕ → ℤ) (D k : ℕ), sZ k (∑ j ∈ rI 1 D, uH (f j) * sH ^ j) =
        if 1 ≤ k ∧ k ≤ D then f k else 0 := by
    intro f D k; rw [sE]; by_cases hk : 1 ≤ k ∧ k ≤ D
    · rw [if_pos hk, sum_eq_single k]
      · rw [vM, vN, if_pos rfl, mul_one]
      · intro j _ j1; rw [vM, vN, if_neg j1.symm, mul_zero]
      · intro hE; exact absurd (r2.mpr hk) hE
    · rw [if_neg hk]; refine r5 fun j hj => ?_; rw [vM, vN,
        if_neg (fun j3 : k = j => hk (j3.symm ▸ r2.mp hj)), mul_zero]
  have fb : {m : ℕ | parityBlock m = 1}.Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro d; by_contra hno; apply pV.1 a355151 (8 * d + 7)
    intro k; rw [vS, show sZ k seriesA = a355151 k from vK k _, fg]
    by_cases jD : k = 0
    · subst jD; simp only [rX, false_and, ↓reduceIte, sub_zero,
        show a355151 0 = 0 from rfl]; exact dvd_zero 2
    · by_cases hkD : k ≤ 8 * d + 7
      · rw [if_pos ⟨by omega, hkD⟩, sub_self]; exact dvd_zero 2
      · rw [if_neg (by omega), sub_zero]; have kB : d < k / 8 := by omega
        have fh : parityBlock (k / 8) = 0 :=
          (fk (k / 8)).resolve_right fun h1 => hno ⟨k / 8, h1, kB⟩
        have ha := fu 1 odd_one k; rw [fh, ite_self, sub_zero] at ha; exact ha
  have fa : {m : ℕ | parityBlock m = 0}.Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro d; by_contra hno
    let f : ℕ → ℤ := fun k => sZ k ((1 + sH ^ 4) * seriesA); apply pV.2.1 f (8 * d + 11)
    intro k; rw [vS, fg]; by_cases jD : k = 0
    · subst jD
      rw [if_neg (by omega), sub_zero, vL, rA,
        sum_singleton, show sZ 0 seriesA = 0 from vK 0 _, mul_zero]
      exact dvd_zero 2
    · by_cases hkD : k ≤ 8 * d + 11
      · rw [if_pos ⟨by omega, hkD⟩, sub_self]; exact dvd_zero 2
      · rw [if_neg (by omega), sub_zero, show sZ k ((1 + sH ^ 4) * seriesA) =
            sZ k seriesA + sZ (k - 4) seriesA by
            rw [add_mul, one_mul, vT, qg seriesA (by omega)],
          show sZ k seriesA = a355151 k from vK k _,
          show sZ (k - 4) seriesA = a355151 (k - 4) from vK (k - 4) _]
        have ha1 := fu 1 odd_one k; have ha2 := fu 1 odd_one (k - 4)
        have fm : parityBlock (k / 8) = 1 :=
          (fk (k / 8)).resolve_left fun h0 => hno ⟨k / 8, h0, by omega⟩
        have fq : parityBlock ((k - 4) / 8) = 1 :=
          (fk ((k - 4) / 8)).resolve_left fun h0 => hno ⟨(k - 4) / 8, h0, by omega⟩
        rw [fm] at ha1; rw [fq] at ha2
        have m4 : ∀ x : ℕ, x % 8 ∈ rQ ↔ x % 4 ≠ 0 := fun x => by
          simp only [rU]; omega
        have fs : (k % 8 ∈ rQ) ↔
            ((k - 4) % 8 ∈ rQ) := by rw [m4, m4]; omega
        have hN := dvd_add ha1 ha2; by_cases hE : k % 8 ∈ rQ
        · rw [if_pos hE, if_pos (fs.mp hE),
            show mobiusThetaCoeff 1 k - 1 + (mobiusThetaCoeff 1 (k - 4) - 1) =
              (mobiusThetaCoeff 1 k + mobiusThetaCoeff 1 (k - 4)) - 2 by ring] at hN
          exact (dvd_sub_left (dvd_refl 2)).mp hN
        · rw [if_neg hE, if_neg (fun h => hE (fs.mpr h)), sub_zero, sub_zero] at hN
          exact hN
  exact ⟨fg, fb, fa⟩

/-- Modulo-`2` parity, infinitude of even values, and density `1/4` for odd-`u` `A_u(X)`. -/
theorem mobiusTheta_mod_two_and_infinitude : (∀ m : ℕ, parityBlock m = 0 ∨ parityBlock m = 1) ∧
    (∀ u : ℤ, Odd u → ∀ n : ℕ, mobiusThetaCoeff u (4 * n) ≡ 0 [ZMOD 2]) ∧
    (∀ u : ℤ, Odd u → ∀ m r : ℕ, r ∈ ({1, 2, 3, 5, 6, 7} : Finset ℕ) →
      mobiusThetaCoeff u (8 * m + r) ≡ parityBlock m [ZMOD 2]) ∧
    (∀ u : ℤ, Odd u → ∀ n : ℕ,
      mobiusThetaCoeff u (4 * n + 1) ≡ mobiusThetaCoeff u (4 * n + 2) [ZMOD 2] ∧
        mobiusThetaCoeff u (4 * n + 2) ≡ mobiusThetaCoeff u (4 * n + 3) [ZMOD 2]) ∧
    (∀ u v : ℤ, Odd u → Odd v → ∀ n : ℕ, mobiusThetaCoeff u n ≡ mobiusThetaCoeff v n [ZMOD 2]) ∧
    (∀ m : ℕ, halfThetaRevCoeff (8 * m + 1) ≡ ∑ j ∈ range (m + 1),
        (if 3 * j ≤ m then (Nat.choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
         else 0) [ZMOD 2]) ∧
    {m : ℕ | parityBlock m = 1}.Infinite ∧
    {m : ℕ | parityBlock m = 0}.Infinite ∧
    (∀ u : ℤ, Odd u → ∀ r ∈ ({1, 2, 3, 5, 6, 7} : Finset ℕ),
      {m : ℕ | Odd (mobiusThetaCoeff u (8 * m + r))}.Infinite ∧
        {m : ℕ | Even (mobiusThetaCoeff u (8 * m + r))}.Infinite) ∧
    {m : ℕ | Odd (halfThetaRevCoeff (8 * m + 1))}.Infinite ∧
    {m : ℕ | Odd (oddSquareRevCoeff m)}.Infinite := by
  have jO : sZ 0 (sH ^ 8) = 0 := rW rfl
  obtain ⟨oct, hoct⟩ : ∃ oct : PS, oct = sH + sH ^ 2 + sH ^ 3 + sH ^ 5 + sH ^ 6 + sH ^ 7 := ⟨_, rfl⟩
  have gd := tT oct hoct
  have fu : ∀ u : ℤ, Odd u → ∀ k : ℕ, (2 : ℤ) ∣ mobiusThetaCoeff u k -
        (if k % 8 ∈ rQ then parityBlock (k / 8) else 0) := by
    intro u hu k; have hc := (qC (zX hu) pp) k
    rwa [vS, show sZ k (mobiusThetaSeries u) = mobiusThetaCoeff u k from
      vK k _, ← hoct, gd k] at hc
  have fk : ∀ m : ℕ, parityBlock m = 0 ∨ parityBlock m = 1 := by
    intro m; simp only [parityBlock]
    have h0 : 0 ≤ a355151 (8 * m + 1) % 2 := Int.emod_nonneg _ (by omega)
    have h1 : a355151 (8 * m + 1) % 2 < 2 := Int.emod_lt_of_pos _ (by omega); omega
  have g9 : ∀ u : ℤ, Odd u → ∀ n : ℕ, mobiusThetaCoeff u (4 * n) ≡ 0 [ZMOD 2] := by
    intro u hu n; rw [uX]; have h := fu u hu (4 * n)
    rw [if_neg (by simp only [rU]; omega)] at h; exact dvd_sub_comm.mp h
  have ff : ∀ u : ℤ, Odd u → ∀ m r : ℕ, r ∈ rQ →
      mobiusThetaCoeff u (8 * m + r) ≡ parityBlock m [ZMOD 2] := by
    intro u hu m r hr; have fr := vF hr
    have h := fu u hu (8 * m + r)
    rw [show (8 * m + r) % 8 = r by omega, if_pos hr, show (8 * m + r) / 8 = m by omega] at h
    exact uX.mpr (dvd_sub_comm.mp h)
  have ga : ∀ u : ℤ, Odd u → ∀ n : ℕ,
      mobiusThetaCoeff u (4 * n + 1) ≡ mobiusThetaCoeff u (4 * n + 2) [ZMOD 2] ∧
        mobiusThetaCoeff u (4 * n + 2) ≡ mobiusThetaCoeff u (4 * n + 3) [ZMOD 2] := by
    intro u hu n; rcases rG n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [show 4 * (m + m) = 8 * m by omega]
      exact ⟨(ff u hu m 1 sF.1).trans (ff u hu m 2 sF.2.1).symm,
        (ff u hu m 2 sF.2.1).trans (ff u hu m 3 sF.2.2.1).symm⟩
    · rw [show 4 * (2 * m + 1) + 1 = 8 * m + 5 by omega,
        show 4 * (2 * m + 1) + 2 = 8 * m + 6 by omega,
        show 4 * (2 * m + 1) + 3 = 8 * m + 7 by omega]
      exact ⟨(ff u hu m 5 sF.2.2.2.1).trans (ff u hu m 6 sF.2.2.2.2.1).symm,
        (ff u hu m 6 sF.2.2.2.2.1).trans (ff u hu m 7 sF.2.2.2.2.2).symm⟩
  have f9 : ∀ u v : ℤ, Odd u → Odd v → ∀ n : ℕ,
      mobiusThetaCoeff u n ≡ mobiusThetaCoeff v n [ZMOD 2] := by
    intro u v hu hv n; exact uX.mpr
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub (fu v hv n) (fu u hu n))
  rcases tU fk fu with ⟨fg, fb, fa⟩
  have fd : ∀ u : ℤ, Odd u → ∀ r ∈ rQ,
      {m : ℕ | Odd (mobiusThetaCoeff u (8 * m + r))}.Infinite ∧
        {m : ℕ | Even (mobiusThetaCoeff u (8 * m + r))}.Infinite := by
    intro u hu r hr; refine ⟨fb.mono fun m hm => ?_, fa.mono fun m hm => ?_⟩
    · have h := uX.mp (ff u hu m r hr); rw [hm] at h; rcases h with ⟨t, ht⟩
      exact ⟨-t, by omega⟩
    · have h := uX.mp (ff u hu m r hr); rw [hm, zero_sub, dvd_neg] at h
      rcases h with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have fc : {m : ℕ | Odd (halfThetaRevCoeff (8 * m + 1))}.Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro d; by_contra hno
    apply pV.2.2 halfThetaRevCoeff (8 * d + 7); intro k
    rw [vS, show sZ k halfThetaRev = halfThetaRevCoeff k from vK k _, fg]
    by_cases jD : k = 0
    · subst jD
      rw [if_neg (by omega), sub_zero, show halfThetaRevCoeff 0 = 0 from rfl]; exact dvd_zero 2
    · by_cases hkD : k ≤ 8 * d + 7
      · rw [if_pos ⟨by omega, hkD⟩, sub_self]; exact dvd_zero 2
      · rw [if_neg (by omega), sub_zero]
        have gb : (2 : ℤ) ∣ halfThetaRevCoeff (8 * (k / 8) + 1) := by
          rcases Int.even_or_odd (halfThetaRevCoeff (8 * (k / 8) + 1)) with ⟨t, ht⟩ | jH
          · exact ⟨t, by omega⟩
          · exact absurd ⟨k / 8, jH, by omega⟩ hno
        by_cases h1 : k % 8 = 1
        · rwa [show k = 8 * (k / 8) + 1 by omega]
        · by_cases h4 : k % 8 = 4
          · rw [show k = 8 * (k / 8) + 4 by omega]
            have f4 := uX.mp (qp.2.1 (k / 8))
            simpa only [sub_sub_cancel] using dvd_sub gb f4
          · exact qp.2.2 k h1 h4
  have f8 : {m : ℕ | Odd (oddSquareRevCoeff m)}.Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro d; by_contra hno
    rcases Set.infinite_iff_exists_gt.mp fc (4 * d + 4) with ⟨m, hm_odd, hm_gt⟩
    have j5 := dvd_sub_comm.mp (uX.mp (qp.1 m))
    have ft : (2 : ℤ) ∣ ∑ j ∈ range (m + 1),
        (if 3 * j ≤ m then (choose (m - 3 * j) j : ℤ) * oddSquareRevCoeff (m - 3 * j)
         else 0) := by
      refine dvd_sum fun j _ => ?_; split_ifs with h3j
      · by_cases j8 : m - 3 * j < j
        · rw [choose_eq_zero_of_lt j8, Nat.cast_zero, zero_mul]; exact dvd_zero 2
        · have f7 : d < m - 3 * j := by omega
          rcases Int.even_or_odd (oddSquareRevCoeff (m - 3 * j)) with ⟨t, ht⟩ | jH
          · exact uV ⟨t, by omega⟩ _
          · exact absurd ⟨m - 3 * j, jH, f7⟩ hno
      · exact dvd_zero 2
    have f6 : (2 : ℤ) ∣ halfThetaRevCoeff (8 * m + 1) := by
      simpa only [sub_add_cancel] using dvd_add j5 ft
    rcases hm_odd with ⟨s, hs⟩; omega
  exact ⟨fk, g9, ff, ga, f9, qp.1, fb, fa, fd, fc, f8⟩
private theorem qf (e : ℕ) : ∀ (r m q s : ℕ), r < 2 ^ e → s < 2 ^ e →
      choose (2 ^ e * m + r) (2 ^ e * q + s) % 2 = (choose m q * choose r s) % 2
  | 0, m, q, 0, _, _ => by simp only [add_zero, choose_zero_right, mul_one]; exact qe e m q
  | 0, m, q, s + 1, _, hs => by
    simp only [add_zero, Nat.choose_zero_succ, mul_zero, zero_mod]; apply z5 e m; intro hdvd
    have hrem : (2 ^ e * q + (s + 1)) % 2 ^ e = s + 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    omega
  | r + 1, m, 0, 0, _, _ => by simp only [mul_zero, add_zero, choose_zero_right]
  | r + 1, m, q + 1, 0, hr, hs => by
    have g9 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
    have ga : 2 ^ e * (q + 1) = 2 ^ e * q + (2 ^ e - 1) + 1 := by rw [mul_succ]; omega
    rw [add_zero, show 2 ^ e * m + (r + 1) = (2 ^ e * m + r) + 1 by omega, ga,
      choose_succ_succ, add_mod, qf e r m q (2 ^ e - 1) (by omega) (by omega),
      Nat.succ_eq_add_one, show (2 ^ e * q + (2 ^ e - 1)) + 1 = 2 ^ e * (q + 1) + 0 by omega,
      qf e r m (q + 1) 0 (by omega) hs,
      choose_eq_zero_of_lt (by omega : r < 2 ^ e - 1), mul_zero, zero_mod, zero_add,
      mod_mod, choose_zero_right, choose_zero_right]
  | r + 1, m, q, s + 1, hr, hs => by
    rw [show 2 ^ e * m + (r + 1) = (2 ^ e * m + r) + 1 by omega,
      show 2 ^ e * q + (s + 1) = (2 ^ e * q + s) + 1 by omega, choose_succ_succ, add_mod,
      qf e r m q s (by omega) (by omega),
      Nat.succ_eq_add_one, show (2 ^ e * q + s) + 1 = 2 ^ e * q + (s + 1) by omega,
      qf e r m q (s + 1) (by omega) hs, ← add_mod, ← mul_add, ← choose_succ_succ]
private theorem p7 : (∀ n q : ℕ, 4 ∣ choose (4 * n) (8 * q + 6)) ∧
    (∀ m q : ℕ, (4 : ℤ) ∣ (choose (8 * m + 4) (8 * q + 2) : ℤ) - 2 * (choose m q : ℤ)) ∧
    (∀ m t : ℕ, 8 ∣ choose (8 * m) (16 * t + 10)) ∧
    (∀ m t : ℕ, (8 : ℤ) ∣ (choose (8 * m) (16 * t + 2) : ℤ) -
      4 * (choose (8 * m) (16 * t + 8) : ℤ)) := by
  have f5 : ∀ a b : ℕ, (b + 1) * choose (a + 1) (b + 1) = (a + 1) * choose a b :=
    fun a b => by rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  refine ⟨fun n q => ?_, fun m q => ?_, fun m t => ?_, fun m t => ?_⟩
  · rcases rG n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show 4 * (m + m) = 8 * m by omega]; exact (qT m (8 * q + 6)).2.1 (by omega)
    · have j4 := f5 (8 * m + 3) (8 * q + 5)
      have hl := qf 3 3 m q 5 (y6 rfl) (y6 rfl)
      rw [show (2 : ℕ) ^ 3 = 8 from rfl, choose_eq_zero_of_lt (y6 rfl : 3 < 5), mul_zero,
        zero_mod] at hl
      rcases dvd_of_mod_eq_zero hl with ⟨w, hw⟩
      rw [show 4 * (2 * m + 1) = 8 * m + 3 + 1 by omega]
      exact qr (e := 2) (b := 4 * q + 3) (by omega) ⟨(2 * m + 1) * w, by
        refine eq_of_mul_eq_mul_left (y6 rfl : 0 < 2) ?_
        trans (8 * q + 5 + 1) * choose (8 * m + 3 + 1) (8 * q + 5 + 1)
        · ring
        trans (8 * m + 3 + 1) * (2 * w)
        · rw [j4, hw]
        · ring⟩
  · have j4 := f5 (8 * m + 3) (8 * q + 1)
    have hl := qf 3 3 m q 1 (y6 rfl) (y6 rfl)
    simp only [show (2 : ℕ) ^ 3 = 8 from rfl, choose_one_right, mul_mod,
      show 3 % 2 = 1 from rfl, mul_one, mod_mod] at hl
    have he : (4 * q + 1) * choose (8 * m + 4) (8 * q + 2) =
        2 * ((2 * m + 1) * choose (8 * m + 3) (8 * q + 1)) := by
      refine eq_of_mul_eq_mul_left (y6 rfl : 0 < 2) ?_
      trans (8 * q + 1 + 1) * choose (8 * m + 3 + 1) (8 * q + 1 + 1)
      · ring
      trans (8 * m + 3 + 1) * choose (8 * m + 3) (8 * q + 1)
      · exact j4
      · ring
    rcases (show (2 : ℤ) ∣ (choose (8 * m + 3) (8 * q + 1) : ℤ) - (choose m q : ℤ) by omega) with
      ⟨r, hr⟩
    set z := (m : ℤ) * (choose (8 * m + 3) (8 * q + 1) : ℤ) - 2 * (q : ℤ) * (choose m q : ℤ) + r
    have hz : 2 * z = (2 * (m : ℤ) + 1) * (choose (8 * m + 3) (8 * q + 1) : ℤ) -
        (4 * (q : ℤ) + 1) * (choose m q : ℤ) := by
      dsimp only [z]; rw [mul_add, ← hr]; ring
    have f4 := congr_arg (Nat.cast : ℕ → ℤ) he
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at f4
    set D := (choose (8 * m + 4) (8 * q + 2) : ℤ) - 2 * (choose m q : ℤ)
    have : (4 * (q : ℤ) + 1) * D = 4 * z := by
      dsimp only [D]; rw [mul_sub, f4, show ∀ a b : ℤ, 2 * a - (4 * (q : ℤ) + 1) * (2 * b) =
        2 * (a - (4 * (q : ℤ) + 1) * b) by intros; ring, ← hz]; ring
    exact ⟨z - (q : ℤ) * D, by rw [mul_sub, ← this]; ring⟩
  · rcases rG m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show 8 * (q + q) = 16 * q by omega]; exact (qd q (16 * t + 10)).2.1 (by omega)
    · have j4 := f5 (16 * q + 7) (16 * t + 9)
      have hl := qf 4 7 q t 9 (y6 rfl) (y6 rfl)
      rw [show (2 : ℕ) ^ 4 = 16 from rfl, choose_eq_zero_of_lt (y6 rfl : 7 < 9), mul_zero,
        zero_mod] at hl
      rcases dvd_of_mod_eq_zero hl with ⟨w, hw⟩
      rw [show 8 * (2 * q + 1) = 16 * q + 7 + 1 by omega]
      exact qr (e := 3) (b := 8 * t + 5) (by omega) ⟨(2 * q + 1) * w, by
        refine eq_of_mul_eq_mul_left (y6 rfl : 0 < 2) ?_
        trans (16 * t + 9 + 1) * choose (16 * q + 7 + 1) (16 * t + 9 + 1)
        · ring
        trans (16 * q + 7 + 1) * (2 * w)
        · rw [j4, hw]
        · ring⟩
  · rcases rG m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show 8 * (q + q) = 16 * q by omega]
      rcases (qd q (16 * t + 8)).2.2.2 (by omega) with ⟨w, hw⟩
      exact dvd_sub (natCast_dvd_natCast.mpr ((qd q (16 * t + 2)).2.1 (by omega)))
        ⟨(w : ℤ), by rw [hw, Nat.cast_mul, Nat.cast_ofNat]; ring⟩
    · rw [show 8 * (2 * q + 1) = 16 * q + 8 by omega]
      have j4 := f5 (16 * q + 7) (16 * t + 1)
      have g9 := qf 4 7 q t 1 (y6 rfl) (y6 rfl)
      have ga := qf 4 8 q t 8 (y6 rfl) (y6 rfl)
      simp only [show (2 : ℕ) ^ 4 = 16 from rfl, choose_one_right, choose_self, mul_one,
        mul_mod, show 7 % 2 = 1 from rfl, mod_mod] at g9 ga
      have hp := g9.trans ga.symm
      rcases (show (2 : ℤ) ∣ (choose (16 * q + 7) (16 * t + 1) : ℤ) -
          (choose (16 * q + 8) (16 * t + 8) : ℤ) by omega) with ⟨r, hr⟩
      set z := (q : ℤ) * (choose (16 * q + 7) (16 * t + 1) : ℤ) -
        4 * (t : ℤ) * (choose (16 * q + 8) (16 * t + 8) : ℤ) + r
      have hz : 2 * z = (2 * (q : ℤ) + 1) * (choose (16 * q + 7) (16 * t + 1) : ℤ) -
          (8 * (t : ℤ) + 1) * (choose (16 * q + 8) (16 * t + 8) : ℤ) := by
        dsimp only [z]; rw [mul_add, ← hr]; ring
      have he : (8 * t + 1) * choose (16 * q + 8) (16 * t + 2) =
          4 * ((2 * q + 1) * choose (16 * q + 7) (16 * t + 1)) := by
        refine eq_of_mul_eq_mul_left (y6 rfl : 0 < 2) ?_
        trans (16 * t + 1 + 1) * choose (16 * q + 7 + 1) (16 * t + 1 + 1)
        · ring
        trans (16 * q + 7 + 1) * choose (16 * q + 7) (16 * t + 1)
        · exact j4
        · ring
      have f4 := congr_arg (Nat.cast : ℕ → ℤ) he
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at f4
      set D := (choose (16 * q + 8) (16 * t + 2) : ℤ) - 4 * (choose (16 * q + 8) (16 * t + 8) : ℤ)
      have : (8 * (t : ℤ) + 1) * D = 8 * z := by
        dsimp only [D]; rw [mul_sub, f4, show ∀ a b : ℤ, 4 * a - (8 * (t : ℤ) + 1) * (4 * b) =
          4 * (a - (8 * (t : ℤ) + 1) * b) by intros; ring, ← hz]; ring
      exact ⟨z - (t : ℤ) * D, by rw [mul_sub, ← this]; ring⟩
private def q8 (u : ℤ) (B s : ℕ) : ℤ := if (B + s) % 2 = 0 then 1 else -u
private theorem zN {u : ℤ} (hu : Odd u) : (8 : ℤ) ∣ u ^ 2 - 1 := by
  rcases hu with ⟨k, rfl⟩; rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨2 * j ^ 2 + j, by ring⟩
  · exact ⟨2 * j ^ 2 + 3 * j + 1, by ring⟩
private theorem qN {u : ℤ} (hu : Odd u) (B s : ℕ) : (∀ k : ℕ, q8 u B (s + 2 * k) = q8 u B s) ∧
    (8 : ℤ) ∣ 4 * q8 u B s - 4 ∧ (4 : ℤ) ∣ 2 * q8 u B s - 2 ∧
    (∀ d K : ℕ, d % 2 = 0 → B + d ≤ K → (8 : ℤ) ∣ mobiusThetaCoeff u (B + d + 1) -
        ∑ r ∈ range (K + 1), q8 u B r * (choose (B + d) r : ℤ) * halfThetaRevCoeff (r + 1)) ∧
    (∀ d K : ℕ, d % 2 = 1 → B + d ≤ K → (8 : ℤ) ∣ u * mobiusThetaCoeff u (B + d + 1) -
        ∑ r ∈ range (K + 1), (-q8 u B r) * (choose (B + d) r : ℤ) * halfThetaRevCoeff (r + 1)) := by
  have ga : ∀ m : ℕ, (8 : ℤ) ∣ (-u) ^ (2 * m) - 1 := by
    intro m; induction m with
    | zero => simp only [mul_zero, pow_zero, sub_self, dvd_zero]
    | succ m' ih =>
      rw [mul_succ, pow_add, show (-u) ^ 2 = u ^ 2 by ring, show (-u) ^ (2 * m') * u ^ 2 - 1 =
          ((-u) ^ (2 * m') - 1) * u ^ 2 + (u ^ 2 - 1) by ring]
      exact dvd_add (uW ih _) (zN hu)
  have g9 : ∀ N K : ℕ, N ≤ K → mobiusThetaCoeff u (N + 1) =
        ∑ r ∈ range (K + 1), (-u) ^ (N - r) * (choose N r : ℤ) * halfThetaRevCoeff (r + 1) := by
    intro N K hNK; rw [mobiusThetaCoeff, if_neg (by omega), rP, vE]
    have jK : ∑ j ∈ rI 1 (N + 1),
        (-u) ^ (N + 1 - j) * (choose N (j - 1) : ℤ) * halfThetaRevCoeff j =
        ∑ r ∈ range (N + 1), (-u) ^ (N - r) * (choose N r : ℤ) * halfThetaRevCoeff (r + 1) := by
      apply sum_bij (fun j _ => j - 1)
      · intro j hj; have := r2.mp hj; exact r1.mpr (by omega)
      · intro a ha b hb h; have := r2.mp ha; have := r2.mp hb; omega
      · intro r hr; have := r1.mp hr
        exact ⟨r + 1, r2.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; have := r2.mp hj
        rw [show N - (j - 1) = N + 1 - j by omega, show j - 1 + 1 = j by omega]
    rw [jK]; symm; rw [← sum_subset (range_mono (by omega : N + 1 ≤ K + 1))]
    intro r _ hnr; rw [r1] at hnr; rw [choose_eq_zero_of_lt (by omega), Nat.cast_zero,
      mul_zero, zero_mul]
  rcases hu with ⟨t, f4⟩; refine ⟨fun k => ?_, ?_, ?_, fun d K hd hK => ?_, fun d K hd hK => ?_⟩
  · simp only [q8, show (B + (s + 2 * k)) % 2 = (B + s) % 2 by omega]
  · simp only [q8]; split_ifs
    · norm_num
    · exact ⟨-(t + 1), by rw [f4]; ring⟩
  · simp only [q8]; split_ifs
    · norm_num
    · exact ⟨-(t + 1), by rw [f4]; ring⟩
  · rw [g9 (B + d) K hK, ← sum_sub_distrib]; refine dvd_sum fun r _ => ?_
    by_cases hr : r ≤ B + d
    · rw [← sub_mul, ← sub_mul]; apply uW; apply uW
      simp only [q8]; split_ifs with hp
      · obtain ⟨m, hm⟩ : ∃ m, B + d - r = 2 * m := ⟨(B + d - r) / 2, by omega⟩; rw [hm]; exact ga m
      · obtain ⟨m, hm⟩ : ∃ m, B + d - r = 2 * m + 1 := ⟨(B + d - r) / 2, by omega⟩
        rw [hm, pow_succ, show (-u) ^ (2 * m) * -u - -u = -u * ((-u) ^ (2 * m) - 1) by ring]
        exact uV (ga m) _
    · simp only [choose_eq_zero_of_lt (by omega : B + d < r), Nat.cast_zero, mul_zero, zero_mul,
        sub_self]
      exact dvd_zero 8
  · rw [g9 (B + d) K hK, mul_sum, ← sum_sub_distrib]; refine dvd_sum fun r _ => ?_
    by_cases hr : r ≤ B + d
    · rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← sub_mul]; apply uW
      apply uW; simp only [q8]; split_ifs with hp
      · obtain ⟨m, hm⟩ : ∃ m, B + d - r = 2 * m + 1 := ⟨(B + d - r) / 2, by omega⟩
        rw [hm, pow_succ, show u * ((-u) ^ (2 * m) * -u) - -1 =
          -((-u) ^ (2 * m) * u ^ 2 - 1) by ring, dvd_neg,
          show (-u) ^ (2 * m) * u ^ 2 = (-u) ^ (2 * (m + 1)) by rw [mul_succ, pow_add]; ring]
        exact ga (m + 1)
      · obtain ⟨m, hm⟩ : ∃ m, B + d - r = 2 * m := ⟨(B + d - r) / 2, by omega⟩
        rw [hm, neg_neg, show u * (-u) ^ (2 * m) - u = u * ((-u) ^ (2 * m) - 1) by ring]
        exact uV (ga m) _
    · simp only [choose_eq_zero_of_lt (by omega : B + d < r), Nat.cast_zero, mul_zero, zero_mul,
        sub_self]
      exact dvd_zero 8
private theorem zE (B d r : ℕ) : (choose (B + d) r : ℤ) = ∑ j ∈ range (d + 1),
        (choose d j : ℤ) * (if j ≤ r then (choose B (r - j) : ℤ) else 0) := by
  induction d generalizing r with
  | zero => simp
  | succ d' ih =>
    cases r with
    | zero =>
      rw [choose_zero_right, Nat.cast_one, sum_eq_single 0]
      · simp
      · intro j _ j1; rw [if_neg (by omega), mul_zero]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    | succ r' =>
      rw [show B + (d' + 1) = (B + d') + 1 by omega, choose_succ_succ, Nat.cast_add,
        ih r', ih (r' + 1)]
      conv_rhs => rw [sum_range_succ']
      rw [sum_range_succ (fun x => (choose (d' + 1) (x + 1) : ℤ) * _),
        show ∑ x ∈ range d', (choose (d' + 1) (x + 1) : ℤ) *
            (if x + 1 ≤ r' + 1 then (choose B (r' + 1 - (x + 1)) : ℤ) else 0) =
          (∑ x ∈ range d', (choose d' x : ℤ) * (if x ≤ r' then (choose B (r' - x) : ℤ) else 0)) +
          ∑ x ∈ range d', (choose d' (x + 1) : ℤ) *
            (if x + 1 ≤ r' + 1 then (choose B (r' + 1 - (x + 1)) : ℤ) else 0) by
          rw [← sum_add_distrib]; refine r4 fun x _ => ?_
          rw [choose_succ_succ, Nat.cast_add, add_mul, Nat.succ_sub_succ, Nat.succ_eq_add_one]
          simp only [show (x + 1 ≤ r' + 1) ↔ (x ≤ r') by omega],
        sum_range_succ (fun j => (choose d' j : ℤ) * (if j ≤ r' then _ else 0)),
        sum_range_succ' (fun j => (choose d' j : ℤ) * (if j ≤ r' + 1 then _ else 0))]
      simp only [choose_zero_right, choose_self, Nat.cast_one, one_mul, Nat.zero_le,
        ↓reduceIte, Nat.sub_zero, Nat.succ_sub_succ, show (d' + 1 ≤ r' + 1) ↔ (d' ≤ r') by omega]
      ring
private theorem qU (u : ℤ) (B K j : ℕ) (qj : ℤ) (hj : B + j ≤ K) : ∑ r ∈ range (K + 1),
      q8 u B r * (qj * (if j ≤ r then (choose B (r - j) : ℤ) else 0)) * halfThetaRevCoeff (r + 1) =
    ∑ t ∈ range (B + 1),
      q8 u B (t + j) * qj * (choose B t : ℤ) * halfThetaRevCoeff (t + j + 1) := by
  set S := (range (K + 1)).filter (fun r => j ≤ r ∧ r - j ≤ B)
  rw [← sum_subset (show S ⊆ _ from filter_subset _ _)]
  · apply sum_bij (fun r _ => r - j)
    · intro r hr; simp only [S, mem_filter, r1] at hr ⊢; omega
    · intro a ha b hb h; simp only [S, mem_filter, r1] at ha hb; omega
    · intro t ht; simp only [r1, S, mem_filter] at ht ⊢
      exact ⟨t + j, ⟨by omega, by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [S, mem_filter, r1] at hr
      rw [if_pos hr.2.1, show r - j + j = r by omega]; ring
  · intro r hr hnr; rw [mem_filter] at hnr; by_cases f4 : j ≤ r
    · have : ¬(r - j ≤ B) := fun h => hnr ⟨hr, f4, h⟩
      rw [if_pos f4, choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero, zero_mul]
    · rw [if_neg f4, mul_zero, mul_zero, zero_mul]
private theorem pl (t : ℕ) :
    ∀ m : ℕ, ∑ i ∈ range m, choose i t = choose m (t + 1)
  | 0 => by simp only [range_zero, sum_empty, Nat.choose_zero_succ]
  | m + 1 => by rw [sum_range_succ, pl t m, add_comm, ← choose_succ_succ]
private theorem z7 (m t j : ℕ) (qj : ℤ) (e : ℕ) (hq : (2 : ℤ) ^ e ∣ qj)
    (hV : 3 ≤ e + (if t % 2 = 1 then 3 else if t % 16 = 10 then 3 else if t % 4 = 2 then 2
       else if t % 8 = 4 then 1 else 0) +
      valBound16Mod8 (t + j + 1)) :
    (8 : ℤ) ∣ qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1) := by
  set eb : ℕ := if t % 2 = 1 then 3 else if t % 16 = 10 then 3 else if t % 4 = 2 then 2
    else if t % 8 = 4 then 1 else 0
  have hb : (2 : ℤ) ^ eb ∣ (choose (8 * m) t : ℤ) := by
    apply natCast_dvd_natCast.mpr; simp only [eb]; split_ifs with h1 h10 h2 h4
    · exact (qT m t).1 h1
    · obtain ⟨q, rfl⟩ : ∃ q, t = 16 * q + 10 := ⟨t / 16, by omega⟩; exact p7.2.2.1 m q
    · exact (qT m t).2.1 h2
    · exact (qT m t).2.2 h4
    · simp only [pow_zero, one_dvd]
  have hc : (2 : ℤ) ^ valBound16Mod8 (t + j + 1) ∣ halfThetaRevCoeff (t + j + 1) :=
    halfThetaRev_shift_congruences.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (t + j + 1) (by omega)
  have jP : (2 : ℤ) ^ (e + eb + valBound16Mod8 (t + j + 1)) ∣
      qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1) := by
    rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul hq hb) hc
  exact dvd_trans (show (8 : ℤ) ∣ (2 : ℤ) ^ (e + eb + valBound16Mod8 (t + j + 1)) from
    by rw [show (8 : ℤ) = (2 : ℤ) ^ 3 from rfl]; exact pow_dvd_pow 2 hV) jP
private theorem pj (m t j : ℕ) (qj : ℤ) (e : ℕ) (hq : (2 : ℤ) ^ e ∣ qj)
    (hV : 3 ≤ e + (if t % 2 = 1 then 4 else if t % 4 = 2 then 3 else if t % 8 = 4 then 2
       else if t % 16 = 8 then 1 else 0) +
      valBound16Mod8 (t + j + 1)) :
    (8 : ℤ) ∣ qj * (choose (16 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1) := by
  set eb : ℕ := if t % 2 = 1 then 4 else if t % 4 = 2 then 3 else if t % 8 = 4 then 2
    else if t % 16 = 8 then 1 else 0
  have hb : (2 : ℤ) ^ eb ∣ (choose (16 * m) t : ℤ) := by
    apply natCast_dvd_natCast.mpr; simp only [eb]; split_ifs with h1 h2 h4 h8
    · exact (qd m t).1 h1
    · exact (qd m t).2.1 h2
    · exact (qd m t).2.2.1 h4
    · exact (qd m t).2.2.2 h8
    · simp only [pow_zero, one_dvd]
  have hc : (2 : ℤ) ^ valBound16Mod8 (t + j + 1) ∣ halfThetaRevCoeff (t + j + 1) :=
    halfThetaRev_shift_congruences.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (t + j + 1) (by omega)
  have jP : (2 : ℤ) ^ (e + eb + valBound16Mod8 (t + j + 1)) ∣
      qj * (choose (16 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1) := by
    rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul hq hb) hc
  exact dvd_trans (by rw [show (8 : ℤ) = (2 : ℤ) ^ 3 from rfl]; exact pow_dvd_pow 2 hV) jP
private theorem pc (r : ℕ) : valBound16Mod8 r = let k := r % 16
      if k = 3 ∨ k = 6 ∨ k = 14 ∨ k = 15 then 3
      else if k = 7 ∨ k = 11 ∨ k = 13 then 2
      else if k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 8 ∨ k = 10 then 1
      else 0 := by
  have jX := m16 (r % 16) (by omega)
  unfold valBound16Mod8
  rcases jX with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h]; rfl)
private theorem p9 (m j : ℕ) (qj : ℤ) (u : ℤ) (e : ℕ)
    (hq : (2 : ℤ) ^ e ∣ qj)
    (hbad : ∀ t : ℕ, 3 ≤ e +
        (if t % 2 = 1 then 3 else if t % 16 = 10 then 3 else if t % 4 = 2 then 2
         else if t % 8 = 4 then 1 else 0) +
        valBound16Mod8 (t + j + 1)) :
    (8 : ℤ) ∣ ∑ t ∈ range (8 * m + 1), q8 u (8 * m) (t + j) * qj * (choose (8 * m) t : ℤ) *
        halfThetaRevCoeff (t + j + 1) :=
  dvd_sum fun t _ => by
    rw [show q8 u (8 * m) (t + j) * qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j +
      1) = q8 u (8 * m) (t + j) * (qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j +
      1)) by ring]
    exact uV (z7 m t j qj e hq (hbad t)) _
private theorem pq (m j : ℕ) (qj : ℤ) (u : ℤ) (e : ℕ)
    (hq : (2 : ℤ) ^ e ∣ qj)
    (hbad : ∀ t : ℕ, 3 ≤ e + (if t % 2 = 1 then 4 else if t % 4 = 2 then 3 else if t % 8 = 4 then 2
         else if t % 16 = 8 then 1 else 0) +
        valBound16Mod8 (t + j + 1)) :
    (8 : ℤ) ∣ ∑ t ∈ range (16 * m + 1), q8 u (16 * m) (t + j) * qj * (choose (16 * m) t : ℤ) *
        halfThetaRevCoeff (t + j + 1) :=
  dvd_sum fun t _ => by
    rw [show q8 u (16 * m) (t + j) * qj * (choose (16 * m) t : ℤ) *
        halfThetaRevCoeff (t + j + 1) = q8 u (16 * m) (t + j) *
        (qj * (choose (16 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1)) by ring]
    exact uV (pj m t j qj e hq (hbad t)) _
private def vG (t : ℕ) : ℕ :=
  if t % 2 = 1 then 3 else if t % 16 = 10 then 3 else if t % 4 = 2 then 2
  else if t % 8 = 4 then 1 else 0
private theorem vH (j e t : ℕ) (h : (j = 1 ∧ e = 2) ∨ (j = 2 ∧ e = 1) ∨ (j = 5 ∧ e = 1)) :
    3 ≤ e + vG t + valBound16Mod8 (t + j + 1) := by
  dsimp only [vG]; by_cases a : t % 2 = 1
  · rw [if_pos a]; omega
  · rw [if_neg a]; by_cases b : t % 16 = 10
    · rw [if_pos b]; omega
    · rw [if_neg b]; by_cases c : t % 4 = 2
      · rw [if_pos c]; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rw [if_neg c, pc, show (t + j + 1) % 16 = (t % 16 + j + 1) % 16 by omega,
          show t % 8 = t % 16 % 8 by omega]
        rcases (show t % 16 = 0 ∨ t % 16 = 4 ∨ t % 16 = 8 ∨ t % 16 = 12 by omega) with
          ht | ht | ht | ht <;> (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            (rw [ht]; exact y6 rfl))
private noncomputable def y8 (u : ℤ) (m j : ℕ) (c : ℤ) : ℤ :=
  ∑ t ∈ range (8 * m + 1), q8 u (8 * m) (t + j) * c * (choose (8 * m) t : ℤ) *
    halfThetaRevCoeff (t + j + 1)
private theorem y7 (t : ℕ) (hnt : ¬t % 8 = 0) :
    (1 ≤ vG t + valBound16Mod8 (t + 0 + 1)) ∧ (1 ≤ vG t + valBound16Mod8 (t + 3 + 1)) := by
  dsimp only [vG]; by_cases a : t % 2 = 1
  · rw [if_pos a]; omega
  · rw [if_neg a]; by_cases b : t % 16 = 10
    · rw [if_pos b]; omega
    · rw [if_neg b]; by_cases c : t % 4 = 2
      · rw [if_pos c]; omega
      · rw [if_neg c, show t % 8 = 4 by omega, if_pos rfl]; omega
private theorem yO {u : ℤ} (hu : Odd u) (m : ℕ) :
    (8 : ℤ) ∣ y8 u m 0 4 + y8 u m 1 12 + y8 u m 2 22 + y8 u m 3 24 +
      y8 u m 4 16 + y8 u m 5 6 + y8 u m 6 1 := by
  have fb : ∀ q : ℕ,
      (8 : ℤ) ∣ halfThetaRevCoeff (16 * q + 7) - 4 * halfThetaRevCoeff (16 * q + 1) :=
    fun q => dvd_sub_comm.mp (uX.mp
      (halfThetaRev_shift_congruences.2.2.2.2.2.2.2.2.2.2.2.1 q))
  have fc : ∀ (j : ℕ) (qj : ℤ) (P : ℕ → Prop) [DecidablePred P], (∀ t ∈ range (8 * m + 1), ¬P t →
        (8 : ℤ) ∣ qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1)) →
      (8 : ℤ) ∣ y8 u m j qj - ∑ t ∈ (range (8 * m + 1)).filter P,
        q8 u (8 * m) (t + j) * qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1) := by
    intro j qj P _ h
    rw [y8, ← sum_filter_add_sum_filter_not (range (8 * m + 1)) P, add_sub_cancel_left]
    refine dvd_sum fun t ht => ?_
    rw [show q8 u (8 * m) (t + j) * qj * (choose (8 * m) t : ℤ) *
      halfThetaRevCoeff (t + j + 1) = q8 u (8 * m) (t + j) *
        (qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1)) by ring]
    exact uV (h t (mem_filter.mp ht).1 (mem_filter.mp ht).2) _
  have fs : ∀ (a : ℕ) (f : ℕ → ℤ), a < 16 →
      ∑ t ∈ (range (8 * m + 1)).filter (fun t => t % 16 = a), f t =
        ∑ q ∈ range (m / 2 + 1), if 16 * q + a ≤ 8 * m then f (16 * q + a) else 0 :=
    fun a f ha => by
      rw [← sum_filter]; refine (sum_nbij (fun q => 16 * q + a)
        (fun q hq => by have := mem_filter.mp hq; exact mem_filter.mpr ⟨r1.mpr (by omega),
          by omega⟩)
        (fun q1 _ q2 _ h => by dsimp only at h; omega)
        (fun t ht => by
          have ⟨h1, h2⟩ := mem_filter.mp ht; have := r1.mp h1
          exact ⟨t / 16, mem_coe.mpr (mem_filter.mpr ⟨r1.mpr (by omega), by omega⟩),
            by dsimp only; omega⟩)
        (fun _ _ => rfl)).symm
  have hj1 := p9 m 1 12 u 2 ⟨3, rfl⟩ (vH 1 2 · (Or.inl ⟨rfl, rfl⟩))
  have hj2 := p9 m 2 22 u 1 ⟨11, rfl⟩ (vH 2 1 · (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have ge := p9 m 3 24 u 3 ⟨3, rfl⟩ (fun _ => by omega)
  have hj4 := p9 m 4 16 u 3 ⟨2, rfl⟩ (fun _ => by omega)
  have fh := p9 m 5 6 u 1 ⟨3, rfl⟩ (vH 5 1 · (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have gd := fc 0 4 (fun t => t % 8 = 0) fun t _ hnt =>
    z7 m t 0 4 2 ⟨1, rfl⟩ (by
      have := (y7 t hnt).1; dsimp only [vG] at this; omega)
  have fk := fc 6 1 (fun t => t % 16 = 0 ∨ t % 16 = 2) fun t _ hnt =>
    z7 m t 6 1 0 ⟨1, rfl⟩ (by
      by_cases a : t % 2 = 1
      · rw [if_pos a]; omega
      · rw [if_neg a]; by_cases b : t % 16 = 10
        · rw [if_pos b]; omega
        · rw [if_neg b, pc, show (t + 6 + 1) % 16 = (t % 16 + 7) % 16 by omega]
          by_cases c : t % 4 = 2
          · rw [if_pos c]; rcases (show t % 16 = 6 ∨ t % 16 = 14 by omega) with h | h <;>
              (rw [h]; exact y6 rfl)
          · rw [if_neg c, show t % 8 = t % 16 % 8 by omega]
            rcases (show t % 16 = 4 ∨ t % 16 = 8 ∨ t % 16 = 12 by omega) with h | h | h <;>
              (rw [h]; exact y6 rfl))
  have gg : (8 : ℤ) ∣
      (∑ t ∈ (range (8 * m + 1)).filter (fun t => t % 8 = 0), q8 u (8 * m) (t + 0) * 4 *
        (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + 0 + 1)) +
      (∑ t ∈ (range (8 * m + 1)).filter (fun t => t % 16 = 0 ∨ t % 16 = 2),
        q8 u (8 * m) (t + 6) * 1 * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + 6 + 1)) := by
    rw [show (range (8 * m + 1)).filter (fun t => t % 8 = 0) =
        (range (8 * m + 1)).filter (fun t => t % 16 = 0) ∪
        (range (8 * m + 1)).filter (fun t => t % 16 = 8) by
        ext t; simp only [mem_filter, mem_union]
        exact ⟨fun ⟨a, b⟩ => if h : t % 16 = 0 then Or.inl ⟨a, h⟩ else Or.inr ⟨a, by omega⟩,
          fun h => h.elim (fun ⟨a, b⟩ => ⟨a, by omega⟩) (fun ⟨a, b⟩ => ⟨a, by omega⟩)⟩,
      sum_union (disjoint_left.mpr fun t a b => by simp only [mem_filter] at a b; omega),
      show (range (8 * m + 1)).filter (fun t => t % 16 = 0 ∨ t % 16 = 2) =
        (range (8 * m + 1)).filter (fun t => t % 16 = 0) ∪
        (range (8 * m + 1)).filter (fun t => t % 16 = 2) by
        ext t; simp only [mem_filter, mem_union]
        exact ⟨fun ⟨a, b⟩ => if h : t % 16 = 0 then Or.inl ⟨a, h⟩ else Or.inr ⟨a, by omega⟩,
          fun h => h.elim (fun ⟨a, b⟩ => ⟨a, by omega⟩) (fun ⟨a, b⟩ => ⟨a, by omega⟩)⟩,
      sum_union (disjoint_left.mpr fun t a b => by simp only [mem_filter] at a b; omega),
      fs 0 _ (y6 rfl), fs 8 _ (y6 rfl), fs 0 _ (y6 rfl), fs 2 _ (y6 rfl),
      show ∀ a b c d : ℤ, (a + b) + (c + d) = (a + c) + (b + d) by intros; ring]
    refine dvd_add ?_ ?_
    · rw [← sum_add_distrib]; refine dvd_sum fun q _ => ?_; split_ifs
      · simp only [add_zero, mul_one, (qN hu (8 * m) (16 * q)).1 3]
        rw [show q8 u (8 * m) (16 * q) * 4 * (choose (8 * m) (16 * q) : ℤ) *
            halfThetaRevCoeff (16 * q + 1) + q8 u (8 * m) (16 * q) *
            (choose (8 * m) (16 * q) : ℤ) * halfThetaRevCoeff (16 * q + 6 + 1) =
            q8 u (8 * m) (16 * q) * (choose (8 * m) (16 * q) : ℤ) *
            ((halfThetaRevCoeff (16 * q + 7) - 4 * halfThetaRevCoeff (16 * q + 1)) +
              8 * halfThetaRevCoeff (16 * q + 1)) by ring]
        exact uV (dvd_add (fb q) (rK 8 _)) _
      · exact dvd_zero 8
    · rw [← sum_add_distrib]; refine dvd_sum fun q _ => ?_; by_cases kA : 16 * q + 8 ≤ 8 * m
      · rw [if_pos kA, if_pos (by omega : 16 * q + 2 ≤ 8 * m), add_zero, mul_one,
          show 16 * q + 2 + 6 = (16 * q + 2) + 2 * 3 by omega, (qN hu (8 * m) (16 * q + 2)).1 3,
          show q8 u (8 * m) (16 * q + 2) * 4 * (choose (8 * m) (16 * q + 8) : ℤ) *
            halfThetaRevCoeff (16 * q + 8 + 1) + q8 u (8 * m) (16 * q + 2) *
            (choose (8 * m) (16 * q + 2) : ℤ) * halfThetaRevCoeff (16 * q + 8 + 1) =
            q8 u (8 * m) (16 * q + 2) * halfThetaRevCoeff (16 * q + 9) *
            (((choose (8 * m) (16 * q + 2) : ℤ) - 4 * (choose (8 * m) (16 * q + 8) : ℤ)) +
              8 * (choose (8 * m) (16 * q + 8) : ℤ)) by ring]
        exact uV (dvd_add (p7.2.2.2 m q) (rK 8 _)) _
      · rw [if_neg kA, if_neg (by omega), add_zero]; exact dvd_zero 8
  have f6 : (8 : ℤ) ∣ y8 u m 0 4 + y8 u m 6 1 := by
    have hs := dvd_add (dvd_add gd fk) gg
    rwa [show ∀ a a' b b' : ℤ, (a - a') + (b - b') + (a' + b') = a + b by intros; ring] at hs
  have ga : (8 : ℤ) ∣ (y8 u m 0 4 + y8 u m 6 1) + y8 u m 1 12 + y8 u m 2 22 + y8 u m 3 24 +
      y8 u m 4 16 + y8 u m 5 6 :=
    dvd_add (dvd_add (dvd_add (dvd_add (dvd_add f6 hj1) hj2) ge) hj4) fh
  rwa [show ∀ a b c d e f g : ℤ, a + g + b + c + d + e + f = a + b + c + d + e + f + g by
    intros; ring] at ga
private theorem pH {u : ℤ} (hu : Odd u) :
    (∀ m : ℕ, mobiusThetaCoeff u (8 * m + 1) + mobiusThetaCoeff u (8 * m + 3) +
      mobiusThetaCoeff u (8 * m + 5) + mobiusThetaCoeff u (8 * m + 7) ≡ 0 [ZMOD 8]) ∧
    (∀ m : ℕ, (mobiusThetaCoeff u (8 * m + 1) - mobiusThetaCoeff u (8 * m + 3)) +
        (mobiusThetaCoeff u (8 * m + 5) - mobiusThetaCoeff u (8 * m + 7)) ≡
      2 * u * (mobiusThetaCoeff u (8 * m + 2) - mobiusThetaCoeff u (8 * m + 6)) [ZMOD 8]) := by
  have hsh := halfThetaRev_shift_congruences
  have gb : ∀ q : ℕ, (2 : ℤ) ∣ halfThetaRevCoeff (8 * q + 4) - halfThetaRevCoeff (8 * q + 1) :=
    fun q => dvd_sub_comm.mp (uX.mp (hsh.2.1 q))
  have f9 : ∀ (B r : ℕ), let b : ℕ → ℤ := fun j => if j ≤ r then (choose B (r - j) : ℤ) else 0
      ((choose B r : ℤ) + (choose (B + 2) r : ℤ) +
          (choose (B + 4) r : ℤ) + (choose (B + 6) r : ℤ) =
        4 * b 0 + 12 * b 1 + 22 * b 2 + 24 * b 3 + 16 * b 4 + 6 * b 5 + 1 * b 6) ∧
      ((choose B r : ℤ) - (choose (B + 2) r : ℤ) + (choose (B + 4) r : ℤ) - (choose (B + 6) r : ℤ) +
          2 * (choose (B + 1) r : ℤ) - 2 * (choose (B + 5) r : ℤ) =
        -12 * b 1 - 30 * b 2 - 36 * b 3 - 24 * b 4 - 8 * b 5 - 1 * b 6) := by
    intro B r b; have gc : ∀ d : ℕ, (choose (B + d) r : ℤ) =
        ∑ j ∈ range (d + 1), (choose d j : ℤ) * b j := fun d => zE B d r
    rw [gc 2, gc 4, gc 6, gc 1, gc 5]
    have hb0 : (choose B r : ℤ) = b 0 := by simp only [b, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [hb0]; simp only [sum_range_succ, range_zero, sum_empty, zero_add,
      Nat.choose, Nat.cast_add, Nat.cast_one]; exact ⟨by ring, by ring⟩
  have f7 : ∀ m s : ℕ, (8 : ℤ) ∣ 4 * q8 u (8 * m) s - 4 := fun m s => (qN hu (8 * m) s).2.1
  have fc : ∀ (m j : ℕ) (qj : ℤ) (P : ℕ → Prop) [DecidablePred P], (∀ t ∈ range (8 * m + 1), ¬P t →
        (8 : ℤ) ∣ qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1)) →
      (8 : ℤ) ∣ (∑ t ∈ range (8 * m + 1), q8 u (8 * m) (t + j) * qj * (choose (8 * m) t : ℤ) *
            halfThetaRevCoeff (t + j + 1)) -
        ∑ t ∈ (range (8 * m + 1)).filter P, q8 u (8 * m) (t + j) * qj * (choose (8 * m) t : ℤ) *
            halfThetaRevCoeff (t + j + 1) := by
    intro m j qj P _ hP; have hX := (sum_filter_add_sum_filter_not (range (8 * m + 1)) P
      (fun t => q8 u (8 * m) (t + j) * qj * (choose (8 * m) t : ℤ) *
        halfThetaRevCoeff (t + j + 1))).symm
    rw [hX, add_sub_cancel_left]; refine dvd_sum fun t ht => ?_; rw [mem_filter] at ht
    rw [show q8 u (8 * m) (t + j) * qj * (choose (8 * m) t : ℤ) *
        halfThetaRevCoeff (t + j + 1) = q8 u (8 * m) (t + j) *
        (qj * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1)) by ring]
    exact uV (hP t ht.1 ht.2) _
  obtain ⟨M8, hM8⟩ : ∃ M8 : ℕ → ℕ → ℤ → ℤ, M8 = fun m j c => ∑ t ∈ range (8 * m + 1),
    q8 u (8 * m) (t + j) * c * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1) := ⟨_, rfl⟩
  have f8 : ∀ (m j : ℕ) (a b : ℤ), M8 m j a - M8 m j b = M8 m j (a - b) := fun m j a b => by
    simp only [hM8, ← sum_sub_distrib]; exact r4 fun _ _ => by ring
  have fa : ∀ m : ℕ, (8 : ℤ) ∣ M8 m 0 4 + M8 m 1 12 + M8 m 2 22 + M8 m 3 24 +
      M8 m 4 16 + M8 m 5 6 + M8 m 6 1 := fun m => by simp only [hM8]; exact yO hu m
  have ft : ∀ (m : ℕ) (c0 c1 c2 c3 c4 c5 c6 : ℤ),
      M8 m 0 c0 + M8 m 1 c1 + M8 m 2 c2 + M8 m 3 c3 + M8 m 4 c4 + M8 m 5 c5 + M8 m 6 c6 =
      ∑ r ∈ range (8 * m + 6 + 1), q8 u (8 * m) r * halfThetaRevCoeff (r + 1) *
        (c0 * (if 0 ≤ r then (choose (8 * m) (r - 0) : ℤ) else 0) +
         c1 * (if 1 ≤ r then (choose (8 * m) (r - 1) : ℤ) else 0) +
         c2 * (if 2 ≤ r then (choose (8 * m) (r - 2) : ℤ) else 0) +
         c3 * (if 3 ≤ r then (choose (8 * m) (r - 3) : ℤ) else 0) +
         c4 * (if 4 ≤ r then (choose (8 * m) (r - 4) : ℤ) else 0) +
         c5 * (if 5 ≤ r then (choose (8 * m) (r - 5) : ℤ) else 0) +
         c6 * (if 6 ≤ r then (choose (8 * m) (r - 6) : ℤ) else 0)) :=
    fun m c0 c1 c2 c3 c4 c5 c6 => by
      simp only [hM8]; rw [← qU u (8 * m) (8 * m + 6) 0 c0 (by omega),
        ← qU u (8 * m) (8 * m + 6) 1 c1 (by omega), ← qU u (8 * m) (8 * m + 6) 2 c2 (by omega),
        ← qU u (8 * m) (8 * m + 6) 3 c3 (by omega), ← qU u (8 * m) (8 * m + 6) 4 c4 (by omega),
        ← qU u (8 * m) (8 * m + 6) 5 c5 (by omega), ← qU u (8 * m) (8 * m + 6) 6 c6 (by omega)]
      simp only [← sum_add_distrib]; exact r4 fun _ _ => by ring
  refine ⟨fun m => ?_, fun m => ?_⟩
  · symm; rw [uX, sub_zero]; have hp := (qN hu (8 * m) 0).2.2.2.1
    have jP := dvd_add (dvd_add (dvd_add (hp 0 (8 * m + 6) (by omega) (by omega))
      (hp 2 (8 * m + 6) (by omega) (by omega))) (hp 4 (8 * m + 6) (by omega) (by omega)))
      (hp 6 (8 * m + 6) (by omega) (by omega))
    have hs := fa m; rw [ft, r4 fun r _ => show
        q8 u (8 * m) r * halfThetaRevCoeff (r + 1) * _ =
          q8 u (8 * m) r * (choose (8 * m) r : ℤ) * halfThetaRevCoeff (r + 1) +
          q8 u (8 * m) r * (choose (8 * m + 2) r : ℤ) * halfThetaRevCoeff (r + 1) +
          q8 u (8 * m) r * (choose (8 * m + 4) r : ℤ) * halfThetaRevCoeff (r + 1) +
          q8 u (8 * m) r * (choose (8 * m + 6) r : ℤ) * halfThetaRevCoeff (r + 1) by
      have hq := (f9 (8 * m) r).1; dsimp only at hq; rw [← hq]; ring] at hs
    simp only [sum_add_distrib] at hs
    simp only [add_zero, show 8 * m + 2 + 1 = 8 * m + 3 from rfl,
      show 8 * m + 4 + 1 = 8 * m + 5 from rfl, show 8 * m + 6 + 1 = 8 * m + 7 from rfl] at jP hs
    rcases jP with ⟨z1, hz1⟩; rcases hs with ⟨z2, hz2⟩; exact ⟨z1 + z2, by omega⟩
  · rw [uX]; refine dvd_neg.mp ?_; rw [neg_sub]; have gf := (qN hu (8 * m) 0).2.2.2.1
    have gh := (qN hu (8 * m) 0).2.2.2.2
    have jP := dvd_add (dvd_sub (dvd_add (dvd_sub (gf 0 (8 * m + 6) (by omega) (by omega))
        (gf 2 (8 * m + 6) (by omega) (by omega))) (gf 4 (8 * m + 6) (by omega) (by omega)))
        (gf 6 (8 * m + 6) (by omega) (by omega)))
      (dvd_sub (uV (gh 5 (8 * m + 6) (by omega) (by omega)) 2)
        (uV (gh 1 (8 * m + 6) (by omega) (by omega)) 2))
    have f5 : (8 : ℤ) ∣ M8 m 0 4 + M8 m 3 (-12) := by
      have f0 := fc m 0 4 (fun t => t % 8 = 0) fun t _ hnt =>
        z7 m t 0 4 2 ⟨1, rfl⟩ (by
      have := (y7 t hnt).1; dsimp only [vG] at this; omega)
      have f3 := fc m 3 (-12) (fun t => t % 8 = 0) fun t _ hnt =>
        z7 m t 3 (-12) 2 ⟨-3, rfl⟩ (by
          have := (y7 t hnt).2; dsimp only [vG] at this; omega)
      have fp : (8 : ℤ) ∣ (∑ t ∈ (range (8 * m + 1)).filter (fun t => t % 8 = 0),
          q8 u (8 * m) (t + 0) * 4 * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + 0 + 1)) +
          ∑ t ∈ (range (8 * m + 1)).filter (fun t => t % 8 = 0),
            q8 u (8 * m) (t + 3) * (-12) * (choose (8 * m) t : ℤ) *
              halfThetaRevCoeff (t + 3 + 1) := by
        rw [← sum_add_distrib]; refine dvd_sum fun t ht => ?_
        have fu : t = 8 * (t / 8) := by have := (mem_filter.mp ht).2; omega
        rcases f7 m t with ⟨a, ha⟩; rcases f7 m (t + 3) with ⟨b, hb⟩; rcases gb (t / 8) with ⟨c, hc⟩
        simp only [add_zero, show t + 3 + 1 = 8 * (t / 8) + 4 by omega,
          show t + 1 = 8 * (t / 8) + 1 by omega]
        exact ⟨(choose (8 * m) t : ℤ) * (a * halfThetaRevCoeff (8 * (t / 8) + 1) -
          3 * b * halfThetaRevCoeff (8 * (t / 8) + 4) -
          halfThetaRevCoeff (8 * (t / 8) + 4) - c), by
          have : q8 u (8 * m) t * 4 * halfThetaRevCoeff (8 * (t / 8) + 1) +
              q8 u (8 * m) (t + 3) * (-12) * halfThetaRevCoeff (8 * (t / 8) + 4) =
              8 * (a * halfThetaRevCoeff (8 * (t / 8) + 1) -
                3 * b * halfThetaRevCoeff (8 * (t / 8) + 4) -
                halfThetaRevCoeff (8 * (t / 8) + 4) - c) := by
            rw [show q8 u (8 * m) t * 4 = 8 * a + 4 by omega,
              show q8 u (8 * m) (t + 3) * (-12) = -3 * (8 * b + 4) by omega,
              show halfThetaRevCoeff (8 * (t / 8) + 1) =
                halfThetaRevCoeff (8 * (t / 8) + 4) - 2 * c by omega]; ring
          trans (choose (8 * m) t : ℤ) * (q8 u (8 * m) t * 4 *
              halfThetaRevCoeff (8 * (t / 8) + 1) + q8 u (8 * m) (t + 3) * (-12) *
              halfThetaRevCoeff (8 * (t / 8) + 4))
          · ring
          · rw [this]; ring⟩
      have hs := dvd_add (dvd_add f0 f3) fp; simp only [hM8]
      rwa [show ∀ a a' b b' : ℤ, (a - a') + (b - b') + (a' + b') = a + b by intros; ring] at hs
    have fm : ∀ j : ℕ, (8 : ℤ) ∣ M8 m j (-8) := fun j => by
      rw [hM8]; exact dvd_sum fun t _ =>
        ⟨-(q8 u (8 * m) (t + j) * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + j + 1)), by ring⟩
    have hm0 : ∀ j : ℕ, M8 m j 0 = 0 := fun j => by rw [hM8]; exact r5 fun _ _ => by ring
    have fh : (8 : ℤ) ∣ M8 m 5 (-2) := by
      rw [hM8]; exact p9 m 5 (-2) u 1 ⟨-1, rfl⟩ (vH 5 1 · (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have f4 : (8 : ℤ) ∣ M8 m 0 4 + M8 m 1 0 + M8 m 2 (-8) + M8 m 3 (-12) +
        M8 m 4 (-8) + M8 m 5 (-2) + M8 m 6 0 := by
      rw [hm0 1, hm0 6, add_zero, add_zero]
      have h := dvd_add (dvd_add (dvd_add f5 (fm 2)) (fm 4)) fh
      rwa [show ∀ a d c e f : ℤ, a + d + c + e + f = a + c + d + e + f by intros; ring] at h
    have g9 : (8 : ℤ) ∣ M8 m 0 0 + M8 m 1 (-12) + M8 m 2 (-30) + M8 m 3 (-36) +
        M8 m 4 (-24) + M8 m 5 (-8) + M8 m 6 (-1) := by
      have hd := dvd_sub f4 (fa m)
      simp only [add_sub_add_comm, f8] at hd; exact hd
    rw [ft, r4 fun r _ => show
        q8 u (8 * m) r * halfThetaRevCoeff (r + 1) * _ =
          (q8 u (8 * m) r * (choose (8 * m) r : ℤ) * halfThetaRevCoeff (r + 1) -
           q8 u (8 * m) r * (choose (8 * m + 2) r : ℤ) * halfThetaRevCoeff (r + 1) +
           q8 u (8 * m) r * (choose (8 * m + 4) r : ℤ) * halfThetaRevCoeff (r + 1) -
           q8 u (8 * m) r * (choose (8 * m + 6) r : ℤ) * halfThetaRevCoeff (r + 1)) +
          (2 * (-q8 u (8 * m) r * (choose (8 * m + 5) r : ℤ) * halfThetaRevCoeff (r + 1)) -
           2 * (-q8 u (8 * m) r * (choose (8 * m + 1) r : ℤ) * halfThetaRevCoeff (r + 1))) by
      have hq := (f9 (8 * m) r).2; dsimp only at hq
      trans q8 u (8 * m) r * halfThetaRevCoeff (r + 1) *
          ((choose (8 * m) r : ℤ) - (choose (8 * m + 2) r : ℤ) +
          (choose (8 * m + 4) r : ℤ) - (choose (8 * m + 6) r : ℤ) +
          2 * (choose (8 * m + 1) r : ℤ) - 2 * (choose (8 * m + 5) r : ℤ))
      · exact congr_arg _ (by omega)
      · ring] at g9
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at g9; convert dvd_add jP g9 using 1
    simp only [add_zero, show 8 * m + 2 + 1 = 8 * m + 3 from rfl,
      show 8 * m + 4 + 1 = 8 * m + 5 from rfl, show 8 * m + 6 + 1 = 8 * m + 7 from rfl,
      show 8 * m + 1 + 1 = 8 * m + 2 from rfl, show 8 * m + 5 + 1 = 8 * m + 6 from rfl]
    ring
private theorem yH {u : ℤ} (hu : Odd u) (m : ℕ) :
    ∑ j ∈ range 4, (mobiusThetaCoeff u (16 * m + 4 * j + 1) -
      mobiusThetaCoeff u (16 * m + 4 * j + 3)) ≡ 0 [ZMOD 8] := by
  symm; rw [uX, sub_zero]; set B := 16 * m; set K := B + 14
  let fw : ℕ → ℤ := fun j => (∑ i ∈ range 4, (choose (4 * i) j : ℤ)) -
      ∑ i ∈ range 4, (choose (4 * i + 2) j : ℤ)
  have fv : (8 : ℤ) ∣ (∑ i ∈ range 4, (mobiusThetaCoeff u (16 * m + 4 * i + 1) -
          mobiusThetaCoeff u (16 * m + 4 * i + 3))) -
      ∑ j ∈ range 15, ∑ t ∈ range (B + 1),
        q8 u B (t + j) * fw j * (choose B t : ℤ) * halfThetaRevCoeff (t + j + 1) := by
    have h1 : (8 : ℤ) ∣ ∑ i ∈ range 4, ((mobiusThetaCoeff u (B + 4 * i + 1) - ∑ r ∈ range (K + 1),
                q8 u B r * (choose (B + 4 * i) r : ℤ) * halfThetaRevCoeff (r + 1)) -
            (mobiusThetaCoeff u (B + (4 * i + 2) + 1) - ∑ r ∈ range (K + 1),
                q8 u B r * (choose (B + (4 * i + 2)) r : ℤ) * halfThetaRevCoeff (r + 1))) :=
      dvd_sum fun i hi => by
        have fd := r1.mp hi; exact dvd_sub
          ((qN hu B 0).2.2.2.1 (4 * i) K (by omega) (by omega))
          ((qN hu B 0).2.2.2.1 (4 * i + 2) K (by omega) (by omega))
    have fq : ∀ d r : ℕ, d ≤ 14 → (choose (B + d) r : ℤ) =
          ∑ j ∈ range 15, (choose d j : ℤ) * (if j ≤ r then (choose B (r - j) : ℤ) else 0) := by
      intro d r hd; rw [zE B d r, ← sum_subset (range_subset_range.mpr (by omega : d + 1 ≤ 15))]
      intro j _ hnj; rw [r1] at hnj
      rw [choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have ff : ∑ j ∈ range 15, ∑ t ∈ range (B + 1),
          q8 u B (t + j) * fw j * (choose B t : ℤ) * halfThetaRevCoeff (t + j + 1) =
        ∑ i ∈ range 4, ((∑ r ∈ range (K + 1),
              q8 u B r * (choose (B + 4 * i) r : ℤ) * halfThetaRevCoeff (r + 1)) -
            ∑ r ∈ range (K + 1), q8 u B r * (choose (B + (4 * i + 2)) r : ℤ) *
                halfThetaRevCoeff (r + 1)) := by
      have hl : ∀ j ∈ range 15, ∑ t ∈ range (B + 1),
            q8 u B (t + j) * fw j * (choose B t : ℤ) * halfThetaRevCoeff (t + j + 1) =
          ∑ r ∈ range (K + 1), q8 u B r * (fw j * if j ≤ r then (choose B (r - j) : ℤ) else 0) *
              halfThetaRevCoeff (r + 1) :=
        fun j hj => (qU u B K j (fw j) (by have := r1.mp hj; omega)).symm
      rw [r4 hl, sum_comm]
      conv_rhs => arg 2; ext i; rw [← sum_sub_distrib]
      conv_rhs => rw [sum_comm]
      refine r4 fun r _ => ?_; have kD : ∀ i ∈ range 4,
          q8 u B r * (choose (B + 4 * i) r : ℤ) * halfThetaRevCoeff (r + 1) -
            q8 u B r * (choose (B + (4 * i + 2)) r : ℤ) * halfThetaRevCoeff (r + 1) =
          ∑ j ∈ range 15, q8 u B r * halfThetaRevCoeff (r + 1) *
              (((choose (4 * i) j : ℤ) - (choose (4 * i + 2) j : ℤ)) *
                if j ≤ r then (choose B (r - j) : ℤ) else 0) := by
        intro i hi; have fd := r1.mp hi
        rw [fq (4 * i) r (by omega), fq (4 * i + 2) r (by omega)]
        rw [show ∀ (s1 s2 a b : ℤ), a * s1 * b - a * s2 * b = a * (s1 - s2) * b by intros; ring,
          ← sum_sub_distrib]
        have : q8 u B r * (∑ x ∈ range 15,
            ((choose (4 * i) x : ℤ) * (if x ≤ r then (choose B (r - x) : ℤ) else 0) -
              (choose (4 * i + 2) x : ℤ) * (if x ≤ r then (choose B (r - x) : ℤ) else 0))) *
            halfThetaRevCoeff (r + 1) =
          q8 u B r * halfThetaRevCoeff (r + 1) * ∑ x ∈ range 15,
            (((choose (4 * i) x : ℤ) - (choose (4 * i + 2) x : ℤ)) *
              if x ≤ r then (choose B (r - x) : ℤ) else 0) := by
          simp only [sub_mul]; ring
        rw [this, mul_sum]
      rw [r4 kD, sum_comm]; refine r4 fun j _ => ?_
      simp only [fw, ← mul_sum, ← sum_mul, sum_sub_distrib]; ring
    rw [ff]; convert h1 using 1
    simp only [sum_sub_distrib, show ∀ i : ℕ, B + (4 * i + 2) + 1 = 16 * m + 4 * i + 3 by omega]
    ring
  suffices hS : (8 : ℤ) ∣ ∑ j ∈ range 15, ∑ t ∈ range (B + 1),
    q8 u B (t + j) * fw j * (choose B t : ℤ) * halfThetaRevCoeff (t + j +
    1) by simpa only [sub_add_cancel] using dvd_add fv hS
  refine dvd_sum fun j hj => ?_
  have fg : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
      j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by
    have := r1.mp hj; rcases (show j < 8 ∨ 8 ≤ j by omega) with _ | _ <;> omega
  have fr : ∀ k : ℕ, fw k = (choose 0 k + choose 4 k + choose 8 k + choose 12 k : ℤ) -
        (choose 2 k + choose 6 k + choose 10 k + choose 14 k : ℤ) := by
    intro k; simp only [fw, sum_range_succ, range_zero, sum_empty, zero_add]
  let ej : ℕ := if j = 2 ∨ j = 4 ∨ j = 5 then 2
    else if j = 6 ∨ j = 12 ∨ j = 13 then 1 else if j = 14 then 0 else 3
  refine pq m j (fw j) u ej ?_ fun t => ?_
  · let qj : ℕ → ℤ
      | 1 => -1 | 2 => -13 | 3 => -28 | 4 => -165 | 5 => -353 | 6 => -1131 | 7 => -344
      | 8 => -319 | 9 => -224 | 10 => -117 | 11 => -44 | 12 => -45 | 13 => -7 | 14 => -1 | _ => 0
    refine ⟨qj j, ?_⟩
    rcases fg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
      (dsimp only [ej, qj]; rw [fr]; simp only [Nat.choose_eq_descFactorial_div_factorial]; rfl)
  · by_cases h3 : j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 12 ∨ j = 13 ∨ j = 14
    · by_cases h4 : t % 4 = 0
      · have hm : ∀ k : ℕ, (t + k + 1) % 16 = (t % 16 + k + 1) % 16 := fun _ => by omega
        rw [pc, hm, show t % 8 = t % 16 % 8 by omega]; simp only [ej, show t % 2 = 0 by omega, h4]
        rcases (show t % 16 = 0 ∨ t % 16 = 4 ∨ t % 16 = 8 ∨ t % 16 = 12 by omega) with
          ht | ht | ht | ht <;>
          (rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rw [ht]; exact y6 rfl))
      · have : 3 ≤ if t % 2 = 1 then 4 else if t % 4 = 2 then 3 else if t % 8 = 4 then 2
            else if t % 16 = 8 then 1 else 0 := by
          by_cases h2 : t % 2 = 1
          · rw [if_pos h2]; omega
          · rw [if_neg h2, if_pos (by omega)]
        omega
    · have : ej = 3 := by
        dsimp only [ej]; split_ifs with a b c
        · omega
        · omega
        · omega
        · rfl
      omega
private theorem tW {u : ℤ} (hu : Odd u) :
    (∀ M : ℕ, (4 : ℤ) ∣ 2 * (∑ i ∈ range M, mobiusThetaCoeff u (8 * i + 1)) -
      2 * ∑ q ∈ range M, (choose M (q + 1) : ℤ) * halfThetaRevCoeff (8 * q + 1)) ∧
    (∀ B : ℕ, (4 : ℤ) ∣ (mobiusThetaCoeff u (B + 1) + u * mobiusThetaCoeff u (B + 2)) +
      ∑ t ∈ range (B + 1), q8 u B (t + 1) * (choose B t : ℤ) * halfThetaRevCoeff (t + 2)) := by
  have jJ : ∀ {x : ℤ}, (8 : ℤ) ∣ x → (4 : ℤ) ∣ x := fun h => dvd_trans ⟨2, rfl⟩ h
  have hsh := halfThetaRev_shift_congruences; have fA := hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have f8 : ∀ i : ℕ, (4 : ℤ) ∣ 2 * mobiusThetaCoeff u (8 * i + 1) -
        2 * ∑ q ∈ range (i + 1), (choose i q : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
    intro i; have h1 := jJ ((qN hu (8 * i) 0).2.2.2.1 0 (8 * i) (by omega) le_rfl)
    simp only [add_zero] at h1; have h2 : (2 : ℤ) ∣ (∑ r ∈ range (8 * i + 1),
          q8 u (8 * i) r * (choose (8 * i) r : ℤ) * halfThetaRevCoeff (r + 1)) -
        ∑ q ∈ range (i + 1), (choose i q : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
      set S8 := (range (8 * i + 1)).filter (fun r => r % 8 = 0)
      have k3 := (sum_filter_add_sum_filter_not (range (8 * i + 1)) (fun r => r % 8 = 0)
        (fun r => q8 u (8 * i) r * (choose (8 * i) r : ℤ) * halfThetaRevCoeff (r + 1))).symm
      rw [k3]; have fr : (2 : ℤ) ∣ ∑ r ∈ (range (8 * i + 1)).filter (fun r => ¬r % 8 = 0),
          q8 u (8 * i) r * (choose (8 * i) r : ℤ) * halfThetaRevCoeff (r + 1) :=
        dvd_sum fun r hr => by
          have hnr := (mem_filter.mp hr).2
          have k7 : 2 ∣ choose (8 * i) r := dvd_of_mod_eq_zero (z5 3 i r
              (by simp only [show (2 : ℕ) ^ 3 = 8 from rfl]; omega))
          exact uW (uV (natCast_dvd_natCast.mpr k7) _) _
      have jK : ∑ r ∈ (range (8 * i + 1)).filter (fun r => r % 8 = 0),
          q8 u (8 * i) r * (choose (8 * i) r : ℤ) * halfThetaRevCoeff (r + 1) =
          ∑ q ∈ range (i + 1), (choose (8 * i) (8 * q) : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
        apply sum_bij (fun r _ => r / 8)
        · intro r hr; simp only [mem_filter, r1] at hr ⊢; omega
        · intro a ha b hb h; simp only [mem_filter] at ha hb; omega
        · intro q hq; simp only [r1, mem_filter] at hq ⊢
          exact ⟨8 * q, ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; simp only [mem_filter] at hr
          have hs1 : q8 u (8 * i) r = 1 := if_pos (by omega)
          rw [hs1, one_mul, show 8 * (r / 8) = r by omega]
      rw [jK, show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring]; refine dvd_add ?_ fr
      rw [← sum_sub_distrib]; refine dvd_sum fun q _ => ?_; rw [← sub_mul]
      apply uW; have hl := qe 3 i q
      simp only [show (2 : ℕ) ^ 3 = 8 from rfl] at hl; omega
    rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; exact ⟨2 * a + b, by omega⟩
  have fs : ∀ M : ℕ, (4 : ℤ) ∣ 2 * (∑ i ∈ range M, mobiusThetaCoeff u (8 * i + 1)) -
        2 * ∑ q ∈ range M, (choose M (q + 1) : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
    intro M; have h1 : (4 : ℤ) ∣ 2 * (∑ i ∈ range M, mobiusThetaCoeff u (8 * i + 1)) -
          2 * ∑ i ∈ range M, ∑ q ∈ range M, (choose i q : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; refine dvd_sum fun i hi => ?_
      have fh := r1.mp hi
      have ge : ∑ q ∈ range M, (choose i q : ℤ) * halfThetaRevCoeff (8 * q + 1) =
          ∑ q ∈ range (i + 1), (choose i q : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
        rw [← sum_subset (range_mono (by omega : i + 1 ≤ M))]
        intro q _ hnq; rw [r1] at hnq; rw [choose_eq_zero_of_lt (by omega), Nat.cast_zero,
          zero_mul]
      rw [ge]; exact f8 i
    have h2 : ∑ i ∈ range M, ∑ q ∈ range M, (choose i q : ℤ) * halfThetaRevCoeff (8 * q + 1) =
        ∑ q ∈ range M, (choose M (q + 1) : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
      rw [sum_comm]; refine r4 fun q _ => ?_; rw [← sum_mul, ← Nat.cast_sum, pl q M]
    rwa [h2] at h1
  have ft : ∀ B : ℕ, (4 : ℤ) ∣
      (mobiusThetaCoeff u (B + 1) + u * mobiusThetaCoeff u (B + 2)) + ∑ t ∈ range (B + 1),
          q8 u B (t + 1) * (choose B t : ℤ) * halfThetaRevCoeff (t + 2) := by
    intro B; have h0 := jJ ((qN hu B 0).2.2.2.1 0 (B + 1) (by omega) (by omega))
    have h1 := jJ ((qN hu B 0).2.2.2.2 1 (B + 1) (by omega) le_rfl)
    simp only [add_zero] at h0; have kM := dvd_add h0 h1; have hN : (∑ r ∈ range (B + 1 + 1),
          q8 u B r * (choose B r : ℤ) * halfThetaRevCoeff (r + 1)) +
        (∑ r ∈ range (B + 1 + 1),
          (-q8 u B r) * (choose (B + 1) r : ℤ) * halfThetaRevCoeff (r + 1)) =
        -(∑ t ∈ range (B + 1),
          q8 u B (t + 1) * 1 * (choose B t : ℤ) * halfThetaRevCoeff (t + 1 + 1)) := by
      rw [← qU u B (B + 1) 1 1 le_rfl, ← sum_neg_distrib, ← sum_add_distrib]
      refine r4 fun r _ => ?_; have hc := zE B 1 r
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, choose_zero_right,
        choose_self, Nat.cast_one, one_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hc
      rw [hc]; ring
    simp only [mul_one, show ∀ t : ℕ, t + 1 + 1 = t + 2 from fun _ => rfl] at hN
    rw [show B + 1 + 1 = B + 2 by omega] at hN kM
    rwa [← add_sub_add_comm, hN, sub_neg_eq_add] at kM
  exact ⟨fs, ft⟩
private theorem tX {u : ℤ} (hu : Odd u) : ∀ m : ℕ,
    mobiusThetaCoeff u (8 * m + 1) + u * mobiusThetaCoeff u (8 * m + 2) ≡
      2 * ∑ i ∈ range m, mobiusThetaCoeff u (8 * i + 1) [ZMOD 4] := by
  rcases tW hu with ⟨fs, ft⟩
  have jJ : ∀ {x : ℤ}, (8 : ℤ) ∣ x → (4 : ℤ) ∣ x := fun h => dvd_trans ⟨2, rfl⟩ h
  have hsh := halfThetaRev_shift_congruences; have fA := hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fc : ∀ q : ℕ, (4 : ℤ) ∣ halfThetaRevCoeff (8 * q + 10) - 2 * halfThetaRevCoeff (8 * q + 1) :=
    fun q => dvd_sub_comm.mp (uX.mp (hsh.2.2.2.1 q))
  intro m; symm; rw [uX]; have gh := ft (8 * m)
  have fu : (4 : ℤ) ∣ (∑ t ∈ range (8 * m + 1),
        q8 u (8 * m) (t + 1) * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + 2)) -
      2 * ∑ q ∈ range m, (choose m (q + 1) : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
    have k3 := (sum_filter_add_sum_filter_not (range (8 * m + 1)) (fun t => t % 8 = 0 ∧ 1 ≤ t)
      (fun t => q8 u (8 * m) (t + 1) * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + 2))).symm
    rw [k3]
    have fr : (4 : ℤ) ∣ ∑ t ∈ (range (8 * m + 1)).filter (fun t => ¬(t % 8 = 0 ∧ 1 ≤ t)),
        q8 u (8 * m) (t + 1) * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + 2) :=
      dvd_sum fun t ht => by
        have hnt := (mem_filter.mp ht).2; by_cases fv : t = 0
        · subst fv; exact uV hsh.2.2.1 _
        · rw [mul_assoc]; apply uV; by_cases jH : t % 2 = 1
          · exact uW
              (jJ (natCast_dvd_natCast.mpr ((qT m t).1 jH))) _
          · by_cases h2 : t % 4 = 2
            · exact uW
                (natCast_dvd_natCast.mpr ((qT m t).2.1 h2)) _
            · have h4 : t % 8 = 4 := by omega
              exact mul_dvd_mul
                (natCast_dvd_natCast.mpr ((qT m t).2.2 h4))
                (dvd_trans (pow_one (2 : ℤ) ▸ pow_dvd_pow (2 : ℤ)
                  (show 1 ≤ valBound8 (t + 2) by
                    unfold valBound8; rw [show (t + 2) % 8 = 6 by omega]
                    exact y6 rfl))
                  (fA (t + 2) (by omega)))
    have jK : ∑ t ∈ (range (8 * m + 1)).filter (fun t => t % 8 = 0 ∧ 1 ≤ t),
        q8 u (8 * m) (t + 1) * (choose (8 * m) t : ℤ) * halfThetaRevCoeff (t + 2) =
        ∑ q ∈ range m, q8 u (8 * m) 1 * (choose (8 * m) (8 * (q + 1)) : ℤ) *
            halfThetaRevCoeff (8 * q + 10) := by
      apply sum_bij (fun t _ => t / 8 - 1)
      · intro t ht; simp only [mem_filter, r1] at ht ⊢; omega
      · intro a ha b hb h; simp only [mem_filter] at ha hb; omega
      · intro q hq; simp only [r1, mem_filter] at hq ⊢
        exact ⟨8 * (q + 1), ⟨by omega, by omega, by omega⟩, by omega⟩
      · intro t ht; simp only [mem_filter] at ht
        rw [show t + 1 = 1 + 2 * (t / 2) by omega, (qN hu (8 * m) 1).1 (t / 2),
          show 8 * (t / 8 - 1 + 1) = t by omega, show 8 * (t / 8 - 1) + 10 = t + 2 by omega]
    rw [jK, show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring]; refine dvd_add ?_ fr
    rw [mul_sum, ← sum_sub_distrib]; refine dvd_sum fun q _ => ?_
    have gg := (qN hu (8 * m) 1).2.2.1; have hl := qe 3 m (q + 1)
    simp only [show (2 : ℕ) ^ 3 = 8 from rfl] at hl
    have gb : (2 : ℤ) ∣ (choose (8 * m) (8 * (q + 1)) : ℤ) - (choose m (q + 1) : ℤ) :=
      by omega
    rcases fc q with ⟨a, ha⟩; rcases gg with ⟨b, hb⟩; rcases gb with ⟨c, hc⟩
    refine ⟨q8 u (8 * m) 1 * (choose (8 * m) (8 * (q + 1)) : ℤ) * a +
      b * (choose (8 * m) (8 * (q + 1)) : ℤ) * halfThetaRevCoeff (8 * q + 1) +
      c * halfThetaRevCoeff (8 * q + 1), ?_⟩
    rw [show halfThetaRevCoeff (8 * q + 10) = 4 * a + 2 * halfThetaRevCoeff (8 * q + 1) by omega,
      show q8 u (8 * m) 1 = 2 * b + 1 by omega,
      show (choose (8 * m) (8 * (q + 1)) : ℤ) = 2 * c + (choose m (q + 1) : ℤ) by omega]
    ring
  have kF := fs m; rcases gh with ⟨a, ha⟩; rcases fu with ⟨b, hb⟩; rcases kF with ⟨c, hc⟩
  set S1 := mobiusThetaCoeff u (8 * m + 1) + u * mobiusThetaCoeff u (8 * m + 2)
  set S2 := 2 * ∑ i ∈ range m, mobiusThetaCoeff u (8 * i + 1)
  have f5 : (4 : ℤ) ∣ S1 + S2 := ⟨a - b + c, by simp only [S1, S2]; omega⟩
  have f4 : (4 : ℤ) ∣ 2 * S2 :=
    ⟨∑ i ∈ range m, mobiusThetaCoeff u (8 * i + 1), by dsimp only [S2]; ring⟩
  simpa only [show S1 + S2 - 2 * S2 = S1 - S2 by ring] using dvd_sub f5 f4
private theorem yD {u : ℤ} (hu : Odd u) :
    (∀ m : ℕ, mobiusThetaCoeff u (8 * m + 1) + u * mobiusThetaCoeff u (8 * m + 2) ≡
      2 * ∑ i ∈ range m, mobiusThetaCoeff u (8 * i + 1) [ZMOD 4]) ∧
    (∀ m : ℕ, mobiusThetaCoeff u (8 * m + 5) + u * mobiusThetaCoeff u (8 * m + 6) ≡
      2 * ∑ i ∈ range (m + 1), mobiusThetaCoeff u (8 * i + 1) [ZMOD 4]) := by
  have jJ : ∀ {x : ℤ}, (8 : ℤ) ∣ x → (4 : ℤ) ∣ x := fun h => dvd_trans ⟨2, rfl⟩ h
  have hsh := halfThetaRev_shift_congruences; have fA := hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases tW hu with ⟨fs, ft⟩
  have fc : ∀ q : ℕ, (4 : ℤ) ∣ halfThetaRevCoeff (8 * q + 10) - 2 * halfThetaRevCoeff (8 * q + 1) :=
    fun q => dvd_sub_comm.mp (uX.mp (hsh.2.2.2.1 q))
  have jA : ∀ m : ℕ, mobiusThetaCoeff u (8 * m + 5) + u * mobiusThetaCoeff u (8 * m + 6) ≡
        2 * ∑ i ∈ range (m + 1), mobiusThetaCoeff u (8 * i + 1) [ZMOD 4] := by
    intro m; symm; rw [uX]; set B := 8 * m + 4; have gh := ft B
    have fu : (4 : ℤ) ∣ (∑ t ∈ range (B + 1),
          q8 u B (t + 1) * (choose B t : ℤ) * halfThetaRevCoeff (t + 2)) -
        2 * ∑ q ∈ range (m + 1), (choose (m + 1) (q + 1) : ℤ) * halfThetaRevCoeff (8 * q + 1) := by
      have k3 := (sum_filter_add_sum_filter_not (range (B + 1))
        (fun t => (t % 8 = 0 ∧ 1 ≤ t) ∨ t % 8 = 2)
        (fun t => q8 u B (t + 1) * (choose B t : ℤ) * halfThetaRevCoeff (t + 2))).symm
      rw [k3]; have fr : (4 : ℤ) ∣
          ∑ t ∈ (range (B + 1)).filter (fun t => ¬((t % 8 = 0 ∧ 1 ≤ t) ∨ t % 8 = 2)),
            q8 u B (t + 1) * (choose B t : ℤ) * halfThetaRevCoeff (t + 2) :=
        dvd_sum fun t ht => by
          have hnt := (mem_filter.mp ht).2; by_cases fv : t = 0
          · subst fv; exact uV hsh.2.2.1 _
          · rw [mul_assoc]; apply uV; by_cases jH : t % 2 = 1
            · rw [show B = 4 * (2 * m + 1) by omega]
              exact uW (natCast_dvd_natCast.mpr ((qm (2 * m + 1) t).1 jH)) _
            · by_cases h6 : t % 8 = 6
              · obtain ⟨q, rfl⟩ : ∃ q, t = 8 * q + 6 := ⟨t / 8, by omega⟩
                rw [show B = 4 * (2 * m + 1) by omega]
                exact uW (natCast_dvd_natCast.mpr (p7.1 (2 * m + 1) q)) _
              · have h4 : t % 8 = 4 := by omega
                exact uV
                  (dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ valBound8 (t + 2) by
                    rw [show (4 : ℤ) = (2 : ℤ) ^ 2 from rfl]
                    exact pow_dvd_pow 2 (by unfold valBound8; rw [show (t + 2) % 8 = 6 by omega]
                                            exact y6 rfl))
                    (fA (t + 2) (by omega))) _
      have gm : (range (B + 1)).filter (fun t => (t % 8 = 0 ∧ 1 ≤ t) ∨ t % 8 = 2) =
          (range (B + 1)).filter (fun t => t % 8 = 0 ∧ 1 ≤ t) ∪
            (range (B + 1)).filter (fun t => t % 8 = 2) := by
        ext t; simp only [mem_filter, mem_union]
        exact ⟨fun ⟨a, b⟩ => b.elim (Or.inl ⟨a, ·⟩) (Or.inr ⟨a, ·⟩),
          fun h => h.elim (fun ⟨a, b⟩ => ⟨a, Or.inl b⟩) (fun ⟨a, b⟩ => ⟨a, Or.inr b⟩)⟩
      rw [gm, sum_union (disjoint_left.mpr fun t h1 h2 => by
        simp only [mem_filter] at h1 h2; omega)]
      have hb0 : ∑ t ∈ (range (B + 1)).filter (fun t => t % 8 = 0 ∧ 1 ≤ t),
          q8 u B (t + 1) * (choose B t : ℤ) * halfThetaRevCoeff (t + 2) = ∑ q ∈ range (m + 1),
            q8 u B 1 * (choose B (8 * (q + 1)) : ℤ) * halfThetaRevCoeff (8 * q + 10) := by
        rw [sum_range_succ, choose_eq_zero_of_lt (by omega : B < 8 * (m + 1)), Nat.cast_zero,
          mul_zero, zero_mul, add_zero]
        apply sum_bij (fun t _ => t / 8 - 1)
        · intro t ht; simp only [mem_filter, r1] at ht ⊢; omega
        · intro a ha b hb h; simp only [mem_filter] at ha hb; omega
        · intro q hq; simp only [r1, mem_filter] at hq ⊢
          exact ⟨8 * (q + 1), ⟨by omega, by omega, by omega⟩, by omega⟩
        · intro t ht; simp only [mem_filter] at ht
          rw [show t + 1 = 1 + 2 * (t / 2) by omega, (qN hu B 1).1 (t / 2),
            show 8 * (t / 8 - 1 + 1) = t by omega, show 8 * (t / 8 - 1) + 10 = t + 2 by omega]
      have fb : ∑ t ∈ (range (B + 1)).filter (fun t => t % 8 = 2),
          q8 u B (t + 1) * (choose B t : ℤ) * halfThetaRevCoeff (t + 2) = ∑ q ∈ range (m + 1),
            q8 u B 1 * (choose B (8 * q + 2) : ℤ) * halfThetaRevCoeff (8 * q + 4) := by
        apply sum_bij (fun t _ => t / 8)
        · intro t ht; simp only [mem_filter, r1] at ht ⊢; omega
        · intro a ha b hb h; simp only [mem_filter] at ha hb; omega
        · intro q hq; simp only [r1, mem_filter] at hq ⊢
          exact ⟨8 * q + 2, ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; simp only [mem_filter] at ht
          rw [show t + 1 = 1 + 2 * (t / 2) by omega, (qN hu B 1).1 (t / 2),
            show 8 * (t / 8) + 2 = t by omega, show 8 * (t / 8) + 4 = t + 2 by omega]
      rw [hb0, fb, show ∀ a1 a2 b c : ℤ, a1 + a2 + b - c = (a1 + a2 - c) + b by intros; ring]
      refine dvd_add ?_ fr; rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      refine dvd_sum fun q _ => ?_; have gg := (qN hu B 1).2.2.1
      have gd := qf 3 4 m (q + 1) 0 (y6 rfl) (y6 rfl)
      simp only [show (2 : ℕ) ^ 3 = 8 from rfl, add_zero, choose_zero_right, mul_one] at gd
      have ff : (2 : ℤ) ∣ (choose B (8 * (q + 1)) : ℤ) - (choose m (q + 1) : ℤ) := by
        dsimp only [B]; omega
      have fg := p7.2.1 m q; have ga := dvd_sub_comm.mp (uX.mp (hsh.2.1 q))
      have gf : (choose (m + 1) (q + 1) : ℤ) = (choose m q : ℤ) + (choose m (q + 1) : ℤ) := by
        rw [choose_succ_succ, Nat.cast_add]
      rw [gf]; rcases fc q with ⟨a, ha⟩; rcases gg with ⟨b, hb⟩; rcases ff with ⟨c, hc⟩
      rcases fg with ⟨d, hd⟩; rcases ga with ⟨e, he⟩
      refine ⟨q8 u B 1 * (choose B (8 * (q + 1)) : ℤ) * a +
        b * (choose B (8 * (q + 1)) : ℤ) * halfThetaRevCoeff (8 * q + 1) +
        c * halfThetaRevCoeff (8 * q + 1) + (2 * b + 1) * d * halfThetaRevCoeff (8 * q + 4) +
        b * (choose m q : ℤ) * halfThetaRevCoeff (8 * q + 4) + (choose m q : ℤ) * e, ?_⟩
      rw [show halfThetaRevCoeff (8 * q + 10) = 4 * a + 2 * halfThetaRevCoeff (8 * q + 1) by omega,
        show q8 u B 1 = 2 * b + 1 by omega,
        show (choose B (8 * (q + 1)) : ℤ) = 2 * c + (choose m (q + 1) : ℤ) by omega,
        show (choose B (8 * q + 2) : ℤ) = 4 * d + 2 * (choose m q : ℤ) by
          dsimp only [B]; omega,
        show halfThetaRevCoeff (8 * q + 4) = 2 * e + halfThetaRevCoeff (8 * q + 1) by omega]
      ring
    have kF := fs (m + 1); rcases gh with ⟨a, ha⟩; rcases fu with ⟨b, hb⟩; rcases kF with ⟨c, hc⟩
    set S1 := mobiusThetaCoeff u (8 * m + 5) + u * mobiusThetaCoeff u (8 * m + 6)
    set S2 := 2 * ∑ i ∈ range (m + 1), mobiusThetaCoeff u (8 * i + 1)
    have f5 : (4 : ℤ) ∣ S1 + S2 := ⟨a - b + c, by
      simp only [S1, S2, B] at ha hb hc ⊢
      rw [show 4 * (a - b + c) = 4 * a - 4 * b + 4 * c by ring, ← ha, ← hb, ← hc]; ring⟩
    have f4 : (4 : ℤ) ∣ 2 * S2 :=
      ⟨∑ i ∈ range (m + 1), mobiusThetaCoeff u (8 * i + 1), by dsimp only [S2]; ring⟩
    simpa only [show S1 + S2 - 2 * S2 = S1 - S2 by ring] using dvd_sub f5 f4
  exact ⟨tX hu, jA⟩

private theorem tY (u : ℤ) (hu : Odd u) :
    ∀ n : ℕ, mobiusThetaCoeff u (4 * n + 1) ≡ mobiusThetaCoeff u (4 * n + 3) [ZMOD 4] := by
  have jJ : ∀ {x : ℤ}, (8 : ℤ) ∣ x → (4 : ℤ) ∣ x :=
    fun h => dvd_trans (⟨2, rfl⟩ : (4 : ℤ) ∣ 8) h
  have hsh := halfThetaRev_shift_congruences
  have fA : ∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ valBound8 r ∣ halfThetaRevCoeff r :=
    hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fB : ∀ r : ℕ, valBound8 r = if r % 8 = 6 then 3 else if r % 8 = 3 ∨ r % 8 = 7 then 2
      else if r % 8 = 0 ∨ r % 8 = 2 ∨ r % 8 = 5 then 1
      else 0 := by
    intro r; have h8 : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨ r % 8 = 4 ∨ r % 8 = 5 ∨
        r % 8 = 6 ∨ r % 8 = 7 := by omega
    unfold valBound8; rcases h8 with h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
  intro n; rw [uX]; set B := 4 * n; set K := B + 2
  have h0 := jJ ((qN hu B 0).2.2.2.1 0 K (by omega) (by omega))
  have h2 := jJ ((qN hu B 0).2.2.2.1 2 K (by omega) (by omega)); simp only [add_zero] at h0
  have kJ := dvd_sub h2 h0; have kE : (∑ r ∈ range (K + 1),
          q8 u B r * (choose (B + 2) r : ℤ) * halfThetaRevCoeff (r + 1)) -
        ∑ r ∈ range (K + 1), q8 u B r * (choose B r : ℤ) * halfThetaRevCoeff (r + 1) =
      (∑ t ∈ range (B + 1),
          q8 u B (t + 1) * 2 * (choose B t : ℤ) * halfThetaRevCoeff (t + 1 + 1)) +
        ∑ t ∈ range (B + 1),
          q8 u B (t + 2) * 1 * (choose B t : ℤ) * halfThetaRevCoeff (t + 2 + 1) := by
    rw [← qU u B K 1 2 (by omega), ← qU u B K 2 1 (by omega),
      ← sum_sub_distrib, ← sum_add_distrib]
    refine r4 fun r _ => ?_; have hc := zE B 2 r
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, choose_zero_right,
      choose_one_right, choose_self, Nat.cast_one, one_mul, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, Nat.cast_ofNat] at hc
    rw [hc]; ring
  rw [show B + 2 + 1 = 4 * n + 3 by omega,
    show ∀ a s1 b s2 : ℤ, (a - s1) - (b - s2) = (a - b) - (s1 - s2) by intros; ring, kE] at kJ
  suffices hS : (4 : ℤ) ∣ (∑ t ∈ range (B + 1), q8 u B (t + 1) * 2 *
        (choose B t : ℤ) * halfThetaRevCoeff (t + 1 + 1)) +
      ∑ t ∈ range (B + 1), q8 u B (t + 2) * 1 * (choose B t : ℤ) *
        halfThetaRevCoeff (t + 2 + 1) by
    simpa only [sub_add_cancel] using dvd_add kJ hS
  refine dvd_add (dvd_sum fun t _ => ?_) (dvd_sum fun t _ => ?_)
  · rw [show q8 u B (t + 1) * 2 * (choose B t : ℤ) * halfThetaRevCoeff (t + 1 + 1) =
      q8 u B (t + 1) * (2 * (choose B t : ℤ) * halfThetaRevCoeff (t + 1 + 1)) by ring]
    apply uV; by_cases fw : t % 2 = 1
    · have hb : (4 : ℤ) ∣ (choose B t : ℤ) := natCast_dvd_natCast.mpr ((qm n t).1 fw)
      exact uW (uV hb 2) _
    · by_cases fx : t % 4 = 2
      · rw [mul_assoc]; exact mul_dvd_mul_left 2 (uW
          (natCast_dvd_natCast.mpr ((qm n t).2 fx)) _)
      · have gc : 1 ≤ valBound8 (t + 1 + 1) := by
          unfold valBound8
          rcases (show (t + 1 + 1) % 8 = 2 ∨ (t + 1 + 1) % 8 = 6 by omega) with h | h <;>
            (rw [h]; exact y6 rfl)
        rw [mul_assoc]; exact mul_dvd_mul_left 2 (uV
          (dvd_trans (pow_one (2 : ℤ) ▸ pow_dvd_pow 2 gc) (fA _ (by omega))) _)
  · rw [mul_one, mul_assoc]; apply uV; by_cases ht1 : t % 2 = 1
    · exact uW (natCast_dvd_natCast.mpr ((qm n t).1 ht1)) _
    · by_cases fy : t % 8 = 6
      · obtain ⟨q, rfl⟩ : ∃ q, t = 8 * q + 6 := ⟨t / 8, by omega⟩; exact uW
          (natCast_dvd_natCast.mpr (p7.1 n q)) _
      · by_cases fw : t % 8 = 2
        · have hb : (2 : ℤ) ∣ (choose B t : ℤ) :=
            natCast_dvd_natCast.mpr ((qm n t).2 (by omega))
          have hc : (2 : ℤ) ∣ halfThetaRevCoeff (t + 2 + 1) :=
            dvd_trans (show (2 : ℤ) ^ 1 ∣ (2 : ℤ) ^ valBound8 (t + 2 + 1) from
              pow_dvd_pow 2 (by rw [fB]; split_ifs <;> omega))
              (by simpa only [pow_one] using fA (t + 2 + 1) (by omega))
          exact mul_dvd_mul hb hc
        · exact uV
            (dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ valBound8 (t + 2 + 1) by
              rw [show (4 : ℤ) = (2 : ℤ) ^ 2 from rfl]
              exact pow_dvd_pow 2 (by rw [fB]; split_ifs <;> omega))
              (fA (t + 2 + 1) (by omega))) _

/-- Complete modulo-`4` hierarchy across the odd-`u` Mobius--Jacobi family `A^{(u)}(X)`. -/
theorem mobiusTheta_mod_four_hierarchy (u : ℤ) (hu : Odd u) :
    (∀ n : ℕ, mobiusThetaCoeff u (4 * n + 1) ≡ mobiusThetaCoeff u (4 * n + 3) [ZMOD 4]) ∧
    (∀ n : ℕ, mobiusThetaCoeff u (4 * n + 1) + 2 * mobiusThetaCoeff u (4 * n + 2) +
        mobiusThetaCoeff u (4 * n + 3) ≡ 0 [ZMOD 4]) ∧
    (∀ m : ℕ, mobiusThetaCoeff u (8 * m + 1) + u * mobiusThetaCoeff u (8 * m + 2) ≡
        2 * ∑ i ∈ range m, mobiusThetaCoeff u (8 * i + 1) [ZMOD 4]) ∧
    (∀ m : ℕ, mobiusThetaCoeff u (8 * m + 5) + u * mobiusThetaCoeff u (8 * m + 6) ≡
        2 * ∑ i ∈ range (m + 1), mobiusThetaCoeff u (8 * i + 1) [ZMOD 4]) ∧
    (∀ m : ℕ, (mobiusThetaCoeff u (8 * m + 5) + u * mobiusThetaCoeff u (8 * m + 6)) -
        (mobiusThetaCoeff u (8 * m + 1) + u * mobiusThetaCoeff u (8 * m + 2)) ≡
          2 * parityBlock m [ZMOD 4] ∧
      mobiusThetaCoeff u (8 * m + 9) + u * mobiusThetaCoeff u (8 * m + 10) ≡
        mobiusThetaCoeff u (8 * m + 5) + u * mobiusThetaCoeff u (8 * m + 6) [ZMOD 4]) ∧
    (∀ j : ℕ, mobiusThetaCoeff u (16 * j + 2) - mobiusThetaCoeff u (16 * j + 6) ≡
        mobiusThetaCoeff u (16 * j + 10) - mobiusThetaCoeff u (16 * j + 14) [ZMOD 4]) := by
  have jJ : ∀ {x : ℤ}, (8 : ℤ) ∣ x → (4 : ℤ) ∣ x :=
    fun h => dvd_trans (⟨2, rfl⟩ : (4 : ℤ) ∣ 8) h
  have hsh := halfThetaRev_shift_congruences
  have fA : ∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ valBound8 r ∣ halfThetaRevCoeff r :=
    hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fB : ∀ r : ℕ, valBound8 r = if r % 8 = 6 then 3 else if r % 8 = 3 ∨ r % 8 = 7 then 2
      else if r % 8 = 0 ∨ r % 8 = 2 ∨ r % 8 = 5 then 1
      else 0 := by
    intro r; have h8 : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨ r % 8 = 4 ∨ r % 8 = 5 ∨
        r % 8 = 6 ∨ r % 8 = 7 := by omega
    unfold valBound8; rcases h8 with h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
  have fd := tY u hu
  have fz : ∀ n : ℕ, mobiusThetaCoeff u (4 * n + 1) + 2 * mobiusThetaCoeff u (4 * n + 2) +
        mobiusThetaCoeff u (4 * n + 3) ≡ 0 [ZMOD 4] := by
    intro n; symm; rw [uX, sub_zero]; rcases uX.mp (fd n) with ⟨a, ha⟩
    rcases uX.mp ((mobiusTheta_mod_two_and_infinitude.2.2.2.1 u hu n).1) with ⟨b, hb⟩
    exact ⟨a + b + mobiusThetaCoeff u (4 * n + 1), by omega⟩
  rcases yD hu with ⟨j2, jA⟩
  have kD : ∀ m : ℕ, (mobiusThetaCoeff u (8 * m + 5) + u * mobiusThetaCoeff u (8 * m + 6)) -
        (mobiusThetaCoeff u (8 * m + 1) + u * mobiusThetaCoeff u (8 * m + 2)) ≡
          2 * parityBlock m [ZMOD 4] ∧
      mobiusThetaCoeff u (8 * m + 9) + u * mobiusThetaCoeff u (8 * m + 10) ≡
        mobiusThetaCoeff u (8 * m + 5) + u * mobiusThetaCoeff u (8 * m + 6) [ZMOD 4] := by
    intro m; refine ⟨?_, ?_⟩
    · have hd := (jA m).sub (j2 m); rw [sum_range_succ, mul_add, add_sub_cancel_left] at hd
      refine hd.trans (uX.mpr ?_); rcases uX.mp
        (mobiusTheta_mod_two_and_infinitude.2.2.1 u hu m 1 sF.1) with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    · simpa only [show 8 * (m + 1) + 1 = 8 * m + 9 by omega,
        show 8 * (m + 1) + 2 = 8 * m + 10 by omega] using (j2 (m + 1)).trans (jA m).symm
  have hp16 : ∀ j : ℕ, mobiusThetaCoeff u (16 * j + 2) - mobiusThetaCoeff u (16 * j + 6) ≡
        mobiusThetaCoeff u (16 * j + 10) - mobiusThetaCoeff u (16 * j + 14) [ZMOD 4] := by
    intro j; have fk := uX.mp ((pH hu).2 (2 * j))
    have fm := uX.mp ((pH hu).2 (2 * j + 1)); have fq := uX.mp (yH hu j)
    rw [sum_range_succ, sum_range_succ, sum_range_succ, range_one, sum_singleton,
      show 16 * j + 4 * 0 + 1 = 16 * j + 1 by omega, show 16 * j + 4 * 0 + 3 = 16 * j + 3 by omega,
      show 16 * j + 4 * 1 + 1 = 16 * j + 5 by omega, show 16 * j + 4 * 1 + 3 = 16 * j + 7 by omega,
      show 16 * j + 4 * 2 + 1 = 16 * j + 9 by omega, show 16 * j + 4 * 2 + 3 = 16 * j + 11 by omega,
      show 16 * j + 4 * 3 + 1 = 16 * j + 13 by omega,
      show 16 * j + 4 * 3 + 3 = 16 * j + 15 by omega] at fq
    rw [show 8 * (2 * j) = 16 * j by omega] at fk
    rw [show 8 * (2 * j + 1) + 1 = 16 * j + 9 by omega,
      show 8 * (2 * j + 1) + 2 = 16 * j + 10 by omega,
      show 8 * (2 * j + 1) + 3 = 16 * j + 11 by omega,
      show 8 * (2 * j + 1) + 5 = 16 * j + 13 by omega,
      show 8 * (2 * j + 1) + 6 = 16 * j + 14 by omega,
      show 8 * (2 * j + 1) + 7 = 16 * j + 15 by omega] at fm
    set D1 := mobiusThetaCoeff u (16 * j + 2) - mobiusThetaCoeff u (16 * j + 6)
    set D2 := mobiusThetaCoeff u (16 * j + 10) - mobiusThetaCoeff u (16 * j + 14)
    have f9 : (8 : ℤ) ∣ 2 * u * (D1 + D2) := by
      rcases fk with ⟨a, ha⟩; rcases fm with ⟨b, hb⟩; rcases fq with ⟨c, hc⟩
      exact ⟨a + b - c, by
        dsimp only [D1, D2]
        rw [show 8 * (a + b - c) = 8 * a + 8 * b - 8 * c by ring, ← ha, ← hb, ← hc]; ring⟩
    have f7 : (4 : ℤ) ∣ u * (D1 + D2) := by
      rcases f9 with ⟨w, hw⟩; rw [mul_assoc] at hw; exact ⟨w, by omega⟩
    have f6 : (4 : ℤ) ∣ D1 + D2 := by
      have gk := jJ (zN hu); rcases f7 with ⟨a, ha⟩
      rcases gk with ⟨b, hb⟩; exact ⟨u * a - b * (D1 + D2), by
        have e1 : u ^ 2 = 1 + 4 * b := by omega
        trans u * (u * (D1 + D2)) - (u ^ 2 - 1) * (D1 + D2)
        · ring
        · rw [ha, e1]; ring⟩
    have fa : (2 : ℤ) ∣ D2 := by
      have h10 := mobiusTheta_mod_two_and_infinitude.2.2.1 u hu (2 * j + 1) 2 sF.2.1
      have g9 := mobiusTheta_mod_two_and_infinitude.2.2.1 u hu (2 * j + 1) 6 sF.2.2.2.2.1
      simpa only [D2, show 8 * (2 * j + 1) + 2 = 16 * j + 10 by omega,
        show 8 * (2 * j + 1) + 6 = 16 * j + 14 by omega] using
        uX.mp (g9.trans h10.symm)
    rw [uX]; rcases f6 with ⟨a, ha⟩; rcases fa with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
  exact ⟨fd, fz, j2, jA, kD, hp16⟩

/-- Universal mod-`8` supercongruences for odd-`u` `mobiusThetaCoeff u`. -/
theorem mobiusTheta_mod_eight_supercongruences (u : ℤ) (hu : Odd u) : (∀ m : ℕ,
      mobiusThetaCoeff u (8 * m + 1) + mobiusThetaCoeff u (8 * m + 3) +
        mobiusThetaCoeff u (8 * m + 5) + mobiusThetaCoeff u (8 * m + 7) ≡ 0 [ZMOD 8]) ∧
    (∀ m : ℕ, (mobiusThetaCoeff u (8 * m + 1) - mobiusThetaCoeff u (8 * m + 3)) +
        (mobiusThetaCoeff u (8 * m + 5) - mobiusThetaCoeff u (8 * m + 7)) ≡
      2 * u * (mobiusThetaCoeff u (8 * m + 2) - mobiusThetaCoeff u (8 * m + 6)) [ZMOD 8]) ∧
    (∀ m : ℕ, ∑ j ∈ range 4, (mobiusThetaCoeff u (16 * m + 4 * j + 1) -
          mobiusThetaCoeff u (16 * m + 4 * j + 3)) ≡ 0 [ZMOD 8]) ∧
    (∀ m : ℕ, mobiusThetaCoeff u (16 * m + 1) + mobiusThetaCoeff u (16 * m + 5) +
        mobiusThetaCoeff u (16 * m + 9) + mobiusThetaCoeff u (16 * m + 13) ≡ 0 [ZMOD 4]) := by
  have h8 := pH hu; refine ⟨h8.1, h8.2, yH hu, fun m => ?_⟩; symm
  rw [uX, sub_zero]; rcases uX.mp (h8.1 (2 * m)) with ⟨a, ha⟩
  rcases uX.mp (h8.1 (2 * m + 1)) with ⟨b, hb⟩
  rcases uX.mp (yH hu m) with ⟨c, hc⟩
  rw [sum_range_succ, sum_range_succ, sum_range_succ, range_one, sum_singleton,
    show 16 * m + 4 * 0 + 1 = 16 * m + 1 by omega, show 16 * m + 4 * 0 + 3 = 16 * m + 3 by omega,
    show 16 * m + 4 * 1 + 1 = 16 * m + 5 by omega, show 16 * m + 4 * 1 + 3 = 16 * m + 7 by omega,
    show 16 * m + 4 * 2 + 1 = 16 * m + 9 by omega, show 16 * m + 4 * 2 + 3 = 16 * m + 11 by omega,
    show 16 * m + 4 * 3 + 1 = 16 * m + 13 by omega,
    show 16 * m + 4 * 3 + 3 = 16 * m + 15 by omega] at hc
  rw [show 8 * (2 * m) = 16 * m by omega] at ha
  rw [show 8 * (2 * m + 1) + 1 = 16 * m + 9 by omega,
    show 8 * (2 * m + 1) + 3 = 16 * m + 11 by omega,
    show 8 * (2 * m + 1) + 5 = 16 * m + 13 by omega,
    show 8 * (2 * m + 1) + 7 = 16 * m + 15 by omega] at hb
  exact ⟨-(a + b + c), by omega⟩
private theorem qx (F : PS) : q6 3 (F ^ 3) (sB (sH ^ 3) F) := by
  have kN : sZ 0 (sH ^ 3) = 0 := rW rfl
  have kM : ∀ A B : PS, q6 3 ((A + B) ^ 3) (A ^ 3 + B ^ 3) := fun A B k => by
    rw [show (A + B) ^ 3 - (A ^ 3 + B ^ 3) = uH 3 * (A ^ 2 * B + A * B ^ 2) by
      rw [t8]; ring, vM]
    exact rK 3 _
  have hN : ∀ n : ℕ, q6 3
      ((∑ j ∈ range n, uH (sZ j F) * sH ^ j) ^ 3)
      (∑ j ∈ range n, uH (sZ j F) * sH ^ (3 * j)) := by
    intro n; induction n with
    | zero => simp only [range_zero, sum_empty, zero_pow (y9 rfl : 3 ≠ 0)]; exact qF 3 0
    | succ n' ih =>
      rw [sum_range_succ, sum_range_succ]; refine qC (kM _ _) (ql ih fun k => ?_)
      rw [vS, mul_pow, ← t6, ← pow_mul, mul_comm n' 3, vM,
        vM, ← sub_mul]
      apply uW; set a := sZ n' F
      have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by
        have := Int.emod_nonneg a (by omega : (3 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < 3); omega
      obtain ⟨q, hq⟩ : ∃ q : ℤ, a = 3 * q + a % 3 :=
        ⟨a / 3, by have := Int.mul_ediv_add_emod a 3; omega⟩
      rcases h3 with hr | hr | hr
      · exact ⟨9 * q ^ 3 - q, by rw [hq, hr]; ring⟩
      · exact ⟨9 * q ^ 3 + 9 * q ^ 2 + 2 * q, by rw [hq, hr]; ring⟩
      · exact ⟨9 * q ^ 3 + 18 * q ^ 2 + 11 * q + 2, by rw [hq, hr]; ring⟩
  intro k; set P := ∑ j ∈ range (k + 1), uH (sZ j F) * sH ^ j
  have f4 : sZ k (F ^ 3) = sZ k (P ^ 3) := by
    have f6 : ∀ i ≤ k, sZ i F = sZ i P := fun i hi => by
      simp only [P, sE, vM, vN]; rw [sum_eq_single i]
      · simp only [↓reduceIte, mul_one]
      · intro j _ j1; rw [if_neg j1.symm, mul_zero]
      · intro hE; exact absurd (r1.mpr (by omega)) hE
    have f5 : ∀ {A1 A2 B1 B2 : PS}, (∀ i ≤ k, sZ i A1 = sZ i A2) →
        (∀ i ≤ k, sZ i B1 = sZ i B2) → ∀ i ≤ k, sZ i (A1 * B1) = sZ i (A2 * B2) :=
      fun hA hB i hi => by
        rw [vL, vL]; exact r4 fun p hp => by
          have := uU.mp hp; rw [hA p.1 (by omega), hB p.2 (by omega)]
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]; exact f5 (f5 f6 f6) f6 k le_rfl
  have hH : sZ k (sB (sH ^ 3) F) = sZ k (∑ j ∈ range (k + 1),
        uH (sZ j F) * sH ^ (3 * j)) := by
    rw [qB kN, sE]; exact r4 fun j _ => by rw [vM, ← pow_mul]
  have hc := hN (k + 1) k
  rwa [vS, ← f4, ← hH, ← vS] at hc
private theorem n2 : let Y1 : PS := halfTheta - sB (sH ^ 9) halfTheta
    sZ 0 Y1 = 0 ∧ sZ 1 Y1 = 1 ∧ ∀ k : ℕ, k % 3 ≠ 1 → sZ k Y1 = 0 := by
  have gc : sZ 0 (sH ^ 9) = 0 := rW rfl
  set Y1 : PS := halfTheta - sB (sH ^ 9) halfTheta; have fb : sZ 0 Y1 = 0 := by
    simp only [Y1, vS, qY, qB gc, zero_add, range_one, sum_singleton, zero_mul, sub_self]
  have fc : sZ 1 Y1 = 1 := by
    rw [show sZ 1 Y1 = sZ 1 halfTheta -
        sZ 1 (sB (sH ^ 9) halfTheta) from vS _ _ _, pO, qB gc,
      r5 fun j _ => by
        rw [← pow_mul, vN, if_neg (by omega), mul_zero], sub_zero]
  have fd : ∀ k : ℕ, k % 3 ≠ 1 → sZ k Y1 = 0 := by
    intro k hk; rw [show sZ k Y1 = sZ k halfTheta -
        sZ k (sB (sH ^ 9) halfTheta) from vS _ _ _, qB gc]
    by_cases j6 : ∃ n ≥ 1, n ^ 2 = k
    · rcases j6 with ⟨n, hn1, rfl⟩; have f4 : n % 3 = 0 := by
        rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
        · exact h
        · exfalso; apply hk; obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
          have : (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := (by ring); omega
        · exfalso; apply hk; obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
          have : (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := (by ring); omega
      obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩; have j9 : 1 ≤ m := by omega
      rw [sum_eq_single (m ^ 2)]
      · rw [← pow_mul, show 9 * m ^ 2 = (3 * m) ^ 2 by ring, vN, if_pos rfl,
          mul_one, qX (3 * m) (by omega), qX m j9,
          show 3 * m - 1 = (m - 1) + 2 * m by omega, pow_add, pow_mul, neg_one_sq, one_pow,
          mul_one, sub_self]
      · intro j _ j1; rw [← pow_mul, vN, if_neg (by
          have : (3 * m) ^ 2 = 9 * m ^ 2 := (by ring); omega), mul_zero]
      · intro hE; refine absurd (r1.mpr ?_) hE
        have : (3 * m) ^ 2 = 9 * m ^ 2 := by ring
        omega
    · rw [qs (fun n hn h => j6 ⟨n, hn, h⟩), r5 fun j _ => by
          by_cases hj : 9 * j = k
          · rw [← pow_mul, vN, if_pos hj.symm, mul_one, qs (fun m hm hmj =>
                j6 ⟨3 * m, by
                  have := s5 (3 * m); rw [show (3 * m) ^ 2 = 9 * m ^ 2 by ring] at this; omega,
          by rw [show (3 * m) ^ 2 = 9 * m ^ 2 by ring]; omega⟩)]
          · rw [← pow_mul, vN, if_neg (Ne.symm hj), mul_zero], sub_self]
  exact ⟨fb, fc, fd⟩
private theorem q4 : ∃ M3 : PS, (∀ k : ℕ, k % 3 ≠ 0 → sZ k M3 = 0) ∧
      q6 3 halfThetaRev ((sH - sH ^ 9) * M3) := by
  have kN : sZ 0 (sH ^ 3) = 0 := rW rfl
  have gc : sZ 0 (sH ^ 9) = 0 := rW rfl
  have kC : ∀ {F G W : PS}, sZ 0 W = 0 → q6 3 F G →
      q6 3 (sB W F) (sB W G) := fun hW hFG k => by
    rw [vS, qB hW, qB hW, ← sum_sub_distrib]
    exact dvd_sum fun j _ => by rw [← sub_mul, ← vS]; exact uW (hFG j) _
  have ge : ∀ {A B : PS} (F : PS), sZ 0 A = 0 → sZ 0 B = 0 → q6 3 A B →
      q6 3 (sB A F) (sB B F) := fun F hA hB hAB k => by
    rw [vS, qB hA, qB hB, ← sum_sub_distrib]; exact dvd_sum fun j _ => by
      rw [← mul_sub, ← vS]; exact uV (qL hAB j k) _
  have ga : ∀ F : PS, q6 3 (F ^ 9) (sB (sH ^ 9) F) := fun F => by
    rw [show (9 : ℕ) = 3 * 3 by omega, pow_mul]; have h1 := qC (qx (F ^ 3))
      (kC kN (qx F))
    have g9 : sB (sH ^ 3)
        (sH ^ 3) = sH ^ 9 := by
      rw [sP (q9 kN), sX (q9 kN), ← pow_mul]
    rwa [sC (q9 kN) (q9 kN) _, g9] at h1
  set Y1 : PS := halfTheta - sB (sH ^ 9) halfTheta; rcases n2 with ⟨fb, fc, fd⟩
  change sZ 0 Y1 = 0 at fb
  set R1 := p4 Y1; have f9 : ∀ k : ℕ, k % 3 ≠ 1 → sZ k R1 = 0 := pe (by omega) fb fc fd
  have f6 : q6 3 (sB halfThetaRev Y1)
      (sH - sH ^ 9) := by
    have hT : q6 3 Y1 (halfTheta - halfTheta ^ 9) := fun k => by
      have : sZ k (Y1 - (halfTheta - halfTheta ^ 9)) = sZ k (halfTheta ^ 9 -
            sB (sH ^ 9) halfTheta) := by
        simp only [Y1, vS]; ring
      rw [this]; exact (ga halfTheta) k
    have hs := kC qJ hT; have f5 : HasSubst halfThetaRev := q9 qJ
    have hr : sB halfThetaRev (halfTheta - halfTheta ^ 9) = sH - sH ^ 9 := by
      rw [sS f5, sP f5, sT]
    rwa [hr] at hs
  set Z : PS := sH - sH ^ 9
  have ff : sZ 0 Z = 0 := by simp only [Z, vS, vO, vN]; rfl
  have f7 : q6 3 halfThetaRev (sB Z R1) := by
    have hs := ge R1 (by
      rw [qB qJ]; simp only [zero_add, range_one, sum_singleton, fb, zero_mul]) ff f6
    rwa [← sC (q9 fb) (q9 qJ), qu fb fc, sX (q9 qJ)] at hs
  set M3 : PS := sY fun k => ∑ q ∈ range (k + 1), sZ (3 * q + 1) R1 *
        sZ k ((sH ^ 3 - sH ^ 27 : PS) ^ q)
  have fa : ∀ (q k : ℕ), k % 3 ≠ 0 → sZ k ((sH ^ 3 - sH ^ 27 : PS) ^ q) = 0 := by
    intro q; induction q with
    | zero => intro k hk; rw [pow_zero, vP, if_neg (by omega)]
    | succ q' ih =>
      intro k hk; rw [pow_succ, vL]; refine r5 fun p hp => ?_
      rw [uU] at hp; by_cases j2 : p.1 % 3 = 0
      · simp only [vS, vN,
          if_neg (by omega : p.2 ≠ 3), if_neg (by omega : p.2 ≠ 27), sub_self, mul_zero]
      · rw [ih p.1 j2, zero_mul]
  have hMp : ∀ k : ℕ, k % 3 ≠ 0 → sZ k M3 = 0 := fun k hk => by
    rw [vK]; exact r5 fun q _ => by rw [fa q k hk, mul_zero]
  have fg : q6 3 (Z ^ 3) (sH ^ 3 - sH ^ 27) := by
    have hc := qx Z; have gb : HasSubst (sH ^ 3) := q9 kN
    rwa [sS gb, sP gb, sX gb, ← pow_mul] at hc
  have hC3 : q6 3 halfThetaRev (Z * M3) := by
    refine qC f7 fun k => ?_; rw [vS, qB ff]
    have fk : ∑ j ∈ range (k + 1), sZ j R1 * sZ k (Z ^ j) = ∑ q ∈ range (k + 1),
          sZ (3 * q + 1) R1 * sZ k (Z ^ (3 * q + 1)) := by
      set S1 := (range (k + 1)).filter (fun j => j % 3 = 1)
      rw [← sum_subset (show S1 ⊆ _ from filter_subset _ _)]
      · symm; set Sq := (range (k + 1)).filter (fun q => 3 * q + 1 ≤ k)
        rw [← sum_subset (show Sq ⊆ _ from filter_subset _ _)]
        · apply sum_bij (fun q _ => 3 * q + 1)
          · intro q hq; simp only [Sq, S1, mem_filter, r1] at hq ⊢; omega
          · intro a _ b _ h; omega
          · intro j hj; simp only [S1, Sq, mem_filter, r1] at hj ⊢
            exact ⟨j / 3, ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        · intro q hq hnq; rw [mem_filter] at hnq; have : ¬(3 * q + 1 ≤ k) := fun h => hnq ⟨hq, h⟩
          rw [qE ff (by omega), mul_zero]
      · intro j hj hnj; rw [mem_filter] at hnj; rw [f9 j (fun h => hnj ⟨hj, h⟩), zero_mul]
    have fh : sZ k (Z * M3) = ∑ q ∈ range (k + 1), sZ (3 * q + 1) R1 *
          sZ k (Z * (sH ^ 3 - sH ^ 27) ^ q) := by
      have hW0 : sZ 0 (sH ^ 3 - sH ^ 27) = 0 := by simp only [vS, vN]; rfl
      have f8 : ∀ i ≤ k, sZ i M3 = ∑ q ∈ range (k + 1), sZ (3 * q + 1) R1 *
            sZ i ((sH ^ 3 - sH ^ 27) ^ q) := fun i hi => by
        rw [vK]; symm; rw [← sum_subset (range_mono (by omega : i + 1 ≤ k + 1))]
        intro q _ hnq; rw [r1] at hnq; rw [qE hW0 (by omega), mul_zero]
      rw [vL]; have gd : ∑ p ∈ antidiagonal k, sZ p.1 Z * sZ p.2 M3 =
          ∑ p ∈ antidiagonal k, ∑ q ∈ range (k + 1), sZ (3 * q + 1) R1 * (sZ p.1 Z *
              sZ p.2 ((sH ^ 3 - sH ^ 27) ^ q)) :=
        r4 fun p hp => by
          rw [f8 p.2 (by have := uU.mp hp; omega), mul_sum]
          exact r4 fun q _ => by ring
      rw [gd, sum_comm]; exact r4 fun q _ => by rw [← mul_sum, ← vL]
    rw [fk, fh, ← sum_sub_distrib]; refine dvd_sum fun q _ => ?_
    rw [← mul_sub, ← vS, pow_succ, mul_comm _ Z, pow_mul]
    exact uV (qG (qF 3 Z) (qL fg q) k) _
  exact ⟨M3, hMp, hC3⟩
private theorem y3 (M3 : PS) (hMp : ∀ k : ℕ, k % 3 ≠ 0 → sZ k M3 = 0)
    (hC3 : q6 3 halfThetaRev ((sH - sH ^ 9) * M3)) :
    (∀ m : ℕ, halfThetaRevCoeff (3 * m + 2) ≡ 0 [ZMOD 3]) ∧
    halfThetaRevCoeff 3 ≡ 0 [ZMOD 3] ∧ halfThetaRevCoeff 6 ≡ 0 [ZMOD 3] ∧
    (∀ m : ℕ, 3 ≤ m → halfThetaRevCoeff (3 * m) ≡ -halfThetaRevCoeff (3 * m - 8) [ZMOD 3]) := by
  set Z : PS := sH - sH ^ 9
  have ff : ∀ (Q : PS) (k : ℕ), sZ k (Z * Q) = (if 1 ≤ k then sZ (k - 1) Q else 0) -
      (if 9 ≤ k then sZ (k - 9) Q else 0) := fun Q k => by
    rw [show Z * Q = sH ^ 1 * Q - sH ^ 9 * Q by dsimp only [Z]; ring, vS, vW Q 1 k, vW Q 9 k]
  have fd := ff M3; have fk : ∀ m : ℕ, halfThetaRevCoeff (3 * m + 2) ≡ 0 [ZMOD 3] := fun m => by
    have h := hC3 (3 * m + 2)
    rw [vS, show sZ (3 * m + 2) halfThetaRev = halfThetaRevCoeff (3 * m + 2)
      from vK _ _, fd, if_pos (by omega), hMp _ (by omega)] at h
    split_ifs at h with h9
    · rw [hMp _ (by omega), sub_zero, sub_zero] at h
      exact uX.mpr (by rw [zero_sub]; exact dvd_neg.mpr h)
    · rw [sub_zero, sub_zero] at h; exact uX.mpr (by rw [zero_sub]; exact dvd_neg.mpr h)
  have fm : halfThetaRevCoeff 3 ≡ 0 [ZMOD 3] := by
    have h := hC3 3; rw [vS, show sZ 3 halfThetaRev = halfThetaRevCoeff 3 from
      vK _ _, fd, if_pos (by omega), if_neg (by omega),
      hMp 2 (by omega), sub_zero, sub_zero] at h
    exact uX.mpr (by rw [zero_sub]; exact dvd_neg.mpr h)
  have fr : halfThetaRevCoeff 6 ≡ 0 [ZMOD 3] := by
    have h := hC3 6; rw [vS, show sZ 6 halfThetaRev = halfThetaRevCoeff 6 from
      vK _ _, fd, if_pos (by omega), if_neg (by omega),
      hMp 5 (by omega), sub_zero, sub_zero] at h
    exact uX.mpr (by rw [zero_sub]; exact dvd_neg.mpr h)
  have fq : ∀ m : ℕ, 3 ≤ m →
      halfThetaRevCoeff (3 * m) ≡ -halfThetaRevCoeff (3 * m - 8) [ZMOD 3] := fun m hm => by
    have h1 := hC3 (3 * m); have h2 := hC3 (3 * m - 8)
    rw [vS, show sZ (3 * m) halfThetaRev = halfThetaRevCoeff (3 * m) from
      vK _ _, fd, if_pos (by omega), hMp _ (by omega),
      if_pos (by omega), zero_sub, sub_neg_eq_add] at h1
    rw [vS, show sZ (3 * m - 8) halfThetaRev = halfThetaRevCoeff (3 * m - 8)
      from vK _ _, fd, if_pos (by omega), show 3 * m - 8 - 1 = 3 * m - 9 by omega] at h2
    have h2' : (3 : ℤ) ∣ halfThetaRevCoeff (3 * m - 8) - sZ (3 * m - 9) M3 := by
      split_ifs at h2 with h9
      · rwa [hMp (3 * m - 8 - 9) (by omega), sub_zero] at h2
      · rwa [sub_zero] at h2
    have hs := dvd_add h1 h2'; rw [uX]; rcases hs with ⟨t, ht⟩; exact ⟨-t, by omega⟩
  exact ⟨fk, fm, fr, fq⟩

private theorem v7 (u : ℤ) (a cf cq : ℕ → ℤ) (ha0 : a 0 = 0)
    (kQa : ∀ k : ℕ, 9 ≤ k → cf k = a k + u * a (k - 9))
    (kQb : ∀ k : ℕ, k < 9 → cf k = a k)
    (f7 : ∀ n : ℕ, (3 : ℤ) ∣ cf (3 * n + 1) - cq (3 * n))
    (f8 : ∀ n : ℕ, (3 : ℤ) ∣ cf (3 * n + 2) + u * cq (3 * n))
    (fb : ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ (cf (3 * n) - u * cf (3 * n - 3) + cf (3 * n - 6)) -
      (cf (3 * n - 2) - u * cf (3 * n - 5)))
    (h03 : (3 : ℤ) ∣ a 3 - cq 0) :
    (∀ n : ℕ, a (3 * n + 2) ≡ -u * a (3 * n + 1) [ZMOD 3]) ∧
    (∀ n : ℕ, 2 ≤ n → a (3 * n) - u * a (3 * n - 3) + a (3 * n - 6) ≡
      a (3 * n - 2) - u * a (3 * n - 5) [ZMOD 3]) := by
  have fh : ∀ n : ℕ, a (3 * n + 2) ≡ -u * a (3 * n + 1) [ZMOD 3] := by
    intro n; induction n using strong_induction_on with
    | h n ih =>
      have g9 : (3 : ℤ) ∣ cf (3 * n + 2) + u * cf (3 * n + 1) := by
        simpa only [show cf (3 * n + 2) + u * cq (3 * n) + u * (cf (3 * n + 1) - cq (3 * n)) =
          cf (3 * n + 2) + u * cf (3 * n + 1) by ring] using
          dvd_add (f8 n) (uV (f7 n) u)
      rw [uX]; by_cases fy : 3 ≤ n
      · rw [kQa (3 * n + 2) (by omega), kQa (3 * n + 1) (by omega),
          show 3 * n + 2 - 9 = 3 * (n - 3) + 2 by omega,
          show 3 * n + 1 - 9 = 3 * (n - 3) + 1 by omega] at g9
        rcases g9 with ⟨x, hx⟩; rcases uX.mp (ih (n - 3) (by omega)) with ⟨y, hy⟩
        exact ⟨-x - u * y, by
          rw [show 3 * (-x - u * y) = -(3 * x) - u * (3 * y) by ring, ← hx, ← hy]; ring⟩
      · rw [kQb (3 * n + 2) (by omega), kQb (3 * n + 1) (by omega)] at g9
        rcases g9 with ⟨x, hx⟩; exact ⟨-x, by rw [show 3 * -x = -(3 * x) by ring, ← hx]; ring⟩
  let D : ℕ → ℤ := fun m => (a (3 * m) - u * a (3 * m - 3) + a (3 * m - 6)) -
    (a (3 * m - 2) - u * a (3 * m - 5))
  have d3 : ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ D n := by
    intro n; induction n using strong_induction_on with
    | h n ih =>
      intro hn; have kL := fb n hn; by_cases fz : 5 ≤ n
      · have hV : (cf (3 * n) - u * cf (3 * n - 3) + cf (3 * n - 6)) -
            (cf (3 * n - 2) - u * cf (3 * n - 5)) = D n + u * D (n - 3) := by
          rw [kQa (3 * n) (by omega), kQa (3 * n - 3) (by omega), kQa (3 * n - 6) (by omega),
            kQa (3 * n - 2) (by omega), kQa (3 * n - 5) (by omega),
            show 3 * n - 9 = 3 * (n - 3) by omega, show 3 * n - 3 - 9 = 3 * (n - 3) - 3 by omega,
            show 3 * n - 6 - 9 = 3 * (n - 3) - 6 by omega,
            show 3 * n - 2 - 9 = 3 * (n - 3) - 2 by omega,
            show 3 * n - 5 - 9 = 3 * (n - 3) - 5 by omega]
          dsimp only [D]; ring
        rw [hV] at kL
        exact (dvd_add_left (uV (ih (n - 3) (by omega) (by omega)) u)).mp kL
      · rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl
        · rwa [kQb (3 * 2) (y6 rfl), kQb (3 * 2 - 3) (y6 rfl), kQb (3 * 2 - 6) (y6 rfl),
            kQb (3 * 2 - 2) (y6 rfl), kQb (3 * 2 - 5) (y6 rfl)] at kL
        · rwa [kQa (3 * 3) (y6 rfl), kQb (3 * 3 - 3) (y6 rfl), kQb (3 * 3 - 6) (y6 rfl),
            kQb (3 * 3 - 2) (y6 rfl), kQb (3 * 3 - 5) (y6 rfl),
            show 3 * 3 - 9 = 0 from rfl, ha0, mul_zero, add_zero] at kL
        · have h1 := f7 0; rw [mul_zero, zero_add, kQb 1 (y6 rfl)] at h1
          have fg : (3 : ℤ) ∣ a 3 - a 1 := by
            simpa only [sub_sub_sub_cancel_right] using dvd_sub h03 h1
          have fs : (cf (3 * 4) - u * cf (3 * 4 - 3) + cf (3 * 4 - 6)) -
              (cf (3 * 4 - 2) - u * cf (3 * 4 - 5)) = D 4 + u * (a 3 - a 1) := by
            rw [kQa (3 * 4) (y6 rfl), kQa (3 * 4 - 3) (y6 rfl), kQb (3 * 4 - 6) (y6 rfl),
              kQa (3 * 4 - 2) (y6 rfl), kQb (3 * 4 - 5) (y6 rfl),
              show 3 * 4 - 3 - 9 = 0 from rfl, ha0]
            dsimp only [D]; ring
          rw [fs] at kL; exact (dvd_add_left (uV fg u)).mp kL
  exact ⟨fh, fun n hn => (uX.mpr (d3 n hn)).symm⟩

private theorem u6 (u : ℤ) (M3 g N3 P3 : PS) (hg : g = p3 u) (ge : sZ 0 g = 0)
    (gf : (1 + uH u * sH) * g = sH) (hC3 : q6 3 halfThetaRev ((sH - sH ^ 9) * M3))
    (fa : ∀ k : ℕ, k % 3 ≠ 0 → sZ k N3 = 0) (f9 : q6 3 (sB g M3) N3)
    (f6 : q6 3 ((1 + uH u * sH) ^ 9) (1 + uH u * sH ^ 9))
    (f5 : q6 3 (sH * (1 + uH u * sH) ^ 8 - sH ^ 9)
      ((sH - uH u * sH ^ 2) * P3 + (sH ^ 3 - uH u * sH ^ 6)))
    (hP3 : P3 = 1 - uH u * sH ^ 3 + sH ^ 6) :
    (∀ n : ℕ, mobiusThetaCoeff u (3 * n + 2) ≡ -u * mobiusThetaCoeff u (3 * n + 1) [ZMOD 3]) ∧
    (∀ n : ℕ, 2 ≤ n → mobiusThetaCoeff u (3 * n) - u * mobiusThetaCoeff u (3 * n - 3) +
      mobiusThetaCoeff u (3 * n - 6) ≡
      mobiusThetaCoeff u (3 * n - 2) - u * mobiusThetaCoeff u (3 * n - 5) [ZMOD 3]) := by
  have kC : ∀ {F G W : PS}, sZ 0 W = 0 → q6 3 F G →
      q6 3 (sB W F) (sB W G) := fun hW hFG k => by
    rw [vS, qB hW, qB hW, ← sum_sub_distrib]
    exact dvd_sum fun j _ => by rw [← sub_mul, ← vS]; exact uW (hFG j) _
  obtain ⟨F9, hF9⟩ : ∃ F9 : PS, F9 = (1 + uH u * sH ^ 9) * mobiusThetaSeries u := ⟨_, rfl⟩
  have fw : q6 3 F9 (((sH - uH u * sH ^ 2) * P3 + (sH ^ 3 - uH u * sH ^ 6)) * N3) := by
    have jN : ∀ (e : ℕ) (A B G H U L R : PS), sZ 0 G = 0 → U * G = sH →
        q6 3 (U ^ (e + 1)) L → q6 3 (sH * U ^ e - sH ^ (e + 1)) R →
        q6 3 H ((sH - sH ^ (e + 1)) * A) → q6 3 (sB G A) B →
        q6 3 (L * sB G H) (R * B) := fun e A B G H U L R h0 hm h6 h5 hc hn => by
      have hS : HasSubst G := q9 h0; have hs := kC h0 hc
      rw [sM hS, sS hS, sP hS, sX hS] at hs
      have h1 := qC (qG (qH h6) (qF 3 (sB G H)))
        (qG (qF 3 (U ^ (e + 1))) (qC hs (qG (qF 3 (G - G ^ (e + 1))) hn)))
      have hi : U ^ (e + 1) * ((G - G ^ (e + 1)) * B) = (sH * U ^ e - sH ^ (e + 1)) * B := by
        rw [← mul_assoc, mul_sub, ← mul_pow, hm, pow_succ, mul_assoc, hm, mul_comm _ sH]
      rw [hi] at h1; exact qC h1 (qG h5 (qF 3 B))
    rw [hF9, qc u, ← hg]; exact jN 8 M3 N3 g halfThetaRev _ _ _ ge gf f6 f5 hC3 f9
  have hP3z : ∀ {S : PS}, (∀ j : ℕ, j % 3 ≠ 0 → sZ j S = 0) →
      ∀ k : ℕ, k % 3 ≠ 0 → sZ k (P3 * S) = 0 := fun hS k hk => by
    rw [vL]; refine r5 fun p hp => ?_; have := uU.mp hp
    by_cases jA : p.2 % 3 = 0
    · simp only [hP3, vT, vS, vP, vM, vN,
        if_neg (by omega : p.1 ≠ 0), if_neg (by omega : p.1 ≠ 3), if_neg (by omega : p.1 ≠ 6),
        mul_zero, sub_zero, add_zero, zero_mul]
    · rw [hS p.2 jA, mul_zero]
  obtain ⟨Q3, hQ3⟩ : ∃ Q3 : PS, Q3 = P3 * N3 := ⟨_, rfl⟩
  have k9 : ∀ k : ℕ, k % 3 ≠ 0 → sZ k Q3 = 0 := hQ3 ▸ hP3z fa
  have kRb : ∀ (S : PS) (d k : ℕ), (∀ j : ℕ, j % 3 ≠ 0 → sZ j S = 0) →
      (k < d ∨ (k - d) % 3 ≠ 0) → sZ k (sH ^ d * S) = 0 := fun S d k hS h => by
    rw [vW]; split_ifs with hd
    · exact hS _ (h.resolve_left (by omega))
    · rfl
  have l0 : ((sH - uH u * sH ^ 2) * P3 + (sH ^ 3 - uH u * sH ^ 6)) * N3 =
      sH ^ 1 * Q3 - uH u * (sH ^ 2 * Q3) + sH ^ 3 * N3 - uH u * (sH ^ 6 * N3) := by rw [hQ3]; ring
  have f7 : ∀ n : ℕ, (3 : ℤ) ∣ sZ (3 * n + 1) F9 - sZ (3 * n) Q3 := fun n => by
    have hc := fw (3 * n + 1); rw [l0, vS, vS, vT, vS, vM,
      vM, qg Q3 (by omega), kRb Q3 2 _ k9 (by omega), kRb N3 3 _ fa (by omega),
      kRb N3 6 _ fa (by omega), vE] at hc
    simpa only [mul_zero, sub_zero, add_zero] using hc
  have f8 : ∀ n : ℕ, (3 : ℤ) ∣ sZ (3 * n + 2) F9 + u * sZ (3 * n) Q3 := fun n => by
    have hc := fw (3 * n + 2); rw [l0, vS, vS, vT, vS, vM,
      vM, kRb Q3 1 _ k9 (by omega), qg Q3 (by omega), kRb N3 3 _ fa (by omega),
      kRb N3 6 _ fa (by omega), vE] at hc
    simpa only [zero_sub, mul_zero, add_zero, sub_zero, sub_neg_eq_add] using hc
  have kQa : ∀ k : ℕ, 9 ≤ k →
      sZ k F9 = mobiusThetaCoeff u k + u * mobiusThetaCoeff u (k - 9) := fun k h9 => by
    rw [hF9, add_mul, one_mul, mul_assoc, vT, vM, qg _ h9]
    exact congr_arg₂ (· + ·) (vK k _) (congr_arg (u * ·) (vK _ _))
  have kQb : ∀ k : ℕ, k < 9 → sZ k F9 = mobiusThetaCoeff u k := fun k h9 => by
    rw [hF9, add_mul, one_mul, mul_assoc, vT, vM, vW,
      if_neg (by omega), mul_zero, add_zero]
    exact vK k _
  obtain ⟨R3, hR3⟩ : ∃ R3 : PS, R3 = P3 * Q3 := ⟨_, rfl⟩
  have kP : ∀ k : ℕ, k % 3 ≠ 0 → sZ k R3 = 0 := hR3 ▸ hP3z k9
  have l1 : P3 * (((sH - uH u * sH ^ 2) * P3 + (sH ^ 3 - uH u * sH ^ 6)) * N3) =
      sH ^ 1 * R3 - uH u * (sH ^ 2 * R3) + sH ^ 3 * Q3 - uH u * (sH ^ 6 * Q3) := by
    rw [hR3, hQ3]; ring
  have fb : ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ (sZ (3 * n) F9 - u * sZ (3 * n - 3) F9 +
          sZ (3 * n - 6) F9) -
        (sZ (3 * n - 2) F9 - u * sZ (3 * n - 5) F9) := fun n hn => by
    have h0 := (qG (qF 3 P3) fw) (3 * n)
    have fx : sZ (3 * n) (P3 * F9) = sZ (3 * n) F9 - u * sZ (3 * n - 3) F9 +
        sZ (3 * n - 6) F9 := by
      simp only [hP3, add_mul, sub_mul, one_mul, mul_assoc, vT, vS,
        vM, qg _ (show 3 ≤ 3 * n by omega), qg _ (show 6 ≤ 3 * n by omega)]
    have fA : sZ (3 * n) (P3 * (((sH - uH u * sH ^ 2) * P3 + (sH ^ 3 - uH u * sH ^ 6)) * N3)) =
        sZ (3 * n - 3) Q3 - u * sZ (3 * n - 6) Q3 := by
      rw [l1, vS, vT, vS, vM, vM, kRb R3 1 _ kP (by omega),
        kRb R3 2 _ kP (by omega), qg Q3 (by omega), qg Q3 (by omega)]
      simp only [mul_zero, sub_zero, zero_add]
    rw [vS, fx, fA] at h0; have hq1 := f7 (n - 1); have hq2 := f7 (n - 2)
    rw [show 3 * (n - 1) + 1 = 3 * n - 2 by omega, show 3 * (n - 1) = 3 * n - 3 by omega] at hq1
    rw [show 3 * (n - 2) + 1 = 3 * n - 5 by omega, show 3 * (n - 2) = 3 * n - 6 by omega] at hq2
    rcases h0 with ⟨a, ha⟩; rcases hq1 with ⟨b, hb⟩; rcases hq2 with ⟨c, hc⟩
    have := congr_arg (u * ·) hc
    rw [mul_sub, ← mul_left_comm] at this; exact ⟨a - b + u * c, by omega⟩
  refine v7 u (mobiusThetaCoeff u) (fun k => sZ k F9) (fun k => sZ k Q3) rfl kQa kQb f7 f8
    fb ?_
  have h0 := fw 3
  rw [l0, vS, vS, vT, vS, vM, vM,
    kRb Q3 1 _ k9 (by omega), kRb Q3 2 _ k9 (by omega), qg N3 (y6 rfl),
    kRb N3 6 _ fa (Or.inl (y6 rfl)), kQb 3 (y6 rfl)] at h0
  simp only [mul_zero, sub_zero, zero_add, show 3 - 3 = 0 from rfl] at h0
  have hQ0 : sZ 0 Q3 = sZ 0 N3 := by
    rw [hQ3, vL, rA, sum_singleton, hP3, vT, vS, vP,
      if_pos rfl, vM, vN, if_neg (y9 rfl), vN, if_neg (y9 rfl),
      mul_zero, sub_zero, add_zero, one_mul]
  rwa [← hQ0] at h0

/-- Mod-`3` congruences for `halfThetaRevCoeff` and `mobiusThetaCoeff u`. -/
theorem halfThetaRev_and_mobiusTheta_mod_three :
    (∀ m : ℕ, halfThetaRevCoeff (3 * m + 2) ≡ 0 [ZMOD 3]) ∧
    halfThetaRevCoeff 3 ≡ 0 [ZMOD 3] ∧
    halfThetaRevCoeff 6 ≡ 0 [ZMOD 3] ∧
    (∀ m : ℕ, 3 ≤ m → halfThetaRevCoeff (3 * m) ≡ -halfThetaRevCoeff (3 * m - 8) [ZMOD 3]) ∧
    (∀ u : ℤ, ¬((3 : ℤ) ∣ u) →
      (∀ n : ℕ, mobiusThetaCoeff u (3 * n + 2) ≡ -u * mobiusThetaCoeff u (3 * n + 1) [ZMOD 3]) ∧
      (∀ n : ℕ, 2 ≤ n → mobiusThetaCoeff u (3 * n) - u * mobiusThetaCoeff u (3 * n - 3) +
          mobiusThetaCoeff u (3 * n - 6) ≡
        mobiusThetaCoeff u (3 * n - 2) - u * mobiusThetaCoeff u (3 * n - 5) [ZMOD 3])) := by
  rcases q4 with ⟨M3, hMp, hC3⟩
  have kN : sZ 0 (sH ^ 3) = 0 := by rw [vN, if_neg (y9 rfl)]
  have gd : sZ 0 (sH ^ 9) = 0 := by rw [vN, if_neg (y9 rfl)]
  have kC : ∀ {F G W : PS}, sZ 0 W = 0 → q6 3 F G →
      q6 3 (sB W F) (sB W G) := fun hW hFG k => by
    rw [vS, qB hW, qB hW, ← sum_sub_distrib]
    exact dvd_sum fun j _ => by rw [← sub_mul, ← vS]; exact uW (hFG j) _
  have gg : ∀ {A B : PS} (F : PS), sZ 0 A = 0 → sZ 0 B = 0 → q6 3 A B →
      q6 3 (sB A F) (sB B F) := fun F hA hB hAB k => by
    rw [vS, qB hA, qB hB, ← sum_sub_distrib]; exact dvd_sum fun j _ => by
      rw [← mul_sub, ← vS]; exact uV (qL hAB j k) _
  have gb : ∀ F : PS, q6 3 (F ^ 9) (sB (sH ^ 9) F) := fun F => by
    rw [show (9 : ℕ) = 3 * 3 by omega, pow_mul]; have h1 := qC (qx (F ^ 3))
      (kC kN (qx F))
    have ga : sB (sH ^ 3)
        (sH ^ 3) = sH ^ 9 := by
      rw [sP (q9 kN), sX (q9 kN), ← pow_mul]
    rwa [sC (q9 kN) (q9 kN) _, ga] at h1
  rcases y3 M3 hMp hC3 with ⟨fk, fm, fr, fq⟩
  refine ⟨fk, fm, fr, fq, fun u hu => ?_⟩; have gh : (3 : ℤ) ∣ u ^ 2 - 1 := by
    have h3 : u % 3 = 1 ∨ u % 3 = 2 := by
      have := Int.emod_nonneg u (by omega : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos u (by omega : (0 : ℤ) < 3)
      have j1 : u % 3 ≠ 0 := fun h0 => hu (Int.dvd_of_emod_eq_zero h0); omega
    obtain ⟨q, hq⟩ : ∃ q : ℤ, u = 3 * q + u % 3 :=
      ⟨u / 3, by have := Int.mul_ediv_add_emod u 3; omega⟩
    rcases h3 with hr | hr
    · exact ⟨3 * q ^ 2 + 2 * q, by rw [hq, hr]; ring⟩
    · exact ⟨3 * q ^ 2 + 4 * q + 1, by rw [hq, hr]; ring⟩
  have fB : (3 : ℤ) ∣ u ^ 3 - u := by
    rw [show u ^ 3 - u = u * (u ^ 2 - 1) by ring]; exact uV gh u
  obtain ⟨g, hg⟩ : ∃ g : PS, g = p3 u := ⟨_, rfl⟩
  have ge : sZ 0 g = 0 := hg ▸ qM u; have gf : (1 + uH u * sH) * g = sH := hg ▸ qS u
  have f4 : q6 3 ((1 + uH u * sH) ^ 3) (1 + uH u * sH ^ 3) := by
    refine qC (qx _) ?_; have gc : HasSubst (sH ^ 3) := q9 kN
    rw [sA gc, qa kN, sM gc, qn kN, sX gc]; exact qF 3 _
  have f6 : q6 3 ((1 + uH u * sH) ^ 9) (1 + uH u * sH ^ 9) := by
    refine qC (gb _) ?_; have fc : HasSubst (sH ^ 9) := q9 gd
    rw [sA fc, qa gd, sM fc, qn gd, sX fc]; exact qF 3 _
  obtain ⟨g3, hg3⟩ : ∃ g3 : PS, g3 = sY fun k => if k % 3 = 0 then sZ k (g ^ 3) else 0 :=
    ⟨_, rfl⟩
  have ft : q6 3 (g ^ 3) g3 := by
    have hO : q6 3 ((1 + uH u * sH ^ 3) * g ^ 3) (sH ^ 3) := by
      have hp : ((1 + uH u * sH) * g) ^ 3 = sH ^ 3 := by rw [gf]
      rw [mul_pow] at hp; have hc := qG (qH f4) (qF 3 (g ^ 3)); rwa [hp] at hc
    intro k; induction k using strong_induction_on with
    | h k ih =>
      rw [vS, hg3, vK]; by_cases hk : k % 3 = 0
      · rw [if_pos hk, sub_self]; exact dvd_zero 3
      · rw [if_neg hk, sub_zero]; have hm := hO k
        rw [vS, vN, if_neg (by omega), sub_zero, add_mul, one_mul,
          vT, mul_assoc, vM] at hm
        by_cases h3 : 3 ≤ k
        · rw [qg _ h3] at hm; have jT := ih (k - 3) (by omega)
          rw [vS, hg3, vK, if_neg (by omega), sub_zero] at jT
          exact (dvd_add_left (uV jT u)).mp hm
        · rwa [vW, if_neg h3, mul_zero, add_zero] at hm
  obtain ⟨N3, hN3⟩ : ∃ N3 : PS, N3 = sY fun k =>
    if k % 3 = 0 then sZ k (sB g M3) else 0 := ⟨_, rfl⟩
  have fa : ∀ k : ℕ, k % 3 ≠ 0 → sZ k N3 = 0 := fun k hk => by rw [hN3, vK, if_neg hk]
  have f9 : q6 3 (sB g M3) N3 := by
    have fu : ∀ (q k : ℕ), k % 3 ≠ 0 → sZ k (g3 ^ q) = 0 := by
      intro q; induction q with
      | zero => intro k hk; rw [pow_zero, vP, if_neg (by omega)]
      | succ q' ih =>
        intro k hk; rw [pow_succ, vL]; exact r5 fun p hp => by
          have := uU.mp hp; by_cases j2 : p.1 % 3 = 0
          · rw [hg3, vK, if_neg (by omega : p.2 % 3 ≠ 0), mul_zero]
          · rw [ih p.1 j2, zero_mul]
    intro k; rw [vS, hN3, vK]; by_cases hk : k % 3 = 0
    · rw [if_pos hk, sub_self]; exact dvd_zero 3
    · rw [if_neg hk, sub_zero, qB ge]; refine dvd_sum fun j _ => ?_; by_cases hj : j % 3 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, j = 3 * q := ⟨j / 3, by omega⟩; apply uV
        rw [pow_mul]; have hc := qL ft q k
        rwa [vS, fu q k hk, sub_zero] at hc
      · rw [hMp j hj, zero_mul]; exact dvd_zero 3
  obtain ⟨P3, hP3⟩ : ∃ P3 : PS, P3 = 1 - uH u * sH ^ 3 + sH ^ 6 := ⟨_, rfl⟩
  have f5 : q6 3 (sH * (1 + uH u * sH) ^ 8 - sH ^ 9)
      ((sH - uH u * sH ^ 2) * P3 + (sH ^ 3 - uH u * sH ^ 6)) := by
    apply pF (U := 1 + uH u * sH) (by
      rw [vT, vP, if_pos rfl, vM,
        vO, if_neg (by omega), mul_zero, add_zero])
    have hZ : q6 3 ((1 + uH u * sH) * (sH * (1 + uH u * sH) ^ 8 - sH ^ 9)) (sH - sH ^ 9) := by
      rw [show (1 + uH u * sH) * (sH * (1 + uH u * sH) ^ 8 - sH ^ 9) = sH * (1 + uH u * sH) ^ 9 -
          (1 + uH u * sH) * sH ^ 9 by ring]
      have hs := q3 (qG (qF 3 sH) f6) (qF 3 ((1 + uH u * sH) * sH ^ 9))
      rwa [show sH * (1 + uH u * sH ^ 9) - (1 + uH u * sH) * sH ^ 9 = sH - sH ^ 9 by ring] at hs
    have hY : q6 3 ((1 + uH u * sH) * ((sH - uH u * sH ^ 2) * P3 + (sH ^ 3 - uH u * sH ^ 6)))
        (sH - sH ^ 9) := fun k => by
      have j4 : (1 + uH u * sH) * ((sH - uH u * sH ^ 2) * P3 + (sH ^ 3 - uH u * sH ^ 6)) -
          (sH - sH ^ 9) =
          uH (u ^ 2 - 1) * (uH u * sH ^ 6 - sH ^ 3 - sH ^ 7 - sH ^ 9) := by
        rw [hP3]; simp only [t4, t6, t1]; ring
      rw [j4, vM]; exact uW gh _
    exact qC hZ (qH hY)
  exact u6 u M3 g N3 P3 hg ge gf hC3 fa f9 f6 f5 hP3
private def q7 {S : Type} [CommRing S] (q : S) : ℕ → ℕ → S
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => q7 q m k + q ^ (k + 1) * q7 q m (k + 1)
private theorem qo {S : Type} [CommRing S] (q : S) : (∀ m k : ℕ, m < k → q7 q m k = 0) ∧
    (∀ m : ℕ, q7 q m m = 1) ∧
    (∀ m k : ℕ, q7 q (m + 1) (k + 1) = q7 q m (k + 1) + q ^ (m - k) * q7 q m k) ∧
    (∀ m k : ℕ, k ≤ m →
      (∏ i ∈ rI 1 k, (1 - q ^ i)) * (∏ i ∈ rI 1 (m - k), (1 - q ^ i)) * q7 q m k =
        ∏ i ∈ rI 1 m, (1 - q ^ i)) := by
  have kB : ∀ m k : ℕ, m < k → q7 q m k = 0 := by
    intro m; induction m with
    | zero => intro k hk; cases k with | zero => omega | succ k' => rfl
    | succ m' ih =>
      intro k hk; cases k with
      | zero => omega
      | succ k' => rw [q7, ih k' (by omega), ih (k' + 1) (by omega), mul_zero, add_zero]
  have f8 : ∀ m : ℕ, q7 q m m = 1 := fun m => by
    induction m with
    | zero => rfl
    | succ m' ih => rw [q7, ih, kB m' (m' + 1) (by omega), mul_zero, add_zero]
  have g9 : ∀ m k : ℕ, q7 q (m + 1) (k + 1) = q7 q m (k + 1) + q ^ (m - k) * q7 q m k := by
    intro m; induction m with
    | zero =>
      intro k; cases k with
      | zero => simp only [q7, mul_zero, zero_add, add_zero, Nat.sub_self, pow_zero, mul_one]
      | succ k' => simp only [q7, mul_zero, add_zero]
    | succ m' ih =>
      intro k; cases k with
      | zero =>
        have h0 : q7 q m' 0 = 1 := by cases m' <;> rfl
        change (1 : S) + q ^ 1 * q7 q (m' + 1) 1 = q7 q (m' + 1) 1 + q ^ (m' + 1) * 1
        conv_lhs => rw [ih 0, h0, Nat.sub_zero]
        conv_rhs => rw [show q7 q (m' + 1) 1 = 1 + q ^ 1 * q7 q m' 1 by rw [q7, h0]]
        rw [pow_succ']; ring
      | succ k' =>
        by_cases hle : k' + 1 ≤ m'
        · have f6 : q7 q (m' + 1) (k' + 1 + 1) =
              q7 q m' (k' + 1) + q ^ (k' + 1 + 1) * q7 q m' (k' + 1 + 1) := rfl
          have f5 : q7 q (m' + 1) (k' + 1) = q7 q m' k' + q ^ (k' + 1) * q7 q m' (k' + 1) := rfl
          have f7 : q7 q (m' + 1 + 1) (k' + 1 + 1) =
              q7 q (m' + 1) (k' + 1) + q ^ (k' + 1 + 1) * q7 q (m' + 1) (k' + 1 + 1) := rfl
          have hV : q ^ (k' + 1 + 1) * q ^ (m' - (k' + 1)) =
              q ^ (m' + 1 - (k' + 1)) * q ^ (k' + 1) := by
            simp only [← pow_add]; congr 1; omega
          conv_lhs => rw [f7, ih k', ih (k' + 1)]
          conv_rhs => rw [f6, f5]
          calc q7 q m' (k' + 1) + q ^ (m' - k') * q7 q m' k' +
                  q ^ (k' + 1 + 1) * (q7 q m' (k' + 1 + 1) + q ^ (m' - (k' + 1)) * q7 q m' (k' + 1))
              = q7 q m' (k' + 1) + q ^ (k' + 1 + 1) * q7 q m' (k' + 1 + 1) +
                  q ^ (m' - k') * q7 q m' k' +
                  (q ^ (k' + 1 + 1) * q ^ (m' - (k' + 1))) * q7 q m' (k' + 1) := by ring
            _ = _ := by
                rw [hV, show m' + 1 - (k' + 1) = m' - k' by omega]; ring
        · by_cases j3 : k' + 1 = m' + 1
          · rw [j3, f8 (m' + 2), kB (m' + 1) (m' + 2) (by omega), f8 (m' + 1),
              Nat.sub_self, pow_zero, one_mul, zero_add]
          · rw [kB _ _ (by omega), kB _ _ (by omega), kB _ _ (by omega), mul_zero, add_zero]
  have ga : ∀ n : ℕ, ∏ i ∈ rI 1 (n + 1), (1 - q ^ i) =
      (∏ i ∈ rI 1 n, (1 - q ^ i)) * (1 - q ^ (n + 1)) := fun n => by
    rw [show rI 1 (n + 1) = insert (n + 1) (rI 1 n) by
        ext i; simp only [mem_insert, r2]; omega,
      prod_insert (by simp only [r2]; omega), mul_comm]
  have f4 : ∀ m k : ℕ, k ≤ m →
      (∏ i ∈ rI 1 k, (1 - q ^ i)) * (∏ i ∈ rI 1 (m - k), (1 - q ^ i)) * q7 q m k =
        ∏ i ∈ rI 1 m, (1 - q ^ i) := by
    intro m; induction m with
    | zero =>
      intro k hk; obtain rfl : k = 0 := by omega
      simp only [q7, show rI 1 0 = ∅ from rL (by omega), prod_empty, mul_one]
    | succ m' ih =>
      intro k hk; cases k with
      | zero =>
        simp only [q7, Nat.sub_zero, show rI 1 0 = ∅ from rL (by omega), prod_empty,
          one_mul, mul_one]
      | succ k' =>
        by_cases j8 : k' < m'
        · rw [q7, mul_add, ga k', show m' + 1 - (k' + 1) = m' - k' by omega,
            show m' - k' = (m' - (k' + 1)) + 1 by omega, ga (m' - (k' + 1))]
          have h1 := ih k' (by omega); have h2 := ih (k' + 1) (by omega)
          rw [show m' - k' = (m' - (k' + 1)) + 1 by omega, ga (m' - (k' + 1))] at h1
          rw [ga k'] at h2; rw [ga m']
          calc _ = (1 - q ^ (k' + 1)) * ((∏ i ∈ rI 1 k', (1 - q ^ i)) *
                ((∏ i ∈ rI 1 (m' - (k' + 1)), (1 - q ^ i)) * (1 - q ^ (m' - (k' + 1) + 1))) *
                q7 q m' k') +
              q ^ (k' + 1) * (1 - q ^ (m' - (k' + 1) + 1)) *
                (((∏ i ∈ rI 1 k', (1 - q ^ i)) * (1 - q ^ (k' + 1))) *
                  (∏ i ∈ rI 1 (m' - (k' + 1)), (1 - q ^ i)) * q7 q m' (k' + 1)) := by ring
            _ = _ := by
              rw [h1, h2]; have hp : q ^ (k' + 1) * q ^ (m' - (k' + 1) + 1) = q ^ (m' + 1) := by
                rw [← pow_add]; congr 1; omega
              calc (1 - q ^ (k' + 1)) * (∏ i ∈ rI 1 m', (1 - q ^ i)) +
                      q ^ (k' + 1) * (1 - q ^ (m' - (k' + 1) + 1)) * (∏ i ∈ rI 1 m', (1 - q ^ i))
                  = (1 - q ^ (k' + 1) * q ^ (m' - (k' + 1) + 1)) *
                      (∏ i ∈ rI 1 m', (1 - q ^ i)) := by ring
                _ = _ := by rw [hp]; ring
        · obtain rfl : k' = m' := by omega
          simp only [f8, Nat.sub_self, show rI 1 0 = ∅ from rL (by omega),
            prod_empty, mul_one]
  exact ⟨kB, f8, g9, f4⟩
private theorem xG {S : Type} [CommRing S] : ∀ (q : S) (M k : ℕ), q7 q (M + 2) (k + 1) =
      (1 + q ^ (M + 1)) * q7 q M k + q ^ (k + 1) * q7 q M (k + 1) +
        (if 1 ≤ k then q ^ (M + 1 - k) * q7 q M (k - 1) else 0) := fun q M k => by
  rw [(qo q).2.2.1 (M + 1) k, show q7 q (M + 1) (k + 1) =
    q7 q M k + q ^ (k + 1) * q7 q M (k + 1) from rfl]
  cases k with
  | zero =>
    simp only [rX, ↓reduceIte, add_zero, Nat.sub_zero,
      show q7 q (M + 1) 0 = 1 from rfl, show q7 q M 0 = 1 by cases M <;> rfl]; ring
  | succ k' =>
    rw [if_pos (by omega), vE, show q7 q (M + 1) (k' + 1) =
      q7 q M k' + q ^ (k' + 1) * q7 q M (k' + 1) from rfl]
    by_cases hle : k' + 1 ≤ M + 1
    · have hp : q ^ (M + 1 - (k' + 1)) * q ^ (k' + 1) = q ^ (M + 1) := by
        rw [← pow_add]; congr 1; omega
      trans (1 + q ^ (M + 1 - (k' + 1)) * q ^ (k' + 1)) * q7 q M (k' + 1) +
          q ^ (k' + 1 + 1) * q7 q M (k' + 1 + 1) +
          q ^ (M + 1 - (k' + 1)) * q7 q M k'
      · ring
      · rw [hp]
    · simp only [(qo q).1 M (k' + 1) (by omega),
        (qo q).1 M (k' + 1 + 1) (by omega), mul_zero, add_zero, zero_add]
private theorem xD {S : Type} [CommRing S] [Nontrivial S] (X : S)
    (qK : ∀ {A B : S}, A ≠ 0 → B ≠ 0 → A * B ≠ 0) (f5 : ∀ d ≥ 1, 1 - X ^ d ≠ 0) :
    ∀ N : ℕ, ∏ n ∈ rI 1 N, (1 - X ^ (2 * n - 1)) ^ 2 =
      q7 (X ^ 2) (2 * N) N + 2 * ∑ j ∈ rI 1 N, (-1 : S) ^ j * X ^ (j ^ 2) *
            q7 (X ^ 2) (2 * N) (N - j) := by
  set q : S := X ^ 2; intro N; induction N with
  | zero => simp only [mul_zero, q7, show rI 1 0 = ∅ from rL (by omega),
    prod_empty, sum_empty, mul_zero, add_zero]
  | succ N' ih =>
    let b : ℕ → S := fun j =>
      if j ≤ N' then (-1 : S) ^ j * X ^ (j ^ 2) * q7 q (2 * N') (N' - j) else 0
    let b' : ℕ → S := fun j => (-1 : S) ^ j * X ^ (j ^ 2) * q7 q (2 * (N' + 1)) (N' + 1 - j)
    have fu : b' 0 = (1 + X ^ (4 * N' + 2)) * b 0 - 2 * X ^ (2 * N' + 1) * b 1 := by
      cases N' with
      | zero =>
        simp only [b', b, mul_zero, zero_add, Nat.sub_zero, Nat.sub_self, le_refl,
          rX, ↓reduceIte, pow_zero, one_mul, q7, mul_zero, sub_zero,
          show q ^ 1 = X ^ 2 by simp only [q, pow_one]]; ring
      | succ m =>
        have hs := xG q (2 * (m + 1)) (m + 1); have gc : q ^ (m + 2) * q7 q (2 * (m + 1)) (m + 2) =
            q ^ (m + 2) * q7 q (2 * (m + 1)) m := by
          have hf1 := (qo q).2.2.2 (2 * (m + 1)) (m + 2) (by omega)
          have hf2 := (qo q).2.2.2 (2 * (m + 1)) m (by omega)
          rw [show 2 * (m + 1) - (m + 2) = m by omega] at hf1
          rw [show 2 * (m + 1) - m = m + 2 by omega, mul_comm (∏ i ∈ rI 1 m, _)] at hf2
          have j3 : (∏ i ∈ rI 1 (m + 2), (1 - q ^ i)) * ((∏ i ∈ rI 1 m, (1 - q ^ i)) *
                (q7 q (2 * (m + 1)) (m + 2) - q7 q (2 * (m + 1)) m)) = 0 := by
            rw [← mul_assoc, mul_sub, hf1, hf2, sub_self]
          have f9 : ∀ {P : S} (u : ℕ), (∏ i ∈ rI 1 u, (1 - q ^ i)) * P = 0 → P = 0 :=
            fun {P} u h => by
              by_contra hP; refine (?_ : (∏ i ∈ rI 1 u, (1 - q ^ i)) * P ≠ 0) h
              refine qK ?_ hP; clear h; induction u with
              | zero => exact one_ne_zero
              | succ u ih =>
                rw [rH (by omega)]; refine qK ih ?_
                rw [← pow_mul]; exact f5 _ (by omega)
          rw [sub_eq_zero.mp (f9 m (f9 (m + 2) j3))]
        simp only [b', b, Nat.sub_zero, pow_zero, pow_one, one_pow, one_mul, Nat.zero_le,
          show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega,
          show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, hs, if_pos (by omega : 1 ≤ m + 1),
          show 2 * (m + 1) + 1 - (m + 1) = m + 1 + 1 by omega, gc, zero_pow (y9 rfl : 2 ≠ 0)]
        simp only [q, ← pow_mul, show 2 * (2 * (m + 1) + 1) = 4 * (m + 1) + 2 by omega,
          show 2 * (m + 1 + 1) = (2 * (m + 1) + 1) + 1 by omega, pow_succ X (2 * (m + 1) + 1)]
        ring
    have fv : ∀ j ∈ rI 1 (N' + 1),
        b' j = (1 + X ^ (4 * N' + 2)) * b j - X ^ (2 * N' + 1) * b (j - 1) -
          X ^ (2 * N' + 1) * b (j + 1) := fun j hj => by
      have fg := r2.mp hj; by_cases fh : j = N' + 1
      · subst fh
        simp only [b', b, vE, Nat.sub_self, le_refl,
          show ∀ K : ℕ, q7 q K 0 = 1 from fun K => by cases K <;> rfl,
          show ¬(N' + 1 ≤ N') by omega, show ¬(N' + 1 + 1 ≤ N') by omega, ↓reduceIte,
          mul_one, mul_zero, sub_zero, zero_sub, pow_succ (-1 : S) N',
          show (N' + 1) ^ 2 = 2 * N' + 1 + N' ^ 2 by ring, pow_add]; ring
      · have hs := xG q (2 * N') (N' - j)
        simp only [b', b, show 2 * (N' + 1) = 2 * N' + 2 by omega,
          show N' + 1 - j = (N' - j) + 1 by omega, hs, show j ≤ N' by omega,
          show j - 1 ≤ N' by omega, ↓reduceIte, show N' - (j - 1) = N' - j + 1 by omega]
        have h1 : X ^ (j ^ 2) * q ^ (N' - j + 1) = X ^ (2 * N' + 1) * X ^ ((j - 1) ^ 2) := by
          simp only [q, ← pow_mul, ← pow_add]; congr 1
          obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
          rw [vE, add_sq]; omega
        have fx : (-1 : S) ^ j = -((-1) ^ (j - 1)) := by
          conv_lhs => rw [show j = j - 1 + 1 by omega]
          rw [pow_succ, mul_neg, mul_one]
        by_cases j8 : j < N'
        · rw [if_pos (by omega : 1 ≤ N' - j), if_pos (by omega : j + 1 ≤ N'),
            show N' - (j + 1) = N' - j - 1 by omega]
          have h2 : X ^ (j ^ 2) * q ^ (2 * N' + 1 - (N' - j)) =
              X ^ (2 * N' + 1) * X ^ ((j + 1) ^ 2) := by
            simp only [q, ← pow_mul, ← pow_add]; congr 1; rw [add_sq]; omega
          simp only [q, ← pow_mul, show 2 * (2 * N' + 1) = 4 * N' + 2 by omega] at h1 h2 ⊢
          rw [pow_succ (-1 : S) j, fx]
          trans -((-1 : S) ^ (j - 1)) * (1 + X ^ (4 * N' + 2)) * X ^ (j ^ 2) *
              q7 (X ^ 2) (2 * N') (N' - j) -
              (-1) ^ (j - 1) * (X ^ (j ^ 2) * X ^ (2 * (N' - j + 1))) *
              q7 (X ^ 2) (2 * N') (N' - j + 1) -
              (-1) ^ (j - 1) * (X ^ (j ^ 2) * X ^ (2 * (2 * N' + 1 - (N' - j)))) *
              q7 (X ^ 2) (2 * N') (N' - j - 1)
          · ring
          · rw [h1, h2]; ring
        · rw [show j = N' by omega] at h1 fx ⊢
          simp only [Nat.sub_self, rX, show ¬(N' + 1 ≤ N') by omega,
            ↓reduceIte, add_zero, mul_zero, sub_zero]
          simp only [q, ← pow_mul, show 2 * (2 * N' + 1) = 4 * N' + 2 by omega] at h1 ⊢; rw [fx]
          trans -((-1 : S) ^ (N' - 1)) * (1 + X ^ (4 * N' + 2)) *
              X ^ (N' ^ 2) * q7 (X ^ 2) (2 * N') 0 -
              (-1) ^ (N' - 1) * (X ^ (N' ^ 2) * X ^ (2 * (0 + 1))) *
              q7 (X ^ 2) (2 * N') 1
          · ring
          · simp only [Nat.sub_self, zero_add] at h1; rw [h1]; ring
    rw [show rI 1 (N' + 1) = insert (N' + 1) (rI 1 N') by
        ext i; simp only [mem_insert, r2]; omega,
      prod_insert (by simp only [r2]; omega), ih, show 2 * (N' + 1) - 1 = 2 * N' + 1 by omega,
      show q7 q (2 * (N' + 1)) (N' + 1) = b' 0 by
        simp only [b', pow_zero, zero_pow (y9 rfl : 2 ≠ 0), one_mul, Nat.sub_zero],
      show ∑ j ∈ insert (N' + 1) (rI 1 N'),
          (-1 : S) ^ j * X ^ (j ^ 2) * q7 q (2 * (N' + 1)) (N' + 1 - j) =
        ∑ j ∈ rI 1 (N' + 1), b' j by
        congr 1; ext i; simp only [mem_insert, r2]; omega, r4 fv, fu]
    have jS : ∀ (M : ℕ) (f : ℕ → S), ∑ j ∈ rI 1 M, f j = ∑ i ∈ range M, f (i + 1) := fun M f =>
      sum_bij (fun j _ => j - 1) (fun j h => r1.mpr (by have := r2.mp h; omega))
        (fun _ ha _ hb _ => by have := r2.mp ha; have := r2.mp hb; omega)
        (fun i h => ⟨i + 1, r2.mpr ⟨by omega, by have := r1.mp h; omega⟩, by omega⟩)
        (fun j h => by rw [show j - 1 + 1 = j by have := r2.mp h; omega])
    have hz1 : b (N' + 1) = 0 := by simp only [b, show ¬(N' + 1 ≤ N') by omega, ↓reduceIte]
    have hz2 : b (N' + 2) = 0 := by simp only [b, show ¬(N' + 2 ≤ N') by omega, ↓reduceIte]
    have fw : ∑ j ∈ rI 1 (N' + 1), b j = ∑ j ∈ rI 1 N', b j := by
      rw [jS, jS, sum_range_succ, hz1, add_zero]
    have fz : ∑ j ∈ rI 1 (N' + 1), b (j - 1) = b 0 + ∑ j ∈ rI 1 N', b j := by
      simp only [jS, vE]; rw [sum_range_succ', add_comm]
    have k3 : ∑ j ∈ rI 1 (N' + 1), b (j + 1) = (∑ j ∈ rI 1 N', b j) - b 1 := by
      have h := sum_range_succ' (fun i => b (i + 1)) N'
      rw [sum_range_succ (fun i => b (i + 1)) N', hz1, add_zero, zero_add] at h
      rw [jS (N' + 1), sum_range_succ (fun i => b (i + 1 + 1)) N', hz2, add_zero, jS N', h]; ring
    simp only [sum_sub_distrib, ← mul_sum, fw, fz, k3]; have f7 : q7 q (2 * N') N' = b 0 := by
      simp only [b, Nat.zero_le, ↓reduceIte, pow_zero, zero_pow (y9 rfl : 2 ≠ 0),
        one_mul, Nat.sub_zero]
    have kE : ∑ j ∈ rI 1 N', (-1 : S) ^ j * X ^ (j ^ 2) *
        q7 q (2 * N') (N' - j) = ∑ j ∈ rI 1 N', b j :=
      r4 fun j hj => by simp only [b, (r2.mp hj).2, ↓reduceIte]
    have fA : (1 - X ^ (2 * N' + 1) : S) ^ 2 = 1 + X ^ (4 * N' + 2) - 2 * X ^ (2 * N' + 1) := by
      rw [show 4 * N' + 2 = (2 * N' + 1) + (2 * N' + 1) by omega, pow_add]; ring
    rw [f7, kE, fA]; ring
private theorem xC {R : Type} [CommRing R] [Nontrivial R] (X : R)
    (qK : ∀ {A B : R}, A ≠ 0 → B ≠ 0 → A * B ≠ 0) (f5 : ∀ d ≥ 1, 1 - X ^ d ≠ 0) :
    ∀ N : ℕ, ∏ n ∈ rI 1 N, (1 - X ^ n) ^ 2 = ∑ m ∈ range (N + 1),
        Int.castRingHom R ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) * X ^ (m * (m + 1) / 2) *
          q7 X (2 * N + 1) (N - m) := by
  let C := Int.castRingHom R
  have j7 : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m => Nat.mul_div_cancel' (by
      rcases rG m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩)
  intro N; induction N with
  | zero =>
    simp only [show rI 1 0 = ∅ from rL (by omega), prod_empty, zero_add, range_one,
      sum_singleton, pow_zero, mul_zero, zero_mul, Nat.cast_zero, one_mul, map_one, Nat.zero_div,
      Nat.sub_zero, q7]
  | succ N' ih =>
    let s : ℕ → R := fun m => if m ≤ N' then (-1 : R) ^ m * X ^ (m * (m + 1) / 2) *
        q7 X (2 * N' + 1) (N' - m) else 0
    let s' : ℕ → R := fun m => (-1 : R) ^ m * X ^ (m * (m + 1) / 2) *
        q7 X (2 * (N' + 1) + 1) (N' + 1 - m)
    have hs0 : s' 0 = (1 + X ^ (2 * N' + 2)) * s 0 + X ^ (N' + 1) * s 0 - X ^ (N' + 1) * s 1 := by
      have hs := xG X (2 * N' + 1) N'
      have gc : q7 X (2 * N' + 1) (N' + 1) = q7 X (2 * N' + 1) N' := by
        have hf1 := (qo X).2.2.2 (2 * N' + 1) (N' + 1) (by omega)
        have hf2 := (qo X).2.2.2 (2 * N' + 1) N' (by omega)
        rw [show 2 * N' + 1 - (N' + 1) = N' by omega] at hf1
        rw [show 2 * N' + 1 - N' = N' + 1 by omega, mul_comm (∏ i ∈ rI 1 N', _)] at hf2
        have f8 : ∀ {P : R} (u : ℕ), (∏ i ∈ rI 1 u, (1 - X ^ i)) * P = 0 → P = 0 :=
          fun {P} u h => by
            by_contra hP; refine (?_ : (∏ i ∈ rI 1 u, (1 - X ^ i)) * P ≠ 0) h
            refine qK ?_ hP; clear h; induction u with
            | zero => exact one_ne_zero
            | succ u ih => rw [rH (by omega)]; exact qK ih (f5 _ (by omega))
        exact sub_eq_zero.mp (f8 N' (f8 (N' + 1)
          (by rw [← mul_assoc, mul_sub, hf1, hf2, sub_self])))
      cases N' with
      | zero =>
        simp only [s', s, mul_zero, zero_add, Nat.sub_zero, le_refl, rX,
          ↓reduceIte, pow_zero, one_mul, q7, pow_one, mul_zero, sub_zero]; ring
      | succ r =>
        simp only [s', s, Nat.zero_le, show 1 ≤ r + 1 by omega, ↓reduceIte, pow_zero, pow_one,
          zero_mul, one_mul, Nat.zero_div, show 1 * (1 + 1) / 2 = 1 by omega, Nat.sub_zero,
          show r + 1 - 1 = r by omega, show 2 * (r + 1 + 1) + 1 = 2 * (r + 1) + 1 + 2 by omega,
          hs, gc, if_pos (by omega : 1 ≤ r + 1)]
        rw [show 2 * (r + 1) + 1 + 1 - (r + 1) = r + 1 + 1 + 1 by omega,
          pow_succ X (r + 1 + 1), pow_succ X (r + 1)]; ring
    have fz : ∀ m ∈ rI 1 (N' + 1), s' m = (1 + X ^ (2 * N' + 2)) * s m - X ^ (N' + 1) * s (m - 1) -
          X ^ (N' + 1) * s (m + 1) := fun m hm => by
      have fm := r2.mp hm; by_cases fq : m = N' + 1
      · subst fq
        simp only [s', s, vE, Nat.sub_self, le_refl,
          show ∀ K : ℕ, q7 X K 0 = 1 from fun K => by cases K <;> rfl,
          show ¬(N' + 1 ≤ N') by omega, show ¬(N' + 1 + 1 ≤ N') by omega, ↓reduceIte,
          mul_one, mul_zero, sub_zero, zero_sub, pow_succ (-1 : R) N',
          show (N' + 1) * (N' + 1 + 1) / 2 = N' + 1 + N' * (N' + 1) / 2 by
            have := j7 N'; have := j7 (N' + 1)
            have : (N' + 1) * (N' + 1 + 1) = 2 * (N' + 1) + N' * (N' + 1) := by ring
            omega, pow_add]; ring
      · have hs := xG X (2 * N' + 1) (N' - m)
        simp only [s', s, show 2 * (N' + 1) + 1 = 2 * N' + 1 + 2 by omega,
          show N' + 1 - m = N' - m + 1 by omega, hs, show m ≤ N' by omega,
          show m - 1 ≤ N' by omega, ↓reduceIte, show N' - (m - 1) = N' - m + 1 by omega]
        have h1 : X ^ (m * (m + 1) / 2) * X ^ (N' - m + 1) =
            X ^ (N' + 1) * X ^ ((m - 1) * (m - 1 + 1) / 2) := by
          simp only [← pow_add]; congr 1
          obtain ⟨u, rfl⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
          have h1m := j7 (u + 1); have h2m := j7 u
          have : (u + 1) * (u + 1 + 1) = u * (u + 1) + 2 * (u + 1) := by ring
          rw [vE]; omega
        have ga : (-1 : R) ^ m = -((-1) ^ (m - 1)) := by
          conv_lhs => rw [show m = m - 1 + 1 by omega]
          rw [pow_succ, mul_neg, mul_one]
        by_cases j8 : m < N'
        · rw [if_pos (by omega : 1 ≤ N' - m), if_pos (by omega : m + 1 ≤ N'),
            show N' - (m + 1) = N' - m - 1 by omega]
          have h2 : X ^ (m * (m + 1) / 2) * X ^ (2 * N' + 1 + 1 - (N' - m)) =
              X ^ (N' + 1) * X ^ ((m + 1) * (m + 1 + 1) / 2) := by
            simp only [← pow_add]; congr 1; have := j7 m; have := j7 (m + 1)
            have : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 1 + 1) := by ring
            omega
          rw [pow_succ (-1 : R) m, ga]
          trans -((-1 : R) ^ (m - 1)) * (1 + X ^ (2 * N' + 2)) *
              X ^ (m * (m + 1) / 2) * q7 X (2 * N' + 1) (N' - m) -
              (-1) ^ (m - 1) * (X ^ (m * (m + 1) / 2) * X ^ (N' - m + 1)) *
              q7 X (2 * N' + 1) (N' - m + 1) -
              (-1) ^ (m - 1) * (X ^ (m * (m + 1) / 2) * X ^ (2 * N' + 1 + 1 - (N' - m))) *
              q7 X (2 * N' + 1) (N' - m - 1)
          · ring
          · rw [h1, h2]; ring
        · rw [show m = N' by omega] at h1 ga ⊢
          simp only [Nat.sub_self, rX, show ¬(N' + 1 ≤ N') by omega,
            ↓reduceIte, add_zero, mul_zero, sub_zero, ga]
          trans -((-1 : R) ^ (N' - 1)) * (1 + X ^ (2 * N' + 2)) *
              X ^ (N' * (N' + 1) / 2) * q7 X (2 * N' + 1) 0 -
              (-1) ^ (N' - 1) * (X ^ (N' * (N' + 1) / 2) * X ^ (0 + 1)) *
              q7 X (2 * N' + 1) 1
          · ring
          · simp only [Nat.sub_self, zero_add] at h1; rw [h1]; ring
    have fb : ∀ m : ℕ, C ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) =
        ((2 * m + 1 : ℕ) : R) * (-1 : R) ^ m := fun m => by
      rw [map_mul, map_pow, map_neg, map_one,
        show (2 * m + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by simp only [Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one], map_natCast]; ring
    have hz1 : s (N' + 1) = 0 := by simp only [s, show ¬(N' + 1 ≤ N') by omega, ↓reduceIte]
    have hz2 : s (N' + 2) = 0 := by simp only [s, show ¬(N' + 2 ≤ N') by omega, ↓reduceIte]
    let T := ∑ m ∈ range (N' + 1), ((2 * m + 1 : ℕ) : R) * s m
    have fy : ∑ i ∈ range (N' + 1), ((2 * (i + 1) + 1 : ℕ) : R) * s (i + 2) =
        (∑ i ∈ range (N' + 1), ((2 * i : ℕ) : R) * s i) -
          (∑ i ∈ range (N' + 1), s i) + s 0 - s 1 := by
      have ha := sum_range_succ' (fun j => ((2 * j : ℕ) : R) * s j - s j) (N' + 1 + 1)
      rw [sum_range_succ' _ (N' + 1)] at ha
      rw [sum_range_succ _ (N' + 1 + 1), sum_range_succ _ (N' + 1), hz1, hz2] at ha
      simp only [sum_sub_distrib, mul_zero, zero_add, sub_self,
        add_zero, show ∀ i : ℕ, ((2 * (i + 1 + 1) : ℕ) : R) * s (i + 1 + 1) -
          s (i + 1 + 1) = ((2 * (i + 1) + 1 : ℕ) : R) * s (i + 2) by
          intro i; push_cast; ring] at ha
      calc _ = (∑ i ∈ range (N' + 1), ((2 * i : ℕ) : R) * s i -
            ∑ i ∈ range (N' + 1), s i) - (-s 0 + (((2 * 1 : ℕ) : R) * s 1 - s 1)) := by
            rw [ha]; ring
        _ = _ := by simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    have fB : ∑ i ∈ range (N' + 1), ((2 * (i + 1) + 1 : ℕ) : R) *
        (s i + s (i + 2)) = s 0 - s 1 + 2 * T := by
      rw [r4 fun i _ => mul_add (((2 * (i + 1) + 1 : ℕ) : R)) (s i) (s (i + 2)),
        sum_add_distrib, fy]
      have hc : (∑ i ∈ range (N' + 1), ((2 * (i + 1) + 1 : ℕ) : R) * s i) +
          (∑ i ∈ range (N' + 1), ((2 * i : ℕ) : R) * s i) - ∑ i ∈ range (N' + 1), s i = 2 * T := by
        simp only [T, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact r4 fun i _ => by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
      trans s 0 - s 1 + ((∑ i ∈ range (N' + 1), ((2 * (i + 1) + 1 : ℕ) : R) * s i) +
          (∑ i ∈ range (N' + 1), ((2 * i : ℕ) : R) * s i) - ∑ i ∈ range (N' + 1), s i)
      · ring
      · rw [hc]
    have f4 : ∑ i ∈ range (N' + 1), ((2 * (i + 1) + 1 : ℕ) : R) * s (i + 1) = T - s 0 := by
      have := sum_range_succ' (fun m => ((2 * m + 1 : ℕ) : R) * s m) (N' + 1)
      rw [sum_range_succ, hz1, mul_zero, add_zero, mul_zero, zero_add, Nat.cast_one,
        one_mul] at this
      dsimp only [T]; rw [this]; ring
    rw [show rI 1 (N' + 1) = insert (N' + 1) (rI 1 N') by
        ext i; simp only [mem_insert, r2]; omega,
      prod_insert (by simp only [r2]; omega), ih,
      show ∑ m ∈ range (N' + 1), C ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) *
        X ^ (m * (m + 1) / 2) * q7 X (2 * N' + 1) (N' - m) = T from
        r4 fun m hm => by
          simp only [s, show m ≤ N' by have := r1.mp hm; omega, ↓reduceIte, fb, mul_assoc],
      sum_range_succ' _ (N' + 1),
      show C ((-1 : ℤ) ^ 0 * (2 * (0 : ℕ) + 1 : ℤ)) * X ^ (0 * (0 + 1) / 2) *
        q7 X (2 * (N' + 1) + 1) (N' + 1 - 0) = s' 0 by
        simp only [fb, mul_zero, zero_add, Nat.cast_one, one_mul, s'],
      show ∑ k ∈ range (N' + 1), C ((-1 : ℤ) ^ (k + 1) * (2 * (k + 1 : ℕ) + 1 : ℤ)) *
        X ^ ((k + 1) * (k + 1 + 1) / 2) * q7 X (2 * (N' + 1) + 1) (N' + 1 - (k + 1)) =
        (1 + X ^ (2 * N' + 2)) * (T - s 0) - X ^ (N' + 1) * (s 0 - s 1 + 2 * T) by
        rw [← fB, ← f4, mul_sum, mul_sum, ← sum_sub_distrib]; refine r4 fun k hk => ?_
        have hm := fz (k + 1) (r2.mpr ⟨by omega, by have := r1.mp hk; omega⟩)
        trans ((2 * (k + 1) + 1 : ℕ) : R) * s' (k + 1)
        · simp only [fb, s', mul_assoc]
        · rw [hm, vE]; ring,
      hs0, show (1 - X ^ (N' + 1) : R) ^ 2 = 1 + X ^ (2 * N' + 2) - 2 * X ^ (N' + 1) by
        rw [show 2 * N' + 2 = (N' + 1) + (N' + 1) by omega, pow_add]; ring]; ring
private theorem qK {A B : PS} (hA : A ≠ 0) (hB : B ≠ 0) : A * B ≠ 0 := by
  classical
  have f4 : ∃ i, sZ i A ≠ 0 := by
    by_contra h; exact hA (ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  have hBe : ∃ j, sZ j B ≠ 0 := by
    by_contra h; exact hB (ext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
  intro h; have hc := congr_arg (sZ (Nat.find f4 + Nat.find hBe)) h
  rw [vU, vL, sum_eq_single (Nat.find f4, Nat.find hBe) (fun p hp j1 => by
    rcases p with ⟨p1,
      p2⟩; have hij : p1 + p2 = Nat.find f4 + Nat.find hBe := uU.mp hp
    by_cases h1 : p1 < Nat.find f4
    · rw [not_not.mp (Nat.find_min f4 h1), zero_mul]
    · have g9 : p1 ≠ Nat.find f4 ∨ p2 ≠ Nat.find hBe := by
        by_cases he : p1 = Nat.find f4
        · exact Or.inr fun h2 => j1 (Prod.ext he h2)
        · exact Or.inl he
      rw [not_not.mp (Nat.find_min hBe (show p2 < Nat.find hBe by omega)), mul_zero])
    (fun h => absurd (uU.mpr rfl) h)] at hc
  exact mul_ne_zero (Nat.find_spec f4) (Nat.find_spec hBe) hc
private theorem w8 : ∀ d ≥ 1, (1 - sH ^ d : PS) ≠ 0 := fun d hd h => by
  have hc := congr_arg (sZ 0) h
  simp only [vS, vP, ↓reduceIte, vN, show 0 ≠ d by omega, sub_zero,
    vU, one_ne_zero] at hc
private theorem u7 : ∀ (d N M a r : ℕ), 1 ≤ d → a ≤ N → N ≤ M → N ≤ M - a → r < d * (a + 1) →
    sZ r ((∏ i ∈ rI 1 N, (1 - sH ^ (d * i))) * q7 (sH ^ d) M a) = sZ r (1 : PS) := by
  have fs : ∀ (S : Finset ℕ) (f : ℕ → ℕ) (r : ℕ), 1 ≤ r → (∀ i ∈ S, r < f i) →
      sZ r (∏ i ∈ S, (1 - sH ^ f i : PS)) = 0 ∧ sZ 0 (∏ i ∈ S, (1 - sH ^ f i : PS)) = 1 := by
    intro S f; induction S using Finset.induction_on with
    | empty =>
      intro r hr _; simp only [prod_empty, vP, if_neg (by omega : r ≠ 0), if_true, and_self]
    | @insert a s ha ih =>
      intro r hr j8; have f4 : sZ 0 (∏ i ∈ s, (1 - sH ^ f i : PS)) = 1 :=
        (ih 1 le_rfl fun i hi => by have := j8 i (mem_insert_of_mem hi); omega).2
      have ff : r < f a := j8 a (mem_insert_self a s); rw [prod_insert ha]; refine ⟨?_, ?_⟩
      · rw [vL]; refine r5 fun p hp => ?_; have hN := uU.mp hp
        by_cases j2 : p.1 = 0
        · rw [j2, vS, vP, if_pos rfl, vN, if_neg (by omega), sub_zero, one_mul,
            (ih p.2 (by omega) fun i hi => by have := j8 i (mem_insert_of_mem hi); omega).1]
        · rw [vS, vP, if_neg j2, vN, if_neg (by omega), sub_self, zero_mul]
      · rw [vL, rA, sum_singleton, vS,
          vP, if_pos rfl, vN, if_neg (by omega), sub_zero, one_mul, f4]
  have fr : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ i ∈ S, 1 ≤ f i) →
      sZ 0 (∏ i ∈ S, (1 - sH ^ f i)) = 1 := by
    intro S f; induction S using Finset.induction_on with
    | empty => intro _; simp only [prod_empty, vP, ↓reduceIte]
    | @insert a s ha ih =>
      intro hle; rw [prod_insert ha, vL, rA, sum_singleton, vS,
        vP, if_pos rfl, vN,
        if_neg (by have := hle a (mem_insert_self a s); omega), sub_zero, one_mul,
        ih fun i hi => hle i (mem_insert_of_mem hi)]
  intro d N M a r hd haN hNM haM hr; set q : PS := sH ^ d; have j4 := (qo q).2.2.2 M a (by omega)
  have hX : ∀ u v : ℕ, u ≤ v → ∏ i ∈ rI 1 v, (1 - q ^ i) =
        (∏ i ∈ rI 1 u, (1 - q ^ i)) * ∏ i ∈ rI (u + 1) v, (1 - q ^ i) := fun u v huv => by
    rw [← prod_union (disjoint_left.mpr fun i h1 h2 => by simp only [r2] at h1 h2; omega)]
    congr 1; ext i; simp only [mem_union, r2]; omega
  have f8 : ∀ {A B : PS} (u : ℕ),
      (∏ i ∈ rI 1 u, (1 - q ^ i)) * A = (∏ i ∈ rI 1 u, (1 - q ^ i)) * B → A = B := by
    intro A B u j3; have gd : sZ 0 (∏ i ∈ rI 1 u, (1 - q ^ i)) = 1 := by
      simp_rw [q, ← pow_mul]
      exact fr (rI 1 u) (fun i => d * i) fun i hi =>
        Nat.mul_pos (by omega) (by have := (r2.mp hi).1; omega)
    apply sQ; intro k; induction k using strong_induction_on with
    | h k ih =>
      have hk := congr_arg (sZ k) j3; rw [← sub_eq_zero, ← vS, ← mul_sub, vL,
        ← add_sum_erase _ _ (show (0,
          k) ∈ antidiagonal k from uU.mpr (Nat.zero_add k)), gd, one_mul,
        r5 fun p hp => by
          have hm := uU.mp (mem_of_mem_erase hp)
          have j1 : p.1 ≠ 0 := fun h0 => (mem_erase.mp hp).1 (Prod.ext h0 (by omega))
          rw [vS, ih p.2 (by omega), sub_self, mul_zero], add_zero, vS, sub_eq_zero]
        at hk
      exact hk
  have h1 : (∏ i ∈ rI 1 (M - a), (1 - q ^ i)) * q7 q M a = ∏ i ∈ rI (a + 1) M, (1 - q ^ i) :=
    f8 a (by rw [← mul_assoc, j4, hX a M (by omega)])
  have h2 : (∏ i ∈ rI (N + 1) (M - a), (1 - q ^ i)) * ((∏ i ∈ rI 1 N, (1 - q ^ i)) * q7 q M a) =
      ∏ i ∈ rI (a + 1) M, (1 - q ^ i) := by
    rw [← mul_assoc, mul_comm _ (∏ i ∈ rI 1 N, (1 - q ^ i)), ← hX N (M - a) (by omega), h1]
  have fa : ∀ (u v : ℕ), a < u → ∀ t < d * (a + 1), sZ t (∏ i ∈ rI u v, (1 - q ^ i)) =
        sZ t (1 : PS) := fun u v hau t ht => by
    simp_rw [q, ← pow_mul]
    cases t with
    | zero =>
      rw [fr (rI u v) (fun i => d * i) fun i hi =>
        Nat.mul_pos (by omega) (by have := (r2.mp hi).1; omega), vP, if_pos rfl]
    | succ t' =>
      rw [(fs (rI u v) (fun i => d * i) (t' + 1) (by omega) fun i hi => by
        have hO : d * (a + 1) ≤ d * i :=
          Nat.mul_le_mul_left d (by have := (r2.mp hi).1; omega)
        omega).1, vP, if_neg (by omega)]
  induction r using strong_induction_on with
  | h r ih =>
    have hk := congr_arg (sZ r) h2; rw [fa (a + 1) M (by omega) r hr, vL,
      ← add_sum_erase _ _ (show (0,
        r) ∈ antidiagonal r from uU.mpr (Nat.zero_add r)),
      fa (N + 1) (M - a) (by omega) 0 (by omega), vP, if_pos rfl, one_mul,
      r5 fun p hp => by
        have hm := uU.mp (mem_of_mem_erase hp)
        have j1 : p.1 ≠ 0 := fun h0 => (mem_erase.mp hp).1 (Prod.ext h0 (by omega))
        rw [fa (N + 1) (M - a) (by omega) p.1 (by omega),
          vP, if_neg j1, zero_mul], add_zero] at hk
    simpa only [q, ← pow_mul] using hk
private theorem px : thetaFour = jacobiThetaFourProd ∧ (eulerCubeProd = sY fun k =>
      ∑ m ∈ range (k + 1), if m * (m + 1) = 2 * k then (-1 : ℤ) ^ m * (2 * m + 1 : ℤ) else 0) ∧
    q6 2 ramanujanPsi eulerCubeProd := by
  have ft := u7
  have jt : thetaFour = jacobiThetaFourProd := by
    apply sQ; intro k; rw [jacobiThetaFourProd, vK, rP, sG, rB, xD sH qK w8 k, mul_add,
      mul_left_comm _ (2 : PS), mul_sum, vT, show (2 : PS) = uH 2 from (t8 2).symm,
      vM, sE, ft 2 k (2 * k) k k (by omega) le_rfl (by omega) (by omega) (by omega),
      thetaFour, vK, vP]
    congr 2; refine r4 fun j hj => ?_; have fg := r2.mp hj
    rw [show (-1 : PS) = uH (-1) by rw [t2, t1], ← t6,
      show (∏ i ∈ rI 1 k, (1 - sH ^ (2 * i))) * (uH ((-1 : ℤ) ^ j) * sH ^ (j ^ 2) *
            q7 (sH ^ 2) (2 * k) (k - j)) =
        uH ((-1 : ℤ) ^ j) * (sH ^ (j ^ 2) * ((∏ i ∈ rI 1 k, (1 - sH ^ (2 * i))) *
            q7 (sH ^ 2) (2 * k) (k - j))) by ring, vM]
    by_cases hle : j ^ 2 ≤ k
    · rw [qg _ hle, ft 2 k (2 * k) (k - j) (k - j ^ 2) (by omega) (by omega) (by omega) (by omega)
          (by
            have := s5 j; rcases j with _ | _ | d
            · omega
            · omega
            · have : (d + 2) ^ 2 = d ^ 2 + 4 * d + 4 := by ring
              omega), vP]
      split_ifs with h1 h2 h2
      · omega
      · omega
      · omega
      · simp only [mul_zero]
    · have fC : sZ k (sH ^ (j ^ 2) * ((∏ i ∈ rI 1 k, (1 - sH ^ (2 * i))) *
            q7 (sH ^ 2) (2 * k) (k - j))) = 0 := by
        rw [vL]; exact r5 fun p hp => by
          rw [vN, if_neg (by have := uU.mp hp; omega), zero_mul]
      rw [if_neg (by omega), fC, mul_zero]
  have cb : eulerCubeProd = sY fun k => ∑ m ∈ range (k + 1),
        if m * (m + 1) = 2 * k then (-1 : ℤ) ^ m * (2 * m + 1 : ℤ) else 0 := by
    have j7 : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m => Nat.mul_div_cancel' (by
        rcases rG m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (2 * t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by ring⟩)
    apply sQ; intro k; rw [eulerCubeProd, vK, vK, rP, sG, show ∏ n ∈ rI 1 k, (1 - sH ^ n) ^ 3 =
        (∏ n ∈ rI 1 k, (1 - sH ^ n)) * ∏ n ∈ rI 1 k, (1 - sH ^ n) ^ 2 by
        rw [← rB]; exact prod_congr rfl fun n _ => by ring,
      show ∏ n ∈ rI 1 k, (1 - sH ^ n) ^ 2 = ∑ m ∈ range (k + 1),
          uH ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) * sH ^ (m * (m + 1) / 2) *
            q7 sH (2 * k + 1) (k - m) by
        exact (xC sH qK w8 k).trans
          (r4 fun m _ => by rw [uJ]),
        mul_sum, sE]
    refine r4 fun m hm => ?_; have hmk : m ≤ k := by have := r1.mp hm; omega
    rw [show (∏ n ∈ rI 1 k, (1 - sH ^ n)) *
        (uH ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) * sH ^ (m * (m + 1) / 2) * q7 sH (2 * k + 1) (k - m)) =
      uH ((-1 : ℤ) ^ m * (2 * m + 1 : ℤ)) * (sH ^ (m * (m + 1) / 2) *
        ((∏ n ∈ rI 1 k, (1 - sH ^ n)) * q7 sH (2 * k + 1) (k - m))) by
      ring, vM]
    have f5 : ∀ i : ℕ, sH ^ (1 * i) = sH ^ i := fun i => by rw [one_mul]
    by_cases hle : m * (m + 1) / 2 ≤ k
    · rw [qg _ hle]
      have f6 := ft 1 k (2 * k + 1) (k - m) (k - m * (m + 1) / 2) le_rfl (by omega)
        (by omega) (by omega) (by
          have : 2 * m ≤ 2 * (m * (m + 1) / 2) := by
            rw [j7 m]; have : m + m ^ 2 = m * (m + 1) := by ring
            have := s5 m; omega
          omega)
      simp only [pow_one, one_mul] at f6; rw [f6, vP]; have := j7 m
      split_ifs <;> omega
    · have fC : sZ k (sH ^ (m * (m + 1) / 2) * ((∏ n ∈ rI 1 k, (1 - sH ^ n)) *
            q7 sH (2 * k + 1) (k - m))) = 0 := by
        rw [vL]; exact r5 fun p hp => by
          rw [vN, if_neg (by have := uU.mp hp; omega), zero_mul]
      rw [if_neg (by have := j7 m; omega), fC, mul_zero]
  refine ⟨jt, cb, fun k => ?_⟩
  rw [vS, ramanujanPsi, cb, vK, vK, ← sum_sub_distrib]
  refine dvd_sum fun m _ => ?_; split_ifs
  · rcases rG m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [(Nat.two_mul t).symm, pow_mul, neg_one_sq, one_pow, one_mul]
      exact ⟨-(2 * (t : ℤ)), by omega⟩
    · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
      exact ⟨2 * (t : ℤ) + 2, by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring⟩
  · simp only [sub_self, dvd_zero]
private theorem pD {R : Type} [CommRing R] (hK : ∀ {A B : R}, A ≠ 0 → B ≠ 0 → A * B ≠ 0)
    {A B G : R} (hA : A ≠ 0) (h : A * B = A * G) : B = G :=
  sub_eq_zero.mp (by by_contra j1; exact hK hA j1 (by rw [mul_sub, h, sub_self]))
private theorem pB {R : Type} [CommRing R] [Nontrivial R]
    (hK : ∀ {A B : R}, A ≠ 0 → B ≠ 0 → A * B ≠ 0) {S : Finset ℕ} {f : ℕ → R}
    (hf : ∀ m ∈ S, f m ≠ 0) : ∏ m ∈ S, f m ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact one_ne_zero
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact hK (hf a (mem_insert_self a s)) (ih fun m hm => hf m (mem_insert_of_mem hm))
private noncomputable def qA (s : ℤ) (d : ℕ) : PS := sY fun j => if d ∣ j then s ^ (j / d) else 0
private theorem pk (s : ℤ) {d : ℕ} (hd : 1 ≤ d) : (1 - uH s * sH ^ d) * qA s d = 1 := by
  apply sQ; intro j; rw [sub_mul, one_mul, vS, mul_assoc, vM, vP]; by_cases hj : j < d
  · rw [vW, if_neg (by omega), mul_zero, sub_zero, qA, vK]; rcases j with _ | j
    · simp only [dvd_zero, Nat.zero_div, pow_zero, ↓reduceIte]
    · rw [if_neg (fun h => by have := le_of_dvd (by omega) h; omega), if_neg (by omega)]
  · have g9 : j ≠ 0 := by omega
    rw [vW, if_pos (by omega), qA, vK, if_neg g9]; by_cases dv : d ∣ j
    · rcases dv with ⟨q, rfl⟩; rcases q with _ | q
      · exact absurd (Nat.mul_zero d) g9
      · rw [if_pos ⟨q + 1, rfl⟩, show d * (q + 1) - d = d * q by rw [mul_succ]; omega,
          vK, if_pos ⟨q, rfl⟩, mul_div_cancel_left (q + 1) (by omega),
          mul_div_cancel_left q (by omega), pow_succ', sub_self]
    · rw [if_neg dv, vK,
        if_neg (fun ⟨q, hq⟩ => dv ⟨q + 1, by rw [mul_succ]; omega⟩), mul_zero, sub_zero]
private theorem u8 {R : Type} [CommRing R] {qK : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x * y ≠ 0} :
    ∀ (n : ℕ) (p : Polynomial R) (f : ℕ → R), (∀ i ≤ n, ∀ j ≤ n, i ≠ j → f i ≠ f j) →
    (∀ i ≤ n, p.eval (f i) = 0) → p.natDegree ≤ n → p = 0 := by
  have hdvd : ∀ (p : Polynomial R) (r : R), p.eval r = 0 →
      ∃ g, p = (Polynomial.X - Polynomial.C r) * g := fun p r hr => by
    have jG : ∀ m : ℕ, Polynomial.X - Polynomial.C r ∣
        Polynomial.X ^ m - Polynomial.C (r ^ m) := fun m => by
      induction m with
      | zero => simp only [pow_zero, map_one, sub_self, dvd_zero]
      | succ m ih =>
        rcases ih with ⟨q, hq⟩; refine ⟨Polynomial.X ^ m + Polynomial.C r * q, ?_⟩
        rw [show Polynomial.X ^ (m + 1) - Polynomial.C (r ^ (m + 1)) =
          (Polynomial.X - Polynomial.C r) * Polynomial.X ^ m +
          Polynomial.C r * (Polynomial.X ^ m - Polynomial.C (r ^ m)) by
          simp only [pow_succ, map_mul]; ring, hq]; ring
    rw [show p = ∑ m ∈ range (p.natDegree + 1),
        Polynomial.C (p.coeff m) * (Polynomial.X ^ m - Polynomial.C (r ^ m)) by
      simp only [mul_sub, sum_sub_distrib, ← Polynomial.C_mul, ← map_sum,
        ← Polynomial.eval_eq_sum_range, hr, map_zero, sub_zero]
      exact Polynomial.as_sum_range_C_mul_X_pow p]
    exact dvd_sum fun m _ => by
      rcases jG m with ⟨q, hq⟩; exact ⟨Polynomial.C (p.coeff m) * q, by rw [hq]; ring⟩
  intro n; induction n with
  | zero =>
    intro p f _ h0 hd; rw [Polynomial.eq_C_of_natDegree_le_zero hd] at h0 ⊢
    have hv := h0 0 le_rfl; rw [Polynomial.eval_C] at hv; rw [hv, map_zero]
  | succ n ih =>
    intro p f jC h0 hd; obtain ⟨g, rfl⟩ := hdvd p (f (n + 1)) (h0 (n + 1) le_rfl)
    rcases eq_or_ne g 0 with rfl | hg
    · exact mul_zero _
    · refine absurd (ih g f (fun i hi j hj => jC i (by omega) j (by omega)) (fun i hi => ?_)
        ?_) hg
      · have hv := h0 i (by omega)
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hv
        by_contra j1; exact qK (sub_ne_zero.mpr
          (jC i (by omega) (n + 1) (by omega) (by omega))) j1 hv
      · have gd : g.natDegree + 1 ≤ ((Polynomial.X - Polynomial.C (f (n + 1))) * g).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by
            rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, sub_zero]
            exact Polynomial.leadingCoeff_ne_zero.mpr hg)
        omega
private theorem pw {R : Type} [CommRing R] [Nontrivial R]
    (qK : ∀ {A B : R}, A ≠ 0 → B ≠ 0 → A * B ≠ 0)
    (N : ℕ) (a b : ℕ → R) (c d : R) (tk : ℕ → R)
    (hPd : (∏ m ∈ rI 1 N, (d - a m)) ≠ 0) (hbd : ∀ k ∈ rI 1 N, d ≠ b k)
    (hbb : ∀ k ∈ rI 1 N, ∀ m ∈ rI 1 N, k ≠ m → b k ≠ b m)
    (htk : ∀ k ∈ rI 1 N, tk k * ((b k - d) * (c - b k) * (∏ m ∈ rI 1 N, (d - a m)) *
      (∏ m ∈ (rI 1 N).erase k, (b k - b m))) =
      (c - d) * (∏ m ∈ rI 1 N, (d - b m)) * (∏ m ∈ rI 1 N, (b k - a m))) :
    (∏ m ∈ rI 1 N, (c - a m)) * (∏ m ∈ rI 1 N, (d - b m)) =
      (∏ m ∈ rI 1 N, (c - b m)) * (∏ m ∈ rI 1 N, (d - a m)) * (1 + ∑ k ∈ rI 1 N, tk k) := by
  have ge := @u8 R _ @qK
  set S := rI 1 N; let P : R → R := fun x => ∏ m ∈ S, (x - a m)
  let Q : R → R := fun x => ∏ m ∈ S, (x - b m)
  let Qk : ℕ → R := fun k => ∏ m ∈ S.erase k, (b k - b m)
  have gb : Q d ≠ 0 := pB qK fun k hk => sub_ne_zero.mpr (hbd k hk)
  have ff : (∏ j ∈ S, Qk j) ≠ 0 := pB qK fun k hk => pB qK fun m hm =>
    sub_ne_zero.mpr (hbb k hk m (mem_of_mem_erase hm) (ne_of_mem_erase hm).symm)
  have f7 : ∀ (T : Finset ℕ) (g : ℕ → R),
      (∏ m ∈ T, (Polynomial.X - Polynomial.C (g m))).natDegree ≤ T.card := fun T g => by
    induction T using Finset.induction_on with
    | empty => simp only [prod_empty, Polynomial.natDegree_one, card_empty, le_refl]
    | insert x s hx ih =>
      rw [prod_insert hx, card_insert_of_notMem hx]
      refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_X_sub_C]; omega
  have f8 : ∀ (T : Finset ℕ) (g : ℕ → Polynomial R),
      (∀ k ∈ T, (g k).natDegree ≤ N) → (∑ k ∈ T, g k).natDegree ≤ N := fun T g hg => by
    induction T using Finset.induction_on with
    | empty => simp only [sum_empty, Polynomial.natDegree_zero, Nat.zero_le]
    | insert x s hx ih =>
      rw [sum_insert hx]; exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (hg x (mem_insert_self x s)) (ih fun k hk => hg k (mem_insert_of_mem hk)))
  let G : Polynomial R :=
    Polynomial.C (Q d * ∏ j ∈ S, Qk j) * (∏ m ∈ S, (Polynomial.X - Polynomial.C (a m))) -
    Polynomial.C ((∏ j ∈ S, Qk j) * P d) * (∏ m ∈ S, (Polynomial.X - Polynomial.C (b m))) +
    ∑ k ∈ S, Polynomial.C ((∏ j ∈ S.erase k, (d - b j)) * (∏ j ∈ S.erase k, Qk j) * P (b k)) *
      ((Polynomial.X - Polynomial.C d) * ∏ m ∈ S.erase k, (Polynomial.X - Polynomial.C (b m)))
  have gc : S.card = N := by rw [rO]; omega
  have f5 : G.natDegree ≤ N :=
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans ((f7 S a).trans gc.le))
        ((Polynomial.natDegree_C_mul_le _ _).trans ((f7 S b).trans gc.le))))
      (f8 S _ fun k hk => (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_mul_le.trans (by
          have : (S.erase k).card + 1 = N := by rw [card_erase_add_one hk, gc]
          have := f7 (S.erase k) b; rw [Polynomial.natDegree_X_sub_C]; omega))))
  let f : ℕ → R := fun i => if i = 0 then d else b i
  have f9 : ∀ (T : Finset ℕ) (g : ℕ → R) (x : R),
      (∏ m ∈ T, (Polynomial.X - Polynomial.C (g m))).eval x = ∏ m ∈ T, (x - g m) := fun T g x => by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have ga : G = 0 := ge N G f (fun i hi j hj hij => by
    simp only [f]; split_ifs
    · omega
    · exact hbd j (r2.mpr ⟨by omega, hj⟩)
    · exact (hbd i (r2.mpr ⟨by omega, hi⟩)).symm
    · exact hbb i (r2.mpr ⟨by omega, hi⟩) j (r2.mpr ⟨by omega, hj⟩) hij) (fun i hi => by
    simp only [G, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_finsetSum, f9]
    by_cases fc : i = 0
    · have fb : f i = d := if_pos fc
      simp only [fb, sub_self, zero_mul, mul_zero, sum_const_zero, add_zero]
      change (Q d * ∏ j ∈ S, Qk j) * P d - ((∏ j ∈ S, Qk j) * P d) * Q d = 0; ring
    · have fa : f i = b i := if_neg fc; have fd : i ∈ S := r2.mpr ⟨by omega, hi⟩
      have f6 : ∏ m ∈ S, (b i - b m) = 0 := prod_eq_zero fd (sub_self _)
      have h1 : (d - b i) * ∏ j ∈ S.erase i, (d - b j) = Q d :=
        mul_prod_erase S (fun m => d - b m) fd
      have h2 : Qk i * ∏ j ∈ S.erase i, Qk j = ∏ j ∈ S, Qk j := mul_prod_erase S Qk fd
      simp only [fa, f6, mul_zero, sub_zero]; rw [sum_eq_single i (fun k _ hki => by
        have g9 : ∏ m ∈ S.erase k, (b i - b m) = 0 :=
          prod_eq_zero (mem_erase.mpr ⟨fun h => hki h.symm, fd⟩) (sub_self _)
        rw [g9, mul_zero, mul_zero]) (fun h => absurd fd h)]
      change (Q d * ∏ j ∈ S, Qk j) * P (b i) +
        ((∏ j ∈ S.erase i, (d - b j)) * (∏ j ∈ S.erase i, Qk j) * P (b i)) * ((b i - d) * Qk i) = 0
      rw [← h1, ← h2]; ring) f5
  have f4 : G.eval c = 0 := by rw [ga, Polynomial.eval_zero]
  simp only [G, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_finsetSum, f9] at f4
  refine pD qK (qK (qK gb ff) hPd) ?_
  have kD : ((Q d * ∏ j ∈ S, Qk j) * P c - ((∏ j ∈ S, Qk j) * P d) * Q c +
      ∑ k ∈ S, ((∏ j ∈ S.erase k, (d - b j)) * (∏ j ∈ S.erase k, Qk j) * P (b k)) *
        ((c - d) * ∏ m ∈ S.erase k, (c - b m))) * (Q d * P d) = 0 := by
    rw [f4, zero_mul]
  rw [add_mul, sub_mul, sum_mul, show ∑ k ∈ S,
      ((∏ j ∈ S.erase k, (d - b j)) * (∏ j ∈ S.erase k, Qk j) * P (b k)) *
      ((c - d) * ∏ m ∈ S.erase k, (c - b m)) * (Q d * P d) =
      -(∑ k ∈ S, (Q d * (∏ j ∈ S, Qk j) * P d) * (Q c * P d * tk k)) by
    rw [← sum_neg_distrib]; refine r4 fun k hk => ?_
    have h1 : (d - b k) * ∏ j ∈ S.erase k, (d - b j) = Q d := mul_prod_erase S (fun m => d - b m) hk
    have h2 : Qk k * ∏ j ∈ S.erase k, Qk j = ∏ j ∈ S, Qk j := mul_prod_erase S Qk hk
    have h3 : (c - b k) * ∏ m ∈ S.erase k, (c - b m) = Q c := mul_prod_erase S (fun m => c - b m) hk
    calc ((∏ j ∈ S.erase k, (d - b j)) * (∏ j ∈ S.erase k, Qk j) * P (b k)) *
          ((c - d) * ∏ m ∈ S.erase k, (c - b m)) * (Q d * P d)
        = ((∏ j ∈ S.erase k, (d - b j)) * (∏ j ∈ S.erase k, Qk j) *
            (∏ m ∈ S.erase k, (c - b m)) * P d) *
          (tk k * ((b k - d) * (c - b k) * P d * Qk k)) := by
            dsimp only [P, Q, Qk] at htk ⊢; rw [htk k hk]; ring
      _ = -((Q d * (∏ j ∈ S, Qk j) * P d) * (Q c * P d * tk k)) := by
          rw [← h1, ← h2, ← h3]; ring] at kD
  refine sub_eq_zero.mp ?_; rw [show (Q d * (∏ j ∈ S, Qk j) * P d) * (P c * Q d) -
      (Q d * (∏ j ∈ S, Qk j) * P d) * (Q c * P d * (1 + ∑ k ∈ S, tk k)) =
      (Q d * ∏ j ∈ S, Qk j) * P c * (Q d * P d) - (∏ j ∈ S, Qk j) * P d * Q c * (Q d * P d) +
      -(∑ k ∈ S, (Q d * (∏ j ∈ S, Qk j) * P d) * (Q c * P d * tk k)) by
    rw [mul_add, mul_one, mul_add, mul_sum, mul_sum]; ring]; exact kD
private theorem w0 : ∀ d ≥ 1, (1 + sH ^ d : PS) * qA (-1) d = 1 := fun d hd => by
  simpa only [t2, t1, neg_mul, one_mul, sub_neg_eq_add] using pk (-1) hd
private theorem w6 : ∀ d ≥ 1, (1 - sH ^ d : PS) * qA 1 d = 1 := fun d hd => by
  simpa only [t1, one_mul] using pk 1 hd
private theorem w7 : ∀ d ≥ 1, (1 + sH ^ d : PS) ≠ 0 := fun d hd h => by
  have hc := congr_arg (sZ 0) h
  simp only [vT, vP, ↓reduceIte, vN, show 0 ≠ d by omega, add_zero,
    vU, one_ne_zero] at hc
private theorem w9 : ∀ d : ℕ, (sH ^ d) ≠ 0 := fun d h => by
  have hc := congr_arg (sZ d) h; simp only [vN, ↓reduceIte, vU, one_ne_zero] at hc
private theorem wA : ∀ n : ℕ, (-1 : PS) ^ n ≠ 0 := fun n => by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => rw [pow_succ]; exact qK ih (neg_ne_zero.mpr one_ne_zero)
private theorem wB {R : Type} [CommRing R] :
    ∀ (M k : ℕ) (f : ℕ → R), k ≤ M → (∏ m ∈ rI 1 M, f (k + m)) * (∏ j ∈ rI 1 k, f j) =
    (∏ m ∈ rI 1 M, f m) * (∏ j ∈ rI 1 k, f (M + j)) := fun M k f hk => by
  induction k with
  | zero => simp only [rL (rX), prod_empty, mul_one, zero_add]
  | succ k ih =>
    have h1 : (∏ m ∈ rI 1 M, f (k + 1 + m)) * f (k + 1) =
        (∏ m ∈ rI 1 M, f (k + m)) * f (M + (k + 1)) := by
      clear ih hk; induction M with
      | zero => simp only [rL (rX), prod_empty, one_mul, zero_add]
      | succ M ihm =>
        rw [rH (by omega), rH (by omega), mul_right_comm, ihm,
          show k + 1 + (M + 1) = M + 1 + (k + 1) by omega, show k + (M + 1) = M + (k + 1) by omega]
    rw [rH (by omega), rH (by omega), ← mul_assoc,
      mul_right_comm _ _ (f (k + 1)), h1, mul_right_comm, ih (by omega), mul_assoc]
private theorem wC {R : Type} [CommRing R] : ∀ (M k : ℕ) (f : ℕ → R), k ≤ M →
    (∏ j ∈ rI 1 (M - k), f j) * (∏ j ∈ rI 1 k, f (M + 1 - j)) = ∏ m ∈ rI 1 M, f m := by
  intro M k f hk; induction k with
  | zero => simp only [rL (rX), prod_empty, mul_one, Nat.sub_zero]
  | succ k ih =>
    rw [rH (by omega), ← mul_assoc, ← ih (by omega),
      show M - k = M - (k + 1) + 1 by omega, rH (by omega),
      show M - (k + 1) + 1 = M + 1 - (k + 1) by omega]; ring
private theorem wD {R : Type} [CommRing R] : ∀ (N k : ℕ) (g : ℕ → R), k ∈ rI 1 N →
    ∏ m ∈ rI 1 N, g m = (∏ m ∈ rI 1 k, g m) * ∏ m ∈ rI (k + 1) N, g m := fun N k g hk => by
  have := (r2.mp hk).2
  rw [show rI 1 N = rI 1 k ∪ rI (k + 1) N by ext m; simp only [mem_union, r2]; omega,
    prod_union (disjoint_left.mpr fun m a b => by simp only [r2] at a b; omega)]
private theorem wE {R : Type} [CommRing R] : ∀ (N k : ℕ) (g : ℕ → R), k ∈ rI 1 N →
    ∏ m ∈ (rI 1 N).erase k, g m = (∏ m ∈ rI 1 (k - 1), g m) * ∏ m ∈ rI (k + 1) N, g m :=
  fun N k g hk => by
    have := r2.mp hk; rw [show (rI 1 N).erase k = rI 1 (k - 1) ∪ rI (k + 1) N by
      ext m; simp only [mem_union, mem_erase, r2]; omega,
      prod_union (disjoint_left.mpr fun m a b => by simp only [r2] at a b; omega)]
private theorem wF {R : Type} [CommRing R] : ∀ (k : ℕ) (g : ℕ → R), ∏ m ∈ rI 1 k,
  g (k + 1 - m) = ∏ j ∈ rI 1 k, g j :=
  fun k g => prod_bij (fun m _ => k + 1 - m)
    (fun m hm => r2.mpr ⟨by have := r2.mp hm; omega, by have := r2.mp hm; omega⟩)
    (fun _ a _ b _ => by have := r2.mp a; have := r2.mp b; omega)
    (fun j hj => ⟨k + 1 - j, r2.mpr ⟨by have := r2.mp hj; omega,
      by have := r2.mp hj; omega⟩, by have := r2.mp hj; omega⟩) (fun _ _ => rfl)
private theorem wG {R : Type} [CommRing R] : ∀ (N k : ℕ) (g : ℕ → R), k ≤ N →
    ∏ m ∈ rI (k + 1) N, g (m - k) = ∏ j ∈ rI 1 (N - k), g j := fun N k g hk =>
  prod_bij (fun m _ => m - k)
    (fun m hm => r2.mpr ⟨by have := r2.mp hm; omega, by have := r2.mp hm; omega⟩)
    (fun _ a _ b _ => by have := r2.mp a; have := r2.mp b; omega)
    (fun j hj => ⟨j + k, r2.mpr ⟨by have := r2.mp hj; omega,
      by have := r2.mp hj; omega⟩, by omega⟩) (fun _ _ => rfl)
private theorem wH {R : Type} [CommRing R] : ∀ (N : ℕ) (f : ℕ → R),
    (∏ m ∈ rI 1 N, f (2 * m - 1)) * (∏ m ∈ rI 1 N, f (2 * m)) = ∏ m ∈ rI 1 (2 * N), f m := by
  intro N f; induction N with
  | zero => simp only [Nat.mul_zero, rL (rX), prod_empty, mul_one]
  | succ N ih =>
    have ga : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
    rw [rH (by omega), rH (by omega), ga,
      show 2 * (N + 1) = 2 * N + 1 + 1 by omega, rH (by omega),
      rH (by omega), ← ih]; ring
private theorem v9 {R : Type} [CommRing R]
    (s0 s1 s2 s3 x0 x1 x2 x3 x4 x5 x6 i1 i4 i2 q0 b1 b2 fe0 fe2 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      p12 s2' p13 p14 : R)
    (hs : -(s0 * s1 * s2 * s3 * s3) = s3 * s2')
    (hx : x0 * x1 * x1 * x2 * x3 = x4 * x5 * x6)
    (hgh : i1 * i4 * q0 * b1 ^ 2 * fe0 ^ 2 = 4 * i2 * fe0 * fe2)
    (hgm : p1 ^ 2 * p2 = p3 * p4 * p5 * p6)
    (hgk : p7 * (p8 * fe0) * (p9 * p10) = p11 ^ 2 * p12)
    (hgq : p6 * p12 * (p13 * p14) = 1) :
    i1 * (i4 * s0 * x0 * q0 * (p2 * p10 * p13 * p14)) *
      (-(s3 * x1 * fe0 ^ 2) * (s3 * x1 * b1 ^ 2) * (b2 * x2 * p1 ^ 2) *
        (s1 * s2 * x3 * p7 * p8 * p9)) =
    fe2 * (s3 * 4 * x4) * (s2' * x5 * p11 ^ 2) * (i2 * b2 * x6 * p3 * p4 * p5) := by
  trans (-(s0 * s1 * s2 * s3 * s3)) * (x0 * x1 * x1 * x2 * x3) *
      (i1 * i4 * q0 * b1 ^ 2 * fe0 ^ 2) * (p1 ^ 2 * p2) *
      (b2 * p7 * p8 * p9 * p10 * p13 * p14)
  · ring
  trans (s3 * s2') * (x4 * x5 * x6) * (4 * i2 * fe0 * fe2) * (p3 * p4 * p5 * p6) *
      (b2 * p7 * p8 * p9 * p10 * p13 * p14)
  · rw [hs, hx, hgh, hgm]
  trans fe2 * (s3 * 4 * x4) * (s2' * x5) * (p7 * (p8 * fe0) * (p9 * p10)) *
      (i2 * b2 * x6 * p3 * p4 * p5) * (p6 * (p13 * p14))
  · ring
  trans fe2 * (s3 * 4 * x4) * (s2' * x5 * p11 ^ 2) * (i2 * b2 * x6 * p3 * p4 * p5) *
      (p6 * p12 * (p13 * p14))
  · rw [hgk]; ring
  · rw [hgq, mul_one]
private theorem u9 {R : Type} [CommRing R] (X sg : R) (N o k : ℕ) (ho : o = 0 ∨ o = 1)
    (hk : k ∈ rI 1 N) (a b : ℕ → R) :
    let s := o + 1; let fo (j : ℕ) : R := 1 + X ^ (if o = 1 then 2 * j - 1 else j)
    (∀ k ∈ rI 1 N, ∀ m ∈ rI 1 N, b k - a m =
      -sg * X ^ (if m ≤ k then s * N - s * k else s * N + o - s * m) * fo (k + m) *
      (if o = 0 ∧ m = k then Int.castRingHom R 2 else
        fo (if m ≤ k then k + o - m else m - k))) →
    (if o = 1 then (1 : R) else fo k) * ∏ m ∈ rI 1 N, (b k - a m) =
      (if o = 1 then (1 : R) else Int.castRingHom R 2) * (-sg) ^ N *
      X ^ (k * (s * N - s * k) + ∑ m ∈ rI (k + 1) N, (s * N + o - s * m)) *
      (∏ m ∈ rI 1 N, fo (k + m)) * (∏ j ∈ rI 1 k, fo j) * (∏ j ∈ rI 1 (N - k), fo j) := by
  intro s fo ff; let C := Int.castRingHom R; have ⟨hk1, fJ⟩ := r2.mp hk
  have fh : (rI 1 N).card = N := by rw [rO]; omega
  have k3 := @wD R _; have fT := @wF R _; have fV := @wG R _
  rw [prod_congr rfl fun m hm => ff k hk m hm]
  simp only [rB, prod_const, fh, prod_pow_eq_pow_sum]
  have fB : ∑ m ∈ rI 1 N, (if m ≤ k then s * N - s * k else s * N + o - s * m) =
      k * (s * N - s * k) + ∑ m ∈ rI (k + 1) N, (s * N + o - s * m) := by
    rw [show rI 1 N = rI 1 k ∪ rI (k + 1) N by
        ext m; simp only [mem_union, r2]; omega,
      sum_union (disjoint_left.mpr fun m a b => by simp only [r2] at a b; omega),
      r4 fun m hm => if_pos (r2.mp hm).2,
      r4 fun m hm => if_neg (by have := r2.mp hm; omega),
      sum_const, rO, vE, smul_eq_mul]
  rw [k3 N k (fun m => if o = 0 ∧ m = k then C 2 else
    fo (if m ≤ k then k + o - m else m - k)) hk]
  have jA : ∏ m ∈ rI (k + 1) N,
      (if o = 0 ∧ m = k then (C 2 : R) else fo (if m ≤ k then k + o - m else m - k)) =
      ∏ j ∈ rI 1 (N - k), fo j := by
    rw [prod_congr rfl fun m hm => by
      have := r2.mp hm; rw [if_neg (by omega), if_neg (by omega)]]
    exact fV N k fo fJ
  have j2 : (if o = 1 then (1 : R) else fo k) * ∏ m ∈ rI 1 k,
      (if o = 0 ∧ m = k then (C 2 : R) else fo (if m ≤ k then k + o - m else m - k)) =
      (if o = 1 then (1 : R) else C 2) * ∏ j ∈ rI 1 k, fo j := by
    rcases ho with rfl | rfl
    · simp only [show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, true_and, Nat.add_zero]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [rH (by omega : 1 ≤ k' + 1), if_pos rfl,
        prod_congr rfl fun m hm => by
          have := r2.mp hm; rw [if_neg (by omega), if_pos (by omega)], fT k' fo,
        show fo (k' + 1) * ((∏ j ∈ rI 1 k', fo j) * C 2) =
          C 2 * ((∏ j ∈ rI 1 k', fo j) * fo (k' + 1)) by ring,
        ← rH (by omega : 1 ≤ k' + 1) fo]
    · simp only [↓reduceIte, show (1 : ℕ) ≠ 0 from y9 rfl, false_and, one_mul]
      rw [prod_congr rfl fun m hm => congr_arg fo (if_pos (r2.mp hm).2)]; exact fT k fo
  rw [fB, jA]
  refine Eq.trans (b := (-sg) ^ N * X ^ (k * (s * N - s * k) +
      ∑ m ∈ rI (k + 1) N, (s * N + o - s * m)) * (∏ m ∈ rI 1 N, fo (k + m)) *
      ((if o = 1 then (1 : R) else fo k) * ∏ m ∈ rI 1 k, if o = 0 ∧ m = k then C 2 else
        fo (if m ≤ k then k + o - m else m - k)) * ∏ j ∈ rI 1 (N - k), fo j) (by ring) ?_
  rw [j2]; ring
private theorem uA {R : Type} [CommRing R] (X sg : R) (N o k : ℕ) (hk : k ∈ rI 1 N)
    (b : ℕ → R) : let s := o + 1; let fe (j : ℕ) : R := 1 - X ^ (if o = 1 then 2 * j else j)
    (∀ k ∈ rI 1 N, ∀ m ∈ rI 1 N, k ≠ m → b k - b m =
      (if m < k then -sg * X ^ (s * N - s * k) else sg * X ^ (s * N - s * m)) *
      fe (k + m) * fe (if m < k then k - m else m - k)) →
    fe (k + k) * ∏ m ∈ (rI 1 N).erase k, (b k - b m) = (-sg) ^ (k - 1) * sg ^ (N - k) *
      X ^ ((k - 1) * (s * N - s * k) + ∑ m ∈ rI (k + 1) N, (s * N - s * m)) *
      (∏ m ∈ rI 1 N, fe (k + m)) * (∏ j ∈ rI 1 (k - 1), fe j) *
      (∏ j ∈ rI 1 (N - k), fe j) := by
  intro s fe fg; have ⟨hk1, fJ⟩ := r2.mp hk
  have fz := @wE R _; have fT := @wF R _; have fV := @wG R _
  rw [prod_congr rfl fun m hm =>
    fg k hk m (mem_of_mem_erase hm) (ne_of_mem_erase hm).symm]
  simp only [rB, fz N k _ hk]
  have fF : fe (k + k) * ((∏ m ∈ rI 1 (k - 1), fe (k + m)) *
      ∏ m ∈ rI (k + 1) N, fe (k + m)) = ∏ m ∈ rI 1 N, fe (k + m) := by
    rw [← fz N k (fun m => fe (k + m)) hk]
    exact mul_prod_erase (rI 1 N) (fun m => fe (k + m)) hk
  have gf : ∏ m ∈ rI 1 (k - 1),
      (if m < k then -sg * X ^ (s * N - s * k) else sg * X ^ (s * N - s * m)) =
      (-sg) ^ (k - 1) * X ^ ((k - 1) * (s * N - s * k)) := by
    rw [prod_congr rfl fun m hm => if_pos (by have := r2.mp hm; omega), prod_const,
      show (rI 1 (k - 1)).card = k - 1 by rw [rO]; omega, mul_pow, ← pow_mul,
      mul_comm (s * N - s * k)]
  have gg : ∏ m ∈ rI (k + 1) N,
      (if m < k then -sg * X ^ (s * N - s * k) else sg * X ^ (s * N - s * m)) =
      sg ^ (N - k) * X ^ ∑ m ∈ rI (k + 1) N, (s * N - s * m) := by
    rw [prod_congr rfl fun m hm => if_neg (by have := r2.mp hm; omega),
      rB, prod_const,
      show (rI (k + 1) N).card = N - k by rw [rO]; omega, prod_pow_eq_pow_sum]
  have hr1 : ∏ m ∈ rI 1 (k - 1), fe (if m < k then k - m else m - k) =
      ∏ j ∈ rI 1 (k - 1), fe j := by
    rw [prod_congr rfl fun m hm => congr_arg fe (if_pos (by have := r2.mp hm; omega))]
    simpa only [show k - 1 + 1 = k by omega] using fT (k - 1) fe
  have fS : ∏ m ∈ rI (k + 1) N, fe (if m < k then k - m else m - k) =
      ∏ j ∈ rI 1 (N - k), fe j := by
    rw [prod_congr rfl fun m hm => congr_arg fe (if_neg (by have := r2.mp hm; omega))]
    exact fV N k fe fJ
  rw [gf, gg, hr1, fS, pow_add, ← fF]; ring
private theorem wI {R : Type} [CommRing R] [Nontrivial R]
    (qK : ∀ {A B : R}, A ≠ 0 → B ≠ 0 → A * B ≠ 0) (X : R) (qA : ℤ → ℕ → R)
    (f6 : ∀ d ≥ 1, (1 + X ^ d) * qA (-1) d = 1) (g9 : ∀ d ≥ 1, (1 - X ^ d) * qA 1 d = 1)
    (f7 : ∀ d ≥ 1, 1 + X ^ d ≠ 0) (f5 : ∀ d ≥ 1, 1 - X ^ d ≠ 0)
    (jW : ∀ d : ℕ, X ^ d ≠ 0) (fL : ∀ n : ℕ, (-1 : R) ^ n ≠ 0)
    (o : ℕ) (ho : o = 0 ∨ o = 1) (N : ℕ) :
    let eo : ℕ → ℕ := fun j => if o = 1 then 2 * j - 1 else j
    let ee : ℕ → ℕ := fun j => if o = 1 then 2 * j else j
    (∏ m ∈ rI 1 N, (1 - X ^ eo m) * (1 - X ^ ee m) * qA (-1) (eo m) * qA (-1) (ee m)) ^ 2 =
    1 + ∑ k ∈ rI 1 N, Int.castRingHom R ((if o = 1 then 4 else 8) * (-1 : ℤ) ^ k) * X ^ k *
      (if o = 1 then qA (-1) (2 * k) else qA (-1) k ^ 2) *
      ∏ j ∈ rI 1 k, (1 + X ^ eo (N + j)) * (1 - X ^ ee (N + 1 - j)) *
        qA (-1) (eo (N + 1 - j)) * qA 1 (ee (N + j)) := by
  let C := Int.castRingHom R
  have fR := @wB R _; have fQ := @wC R _; have k3 := @wD R _
  have fz := @wE R _; have fT := @wF R _; have fV := @wG R _
  have jZ : ∀ (e u : ℕ) (sg : R), e + u = e + u →
      sg * C 2 * (X ^ e * X ^ u) - sg * X ^ e * (1 + (X ^ u) ^ 2) = -sg * X ^ e * (1 - X ^ u) ^ 2 ∧
      sg * C 2 * (X ^ e * X ^ u) + sg * X ^ e * (1 + (X ^ u) ^ 2) = sg * X ^ e * (1 + X ^ u) ^ 2 :=
    fun _ _ _ _ => by simp only [map_ofNat]; exact ⟨by ring, by ring⟩
  have fs : ∀ (e d v : ℕ) (u : R),
      u * X ^ e * (1 + X ^ (d + d + v)) - u * (X ^ e * X ^ d) * (1 + X ^ v) =
        u * X ^ e * (1 - X ^ (d + v)) * (1 - X ^ d) ∧
      u * X ^ e * (1 + X ^ (d + d + v)) + u * (X ^ e * X ^ d) * (1 + X ^ v) =
        u * X ^ e * (1 + X ^ (d + v)) * (1 + X ^ d) := fun _ _ _ _ => by
    simp only [pow_add]; exact ⟨by ring, by ring⟩
  let s := o + 1; let eo : ℕ → ℕ := fun j => if o = 1 then 2 * j - 1 else j
  let ee : ℕ → ℕ := fun j => if o = 1 then 2 * j else j; let fo : ℕ → R := fun j => 1 + X ^ eo j
  let fe : ℕ → R := fun j => 1 - X ^ ee j; let sg : R := if o = 1 then 1 else -1
  obtain ⟨a, ha⟩ : ∃ a : ℕ → R, a = fun m =>
    sg * X ^ (s * N + o - s * m) * (1 + X ^ (2 * eo m)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → R, b = fun m =>
    -sg * X ^ (s * N - s * m) * (1 + X ^ (2 * ee m)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : R, c = sg * C 2 * X ^ (s * N) := ⟨_, rfl⟩
  obtain ⟨d, hd0⟩ : ∃ d : R, d = -(sg * C 2 * X ^ (s * N)) := ⟨_, rfl⟩
  obtain ⟨tk, htk⟩ : ∃ tk : ℕ → R, tk = fun k => C ((if o = 1 then 4 else 8) * (-1 : ℤ) ^ k) *
    X ^ k * (if o = 1 then qA (-1) (2 * k) else qA (-1) k ^ 2) *
    ∏ j ∈ rI 1 k, fo (N + j) * fe (N + 1 - j) *
      qA (-1) (eo (N + 1 - j)) * qA 1 (ee (N + j)) := ⟨_, rfl⟩
  have fx : ∀ m ∈ rI 1 N, (s * N + o - s * m) + eo m = s * N := fun m hm => by
    have := r2.mp hm; rcases ho with rfl | rfl
    · change (1 * N + 0 - 1 * m) + m = 1 * N; omega
    · change (2 * N + 1 - 2 * m) + (2 * m - 1) = 2 * N; omega
  have fv : ∀ m ∈ rI 1 N, (s * N - s * m) + ee m = s * N := fun m hm => by
    have := r2.mp hm; rcases ho with rfl | rfl
    · change (1 * N - 1 * m) + m = 1 * N; omega
    · change (2 * N - 2 * m) + 2 * m = 2 * N; omega
  have fk : ∀ m ∈ rI 1 N, c - a m = -sg * X ^ (s * N + o - s * m) * (1 - X ^ eo m) ^ 2 :=
    fun m hm => by
      simpa only [hc, ha, ← pow_add, fx m hm, pow_mul'] using
        (jZ (s * N + o - s * m) (eo m) sg rfl).1
  have fm : ∀ m ∈ rI 1 N, c - b m = sg * X ^ (s * N - s * m) * (1 + X ^ ee m) ^ 2 :=
    fun m hm => by
      simpa only [hc, hb, ← pow_add, fv m hm, pow_mul', neg_mul, sub_neg_eq_add] using
        (jZ (s * N - s * m) (ee m) sg rfl).2
  have fq : ∀ m ∈ rI 1 N, d - a m = -sg * X ^ (s * N + o - s * m) * fo m ^ 2 := fun m hm => by
    have := (jZ (s * N + o - s * m) (eo m) (-sg) rfl).2
    simp only [hd0, ha, fo, ← pow_add, fx m hm, pow_mul'] at this ⊢; rw [← this]; ring
  have fr : ∀ m ∈ rI 1 N, d - b m = sg * X ^ (s * N - s * m) * fe m ^ 2 := fun m hm => by
    have := (jZ (s * N - s * m) (ee m) sg rfl).1
    simp only [hd0, hb, fe, ← pow_add, fv m hm, pow_mul'] at this ⊢
    rw [show -(sg * C 2 * (X ^ N) ^ s) - -sg * X ^ (s * N - s * m) * (1 + (X ^ ee m) ^ 2) =
      -(sg * C 2 * (X ^ N) ^ s - sg * X ^ (s * N - s * m) * (1 + (X ^ ee m) ^ 2)) by ring, this]
    ring
  have fg : ∀ k ∈ rI 1 N, ∀ m ∈ rI 1 N, k ≠ m → b k - b m =
      (if m < k then -sg * X ^ (s * N - s * k) else sg * X ^ (s * N - s * m)) *
        fe (k + m) * fe (if m < k then k - m else m - k) := fun k hk m hm hkm => by
    have := r2.mp hk; have := r2.mp hm; by_cases j8 : m < k
    · have h1 : s * N - s * k + ee (k - m) = s * N - s * m ∧
          ee (k - m) + ee (k - m) + 2 * ee m = 2 * ee k ∧ ee (k - m) + 2 * ee m = ee (k + m) := by
        rcases ho with rfl | rfl
        · simp only [s, ee, show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, zero_add, one_mul]; omega
        · dsimp only [s, ee]; simp only [↓reduceIte]; omega
      have hd := (fs (s * N - s * k) (ee (k - m)) (2 * ee m) (-sg)).1
      rw [if_pos j8, if_pos j8]; simp only [hb, fe, ← pow_add, h1.1, h1.2.1, h1.2.2] at hd ⊢
      exact hd
    · have h1 : s * N - s * m + ee (m - k) = s * N - s * k ∧
          ee (m - k) + ee (m - k) + 2 * ee k = 2 * ee m ∧ ee (m - k) + 2 * ee k = ee (k + m) := by
        rcases ho with rfl | rfl
        · simp only [s, ee, show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, zero_add, one_mul]; omega
        · dsimp only [s, ee]; simp only [↓reduceIte]; omega
      have hd := (fs (s * N - s * m) (ee (m - k)) (2 * ee k) sg).1
      rw [if_neg j8, if_neg j8]; simp only [hb, fe, ← pow_add, h1.1, h1.2.1, h1.2.2] at hd ⊢
      rw [← hd]; ring
  have ff : ∀ k ∈ rI 1 N, ∀ m ∈ rI 1 N, b k - a m =
      -sg * X ^ (if m ≤ k then s * N - s * k else s * N + o - s * m) * fo (k + m) *
        (if o = 0 ∧ m = k then C 2 else fo (if m ≤ k then k + o - m else m - k)) :=
    fun k hk m hm => by
      have := r2.mp hk; have := r2.mp hm; by_cases hle : m ≤ k
      · rw [if_pos hle, if_pos hle]; by_cases hmk : o = 0 ∧ m = k
        · rw [if_pos hmk]; rcases hmk with ⟨rfl, rfl⟩
          simp only [ha, hb, fo, eo, ee, s, show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, map_ofNat,
            (Nat.two_mul m).symm, add_zero]; ring
        · rw [if_neg hmk]; have h1 : s * N - s * k + eo (k + o - m) = s * N + o - s * m ∧
              eo (k + o - m) + eo (k + o - m) + 2 * eo m = 2 * ee k ∧
              eo (k + o - m) + 2 * eo m = eo (k + m) := by
            rcases ho with rfl | rfl
            · simp only [s, eo, ee, show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, zero_add, one_mul]
              omega
            · dsimp only [s, eo, ee]; simp only [↓reduceIte]; omega
          have hd := (fs (s * N - s * k) (eo (k + o - m)) (2 * eo m) (-sg)).2
          simp only [ha, hb, fo, ← pow_add, h1.1, h1.2.1, h1.2.2] at hd ⊢; rw [← hd]; ring
      · rw [if_neg hle, if_neg (by omega), if_neg hle]
        have h1 : s * N + o - s * m + eo (m - k) = s * N - s * k ∧
            eo (m - k) + eo (m - k) + 2 * ee k = 2 * eo m ∧
            eo (m - k) + 2 * ee k = eo (k + m) := by
          rcases ho with rfl | rfl
          · simp only [s, eo, ee, show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, zero_add, one_mul]
            omega
          · dsimp only [s, eo, ee]; simp only [↓reduceIte]; omega
        have hd := (fs (s * N + o - s * m) (eo (m - k)) (2 * ee k) (-sg)).2
        simp only [ha, hb, fo, ← pow_add, h1.1, h1.2.1, h1.2.2] at hd ⊢; rw [← hd]; ring
  have fh : (rI 1 N).card = N := by rw [rO]; omega
  have fX : ∀ n : ℕ, sg ^ n ≠ 0 := fun n => by
    rcases ho with rfl | rfl <;> simp only [sg, show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, one_pow]
    · exact fL n
    · exact one_ne_zero
  have k5 : ∀ n : ℕ, (-sg) ^ n ≠ 0 := fun n => by
    rcases ho with rfl | rfl <;>
      simp only [sg, show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, neg_neg, one_pow]
    · exact one_ne_zero
    · exact fL n
  have fy : ∀ j ≥ 1, 1 ≤ eo j := fun j hj => by
    rcases ho with rfl | rfl <;> (dsimp only [eo]; split_ifs <;> omega)
  have jU : ∀ j ≥ 1, 1 ≤ ee j := fun j hj => by
    rcases ho with rfl | rfl <;> (dsimp only [ee]; split_ifs <;> omega)
  have hPd : ∏ m ∈ rI 1 N, (d - a m) =
      (-sg) ^ N * X ^ (∑ m ∈ rI 1 N, (s * N + o - s * m)) * (∏ m ∈ rI 1 N, fo m) ^ 2 := by
    simp only [prod_congr rfl fq, rB, prod_const, fh, prod_pow_eq_pow_sum, prod_pow]
  have gb : ∏ m ∈ rI 1 N, (d - b m) =
      sg ^ N * X ^ (∑ m ∈ rI 1 N, (s * N - s * m)) * (∏ m ∈ rI 1 N, fe m) ^ 2 := by
    simp only [prod_congr rfl fr, rB, prod_const, fh, prod_pow_eq_pow_sum, prod_pow]
  have fa : ∏ m ∈ rI 1 N, (c - a m) = (-sg) ^ N * X ^ (∑ m ∈ rI 1 N, (s * N + o - s * m)) *
      (∏ m ∈ rI 1 N, (1 - X ^ eo m)) ^ 2 := by
    simp only [prod_congr rfl fk, rB, prod_const, fh, prod_pow_eq_pow_sum, prod_pow]
  have fb : ∏ m ∈ rI 1 N, (c - b m) = sg ^ N * X ^ (∑ m ∈ rI 1 N, (s * N - s * m)) *
      (∏ m ∈ rI 1 N, (1 + X ^ ee m)) ^ 2 := by
    simp only [prod_congr rfl fm, rB, prod_const, fh, prod_pow_eq_pow_sum, prod_pow]
  have fM := pw qK N a b c d tk
    (by
      rw [hPd, sq]; have hp := pB qK (S := rI 1 N) fun m hm => f7 _ (fy m (r2.mp hm).1)
      exact qK (qK (k5 N) (jW _)) (qK hp hp))
    (fun k hk h => absurd (sub_eq_zero.mpr h) (by
      rw [fr k hk, sq]; have hf := f5 _ (jU k (r2.mp hk).1)
      exact qK (qK (by simpa only [pow_one] using fX 1) (jW _))
        (qK hf hf)))
    (fun k hk m hm hkm h => absurd (sub_eq_zero.mpr h) (by
      rw [fg k hk m hm hkm]; have := r2.mp hk; have := r2.mp hm
      refine qK (qK ?_ (f5 _ (jU _ (by omega))))
        (f5 _ (jU _ (by split_ifs <;> omega)))
      split_ifs
      · exact qK (by simpa only [pow_one] using k5 1) (jW _)
      · exact qK (by simpa only [pow_one] using fX 1) (jW _)))
    (fun k hk => by
      have ⟨hk1, fJ⟩ := r2.mp hk
      have f9 := u9 X sg N o k ho hk a b ff; have fc := uA X sg N o k hk b fg
      have fE : (∏ j ∈ rI 1 (k - 1), fe j) * fe k = ∏ j ∈ rI 1 k, fe j := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact (rH (by omega : 1 ≤ k' + 1) fe).symm
      have fC : fe (k + k) = fe k * (1 + X ^ ee k) := by
        simp only [fe, ee]; rcases ho with rfl | rfl <;>
          simp only [show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte]
        · rw [pow_add]; ring
        · rw [show 2 * (k + k) = 2 * k + 2 * k by omega, pow_add]; ring
      have gq : (∏ j ∈ rI 1 k, fo (N + 1 - j)) * (∏ j ∈ rI 1 k, fe (N + j)) *
          ((∏ j ∈ rI 1 k, qA (-1) (eo (N + 1 - j))) * ∏ j ∈ rI 1 k, qA 1 (ee (N + j))) = 1 := by
        simp only [← rB]; refine prod_eq_one fun j hj => ?_; have := r2.mp hj
        rw [show fo (N + 1 - j) * fe (N + j) * (qA (-1) (eo (N + 1 - j)) * qA 1 (ee (N + j))) =
            (fo (N + 1 - j) * qA (-1) (eo (N + 1 - j))) * (fe (N + j) * qA 1 (ee (N + j))) by ring,
          f6 _ (fy _ (by omega)), g9 _ (jU _ (by omega)), one_mul]
      have hV : k + (s * N - s * k) + (s * N - s * k) + (∑ m ∈ rI 1 N, (s * N + o - s * m)) +
          ((k - 1) * (s * N - s * k) + ∑ m ∈ rI (k + 1) N, (s * N - s * m)) =
          s * N + (∑ m ∈ rI 1 N, (s * N - s * m)) +
          (k * (s * N - s * k) + ∑ m ∈ rI (k + 1) N, (s * N + o - s * m)) := by
        have fZ : rI 1 N = rI 1 k ∪ rI (k + 1) N := by
          ext m; simp only [mem_union, r2]; omega
        have fu : Disjoint (rI 1 k) (rI (k + 1) N) := disjoint_left.mpr fun m a b => by
          have := r2.mp a; have := r2.mp b; omega
        have ft : ∑ m ∈ rI 1 k, (s * N + o - s * m) =
            (∑ m ∈ rI 1 k, (s * N - s * m)) + o * k := by
          rw [r4 fun m hm => show s * N + o - s * m = (s * N - s * m) + o by
            have := r2.mp hm; simp only [s]; rcases ho with rfl | rfl <;> omega,
            sum_add_distrib, sum_const, rO, vE, smul_eq_mul, mul_comm k o]
        have hkm : (k - 1) * (s * N - s * k) + (s * N - s * k) = k * (s * N - s * k) := by
          cases k with | zero => omega | succ k => simp only [vE, succ_mul]
        rw [fZ, sum_union fu, sum_union fu, ft, ← hkm]; simp only [s]; have : k ≤ N := fJ
        rcases ho with rfl | rfl <;> omega
      have hfo : (if o = 1 then (1 : R) else fo k) ≠ 0 := by
        rcases ho with rfl | rfl
        · rw [if_neg (by omega)]; exact f7 _ (fy k hk1)
        · rw [if_pos rfl]; exact one_ne_zero
      refine pD qK (qK (f5 _ (jU (k + k) (by omega))) hfo) ?_
      rw [show (fe (k + k) * (if o = 1 then 1 else fo k)) *
          (tk k * ((b k - d) * (c - b k) * (∏ m ∈ rI 1 N, (d - a m)) *
            ∏ m ∈ (rI 1 N).erase k, (b k - b m))) =
          (if o = 1 then 1 else fo k) * tk k * ((b k - d) * (c - b k) *
            (∏ m ∈ rI 1 N, (d - a m)) * (fe (k + k) * ∏ m ∈ (rI 1 N).erase k, (b k - b m)))
          by ring, show (fe (k + k) * (if o = 1 then 1 else fo k)) *
          ((c - d) * (∏ m ∈ rI 1 N, (d - b m)) * ∏ m ∈ rI 1 N, (b k - a m)) =
          fe (k + k) * (c - d) * (∏ m ∈ rI 1 N, (d - b m)) *
            ((if o = 1 then 1 else fo k) * ∏ m ∈ rI 1 N, (b k - a m)) by ring,
        fc, f9, show b k - d = -(d - b k) by ring, fr k hk, fm k hk, hPd, gb,
        show c - d = sg * C 4 * X ^ (s * N) by simp only [hc, hd0, map_ofNat]; ring]
      have fW : (-1 : R) ^ k * (-sg) ^ (k - 1) * sg ^ (N - k) * sg * sg = -sg ^ (N + 1) := by
        rcases ho with rfl | rfl <;>
          simp only [sg, show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, neg_neg, one_pow, mul_one]
        · rw [pow_succ, ← pow_add, show k + (N - k) = N by omega]; ring
        · cases k with
          | zero => omega
          | succ k => rw [vE, pow_succ, mul_right_comm, ← mul_pow, neg_mul_neg,
              one_mul, one_pow, one_mul]
      have gh : (if o = 1 then (1 : R) else fo k) * (if o = 1 then 4 else 8) *
          (if o = 1 then qA (-1) (2 * k) else qA (-1) k ^ 2) *
          (1 + X ^ ee k) ^ 2 * fe k ^ 2 = 4 * (if o = 1 then 1 else 2) * fe k * fe (k + k) := by
        rw [fC]; rcases ho with rfl | rfl <;>
          simp only [show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, fo, eo, ee]
        · rw [show (1 + X ^ k : R) * 8 * qA (-1) k ^ 2 * (1 + X ^ k) ^ 2 * fe k ^ 2 =
            4 * 2 * ((1 + X ^ k) * qA (-1) k) ^ 2 * fe k * (fe k * (1 + X ^ k)) by ring,
            f6 k hk1, one_pow, mul_one]
        · rw [show (1 : R) * 4 * qA (-1) (2 * k) * (1 + X ^ (2 * k)) ^ 2 * fe k ^ 2 =
            4 * 1 * ((1 + X ^ (2 * k)) * qA (-1) (2 * k)) * fe k *
              (fe k * (1 + X ^ (2 * k))) by ring, f6 (2 * k) (by omega), mul_one]
      have gm : (∏ m ∈ rI 1 N, fo m) ^ 2 * ∏ j ∈ rI 1 k, fo (N + j) =
          (∏ m ∈ rI 1 N, fo (k + m)) * (∏ j ∈ rI 1 k, fo j) *
          (∏ j ∈ rI 1 (N - k), fo j) * ∏ j ∈ rI 1 k, fo (N + 1 - j) := by
        rw [sq, mul_assoc, fR N k fo fJ, ← fQ N k fo fJ]; ring
      have gk : (∏ m ∈ rI 1 N, fe (k + m)) * ((∏ j ∈ rI 1 (k - 1), fe j) * fe k) *
          ((∏ j ∈ rI 1 (N - k), fe j) * ∏ j ∈ rI 1 k, fe (N + 1 - j)) =
          (∏ m ∈ rI 1 N, fe m) ^ 2 * ∏ j ∈ rI 1 k, fe (N + j) := by
        rw [fE, fR N k fe fJ, fQ N k fe fJ]; ring
      have fd : (X : R) ^ k * X ^ (s * N - s * k) * X ^ (s * N - s * k) *
          X ^ (∑ m ∈ rI 1 N, (s * N + o - s * m)) *
          X ^ ((k - 1) * (s * N - s * k) + ∑ m ∈ rI (k + 1) N, (s * N - s * m)) =
          X ^ (s * N) * X ^ (∑ m ∈ rI 1 N, (s * N - s * m)) *
          X ^ (k * (s * N - s * k) + ∑ m ∈ rI (k + 1) N, (s * N + o - s * m)) := by
        simp only [← pow_add]; exact congr_arg _ hV
      have fW' : -((-1 : R) ^ k * (-sg) ^ (k - 1) * sg ^ (N - k) * sg * sg) = sg * sg ^ N := by
        rw [fW, neg_neg, pow_succ']
      have c48 : C (if o = 1 then (4 : ℤ) else 8) = (if o = 1 then (4 : R) else 8) := by
        rcases ho with rfl | rfl <;> simp only [show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte, map_ofNat]
      simp only [htk, map_mul, map_pow, map_neg, map_one, c48, map_ofNat, rB]
      exact v9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        fW' fd gh gm gk gq)
  rw [fa, gb, fb, hPd] at fM; have fN : (∏ m ∈ rI 1 N, (1 - X ^ eo m) * fe m) ^ 2 =
      (∏ m ∈ rI 1 N, fo m * (1 + X ^ ee m)) ^ 2 * (1 + ∑ k ∈ rI 1 N, tk k) :=
    pD qK (qK (qK (k5 N) (fX N)) (qK (jW (∑ m ∈ rI 1 N, (s * N + o - s * m)))
      (jW (∑ m ∈ rI 1 N, (s * N - s * m))))) (by
        simp only [rB, mul_pow]
        trans (-sg) ^ N * X ^ (∑ m ∈ rI 1 N, (s * N + o - s * m)) *
            (∏ m ∈ rI 1 N, (1 - X ^ eo m)) ^ 2 *
          (sg ^ N * X ^ (∑ m ∈ rI 1 N, (s * N - s * m)) * (∏ m ∈ rI 1 N, fe m) ^ 2)
        · ring
        · rw [fM]; ring)
  have ge : (∏ m ∈ rI 1 N, fo m * (1 + X ^ ee m)) *
      (∏ m ∈ rI 1 N, qA (-1) (eo m) * qA (-1) (ee m)) = 1 := by
    rw [← rB]; refine prod_eq_one fun m hm => ?_; have j9 := (r2.mp hm).1
    rw [show fo m * (1 + X ^ ee m) * (qA (-1) (eo m) * qA (-1) (ee m)) =
        (fo m * qA (-1) (eo m)) * ((1 + X ^ ee m) * qA (-1) (ee m)) by ring,
      f6 _ (fy m j9), f6 _ (jU m j9), one_mul]
  refine Eq.trans (b := (∏ m ∈ rI 1 N, (1 - X ^ eo m) * fe m) ^ 2 *
      (∏ m ∈ rI 1 N, qA (-1) (eo m) * qA (-1) (ee m)) ^ 2) (by simp only [rB, mul_pow]; ring) ?_
  refine Eq.trans (b := ((∏ m ∈ rI 1 N, fo m * (1 + X ^ ee m)) *
      (∏ m ∈ rI 1 N, qA (-1) (eo m) * qA (-1) (ee m))) ^ 2 * (1 + ∑ k ∈ rI 1 N, tk k))
      (by rw [fN]; ring) ?_
  rw [ge, one_pow, one_mul, htk]
private theorem vB {R : Type} [CommRing R] (qK : ∀ {A B : R}, A ≠ 0 → B ≠ 0 → A * B ≠ 0)
    (X : R) (f5 : ∀ d ≥ 1, 1 - X ^ d ≠ 0) (M : ℕ) :
    (∏ j ∈ rI 1 M, (1 - X ^ (2 * j - 1))) * (∏ m ∈ rI 1 M, (1 + X ^ m)) =
      ∏ m ∈ rI (M + 1) (2 * M), (1 - X ^ m) := by
  induction M with
  | zero => simp only [Nat.mul_zero, rL (rX), prod_empty, mul_one]
  | succ M ih =>
    refine pD qK (f5 (M + 1) (by omega)) ?_
    rw [show (1 - X ^ (M + 1)) * ∏ m ∈ rI (M + 1 + 1) (2 * (M + 1)), (1 - X ^ m) =
        (∏ m ∈ rI (M + 1) (2 * M), (1 - X ^ m)) *
        ((1 - X ^ (2 * M + 1)) * (1 - X ^ (2 * M + 2))) by
        rcases M with _ | M
        · simp only [zero_add, mul_zero, mul_one, rM, prod_singleton,
            rL (rX), prod_empty, one_mul]
        · rw [show 2 * (M + 1 + 1) = 2 * M + 3 + 1 by omega, rH (by omega),
            rH (by omega), show rI (M + 1 + 1) (2 * (M + 1)) =
              insert (M + 1 + 1) (rI (M + 1 + 1 + 1) (2 * M + 2)) by
              ext i; simp only [mem_insert, r2]; omega,
            prod_insert (by simp only [r2]; omega)]
          ring, ← ih, rH (by omega), rH (by omega),
      show 2 * (M + 1) - 1 = 2 * M + 1 by omega,
      show (1 - X ^ (2 * M + 2)) = (1 - X ^ (M + 1)) * (1 + X ^ (M + 1)) by
        rw [show 2 * M + 2 = (M + 1) + (M + 1) by omega, pow_add]; ring]; ring
private theorem vC (r : ℕ) :
    (∑ k ∈ (rI 1 r).filter (fun k => 2 * k ∣ r - k), (-1 : ℤ) ^ (k + (r - k) / (2 * k)) =
      ∑ n ∈ (rI 1 r).filter (fun n => 2 * n - 1 ∣ r), (-1 : ℤ) ^ (n + r / (2 * n - 1) - 1)) ∧
    (∑ k ∈ (rI 1 r).filter (fun k => k ∣ r), (-1 : ℤ) ^ (k + r / k - 1) * (r / k : ℤ) =
      ∑ n ∈ (rI 1 r).filter (fun n => n ∣ r), (-1 : ℤ) ^ (n + r / n - 1) * (n : ℤ)) :=
  ⟨sum_bij (fun k _ => (r - k) / (2 * k) + 1)
    (fun k hk => by
      obtain ⟨hI, q, hq⟩ := mem_filter.mp hk; have := r2.mp hI
      rw [hq, mul_div_cancel_left q (by omega)]
      have fU : r = (2 * q + 1) * k := by rw [show (2 * q + 1) * k = k + 2 * k * q by ring]; omega
      exact mem_filter.mpr ⟨r2.mpr ⟨by omega,
        by have := Nat.le_mul_of_pos_right (2 * q + 1) (by omega : 0 < k); omega⟩, k, by
        rwa [show 2 * (q + 1) - 1 = 2 * q + 1 by omega]⟩)
    (fun k1 h1 k2 h2 he => by
      obtain ⟨h1I, q1, hq1⟩ := mem_filter.mp h1; have := r2.mp h1I
      obtain ⟨h2I, q2, hq2⟩ := mem_filter.mp h2; have := r2.mp h2I
      rw [hq1, mul_div_cancel_left q1 (by omega), hq2, mul_div_cancel_left q2 (by omega)] at he
      have : q1 = q2 := by omega
      subst this; refine eq_of_mul_eq_mul_left (by omega : 0 < 2 * q1 + 1) ?_
      have : (2 * q1 + 1) * k1 = k1 + 2 * k1 * q1 := by ring
      have : (2 * q1 + 1) * k2 = k2 + 2 * k2 * q1 := by ring
      omega)
    (fun n hn => by
      obtain ⟨hI, k, hk⟩ := mem_filter.mp hn; have := r2.mp hI
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · simp only [Nat.mul_zero] at hk; omega
        · omega
      have fU : r - k = 2 * k * (n - 1) := by
        rcases n with _ | n
        · omega
        · have : (2 * (n + 1) - 1) * k = k + 2 * k * n := by
            rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring
          rw [vE]; omega
      exact ⟨k, mem_filter.mpr ⟨r2.mpr ⟨hk1,
        hk ▸ Nat.le_mul_of_pos_left k (by omega)⟩, n - 1, fU⟩, by
        rw [fU, mul_div_cancel_left (n - 1) (by omega)]; omega⟩)
    (fun k hk => by
      obtain ⟨hI, q, hq⟩ := mem_filter.mp hk; have := r2.mp hI
      have fU : r = (2 * (q + 1) - 1) * k := by
        rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega,
          show (2 * q + 1) * k = k + 2 * k * q by ring]; omega
      rw [hq, mul_div_cancel_left q (by omega), fU, mul_div_cancel_left k (by omega),
        show q + 1 + k - 1 = k + q by omega]),
  sum_bij (fun k _ => r / k)
    (fun k hk => by
      obtain ⟨hI, q, hq⟩ := mem_filter.mp hk; have := r2.mp hI
      have hq1 : 1 ≤ q := by
        rcases q with _ | q
        · rw [mul_zero] at hq; omega
        · omega
      rw [hq, mul_div_cancel_left q (by omega)]
      exact mem_filter.mpr ⟨r2.mpr ⟨hq1, Nat.le_mul_of_pos_left q (by omega)⟩, k, by ring⟩)
    (fun k1 h1 k2 h2 he => by
      obtain ⟨h1I, q1, hq1⟩ := mem_filter.mp h1; have := r2.mp h1I
      obtain ⟨h2I, q2, hq2⟩ := mem_filter.mp h2; have := r2.mp h2I
      rw [show r / k1 = q1 by rw [hq1, mul_div_cancel_left q1 (by omega)],
        show r / k2 = q2 by rw [hq2, mul_div_cancel_left q2 (by omega)]] at he
      subst he
      have : 1 ≤ q1 := by
        rcases q1 with _ | q1
        · rw [mul_zero] at hq1; omega
        · omega
      exact eq_of_mul_eq_mul_right (by omega) (hq1.symm.trans hq2))
    (fun n hn => by
      obtain ⟨hI, k, hk⟩ := mem_filter.mp hn; have := r2.mp hI
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · rw [mul_zero] at hk; omega
        · omega
      exact ⟨k, mem_filter.mpr ⟨r2.mpr ⟨hk1, hk ▸ Nat.le_mul_of_pos_left k (by omega)⟩, n,
        by rw [hk, mul_comm]⟩, by rw [hk, mul_comm, mul_div_cancel_left n (by omega)]⟩)
    (fun k hk => by
      obtain ⟨hI, q, hq⟩ := mem_filter.mp hk; have := r2.mp hI
      have hq1 : 1 ≤ q := by
        rcases q with _ | q
        · rw [mul_zero] at hq; omega
        · omega
      rw [hq, mul_div_cancel_left q (by omega), mul_div_cancel k (by omega), add_comm,
        Nat.cast_mul, Int.mul_ediv_cancel_left _ (by omega)])⟩
private def uM (r : ℕ) (A B : PS) : Prop := ∀ i ≤ r, sZ i A = sZ i B
private theorem uD (jt : thetaFour = jacobiThetaFourProd) :
    (∀ r M, r ≤ M → uM r thetaFour (∏ m ∈ rI 1 (2 * M), (1 - sH ^ m : PS) * qA (-1) m)) ∧
    (∀ r N k o, 2 * r ≤ N → k ≤ r → (o = 0 ∨ o = 1) →
      uM r (∏ j ∈ rI 1 k, (1 + sH ^ (if o = 1 then 2 * (N + j) - 1 else N + j)) *
        (1 - sH ^ (if o = 1 then 2 * (N + 1 - j) else N + 1 - j)) *
        qA (-1) (if o = 1 then 2 * (N + 1 - j) - 1 else N + 1 - j) *
        qA 1 (if o = 1 then 2 * (N + j) else N + j)) 1) ∧
    (∀ (r N : ℕ) (g : ℕ → PS), r ≤ N →
      ∑ k ∈ rI 1 N, sZ r (sH ^ k * g k) = ∑ k ∈ rI 1 r, sZ r (sH ^ k * g k)) := by
  have f6 := w0; have f5 := w8; have k3 := @wD PS _; have fw := @wH PS _
  let f4 : ℕ → PS → PS → Prop := fun r A B => ∀ i ≤ r, sZ i A = sZ i B
  have hO : ∀ {r : ℕ} {A1 B1 A2 B2 : PS}, f4 r A1 B1 → f4 r A2 B2 →
      f4 r (A1 * A2) (B1 * B2) := fun h1 h2 i hi => by
    rw [vL, vL]; refine r4 fun p hp => ?_
    have := uU.mp hp; rw [h1 p.1 (by omega), h2 p.2 (by omega)]
  have jG : ∀ {r : ℕ} {A B : PS} (e : ℕ), f4 r A B → f4 r (A ^ e) (B ^ e) := by
    intro r A B e h; induction e with
    | zero => intro _ _; rfl
    | succ e ih => simpa only [pow_succ] using hO ih h
  have fP : ∀ (r : ℕ) (T : Finset ℕ) (f : ℕ → PS), (∀ j ∈ T, f4 r (f j) 1) →
      f4 r (∏ j ∈ T, f j) 1 := fun r T f hf => by
    induction T using Finset.induction_on with
    | empty => intro _ _; rfl
    | insert a s ha ih =>
      rw [prod_insert ha, ← mul_one (1 : PS)]
      exact hO (hf a (mem_insert_self a s)) (ih fun j hj => hf j (mem_insert_of_mem hj))
  have f8 : ∀ {r d : ℕ} (s : ℤ), r < d → f4 r (1 - uH s * sH ^ d) 1 := fun s hd i hi => by
    rw [vS, mul_comm (uH s), vW, if_neg (by omega), sub_zero]
  have fG : ∀ {r d : ℕ} (s : ℤ), r < d → f4 r (qA s d) 1 := fun s hd i hi => by
    rw [qA, vK, vP]; rcases i with _ | i
    · simp only [dvd_zero, Nat.zero_div, pow_zero, ↓reduceIte]
    · rw [if_neg (fun h => by have := le_of_dvd (by omega) h; omega), if_neg (by omega)]
  have fA := vB qK sH f5
  have gp : ∀ (r M : ℕ), r ≤ M →
      f4 r thetaFour (∏ m ∈ rI 1 (2 * M), (1 - sH ^ m : PS) * qA (-1) m) := fun r M hrM => by
    let g : ℕ → PS := fun n => (1 - sH ^ (2 * n)) * (1 - sH ^ (2 * n - 1)) ^ 2
    have h1 : f4 r thetaFour (∏ n ∈ rI 1 M, g n) := fun i hi => by
      rw [jt, jacobiThetaFourProd, vK, rP, sG,
        show rI 1 M = rI 1 i ∪ rI (i + 1) M by ext n; simp only [mem_union, r2]; omega,
        prod_union (disjoint_left.mpr fun n a b => by simp only [r2] at a b; omega)]
      refine (by rw [mul_one] : sZ i ((∏ n ∈ rI 1 i, g n) * 1) = _).symm.trans ?_
      exact (hO (fun _ _ => rfl) (fP i (rI (i + 1) M) g fun n hn => by
        have := (r2.mp hn).1
        have e1 := @f8 i (2 * n) 1 (by omega); have e2 := @f8 i (2 * n - 1) 1 (by omega)
        simp only [t1, one_mul] at e1 e2
        simpa only [one_mul, one_pow] using hO e1 (jG 2 e2)) i le_rfl).symm
    have h2 : (∏ n ∈ rI 1 M, g n) * (∏ m ∈ rI 1 (2 * M), (1 + sH ^ m)) =
        (∏ m ∈ rI 1 (2 * M), (1 - sH ^ m)) * ∏ m ∈ rI (M + 1) (2 * M), (1 - sH ^ (2 * m)) := by
      have gd : ∏ n ∈ rI 1 M, g n =
          (∏ m ∈ rI 1 (2 * M), (1 - sH ^ m)) * ∏ n ∈ rI 1 M, (1 - sH ^ (2 * n - 1)) := by
        simp only [g, rB, sq, ← fw M (fun m => (1 - sH ^ m : PS))]; ring
      have hpm : ∏ m ∈ rI 1 (2 * M), (1 + sH ^ m : PS) =
          (∏ m ∈ rI 1 M, (1 + sH ^ m)) * ∏ m ∈ rI (M + 1) (2 * M), (1 + sH ^ m) := by
        rcases M with _ | M
        · simp only [Nat.mul_zero, rL (rX), prod_empty, mul_one]
        · exact k3 (2 * (M + 1)) (M + 1) _ (r2.mpr ⟨by omega, by omega⟩)
      rw [gd, hpm, show ((∏ m ∈ rI 1 (2 * M), (1 - sH ^ m : PS)) *
            ∏ n ∈ rI 1 M, (1 - sH ^ (2 * n - 1))) *
          ((∏ m ∈ rI 1 M, (1 + sH ^ m)) * ∏ m ∈ rI (M + 1) (2 * M), (1 + sH ^ m)) =
          (∏ m ∈ rI 1 (2 * M), (1 - sH ^ m)) * (((∏ n ∈ rI 1 M, (1 - sH ^ (2 * n - 1))) *
            ∏ m ∈ rI 1 M, (1 + sH ^ m)) * ∏ m ∈ rI (M + 1) (2 * M), (1 + sH ^ m)) by ring,
        fA M, ← rB, prod_congr rfl fun m _ =>
          show (1 - sH ^ m : PS) * (1 + sH ^ m) = 1 - sH ^ (2 * m) by
            rw [Nat.two_mul m, pow_add]; ring]
    have h3 : ∏ n ∈ rI 1 M, g n = (∏ m ∈ rI 1 (2 * M), (1 - sH ^ m) * qA (-1) m) *
        ∏ m ∈ rI (M + 1) (2 * M), (1 - sH ^ (2 * m)) := by
      have hi : (∏ m ∈ rI 1 (2 * M), (1 + sH ^ m : PS)) * ∏ m ∈ rI 1 (2 * M), qA (-1) m = 1 := by
        rw [← rB]; exact prod_eq_one fun m hm => f6 m (r2.mp hm).1
      trans ((∏ n ∈ rI 1 M, g n) * ∏ m ∈ rI 1 (2 * M), (1 + sH ^ m)) *
          ∏ m ∈ rI 1 (2 * M), qA (-1) m
      · rw [mul_assoc, hi, mul_one]
      · rw [h2, rB]; ring
    intro i hi; rw [h1 i hi, h3]
    simpa only [mul_one] using hO (fun _ _ => rfl) (fP r _ _ fun m hm => by
      have := (r2.mp hm).1; simpa only [t1, one_mul] using f8 1 (by omega)) i hi
  have gn : ∀ (r N k o : ℕ), 2 * r ≤ N → k ≤ r → (o = 0 ∨ o = 1) →
      f4 r (∏ j ∈ rI 1 k, (1 + sH ^ (if o = 1 then 2 * (N + j) - 1 else N + j)) *
        (1 - sH ^ (if o = 1 then 2 * (N + 1 - j) else N + 1 - j)) *
        qA (-1) (if o = 1 then 2 * (N + 1 - j) - 1 else N + 1 - j) *
        qA 1 (if o = 1 then 2 * (N + j) else N + j)) 1 := fun r N k o hrN fK ho =>
    fP r (rI 1 k) _ fun j hj => by
      have := r2.mp hj
      rw [show (1 : PS) = 1 * 1 * 1 * 1 by simp only [mul_one]]; exact hO (hO (hO
        (by
          simpa only [t2, t1, neg_mul, one_mul, sub_neg_eq_add] using
            f8 (r := r) (d := if o = 1 then 2 * (N + j) - 1 else N + j) (-1)
              (by split_ifs <;> omega))
        (by
          simpa only [t1, one_mul] using
            f8 (r := r) (d := if o = 1 then 2 * (N + 1 - j) else N + 1 - j) 1
              (by split_ifs <;> omega)))
        (fG (r := r) (d := if o = 1 then 2 * (N + 1 - j) - 1 else N + 1 - j) (-1)
          (by split_ifs <;> omega)))
        (fG (r := r) (d := if o = 1 then 2 * (N + j) else N + j) 1
          (by split_ifs <;> omega))
  have fY : ∀ (r N : ℕ) (g : ℕ → PS), r ≤ N →
      ∑ k ∈ rI 1 N, sZ r (sH ^ k * g k) = ∑ k ∈ rI 1 r, sZ r (sH ^ k * g k) :=
    fun r N g hrN => by
      rw [show rI 1 N = rI 1 r ∪ rI (r + 1) N by ext k; simp only [mem_union, r2]; omega,
        sum_union (disjoint_left.mpr fun k a b => by simp only [r2] at a b; omega),
        sum_eq_zero (s := rI (r + 1) N) fun k hk => by
          have := (r2.mp hk).1
          rw [vW, if_neg (show ¬(k ≤ r) by omega)], add_zero]
  exact ⟨gp, gn, fY⟩
private theorem py (jt : thetaFour = jacobiThetaFourProd) :
    thetaFour ^ 2 = lambertTwoSq ∧ thetaFour ^ 4 = lambertFourSq := by
  have f6 := w0; have g9 := w6; have f7 := w7; have f5 := w8; have fL := wA
  have fR := @wB PS _; have fQ := @wC PS _; have k3 := @wD PS _
  have fz := @wE PS _; have fT := @wF PS _; have fV := @wG PS _; have fw := @wH PS _
  have gc : ∀ (o : ℕ), o = 0 ∨ o = 1 → ∀ N : ℕ,
      let eo : ℕ → ℕ := fun j => if o = 1 then 2 * j - 1 else j
      let ee : ℕ → ℕ := fun j => if o = 1 then 2 * j else j
      (∏ m ∈ rI 1 N, (1 - sH ^ eo m) * (1 - sH ^ ee m) * qA (-1) (eo m) * qA (-1) (ee m)) ^ 2 =
      1 + ∑ k ∈ rI 1 N, uH ((if o = 1 then 4 else 8) * (-1 : ℤ) ^ k) * sH ^ k *
        (if o = 1 then qA (-1) (2 * k) else qA (-1) k ^ 2) *
        ∏ j ∈ rI 1 k, (1 + sH ^ eo (N + j)) * (1 - sH ^ ee (N + 1 - j)) *
          qA (-1) (eo (N + 1 - j)) * qA 1 (ee (N + j)) := fun o ho N => by
    exact (wI qK sH qA w0 w6 w7 w8 w9 wA o ho N).trans
      (congr_arg (1 + ·) (r4 fun k _ => by rw [uJ]))
  let f4 : ℕ → PS → PS → Prop := fun r A B => ∀ i ≤ r, sZ i A = sZ i B
  have hO : ∀ {r : ℕ} {A1 B1 A2 B2 : PS}, f4 r A1 B1 → f4 r A2 B2 →
      f4 r (A1 * A2) (B1 * B2) := fun h1 h2 i hi => by
    rw [vL, vL]; refine r4 fun p hp => ?_
    have := uU.mp hp; rw [h1 p.1 (by omega), h2 p.2 (by omega)]
  have jG : ∀ {r : ℕ} {A B : PS} (e : ℕ), f4 r A B → f4 r (A ^ e) (B ^ e) := by
    intro r A B e h; induction e with
    | zero => intro _ _; rfl
    | succ e ih => simpa only [pow_succ] using hO ih h
  rcases uD jt with ⟨gp, gn, fY⟩
  refine ⟨sQ fun r => ?_, sQ fun r => ?_⟩
  · set N := 2 * r + 1; have hf2 := gc 1 (Or.inr rfl) N; simp only [↓reduceIte] at hf2
    rw [jG 2 (gp r N (by omega)) r le_rfl, show ∏ m ∈ rI 1 (2 * N),
        (1 - sH ^ m : PS) * qA (-1) m = ∏ m ∈ rI 1 N, (1 - sH ^ (2 * m - 1)) *
        (1 - sH ^ (2 * m)) * qA (-1) (2 * m - 1) * qA (-1) (2 * m) by
      rw [← fw N (fun m => (1 - sH ^ m : PS) * qA (-1) m)]; simp only [rB]; ring,
      hf2, vT, sE, lambertTwoSq, vK, rP, vP]; congr 1
    rw [r4 fun k _ => show sZ r _ = sZ r (sH ^ k *
        (qA (-1) (2 * k) * (uH (4 * (-1 : ℤ) ^ k) * ∏ j ∈ rI 1 k,
          (1 + sH ^ (2 * (N + j) - 1)) * (1 - sH ^ (2 * (N + 1 - j))) *
            qA (-1) (2 * (N + 1 - j) - 1) * qA 1 (2 * (N + j))))) by
          exact congr_arg (sZ r) (by ring),
      fY r N _ (by omega),
      show ∑ k ∈ rI 1 r, sZ r (sH ^ k * (qA (-1) (2 * k) * (uH (4 * (-1 : ℤ) ^ k) *
          ∏ j ∈ rI 1 k, (1 + sH ^ (2 * (N + j) - 1)) * (1 - sH ^ (2 * (N + 1 - j))) *
            qA (-1) (2 * (N + 1 - j) - 1) * qA 1 (2 * (N + j))))) =
        4 * ∑ k ∈ rI 1 r, if 2 * k ∣ r - k then (-1 : ℤ) ^ (k + (r - k) / (2 * k)) else 0 by
      rw [mul_sum]; refine r4 fun k hk => ?_; have ⟨hk1, fK⟩ := r2.mp hk
      have ht := gn r N k 1 (by omega) fK (Or.inr rfl); simp only [↓reduceIte] at ht
      have jS : ∀ P : PS, sH ^ k * (qA (-1) (2 * k) * (uH (4 * (-1 : ℤ) ^ k) * P)) =
          (uH (4 * (-1 : ℤ) ^ k) * (sH ^ k * qA (-1) (2 * k))) * P := fun _ => by ring
      rw [jS, hO (fun _ _ => rfl) ht r le_rfl, mul_one, vM, vW,
        if_pos fK, qA, vK, mul_assoc]; congr 1
      split_ifs <;> simp only [pow_add, mul_zero], ← sum_filter, ← sum_filter]
    exact congr_arg (4 * ·) (vC r).1
  · set M := r + 1; set N := 2 * M
    have fD := gc 0 (Or.inl rfl) N; simp only [show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte] at fD
    rw [jG 4 (gp r M (by omega)) r le_rfl,
      show (∏ m ∈ rI 1 N, (1 - sH ^ m : PS) * qA (-1) m) ^ 4 =
        (∏ m ∈ rI 1 N, (1 - sH ^ m) * (1 - sH ^ m) * qA (-1) m * qA (-1) m) ^ 2 by
        simp only [rB]; ring,
      fD, vT, sE, lambertFourSq, vK, rP, vP]; congr 1
    have fH : ∀ (k j : ℕ), 1 ≤ k → sZ j (qA (-1) k ^ 2) =
        if k ∣ j then (-1 : ℤ) ^ (j / k) * (((j / k : ℕ) : ℤ) + 1) else 0 := fun k j hk1 => by
      rw [sq, vL]; simp only [qA, vK]; by_cases dv : k ∣ j
      · rcases dv with ⟨q, rfl⟩; rw [if_pos ⟨q, rfl⟩, mul_div_cancel_left q (by omega)]
        rw [← sum_subset (show (range (q + 1)).image (fun a => (k * a, k * (q - a))) ⊆
            antidiagonal (k * q) from fun p hp => by
            rcases mem_image.mp hp with ⟨a, ha, rfl⟩; rw [uU, ← Nat.mul_add]
            congr 1; have := r1.mp ha; omega) (fun p hp hnp => by
            by_cases h1 : k ∣ p.1
            · rcases h1 with ⟨a, ha⟩; have := uU.mp hp
              have haq : a ≤ q := Nat.le_of_mul_le_mul_left (by omega : k * a ≤ k * q) hk1
              exact absurd (mem_image.mpr ⟨a, r1.mpr (by omega), Prod.ext ha.symm (by
                have : k * a + k * (q - a) = k * q := by rw [← Nat.mul_add, add_sub_of_le haq]
                omega)⟩) hnp
            · rw [if_neg h1, zero_mul]), sum_image (fun a _ b _ h =>
            eq_of_mul_eq_mul_left hk1 (congr_arg Prod.fst h)), r4 fun a ha => by
            have := r1.mp ha; change (if k ∣ k * a then _ else _) * _ = _
            rw [if_pos ⟨a, rfl⟩, if_pos ⟨q - a, rfl⟩, mul_div_cancel_left a (by omega),
              mul_div_cancel_left (q - a) (by omega), ← pow_add, show a + (q - a) = q by omega],
          sum_const, card_range, nsmul_eq_mul, mul_comm]; simp only [Nat.cast_add, Nat.cast_one]
      · rw [if_neg dv]; exact r5 fun p hp => by
          by_cases h1 : k ∣ p.1
          · rw [if_neg fun h2 => dv (uU.mp hp ▸ dvd_add h1 h2), mul_zero]
          · rw [if_neg h1, zero_mul]
    rw [r4 fun k _ => show sZ r _ = sZ r (sH ^ k * (qA (-1) k ^ 2 *
        (uH (8 * (-1 : ℤ) ^ k) * ∏ j ∈ rI 1 k, (1 + sH ^ (N + j)) * (1 - sH ^ (N + 1 - j)) *
          qA (-1) (N + 1 - j) * qA 1 (N + j)))) by
          exact congr_arg (sZ r) (by ring),
      fY r N _ (by omega), show ∑ k ∈ rI 1 r, sZ r (sH ^ k * (qA (-1) k ^ 2 *
          (uH (8 * (-1 : ℤ) ^ k) * ∏ j ∈ rI 1 k, (1 + sH ^ (N + j)) * (1 - sH ^ (N + 1 - j)) *
            qA (-1) (N + 1 - j) * qA 1 (N + j)))) =
        8 * ∑ k ∈ rI 1 r, if k ∣ r then (-1 : ℤ) ^ (k + r / k - 1) * (r / k : ℤ) else 0 by
      rw [mul_sum]; refine r4 fun k hk => ?_; have ⟨hk1, fK⟩ := r2.mp hk
      have ht := gn r N k 0 (by omega) fK (Or.inl rfl)
      simp only [show (0 : ℕ) ≠ 1 from y9 rfl, ↓reduceIte] at ht
      have jS : ∀ P : PS, sH ^ k * (qA (-1) k ^ 2 * (uH (8 * (-1 : ℤ) ^ k) * P)) =
          (uH (8 * (-1 : ℤ) ^ k) * (sH ^ k * qA (-1) k ^ 2)) * P := fun _ => by ring
      rw [jS, hO (fun _ _ => rfl) ht r le_rfl, mul_one, vM, vW,
        if_pos fK, fH k (r - k) hk1, mul_assoc]; congr 1
      by_cases dv : k ∣ r
      · rcases dv with ⟨q, rfl⟩; rcases q with _ | q
        · omega
        · rw [show k * (q + 1) - k = k * q by rw [mul_succ]; omega, if_pos ⟨q, rfl⟩,
            if_pos ⟨q + 1, rfl⟩, mul_div_cancel_left q (by omega),
            mul_div_cancel_left (q + 1) (by omega), ← mul_assoc, ← pow_add,
            show k + (q + 1) - 1 = k + q by omega]
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.mul_ediv_cancel_left _ (by omega)]
      · rw [if_neg dv, if_neg (fun ⟨q, hq⟩ => dv ⟨q + 1, by rw [mul_succ]; omega⟩), mul_zero],
      ← sum_filter, ← sum_filter]; exact congr_arg (8 * ·) (vC r).2

/-- Jacobi triple product, Euler cube, and Lambert two- and four-square identities. -/
theorem jacobi_product_and_lambert_identities : thetaFour = jacobiThetaFourProd ∧
    (eulerCubeProd = mk fun k => ∑ m ∈ range (k + 1),
        if m * (m + 1) = 2 * k then (-1 : ℤ) ^ m * (2 * m + 1 : ℤ) else 0) ∧
    (∀ k : ℕ, coeff k ramanujanPsi ≡ coeff k eulerCubeProd [ZMOD 2]) ∧
    thetaFour ^ 2 = lambertTwoSq ∧
    thetaFour ^ 4 = lambertFourSq ∧
    (∀ u : ℤ, (1 + C u * X) * subst (mobiusThetaSeries u) jacobiThetaFourProd = 1 + C (u - 2) * X ∧
      (1 + C u * X) ^ 2 * subst (mobiusThetaSeries u) lambertTwoSq = (1 + C (u - 2) * X) ^ 2 ∧
      (1 + C u * X) ^ 4 * subst (mobiusThetaSeries u) lambertFourSq = (1 + C (u - 2) * X) ^ 4) := by
  rcases px with ⟨jt, cb, i0⟩; rcases py jt with ⟨h2, h4⟩
  refine ⟨jt, cb, fun k => (uX.mpr (i0 k)).symm, h2, h4, fun u => ?_⟩
  have hS : HasSubst (mobiusThetaSeries u) := q9 (pI u)
  have e0 : (1 + C u * sH) * subst (mobiusThetaSeries u) thetaFour = 1 + C (u - 2) * sH := by
    rw [(thetaFour_eq_and_subst.2 (mobiusThetaSeries u) (pI u)).2.1]
    exact (mobiusTheta_functional_equation u).2.1
  refine ⟨jt ▸ e0, ?_, ?_⟩
  · rw [← h2, subst_pow hS, ← mul_pow, e0]
  · rw [← h4, subst_pow hS, ← mul_pow, e0]
private def cZ : ℕ → ℤ
  | 1 => 1 | 4 => 1 | 7 => 4 | 9 => -1 | 10 => 22 | 12 => -13 | 13 => 140
  | 15 => -136 | 16 => 970 | _ => 0
private def uZ : ℕ → ℤ
  | 1 | 4 | 9 | 12 | 17 | 20 => 1
  | _ => 0
private theorem yL {k : ℕ} (h1 : k % 8 ≠ 1) (h4 : k % 8 ≠ 4) : uZ k = 0 := by
  match k with
  | 1 | 4 | 9 | 12 | 17 | 20 => omega
  | 0 | 2 | 3 | 5 | 6 | 7 | 8 | 10 | 11 | 13 | 14 | 15 | 16 | 18 | 19 | _ + 21 => rfl
private theorem yA : ∀ k ≤ 38, (2 : ℤ) ∣ halfThetaRevCoeff k - uZ k := by
  have f7 : ∀ b ≤ 4, sZ b ramanujanPsi = if b = 0 ∨ b = 1 ∨ b = 3 then 1 else 0 :=
    fun b hb => by
      simp only [ramanujanPsi, vK]
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        rfl
  have gd : ∀ i ≤ 4, (2 : ℤ) ∣ sZ i ramanujanPsiInv - if i = 3 then 0 else 1 := fun i hi => by
    let Q : PS := 1 + sH + sH ^ 2 + sH ^ 4
    have h1 : (2 : ℤ) ∣ sZ i (Q * (ramanujanPsi * ramanujanPsiInv - 1)) := by
      rw [oddSquareRev_and_lagrange.2.1, sub_self, mul_zero, vU]; exact ⟨0, rfl⟩
    have f9 : ∀ j ≤ 4, (2 : ℤ) ∣ sZ j (Q * ramanujanPsi - 1) := fun j hj => by
      rw [vS, vL, Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => sZ a Q * sZ b ramanujanPsi),
        r4 fun a ha => by rw [f7 (j - a) (by have := r1.mp ha; omega)]]
      simp only [Q, vT, vP, vO, vN]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num [sum_range_succ]
    have h2 : (2 : ℤ) ∣ sZ i ((Q * ramanujanPsi - 1) * ramanujanPsiInv) := by
      rw [vL]; exact dvd_sum fun p hp =>
        uW (f9 p.1 (by have := uU.mp hp; omega)) _
    have hd : (2 : ℤ) ∣ sZ i (ramanujanPsiInv - Q) := by
      have hs := dvd_sub h1 h2; rwa [← vS, show Q * (ramanujanPsi * ramanujanPsiInv - 1) -
        (Q * ramanujanPsi - 1) * ramanujanPsiInv = ramanujanPsiInv - Q by ring] at hs
    rw [vS] at hd; simp only [Q, vT, vP, vO, vN] at hd
    convert hd using 1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  have gc : ∀ i ≤ 4, (2 : ℤ) ∣ oddSquareRevCoeff i - if i = 3 then 0 else 1 := fun i hi => by
    have hl := dvd_sub_comm.mp (uX.mp (oddSquareRev_and_lagrange.2.2.2.2.2.2 i))
    set G : PS := ramanujanPsiInv ^ i
    have f4 : sZ 0 (sH ^ 2) = 0 := rW rfl
    have g9 : sZ 0 (sH ^ 4) = 0 := rW rfl
    have h8 : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → (2 : ℤ) ∣ sZ j (G ^ 8) := fun j hj1 hj4 => by
      have ha : (2 : ℤ) ∣ sZ j (G ^ 8 - sB (sH ^ 2) (G ^ 4)) := by
        rw [show G ^ 8 = (G ^ 4) ^ 2 by ring]; exact qb (G ^ 4) j
      have hb : (2 : ℤ) ∣
          sZ j (sB (sH ^ 2) (G ^ 4) - sB (sH ^ 2) (sB (sH ^ 4) G)) :=
        by
        rw [vS, qB f4, qB f4, ← sum_sub_distrib]; exact dvd_sum fun t _ => by
          have hv := qV G t; rw [vS] at hv; rw [← sub_mul]; exact uW hv _
      have hz : sZ j (sB (sH ^ 2) (sB (sH ^ 4) G)) = 0 := by
        have hX8 : sZ 0 (sH ^ (2 * 4)) = 0 := by rw [vN, if_neg (by omega)]
        rw [sC (q9 g9) (q9 f4) G, sP (q9 f4), sX (q9 f4),
          ← pow_mul, qB hX8]
        exact r5 fun t _ => by rw [← pow_mul, vN, if_neg (by omega), mul_zero]
      rcases ha with ⟨u1, hu1⟩; rcases hb with ⟨u2, hu2⟩
      rw [vS] at hu1 hu2; rw [hz] at hu2; exact ⟨u1 + u2, by omega⟩
    have h0 : sZ 0 (G ^ 8) = 1 := by
      have ga : constantCoeff ramanujanPsiInv = 1 := by
        have h := congr_arg constantCoeff oddSquareRev_and_lagrange.2.1
        rw [map_mul, map_one, sL, f7 0 (by omega), if_pos (by omega), one_mul] at h; exact h
      rw [← sL, map_pow, map_pow, ga, one_pow, one_pow]
    have f8 : (2 : ℤ) ∣ sZ i (ramanujanPsiInv ^ (8 * i + 1)) - sZ i ramanujanPsiInv := by
      have f5 : ((0 : ℕ), i) ∈ antidiagonal i := uU.mpr (Nat.zero_add i)
      rw [pow_succ, pow_mul', show (ramanujanPsiInv ^ i) ^ 8 = G ^ 8 from rfl, vL,
        ← add_sum_erase _ _ f5, h0, one_mul, add_sub_cancel_left]
      exact dvd_sum fun p hp => by
        have hm := uU.mp (mem_of_mem_erase hp)
        have f6 : p.1 ≠ 0 := fun h => (mem_erase.mp hp).1 (Prod.ext h (by omega))
        exact uW (h8 p.1 (by omega) (by omega)) _
    simp only [sG] at hl; simpa only [sub_add_sub_cancel] using dvd_add (dvd_add hl f8) (gd i hi)
  have gb : ∀ m ≤ 4, (2 : ℤ) ∣ halfThetaRevCoeff (8 * m + 1) - if m ≤ 2 then 1 else 0 :=
    fun m hm => by
      have h1 := dvd_sub_comm.mp (uX.mp (qp.1 m))
      have a0 := gc 0 (y6 rfl); have a1 := gc 1 (y6 rfl); have a2 := gc 2 (y6 rfl)
      have a3 := gc 3 (y6 rfl); have a4 := gc 4 (y6 rfl); norm_num at a0 a1 a2 a3 a4
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        (repeat rw [sum_range_succ] at h1
         rw [range_zero, sum_empty] at h1; simp only [Nat.choose] at h1; norm_num at h1 ⊢; omega)
  intro k hk; by_cases h1 : k % 8 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, k = 8 * m + 1 := ⟨k / 8, by omega⟩; have hm := gb m (by omega)
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> exact hm
  · by_cases h4 : k % 8 = 4
    · obtain ⟨m, rfl⟩ : ∃ m, k = 8 * m + 4 := ⟨k / 8, by omega⟩
      have hd := dvd_add (dvd_sub_comm.mp (uX.mp (qp.2.1 m))) (gb m (by omega))
      rw [sub_add_sub_cancel] at hd
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> exact hd
    · rw [yL h1 h4, sub_zero]; exact qp.2.2 k h1 h4
private theorem v0 {R : Type} [CommRing R] (x : R) :
    ∃ p : R, p = x + x ^ 4 + 4 * x ^ 7 - x ^ 9 + 22 * x ^ 10 - 13 * x ^ 12 + 140 * x ^ 13 -
        136 * x ^ 15 + 970 * x ^ 16 ∧
      ∃ q : R, p ^ 4 - p ^ 9 + p ^ 16 - (p - x) = x ^ 17 * q := by
  have hm : ∀ {d : ℕ} {x1 y1 x2 y2 : R}, (∃ q, x1 - y1 = x ^ d * q) →
      (∃ q, x2 - y2 = x ^ d * q) → ∃ q, x1 * x2 - y1 * y2 = x ^ d * q :=
    fun {d x1 y1 x2 y2} ⟨q1, h1⟩ ⟨q2, h2⟩ => ⟨q1 * x2 + y1 * q2, by
      rw [show x1 * x2 - y1 * y2 = (x1 - y1) * x2 + y1 * (x2 - y2) by ring, h1, h2]; ring⟩
  obtain ⟨b1, hb1⟩ : ∃ b : R, b = 1 + x ^ 3 + 4 * x ^ 6 - x ^ 8 + 22 * x ^ 9 -
    13 * x ^ 11 + 140 * x ^ 12 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b : R, b = b1 - 136 * x ^ 14 + 970 * x ^ 15 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b : R, b = 1 + 2 * x ^ 3 + 9 * x ^ 6 - 2 * x ^ 8 +
    52 * x ^ 9 - 28 * x ^ 11 + 340 * x ^ 12 := ⟨_, rfl⟩
  obtain ⟨b4, hb4⟩ : ∃ b : R, b = 1 + 4 * x ^ 3 + 22 * x ^ 6 - 4 * x ^ 8 +
    140 * x ^ 9 - 64 * x ^ 11 + 969 * x ^ 12 := ⟨_, rfl⟩
  obtain ⟨b8, hb8⟩ : ∃ b : R, b = 1 + 8 * x ^ 3 + 60 * x ^ 6 := ⟨_, rfl⟩
  obtain ⟨b9, hb9⟩ : ∃ b : R, b = 1 + 9 * x ^ 3 + 72 * x ^ 6 := ⟨_, rfl⟩
  have h13 : ∃ q, b0 - b1 = x ^ 13 * q := ⟨-136 * x + 970 * x ^ 2, by rw [hb0]; ring⟩
  rcases hm h13 h13 with ⟨q2, hq2⟩
  have h2 : ∃ q, b0 ^ 2 - b2 = x ^ 13 * q :=
    ⟨q2 + (-34 * x + 456 * x ^ 2 + x ^ 3 - 148 * x ^ 4 + 1604 * x ^ 5 + 26 * x ^ 6 -
      852 * x ^ 7 + 6160 * x ^ 8 + 169 * x ^ 9 - 3640 * x ^ 10 + 19600 * x ^ 11), by
      rw [sq, show b0 * b0 - b2 = (b0 * b0 - b1 * b1) + (b1 * b1 - b2) by ring, hq2, hb1, hb2]
      ring⟩
  rcases hm h2 h2 with ⟨q4', hq4'⟩
  rcases (⟨q4' + (-148 * x + 2296 * x ^ 2 + 4 * x ^ 3 - 712 * x ^ 4 + 8824 * x ^ 5 +
      112 * x ^ 6 - 4272 * x ^ 7 + 35360 * x ^ 8 + 784 * x ^ 9 - 19040 * x ^ 10 + 115600 * x ^ 11),
    by rw [show b0 ^ 4 - b4 = (b0 ^ 2 * b0 ^ 2 - b2 * b2) + (b2 * b2 - b4) by ring, hq4', hb2, hb4]
       ring⟩ : ∃ q, b0 ^ 4 - b4 = x ^ 13 * q) with ⟨q4, h4⟩
  obtain ⟨c4, hc4⟩ : ∃ b : R, b = 1 + 4 * x ^ 3 + 22 * x ^ 6 := ⟨_, rfl⟩
  have s4 : ∃ q, b0 ^ 4 - c4 = x ^ 8 * q :=
    ⟨x ^ 5 * q4 + (-4 + 140 * x - 64 * x ^ 3 + 969 * x ^ 4), by
      rw [show b0 ^ 4 - c4 = (b0 ^ 4 - b4) + (b4 - c4) by ring, h4, hb4, hc4]; ring⟩
  rcases hm s4 s4 with ⟨q8', hq8'⟩
  rcases (⟨q8' + (176 * x + 484 * x ^ 4), by
    rw [show b0 ^ 8 - b8 = (b0 ^ 4 * b0 ^ 4 - c4 * c4) + (c4 * c4 - b8) by ring, hq8', hc4, hb8]
    ring⟩ : ∃ q, b0 ^ 8 - b8 = x ^ 8 * q) with ⟨q8, h8⟩
  obtain ⟨c1, hc1⟩ : ∃ b : R, b = 1 + x ^ 3 + 4 * x ^ 6 := ⟨_, rfl⟩
  rcases hm ⟨q8, h8⟩ (⟨-1 + 22 * x - 13 * x ^ 3 + 140 * x ^ 4 - 136 * x ^ 6 + 970 * x ^ 7, by
    rw [hb0, hb1, hc1]; ring⟩ : ∃ q, b0 - c1 = x ^ 8 * q) with ⟨q9', hq9'⟩
  rcases (⟨q9' + (92 * x + 240 * x ^ 4), by
    rw [show b0 ^ 9 - b9 = (b0 ^ 8 * b0 - b8 * c1) + (b8 * c1 - b9) by ring, hq9', hb8, hc1, hb9]
    ring⟩ : ∃ q, b0 ^ 9 - b9 = x ^ 8 * q) with ⟨q9, h9⟩
  have s8 : ∃ q, b0 ^ 8 - 1 = x ^ 1 * q := ⟨x ^ 7 * q8 + (8 * x ^ 2 + 60 * x ^ 5), by
    rw [show b0 ^ 8 - 1 = (b0 ^ 8 - b8) + (b8 - 1) by ring, h8, hb8]; ring⟩
  rcases hm s8 s8 with ⟨q16, h16⟩
  have s9 : x ^ 4 * b4 - x ^ 9 * b9 + x ^ 16 * 1 = x * b0 - x := by rw [hb0, hb1, hb4, hb9]; ring
  exact ⟨x * b0, by rw [hb0, hb1]; ring, q4 - q9 + q16, by
    rw [← s9, show (x * b0) ^ 4 - (x * b0) ^ 9 + (x * b0) ^ 16 -
        (x ^ 4 * b4 - x ^ 9 * b9 + x ^ 16 * 1) = x ^ 4 * (b0 ^ 4 - b4) -
        x ^ 9 * (b0 ^ 9 - b9) + x ^ 16 * (b0 ^ 8 * b0 ^ 8 - 1 * 1) by ring, h4, h9, h16]; ring⟩
private theorem y5 : ∃ P : PS, sZ 0 P = 0 ∧ (∀ k ≤ 16, sZ k P = cZ k) ∧
    ∀ k : ℕ, 2 ≤ k → k ≤ 16 →
      sZ k (P ^ 4) - sZ k (P ^ 9) + sZ k (P ^ 16) = cZ k := by
  rcases v0 sH with ⟨P, hP, q, hq⟩
  have hc0 : ∀ k ≤ 16, sZ k P = cZ k := fun k hk => by
    rw [hP]; simp only [← t8, vT, vS, vM, vO, vN]
    by_cases ek : k = 16
    · subst ek; rfl
    · rcases m16 k (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨P, hc0 0 (y6 rfl), hc0, fun k hk2 hk => ?_⟩
  have h := congr_arg (sZ k) hq
  rw [vS, vT, vS, vS, vO, if_neg (by omega), sub_zero, hc0 k hk,
    vW, if_neg (by omega)] at h
  omega
private theorem yI :
    (∀ k : ℕ, 2 ≤ k → k ≤ 38 → halfThetaRevCoeff k = sZ k (halfThetaRev ^ 4) -
      sZ k (halfThetaRev ^ 9) + sZ k (halfThetaRev ^ 16) -
      sZ k (halfThetaRev ^ 25) + sZ k (halfThetaRev ^ 36)) ∧
    (∀ k ≤ 16, halfThetaRevCoeff k = cZ k) := by
  have hrec : ∀ k : ℕ, 2 ≤ k → k ≤ 38 → halfThetaRevCoeff k = sZ k (halfThetaRev ^ 4) -
      sZ k (halfThetaRev ^ 9) + sZ k (halfThetaRev ^ 16) -
      sZ k (halfThetaRev ^ 25) + sZ k (halfThetaRev ^ 36) := fun k hk2 hQ => by
    have j3 := congr_arg (sZ k) sT
    rw [vO, if_neg (by omega), qB qJ] at j3
    have g9 : ∑ j ∈ range (k + 1), sZ j halfTheta * sZ k (halfThetaRev ^ j) =
        ∑ j ∈ ({1, 4, 9, 16, 25, 36} : Finset ℕ),
          sZ j halfTheta * sZ k (halfThetaRev ^ j) := by
      set S := (range (k + 1)).filter fun j => j ∈ ({1, 4, 9, 16, 25, 36} : Finset ℕ)
      rw [← sum_subset (show S ⊆ _ from filter_subset _ _)]
      · apply sum_subset (fun j hj => (mem_filter.mp hj).2)
        intro j hj hnj; rw [mem_filter] at hnj; rw [qE qJ (by
          by_contra hle; exact hnj ⟨r1.mpr (by omega), hj⟩), mul_zero]
      · intro j hj hnj; rw [mem_filter] at hnj; rw [qs (fun n hn j6 => hnj ⟨hj, by
          simp only [mem_insert, mem_singleton]
          have : n ≤ 6 := by
            by_contra g; have := Nat.mul_le_mul (by omega : 7 ≤ n) (by omega : 7 ≤ n)
            rw [← sq, ← sq] at this; have := r1.mp hj; omega
          rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩), zero_mul]
    rw [g9] at j3
    repeat rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega)] at j3
    rw [sum_singleton, show (1 : ℕ) = 1 ^ 2 from rfl, qX 1 (y6 rfl),
      show (4 : ℕ) = 2 ^ 2 from rfl, qX 2 (y6 rfl), show (9 : ℕ) = 3 ^ 2 from rfl, qX 3 (y6 rfl),
      show (16 : ℕ) = 4 ^ 2 from rfl, qX 4 (y6 rfl), show (25 : ℕ) = 5 ^ 2 from rfl, qX 5 (y6 rfl),
      show (36 : ℕ) = 6 ^ 2 from rfl, qX 6 (y6 rfl)] at j3
    simp only [show (-1 : ℤ) ^ (1 - 1) = 1 from rfl, show (-1 : ℤ) ^ (2 - 1) = -1 from rfl,
      show (-1 : ℤ) ^ (3 - 1) = 1 from rfl, show (-1 : ℤ) ^ (4 - 1) = -1 from rfl,
      show (-1 : ℤ) ^ (5 - 1) = 1 from rfl, show (-1 : ℤ) ^ (6 - 1) = -1 from rfl,
      one_mul, neg_mul] at j3
    rw [show 1 ^ 2 = 1 from rfl, pow_one, show 2 ^ 2 = 4 from rfl, show 3 ^ 2 = 9 from rfl,
      show 4 ^ 2 = 16 from rfl, show 5 ^ 2 = 25 from rfl, show 6 ^ 2 = 36 from rfl] at j3
    rw [show sZ k halfThetaRev = halfThetaRevCoeff k from vK k _] at j3; omega
  rcases y5 with ⟨P0, jM, hc0, hP⟩
  refine ⟨hrec, fun k => ?_⟩; induction k using strong_induction_on with
  | h k ih =>
    intro hk; rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
    · exact halfThetaRev_spec.1
    · exact halfThetaRev_spec.2.1
    · have f9 : ∀ m : ℕ, 2 ≤ m → sZ k (halfThetaRev ^ m) = sZ k (P0 ^ m) :=
        fun m hm => zH qJ jM hm fun j hj => by
          rw [show sZ j halfThetaRev = halfThetaRevCoeff j from vK j _,
            hc0 j (by omega), ih j hj (by omega)]
      rw [hrec k hk2 (by omega), f9 4 (by omega), f9 9 (by omega), f9 16 (by omega),
        qE qJ (by omega : k < 25), qE qJ (by omega : k < 36), sub_zero, add_zero, hP k hk2 hk]
private def yC (m : ℤ) (A B : PS) : Prop := ∀ i ≤ 38, m ∣ sZ i (A - B)
private theorem yR (m : ℤ) (A : PS) : yC m A A := fun _ _ => by
  rw [sub_self, vU]; exact dvd_zero m
private theorem yM {m : ℤ} {A1 B1 A2 B2 : PS} (h1 : yC m A1 B1) (h2 : yC m A2 B2) :
    yC m (A1 * A2) (B1 * B2) := fun i hi => by
  rw [show A1 * A2 - B1 * B2 = (A1 - B1) * A2 + B1 * (A2 - B2) by ring, vT, vL,
    vL]
  exact dvd_add
    (dvd_sum fun p hp => uW (h1 p.1 (by have := uU.mp hp; omega)) _)
    (dvd_sum fun p hp => uV (h2 p.2 (by have := uU.mp hp; omega)) _)
private def yU {R : Type} [CommRing R] (x : R) : R := x * (1 + x ^ 3) * (1 + x ^ 8 + x ^ 16)
private def yW {R : Type} [CommRing R] (x : R) : R := x ^ 8 + 8 * x ^ 11 + 12 * x ^ 14 +
  8 * x ^ 16 + 8 * x ^ 17 + 6 * x ^ 20 + 8 * x ^ 23 + 4 * x ^ 24 + 12 * x ^ 26 +
  8 * x ^ 29 + x ^ 32 + 8 * x ^ 36
private def yX {R : Type} [CommRing R] (x : R) : R :=
  x ^ 16 + 8 * x ^ 22 + 12 * x ^ 28 + 8 * x ^ 32 + 8 * x ^ 34
private def yY {R : Type} [CommRing R] (x : R) : R :=
  x ^ 24 + 8 * x ^ 27 + 4 * x ^ 30 + 8 * x ^ 32 + 8 * x ^ 33 + 2 * x ^ 36
private def yE {R : Type} [CommRing R] (x : R) : R := x ^ 2 + x ^ 8 + x ^ 18 + x ^ 24 + x ^ 34
private def yF {R : Type} [CommRing R] (x : R) : R := x ^ 3 + x ^ 6 + x ^ 9 + x ^ 11 + x ^ 12 +
  x ^ 14 + x ^ 17 + x ^ 20 + x ^ 27 + x ^ 30 + x ^ 33 + x ^ 36
private def yG {R : Type} [CommRing R] (x : R) : R := x ^ 4 + 4 * x ^ 7 + 6 * x ^ 10 + 4 * x ^ 12 +
  4 * x ^ 13 + x ^ 16 + 8 * x ^ 18 + 10 * x ^ 20 + 8 * x ^ 23 + 4 * x ^ 24 + 12 * x ^ 26 +
  8 * x ^ 29 + 10 * x ^ 32 + 3 * x ^ 36
private theorem yK (k : ℕ) : sZ k (yU sH) = uZ k := by
  have he : ∀ {R : Type} [CommRing R] (x : R),
      yU x = x + x ^ 4 + x ^ 9 + x ^ 12 + x ^ 17 + x ^ 20 := fun _ => by dsimp only [yU]; ring
  rw [he]; simp only [vT, vO, vN]
  by_cases hk : k = 1 ∨ k = 4 ∨ k = 9 ∨ k = 12 ∨ k = 17 ∨ k = 20
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hu : uZ k = 0 := by
      rcases (show k < 21 ∨ 21 ≤ k by omega) with hl | hh
      · exact yL (by omega) (by omega)
      · obtain ⟨d, rfl⟩ : ∃ d, k = d + 21 := ⟨k - 21, by omega⟩; rfl
    rw [hu, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]; rfl
private theorem v1 {m : ℤ} {a r : PS} (h : ∃ q t : PS, a - r = (m : PS) * q + sH ^ 39 * t) :
    yC m a r := fun i hi => by
  rcases h with ⟨q, t, hq⟩
  rw [hq, vT, ← u0 m, vM, vW,
    if_neg (by omega), add_zero]
  exact dvd_mul_right m _
private def vD {R : Type} [CommRing R] (x : R) (m : ℤ) (a r : R) : Prop :=
  ∃ q t : R, a - r = (m : R) * q + x ^ 39 * t
private theorem v2 {R : Type} [CommRing R] (x : R) : ∃ b4 a8 b8 c8 : R,
    vD x 16 ((1 + x ^ 8 + x ^ 16) ^ 4) b4 ∧ vD x 16 (x ^ 8 * (1 + x ^ 3) ^ 8) a8 ∧
    vD x 16 (b4 * b4) b8 ∧ (yU x ^ 8 = x ^ 8 * (1 + x ^ 3) ^ 8 * (1 + x ^ 8 + x ^ 16) ^ 8) ∧
    vD x 16 (a8 * b8) (a8 * c8) ∧ vD x 16 (a8 * c8) (yW x) ∧
    (yU x ^ 4 = x ^ 4 * (1 + x ^ 3) ^ 4 * (1 + x ^ 8 + x ^ 16) ^ 4) ∧
    vD x 16 (x ^ 4 * (1 + x ^ 3) ^ 4 * b4) (yG x) := by
  let b4 : R := 1 + 4 * x ^ 8 + 10 * x ^ 16 + 3 * x ^ 32
  let a8 : R := x ^ 8 + 8 * x ^ 11 + 12 * x ^ 14 + 8 * x ^ 17 + 6 * x ^ 20 + 8 * x ^ 23 +
    12 * x ^ 26 + 8 * x ^ 29 + x ^ 32
  let b8 : R := 1 + 8 * x ^ 8 + 4 * x ^ 16 + 10 * x ^ 32
  let c8 : R := 1 + 8 * x ^ 8 + 4 * x ^ 16
  have e1 : vD x 16 ((1 + x ^ 8 + x ^ 16) ^ 4) b4 :=
    ⟨x ^ 24 + x ^ 32, 16 * x + 10 * x ^ 9 + 4 * x ^ 17 + x ^ 25, by dsimp only [b4]; ring⟩
  have e2 : vD x 16 (x ^ 8 * (1 + x ^ 3) ^ 8) a8 :=
    ⟨x ^ 14 + 3 * x ^ 17 + 4 * x ^ 20 + 3 * x ^ 23 + x ^ 26, 0, by dsimp only [a8]; ring⟩
  have e3 : vD x 16 (b4 * b4) b8 := ⟨2 * x ^ 16 + 5 * x ^ 24 + 6 * x ^ 32,
    24 * x + 60 * x ^ 9 + 9 * x ^ 25, by dsimp only [b4, b8]; ring⟩
  have e5 : vD x 16 (a8 * b8) (a8 * c8) :=
    ⟨0, 10 * x * (1 + 8 * x ^ 3 + 12 * x ^ 6 + 8 * x ^ 9 + 6 * x ^ 12 + 8 * x ^ 15 +
      12 * x ^ 18 + 8 * x ^ 21 + x ^ 24), by dsimp only [a8, b8, c8]; ring⟩
  have e6 : vD x 16 (a8 * c8) (yW x) :=
    ⟨4 * x ^ 19 + 6 * x ^ 22 + 4 * x ^ 25 + 2 * x ^ 27 + 3 * x ^ 28 + 3 * x ^ 30 + 4 * x ^ 31 +
      2 * x ^ 33 + 6 * x ^ 34 + x ^ 36 + 4 * x ^ 37,
      32 + 8 * x + 48 * x ^ 3 + 32 * x ^ 6 + 4 * x ^ 9, by dsimp only [a8, c8, yW]; ring⟩
  have e14 : vD x 16 (x ^ 4 * (1 + x ^ 3) ^ 4 * b4) (yG x) :=
    ⟨x ^ 15 + x ^ 18 + x ^ 21 + 2 * x ^ 23 + 3 * x ^ 26 + 2 * x ^ 29,
      12 + 18 * x ^ 3 + 12 * x ^ 6 + 3 * x ^ 9, by dsimp only [b4, yG]; ring⟩
  exact ⟨b4, a8, b8, c8, e1, e2, e3, by dsimp only [yU]; ring, e5, e6, by dsimp only [yU]; ring,
    e14⟩
private theorem uE {R : Type} [CommRing R] (x : R) : ∃ v8 : R,
    vD x 16 (yW x * yW x) (v8 * v8) ∧ vD x 16 (v8 * v8) (yX x) := by
  let v8 : R := x ^ 8 + 12 * x ^ 14 + 6 * x ^ 20 + 4 * x ^ 24 + 12 * x ^ 26
  let e8 : R := x ^ 11 + x ^ 16 + x ^ 17 + x ^ 23 + x ^ 29 + x ^ 36
  have e7 : vD x 16 (yW x * yW x) (v8 * v8) := ⟨(v8 + x ^ 32) * e8 + 4 * e8 ^ 2,
    2 * x + 24 * x ^ 7 + 12 * x ^ 13 + 8 * x ^ 17 + 24 * x ^ 19 + x ^ 25,
    by dsimp only [yW, v8, e8]; ring⟩
  exact ⟨v8, e7, x ^ 22 + 9 * x ^ 28 + 10 * x ^ 34 + 6 * x ^ 38,
    324 * x + 48 * x ^ 5 + 144 * x ^ 7 + 16 * x ^ 9 + 96 * x ^ 11 + 144 * x ^ 13,
    by dsimp only [v8, yX]; ring⟩
private theorem sD {R : Type} [CommRing R] (x : R) :
    ∃ g6 g4 : R, vD x 16 (yX x * yW x) (g4 * g6) ∧ vD x 16 (g4 * g6) (yY x) ∧
    vD x 2 (yU x ^ 2) (yE x) ∧ vD x 2 (yE x * yU x) (yF x) := by
  let g6 : R := x ^ 8 + 8 * x ^ 11 + 12 * x ^ 14 + 8 * x ^ 16 + 8 * x ^ 17 + 6 * x ^ 20
  let g4 : R := x ^ 16 + 8 * x ^ 22 + 12 * x ^ 28
  let g5 : R := 8 + 4 * x + 12 * x ^ 3 + 8 * x ^ 6 + x ^ 9 + 8 * x ^ 13
  exact ⟨g6, g4,
    ⟨0, (1 + 8 * x ^ 6 + 12 * x ^ 12 + 8 * x ^ 16 + 8 * x ^ 18) * g5 + 8 * x * (1 + x ^ 2) *
      (1 + 8 * x ^ 3 + 12 * x ^ 6 + 8 * x ^ 8 + 8 * x ^ 9 + 6 * x ^ 12),
      by dsimp only [yX, yW, g4, g5, g6]; ring⟩,
    ⟨x ^ 30 + 4 * x ^ 33 + 7 * x ^ 36 + 4 * x ^ 38,
      160 + 192 * x ^ 3 + 96 * x ^ 5 + 96 * x ^ 6 + 72 * x ^ 9,
      by dsimp only [g4, g6, yY]; ring⟩,
    ⟨x ^ 5 + x ^ 10 + 2 * x ^ 13 + x ^ 16 + x ^ 18 + 3 * x ^ 21 + x ^ 24 + x ^ 26 + 2 * x ^ 29 +
      x ^ 32 + x ^ 37, x, by dsimp only [yU, yE]; ring⟩,
    ⟨x ^ 19 + x ^ 22 + x ^ 25 + x ^ 28 + x ^ 35 + x ^ 38,
      x ^ 2 + x ^ 4 + x ^ 5 + x ^ 7 + x ^ 12 + x ^ 15, by dsimp only [yU, yE, yF]; ring⟩⟩
private noncomputable def wT (l : List (ℤ × ℕ)) : PS :=
  l.foldr (fun p s => uH p.1 * sH ^ p.2 + s) 0
private theorem wJ (l : List (ℤ × ℕ)) (F : PS) (k : ℕ) : sZ k (wT l * F) =
    l.foldr (fun p s => (if p.2 ≤ k then p.1 * sZ (k - p.2) F else 0) + s) 0 := by
  induction l with
  | nil => rw [wT, List.foldr, zero_mul, vU]; rfl
  | cons p l ih =>
    rw [wT, List.foldr, add_mul, vT, mul_assoc, vM, vW, ← wT, ih, List.foldr]; split_ifs <;> ring
private theorem wK (l : List (ℤ × ℕ)) (k : ℕ) :
    sZ k (wT l) = l.foldr (fun p s => (if k = p.2 then p.1 else 0) + s) 0 := by
  simpa only [mul_one, vP, mul_ite, mul_zero,
    show ∀ (a : ℤ) (n : ℕ), (if n ≤ k then if k - n = 0 then a else 0 else 0) =
      if k = n then a else 0 from fun a n => by split_ifs <;> omega] using wJ l 1 k
private def wL : List (ℤ × ℕ) := [(1, 8), (8, 11), (12, 14), (8, 16), (8, 17), (6, 20),
  (8, 23), (4, 24), (12, 26), (8, 29), (1, 32), (8, 36)]
private def wM : List (ℤ × ℕ) := [(1, 16), (8, 22), (12, 28), (8, 32), (8, 34)]
private def wN : List (ℤ × ℕ) := [(1, 24), (8, 27), (4, 30), (8, 32), (8, 33), (2, 36)]
private def wO : List (ℤ × ℕ) := [(1, 2), (1, 8), (1, 18), (1, 24), (1, 34)]
private def wP : List (ℤ × ℕ) := [(1, 3), (1, 6), (1, 9), (1, 11), (1, 12), (1, 14),
  (1, 17), (1, 20), (1, 27), (1, 30), (1, 33), (1, 36)]
private def wQ : List (ℤ × ℕ) := [(1, 4), (4, 7), (6, 10), (4, 12), (4, 13), (1, 16), (8, 18),
  (10, 20), (8, 23), (4, 24), (12, 26), (8, 29), (10, 32), (3, 36)]
private theorem yB : yC 2 halfThetaRev (yU sH) ∧ yC 8 (halfThetaRev ^ 4) (yU sH ^ 4) ∧
    yC 16 (halfThetaRev ^ 8) (wT wL) ∧ yC 16 (halfThetaRev ^ 16) (wT wM) ∧
    yC 16 (halfThetaRev ^ 24) (wT wN) ∧ yC 2 (yU sH ^ 2) (wT wO) ∧ yC 2 (yU sH ^ 3) (wT wP) ∧
    yC 16 (yU sH ^ 4) (wT wQ) := by
  have kG : ∀ {m : ℤ} {A B D : PS}, yC m A B → yC m B D → yC m A D := fun h1 h2 i hi => by
    simpa only [← vT, sub_add_sub_cancel] using dvd_add (h1 i hi) (h2 i hi)
  have hcm2 : yC 2 halfThetaRev (yU sH) := fun i hi => by
    rw [vS, show sZ i halfThetaRev = halfThetaRevCoeff i from vK i _, yK]
    exact yA i hi
  have j6 : ∀ {m : ℤ} {A B : PS}, yC m A B → yC 2 A B → yC (2 * m) (A ^ 2) (B ^ 2) :=
    fun {m A B} hm h2 i hi => by
      rw [show A ^ 2 - B ^ 2 = (A - B) * (uH 2 * B + (A - B)) by simp only [t8]; ring, vL]
      refine dvd_sum fun p hp => ?_; have := uU.mp hp
      rcases hm p.1 (by omega) with ⟨a, ha⟩; rcases h2 p.2 (by omega) with ⟨b, hb⟩
      rw [ha, vT, vM, hb]; exact ⟨a * (sZ p.2 B + b), by ring⟩
  have f9 := j6 hcm2 hcm2
  have u4 : yC 8 (halfThetaRev ^ 4) (yU sH ^ 4) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul]
    exact j6 f9 fun i hi => dvd_trans ⟨2, rfl⟩ (f9 i hi)
  have fa : yC 16 (halfThetaRev ^ 8) (yU sH ^ 8) := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, pow_mul]
    exact j6 u4 fun i hi => dvd_trans ⟨4, rfl⟩ (u4 i hi)
  rcases v2 sH with ⟨b4, a8, b8, c8, e1, e2, e3, e4, e5, e6, e13, e14⟩
  rcases uE sH with ⟨v8, e7, e8⟩
  rcases sD sH with ⟨g6, g4, e9, e10, e11, e12⟩
  have f8 := v1 e1
  have pL : yW sH = wT wL := by simp only [yW, wT, wL, List.foldr, t1, t8]; ring
  have pM : yX sH = wT wM := by simp only [yX, wT, wM, List.foldr, t1, t8]; ring
  have pN : yY sH = wT wN := by simp only [yY, wT, wN, List.foldr, t1, t8]; ring
  have pO : yE sH = wT wO := by simp only [yE, wT, wO, List.foldr, t1]; ring
  have pP : yF sH = wT wP := by simp only [yF, wT, wP, List.foldr, t1]; ring
  have pQ : yG sH = wT wQ := by simp only [yG, wT, wQ, List.foldr, t1, t8]; ring
  have hW8 : yC 16 (halfThetaRev ^ 8) (wT wL) := pL ▸ kG fa (kG
    (by rw [e4, show (8 : ℕ) = 4 + 4 from rfl, pow_add (1 + sH ^ 8 + sH ^ 16)]
        exact yM (v1 e2) (kG (yM f8 f8) (v1 e3)))
    (kG (v1 e5) (v1 e6)))
  have hW16 : yC 16 (halfThetaRev ^ 16) (wT wM) := pM ▸ kG
    (by rw [show (16 : ℕ) = 8 + 8 from rfl, pow_add]; exact yM (pL.symm ▸ hW8) (pL.symm ▸ hW8))
    (kG (v1 e7) (v1 e8))
  have hW24 : yC 16 (halfThetaRev ^ 24) (wT wN) := pN ▸ kG
    (by rw [show (24 : ℕ) = 16 + 8 from rfl, pow_add]
        exact yM (pM.symm ▸ hW16) (pL.symm ▸ hW8)) (kG (v1 e9) (v1 e10))
  have hU2 := v1 e11
  exact ⟨hcm2, u4, hW8, hW16, hW24, pO ▸ hU2, pP ▸ kG
    (by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one]; exact yM hU2 (yR 2 _))
    (v1 e12), pQ ▸ kG (by rw [e13]; exact yM (yR 16 _) f8) (v1 e14)⟩
private def sV : ℕ → ℕ → Bool
  | 0, _ => true | _ + 1, 0 => false | a + 1, b + 1 => sV a b
private theorem sW (a b : ℕ) (x y : ℤ) : (if a ≤ b then x else y) = cond (sV a b) x y := by
  induction a generalizing b with
  | zero => exact if_pos (Nat.zero_le b)
  | succ a ih => cases b with
    | zero => exact if_neg (Nat.not_succ_le_zero a)
    | succ b => simp only [sV, Nat.add_le_add_iff_right, ih b]
private theorem uF (hrec : ∀ k, 2 ≤ k → k ≤ 38 → halfThetaRevCoeff k = sZ k (halfThetaRev ^ 4) -
      sZ k (halfThetaRev ^ 9) + sZ k (halfThetaRev ^ 16) - sZ k (halfThetaRev ^ 25) +
      sZ k (halfThetaRev ^ 36)) (hJ : ∀ k ≤ 16, halfThetaRevCoeff k = cZ k)
    (fq : ∀ k ≤ 38, k ≠ 36 → sZ k (halfThetaRev ^ 36) = 0)
    (fs : yC 16 (halfThetaRev ^ 9) (wT wL * halfThetaRev))
    (fm : yC 16 (halfThetaRev ^ 25) (wT wN * halfThetaRev)) :
    (8 : ℤ) ∣ halfThetaRevCoeff 18 - 6 ∧ (4 : ℤ) ∣ halfThetaRevCoeff 24 ∧
    (4 : ℤ) ∣ halfThetaRevCoeff 32 ∧ (4 : ℤ) ∣ halfThetaRevCoeff 21 - 2 ∧
    (4 : ℤ) ∣ halfThetaRevCoeff 26 - 2 := by
  rcases yB with ⟨_, u4, _, hW16, _, _, _, u5⟩; have hsh := halfThetaRev_shift_congruences
  let cf (j : ℕ) : ℤ := if j ≤ 16 then cZ j else halfThetaRevCoeff j
  let lC (l : List (ℤ × ℕ)) (k : ℕ) : ℤ :=
    l.foldr (fun p s => (if p.2 ≤ k then p.1 * cf (k - p.2) else 0) + s) 0
  let lQ (l : List (ℤ × ℕ)) (k : ℕ) : ℤ := l.foldr (fun p s => (if k = p.2 then p.1 else 0) + s) 0
  have cC : ∀ l k, sZ k (wT l * halfThetaRev) = lC l k := fun l k => by
    simp_rw [wJ, halfThetaRev, vK, show ∀ j, halfThetaRevCoeff j = cf j from fun j => by
      dsimp only [cf]; split_ifs with h; exacts [hJ j h, rfl]]; rfl
  have fP : ∀ k : ℕ, 2 ≤ k → k ≤ 38 → k ≠ 36 → (8 : ℤ) ∣ halfThetaRevCoeff k -
      (lQ wQ k - lC wL k + lQ wM k - lC wN k) := fun k hk2 hQ j1 => by
    have h4 : (8 : ℤ) ∣ sZ k (halfThetaRev ^ 4) - lQ wQ k := by
      dsimp only [lQ]; rw [← wK wQ k, ← vS,
        show halfThetaRev ^ 4 - wT wQ = (halfThetaRev ^ 4 - yU sH ^ 4) +
        (yU sH ^ 4 - wT wQ) by ring, vT]
      exact dvd_add (u4 k hQ) (dvd_trans ⟨2, rfl⟩ (u5 k hQ))
    have h9 := dvd_trans (⟨2, rfl⟩ : (8 : ℤ) ∣ 16) (fs k hQ)
    have jX := dvd_trans (⟨2, rfl⟩ : (8 : ℤ) ∣ 16) (hW16 k hQ)
    have f9 := dvd_trans (⟨2, rfl⟩ : (8 : ℤ) ∣ 16) (fm k hQ)
    rw [vS, cC] at h9 f9; rw [vS, wK] at jX; rw [hrec k hk2 hQ, fq k hQ j1, add_zero]
    rcases h4 with ⟨z1, e1⟩; rcases h9 with ⟨z2, e2⟩
    rcases jX with ⟨z3, e3⟩; rcases f9 with ⟨z4, e4⟩
    exact ⟨z1 - z2 + z3 - z4, by dsimp only [lQ] at e1 e3 ⊢; omega⟩
  have fQ : (8 : ℤ) ∣ halfThetaRevCoeff 18 - 6 := by
    have hb := fP 18 (y6 rfl) (y6 rfl) (y9 rfl)
    rw [show lQ wQ 18 - lC wL 18 + lQ wM 18 - lC wN 18 = -66 from rfl] at hb
    rcases hb with ⟨z, hz⟩; exact ⟨z - 9, by omega⟩
  have fT : (4 : ℤ) ∣ halfThetaRevCoeff 24 := by
    have hb := dvd_trans (⟨2, rfl⟩ : (4 : ℤ) ∣ 8) (fP 24 (y6 rfl) (y6 rfl) (y9 rfl))
    simpa only [sub_add_cancel] using
      dvd_add hb (⟨-599, rfl⟩ : (4 : ℤ) ∣ lQ wQ 24 - lC wL 24 + lQ wM 24 - lC wN 24)
  have fW : (4 : ℤ) ∣ halfThetaRevCoeff 32 := by
    have hb := dvd_trans (⟨2, rfl⟩ : (4 : ℤ) ∣ 8) (fP 32 (y6 rfl) (y6 rfl) (y9 rfl))
    have hv : (4 : ℤ) ∣ lQ wQ 32 - lC wL 32 + lQ wM 32 - lC wN 32 := by
      rw [show lQ wQ 32 = 10 from rfl, show lQ wM 32 = 8 from rfl, show lC wN 32 = 0 from rfl,
        show lC wL 32 = 6586 + halfThetaRevCoeff 24 + 8 * halfThetaRevCoeff 21 +
          12 * halfThetaRevCoeff 18 by
          dsimp only [lC, wL, List.foldr, cf, cZ]
          simp only [Nat.sub_self, sW, sV, cond]; ring1]
      clear * - fT; omega
    simpa only [sub_add_cancel] using dvd_add hb hv
  have fR : (4 : ℤ) ∣ halfThetaRevCoeff 21 - 2 := by
    have h := uX.mp (hsh.2.2.2.2.2.2.2.2.2.1 0)
    rw [mul_zero, zero_add, zero_add, hJ 9 (y6 rfl)] at h; simp only [cZ] at h; omega
  have fU : (4 : ℤ) ∣ halfThetaRevCoeff 26 - 2 := by
    have h : (4 : ℤ) ∣ 2 * halfThetaRevCoeff 17 - halfThetaRevCoeff 26 :=
      uX.mp (hsh.2.2.2.1 2)
    have f6 : (2 : ℤ) ∣ halfThetaRevCoeff 17 - 1 := yA 17 (y6 rfl)
    omega
  exact ⟨fQ, fT, fW, fR, fU⟩
private theorem uG (D : PS) (df : ℕ → ℤ) (fE : ∀ j : ℕ, sZ j D = df j)
    (ft4 : yC 16 (halfThetaRev ^ 4) ((yU sH + uH 2 * D) ^ 4))
    (ga : ∀ j ≤ 38, j % 2 = 0 → (2 : ℤ) ∣ sZ j (D ^ 2) - sZ (j / 2) D) :
    ∀ k : ℕ, k = 22 ∨ k = 30 ∨ k = 38 → (16 : ℤ) ∣ sZ k (halfThetaRev ^ 4) -
      8 * (wP.foldr (fun p s => (if p.2 ≤ k then p.1 * df (k - p.2) else 0) + s) 0 +
        df (k / 2 - 1) + df (k / 2 - 4) + df (k / 2 - 9) +
        (if 24 ≤ k then df (k / 2 - 12) else 0) + (if 34 ≤ k then df (k / 2 - 17) else 0)) :=
  fun k hk => by
  rcases yB with ⟨_, _, _, _, _, hU2p, u3, u5⟩
  have hQ : k ≤ 38 := by rcases hk with rfl | rfl | rfl <;> exact y6 rfl
  have h1 := ft4 k hQ; have h2 : (16 : ℤ) ∣ sZ k ((yU sH + uH 2 * D) ^ 4 -
      (yU sH ^ 4 + uH 8 * (yU sH ^ 3 * D + yU sH ^ 2 * D ^ 2))) := by
    rw [show (yU sH + uH 2 * D) ^ 4 - (yU sH ^ 4 + uH 8 * (yU sH ^ 3 * D + yU sH ^ 2 * D ^ 2)) =
      uH 16 * (yU sH ^ 2 * D ^ 2 + uH 2 * yU sH * D ^ 3 + D ^ 4) by
        simp only [t8]; ring, vM]
    exact rK 16 _
  have h3 : (16 : ℤ) ∣ sZ k ((yU sH ^ 4 + uH 8 * (yU sH ^ 3 * D + yU sH ^ 2 * D ^ 2)) -
      (wT wQ + uH 8 * (wT wP * D + wT wO * D ^ 2))) := by
    have hm : (2 : ℤ) ∣ sZ k ((yU sH ^ 3 * D + yU sH ^ 2 * D ^ 2) -
        (wT wP * D + wT wO * D ^ 2)) := by
      simpa only [add_sub_add_comm, vT] using
        dvd_add (yM u3 (yR 2 D) k hQ) (yM hU2p (yR 2 (D ^ 2)) k hQ)
    rw [add_sub_add_comm, vT, ← mul_sub, vM]
    exact dvd_add (u5 k hQ) (by rcases hm with ⟨z, hz⟩; exact ⟨z, by omega⟩)
  have f4 := dvd_add (dvd_add h1 h2) h3; simp only [vS, sub_add_sub_cancel] at f4
  have fJ : sZ k (wT wQ) = 0 := by rcases hk with rfl | rfl | rfl <;> (rw [wK]; rfl)
  rw [vT, fJ, zero_add, vM, vT] at f4
  have fH : (2 : ℤ) ∣ sZ k (wT wO * D ^ 2) - (df (k / 2 - 1) + df (k / 2 - 4) +
      df (k / 2 - 9) + (if 24 ≤ k then df (k / 2 - 12) else 0) +
      (if 34 ≤ k then df (k / 2 - 17) else 0)) := by
    rw [wJ]; dsimp only [wO, List.foldr]; simp only [one_mul, add_zero]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rcases ga (k - 2) (by omega) (by omega) with ⟨w1, g2⟩
    rcases ga (k - 8) (by omega) (by omega) with ⟨w2, g4⟩
    rcases ga (k - 18) (by omega) (by omega) with ⟨w3, g5⟩
    rw [show (k - 2) / 2 = k / 2 - 1 by omega, fE] at g2
    rw [show (k - 8) / 2 = k / 2 - 4 by omega, fE] at g4
    rw [show (k - 18) / 2 = k / 2 - 9 by omega, fE] at g5
    have fM : (2 : ℤ) ∣ (if 24 ≤ k then sZ (k - 24) (D ^ 2) else 0) -
        if 24 ≤ k then df (k / 2 - 12) else 0 := by
      split_ifs with h
      · rw [show k / 2 - 12 = (k - 24) / 2 by omega, ← fE]
        exact ga (k - 24) (by omega) (by omega)
      · exact dvd_zero 2
    have fN : (2 : ℤ) ∣ (if 34 ≤ k then sZ (k - 34) (D ^ 2) else 0) -
        if 34 ≤ k then df (k / 2 - 17) else 0 := by
      split_ifs with h
      · rw [show k / 2 - 17 = (k - 34) / 2 by omega, ← fE]
        exact ga (k - 34) (by omega) (by omega)
      · exact dvd_zero 2
    rcases fM with ⟨w4, g6⟩; rcases fN with ⟨w5, g7⟩; exact ⟨w1 + w2 + w3 + w4 + w5, by omega⟩
  have cP : sZ k (wT wP * D) =
      wP.foldr (fun p s => (if p.2 ≤ k then p.1 * df (k - p.2) else 0) + s) 0 := by
    simp_rw [wJ, fE]
  rw [cP] at f4; rcases f4 with ⟨z1, hz1⟩; rcases fH with ⟨z2, hz2⟩
  exact ⟨z1 + z2, by omega⟩
private theorem yZ : halfThetaRevCoeff 38 ≡ 8 [ZMOD 16] := by
  rcases yI with ⟨hrec, hJ⟩; rcases yB with ⟨hcm2, u4, hW8, hW16, hW24, hU2p, u3, u5⟩
  have hsh := halfThetaRev_shift_congruences; have hvb := hsh.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have vb : ∀ (r : ℕ) (d : ℤ) (e : ℕ), d = 2 ^ e → 1 ≤ r → e ≤ valBound16Mod8 r →
      d ∣ halfThetaRevCoeff r := fun r _ e hd hr he =>
    hd ▸ dvd_trans (pow_dvd_pow 2 he) (hvb r hr)
  let cf (j : ℕ) : ℤ := if j ≤ 16 then cZ j else halfThetaRevCoeff j
  have fk : ∀ k : ℕ, sZ k halfThetaRev = cf k := fun k => by
    rw [halfThetaRev, vK]; dsimp only [cf]; split_ifs with h
    · exact hJ k h
    · rfl
  let lC (l : List (ℤ × ℕ)) (k : ℕ) : ℤ :=
    l.foldr (fun p s => (if p.2 ≤ k then p.1 * cf (k - p.2) else 0) + s) 0
  let lQ (l : List (ℤ × ℕ)) (k : ℕ) : ℤ :=
    l.foldr (fun p s => (if k = p.2 then p.1 else 0) + s) 0
  have cC : ∀ (l : List (ℤ × ℕ)) (k : ℕ), sZ k (wT l * halfThetaRev) = lC l k :=
    fun l k => by simp_rw [wJ, fk]; rfl
  have fq : ∀ k ≤ 38, k ≠ 36 → sZ k (halfThetaRev ^ 36) = 0 := fun k hk j1 => by
    have g0 : ∀ m : ℕ, 1 ≤ m → ∀ j < m + 3, j ≠ m → sZ j (halfThetaRev ^ m) = 0 := by
      intro m; induction m with
      | zero => omega
      | succ m' ih =>
        intro _ j hj hjm; rcases Nat.eq_zero_or_pos m' with rfl | hm'
        · rw [zero_add, pow_one, fk]; dsimp only [cf]; rw [if_pos (by omega)]
          rcases (show j = 0 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;> rfl
        · rw [pow_succ, vL]; refine r5 fun p hp => ?_
          have := uU.mp hp; by_cases h2 : p.2 = 1
          · rw [ih hm' p.1 (by omega) (by omega), zero_mul]
          · by_cases f8 : p.2 ≤ 3
            · rw [fk p.2]; dsimp only [cf]; rw [if_pos (by omega)]
              rcases (show p.2 = 0 ∨ p.2 = 2 ∨ p.2 = 3 by omega) with h | h | h <;>
                simp only [h, cZ, mul_zero]
            · rw [qE qJ (by omega), zero_mul]
    exact g0 36 (by omega) k (by omega) j1
  have fs : yC 16 (halfThetaRev ^ 9) (wT wL * halfThetaRev) := by
    rw [show (9 : ℕ) = 8 + 1 from rfl, pow_add, pow_one]; exact yM hW8 (yR 16 halfThetaRev)
  have fm : yC 16 (halfThetaRev ^ 25) (wT wN * halfThetaRev) := by
    rw [show (25 : ℕ) = 24 + 1 from rfl, pow_add, pow_one]; exact yM hW24 (yR 16 halfThetaRev)
  rcases uF hrec hJ fq fs fm with ⟨fQ, fT, fW, fR, fU⟩
  obtain ⟨D, hD⟩ : ∃ D : PS, D = sY fun k =>
    if k ≤ 38 then sZ k (halfThetaRev - yU sH) / 2 else 0 := ⟨_, rfl⟩
  have fF : ∀ k ≤ 38, 2 * sZ k D = halfThetaRevCoeff k - sZ k (yU sH) := fun k hk => by
    rw [hD, vK, if_pos hk]; rcases hcm2 k hk with ⟨t, ht⟩
    rw [ht, Int.mul_ediv_cancel_left t (by omega)]; rw [vS, halfThetaRev, vK] at ht; omega
  have fG : ∀ k : ℕ, k ≤ 38 → k % 8 ≠ 1 → k % 8 ≠ 4 →
      ((4 : ℤ) ∣ halfThetaRevCoeff k → (2 : ℤ) ∣ sZ k D) ∧
      ((4 : ℤ) ∣ halfThetaRevCoeff k - 2 → (2 : ℤ) ∣ sZ k D - 1) := fun k hk h1 h4 => by
    have hd := fF k hk; rw [yK, yL h1 h4, sub_zero] at hd
    exact ⟨fun ⟨z, hz⟩ => ⟨z, by omega⟩, fun ⟨z, hz⟩ => ⟨z, by omega⟩⟩
  have ft : yC 16 halfThetaRev (yU sH + uH 2 * D) := fun i hi => by
    rw [vS, vT, vM, fF i hi, halfThetaRev, vK]; exact ⟨0, by ring⟩
  have ft4 : yC 16 (halfThetaRev ^ 4) ((yU sH + uH 2 * D) ^ 4) := fun i hi => by
    have h2 := yM ft ft
    simpa only [show ∀ A : PS, A ^ 4 = A * A * (A * A) by intro; ring] using yM h2 h2 i hi
  have ga : ∀ j ≤ 38, j % 2 = 0 → (2 : ℤ) ∣ sZ j (D ^ 2) - sZ (j / 2) D := fun j _ hj => by
    have hs := qb D j
    rw [vS, qB (by rw [vN, if_neg (by omega)]), sum_eq_single (j / 2)] at hs
    · rwa [← pow_mul, show 2 * (j / 2) = j by omega, vN, if_pos rfl, mul_one] at hs
    · intro m _ j1; rw [← pow_mul, vN, if_neg (by omega), mul_zero]
    · intro hm; exact absurd (r1.mpr (by omega)) hm
  let dZ : ℕ → ℤ := fun
    | 7 => 2 | 9 => -1 | 10 => 11 | 12 => -7 | 13 => 70 | 15 => -68 | 16 => 485 | _ => 0
  let df (j : ℕ) : ℤ := if j ≤ 16 then dZ j else sZ j D
  have fE : ∀ j : ℕ, sZ j D = df j := fun j => by
    dsimp only [df]; split_ifs with hj
    · have hd := fF j (by omega); rw [hJ j hj, yK] at hd
      have hz : 2 * dZ j = cZ j - uZ j := by
        by_cases h16 : j = 16
        · subst h16; rfl
        · rcases m16 j (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      omega
    · rfl
  let lD (k : ℕ) : ℤ :=
    wP.foldr (fun p s => (if p.2 ≤ k then p.1 * df (k - p.2) else 0) + s) 0 +
      df (k / 2 - 1) + df (k / 2 - 4) + df (k / 2 - 9) +
      (if 24 ≤ k then df (k / 2 - 12) else 0) + (if 34 ≤ k then df (k / 2 - 17) else 0)
  have fr : ∀ k, k = 22 ∨ k = 30 ∨ k = 38 → (16 : ℤ) ∣ sZ k (halfThetaRev ^ 4) - 8 * lD k :=
    uG D df fE ft4 ga
  have fd : ∀ k : ℕ, k = 22 ∨ k = 30 ∨ k = 38 → (16 : ℤ) ∣ halfThetaRevCoeff k -
      (sZ k (halfThetaRev ^ 4) - lC wL k + if k = 22 then 8 else 0) := fun k hk => by
    have hQ : k ≤ 38 := by rcases hk with rfl | rfl | rfl <;> exact y6 rfl
    have h9 := fs k hQ; have jX := hW16 k hQ; have f9 := fm k hQ
    rw [vS, cC] at h9 f9; rw [vS, wK] at jX
    have hM : lQ wM k = if k = 22 then 8 else 0 := by rcases hk with rfl | rfl | rfl <;> rfl
    dsimp only [lQ] at hM; rw [hM] at jX
    have hN : lC wN k = 0 := by rcases hk with rfl | rfl | rfl <;> rfl
    rw [hN, sub_zero] at f9
    rw [hrec k (by omega) hQ, fq k hQ (by omega), add_zero]
    rcases h9 with ⟨a, ha⟩; rcases jX with ⟨b, hb⟩; rcases f9 with ⟨d, hd⟩
    exact ⟨-a + b - d, by omega⟩
  have fv := (fG 18 (y6 rfl) (y9 rfl) (y9 rfl)).2
    (by rcases fQ with ⟨z, hz⟩; exact ⟨2 * z + 1, by omega⟩)
  have fw := (fG 19 (y6 rfl) (y9 rfl) (y9 rfl)).1 (vb 19 4 2 rfl (y6 rfl) (y6 rfl))
  have fx := (fG 21 (y6 rfl) (y9 rfl) (y9 rfl)).2 fR
  have fy := (fG 24 (y6 rfl) (y9 rfl) (y9 rfl)).1 fT
  have fz := (fG 26 (y6 rfl) (y9 rfl) (y9 rfl)).2 fU
  have fA := (fG 27 (y6 rfl) (y9 rfl) (y9 rfl)).1 (vb 27 4 2 rfl (y6 rfl) (y6 rfl))
  have fB := (fG 29 (y6 rfl) (y9 rfl) (y9 rfl)).1 (vb 29 4 2 rfl (y6 rfl) (y6 rfl))
  have fC := (fG 32 (y6 rfl) (y9 rfl) (y9 rfl)).1 fW
  have fD := (fG 35 (y6 rfl) (y9 rfl) (y9 rfl)).1 (vb 35 4 2 rfl (y6 rfl) (y6 rfl))
  have fS : (16 : ℤ) ∣ halfThetaRevCoeff 22 := by
    have gb := fd 22 (Or.inl rfl); have fc := fr 22 (Or.inl rfl)
    rw [show lD 22 = 579 + sZ 19 D by
      dsimp only [lD, wP, List.foldr, df, dZ]; simp only [sW, sV, cond]; ring1] at fc
    rw [show lC wL 22 = 0 from rfl] at gb; clear * - gb fc fw; omega
  have fV : (16 : ℤ) ∣ halfThetaRevCoeff 30 := by
    have gc := fd 30 (Or.inr (Or.inl rfl)); have fc := fr 30 (Or.inr (Or.inl rfl))
    rw [show lD 30 = 566 + sZ 27 D + sZ 24 D + sZ 21 D + sZ 19 D + sZ 18 D by
      dsimp only [lD, wP, List.foldr, df, dZ]
      simp only [Nat.sub_self, sW, sV, cond]; ring1] at fc
    have fg : (16 : ℤ) ∣ lC wL 30 := by
      rw [show lC wL 30 = 12944 + halfThetaRevCoeff 22 + 8 * halfThetaRevCoeff 19 by
        dsimp only [lC, wL, List.foldr, cf, cZ]; simp only [sW, sV, cond]; ring1]
      have h19 := vb 19 2 1 rfl (y6 rfl) (y6 rfl); clear * - fS h19; omega
    clear * - gc fc fg fv fw fx fy fA; omega
  have hs := fd 38 (Or.inr (Or.inr rfl)); have fc := fr 38 (Or.inr (Or.inr rfl))
  rw [show lD 38 = -55 + sZ 35 D + sZ 32 D + sZ 29 D + sZ 27 D + sZ 26 D +
      sZ 24 D + sZ 21 D + 2 * sZ 18 D by
    dsimp only [lD, wP, List.foldr, df, dZ]; simp only [sW, sV, cond]; ring1] at fc
  have fh : (16 : ℤ) ∣ lC wL 38 := by
    rw [show lC wL 38 = -1252 + halfThetaRevCoeff 30 + 8 * halfThetaRevCoeff 27 +
        12 * halfThetaRevCoeff 24 + 8 * halfThetaRevCoeff 22 + 8 * halfThetaRevCoeff 21 +
        6 * halfThetaRevCoeff 18 by
      dsimp only [lC, wL, List.foldr, cf, cZ]; simp only [sW, sV, cond]; ring1]
    have h27 := vb 27 2 1 rfl (y6 rfl) (y6 rfl)
    clear * - fV h27 fT fS fR fQ; omega
  rw [uX]; clear * - hs fc fh fv fx fy fz fA fB fC fD; omega
/-- Initial terms of `C`, `A259938`, `A355151`, `A354651`, and sharpness of `valBound8`. -/
theorem halfThetaRev_two_adic_spectrum_sharp :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map halfThetaRevCoeff =
      [1, 0, 0, 1, 0, 0, 4, 0, -1, 22, 0, -13, 140, 0, -136, 970]) ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map a259938Coeff =
      [1, 0, 0, -1, 0, 0, 4, 0, -1, -22, 0, 13, 140, 0, -136, -970]) ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map a355151 =
      [1, -1, 1, 0, -3, 9, -15, 6, 56, -222, 456, -322]) ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map a354651 =
      [1, 1, 1, 2, 5, 11, 25, 64, 168, 434, 1136, 3046]) ∧
    halfThetaRevCoeff 38 ≡ 8 [ZMOD 16] ∧
    (∀ j : ℕ, j < 8 → ∃ r : ℕ, 1 ≤ r ∧ r % 8 = j ∧ (2 : ℤ) ^ valBound8 j ∣ halfThetaRevCoeff r ∧
        ¬((2 : ℤ) ^ (valBound8 j + 1) ∣ halfThetaRevCoeff r)) := by
  have hJ := yI.2
  have h16 : ∀ k ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ),
      k ≠ 0 ∧ k ≤ 16 := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> exact ⟨y9 rfl, y6 rfl⟩
  have h12 : ∀ n ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ),
      1 ≤ n ∧ n ≤ 12 := fun n hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨y6 rfl, y6 rfl⟩
  have f8 : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map halfThetaRevCoeff =
      [1, 0, 0, 1, 0, 0, 4, 0, -1, 22, 0, -13, 140, 0, -136, 970] :=
    (List.map_congr_left fun k hk => hJ k (h16 k hk).2).trans rfl
  have f5 : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map a259938Coeff =
      [1, 0, 0, -1, 0, 0, 4, 0, -1, -22, 0, 13, 140, 0, -136, -970] :=
    (List.map_congr_left (g := fun k => (-1 : ℤ) ^ (k + 1) * cZ k) fun k hk => by
      rw [a259938Coeff, if_neg (h16 k hk).1, hJ k (h16 k hk).2]).trans rfl
  have f4 : ∀ (u : ℤ) (n : ℕ), 1 ≤ n → n ≤ 12 → mobiusThetaCoeff u n =
      let g := fun i => if i < n then (-u) ^ (n - 1 - i) *
        ((Nat.descFactorial (n - 1) i / Nat.factorial i : ℕ) : ℤ) * cZ (i + 1) else 0
      g 0 + (g 3 + (g 6 + (g 8 + (g 9 + g 11)))) :=
    fun u n hn1 hn12 => by
      have he : mobiusThetaCoeff u n = ∑ i ∈ range n, (-u) ^ (n - 1 - i) *
          ((Nat.descFactorial (n - 1) i / Nat.factorial i : ℕ) : ℤ) * cZ (i + 1) := by
        rw [mobiusThetaCoeff, if_neg (by omega), rP]; exact sum_bij (fun r _ => r - 1)
          (fun r hr => r1.mpr (by have := r2.mp hr; omega))
          (fun a ha b hb _ => by have := r2.mp ha; have := r2.mp hb; omega)
          (fun i hi => ⟨i + 1, r2.mpr ⟨by omega, by have := r1.mp hi; omega⟩, by omega⟩)
          fun r hr => by
            have := r2.mp hr
            rw [show n - 1 - (r - 1) = n - r by omega, show r - 1 + 1 = r by omega,
              ← Nat.choose_eq_descFactorial_div_factorial, hJ r (by omega)]
      have hs : mobiusThetaCoeff u n = ∑ i ∈ ({0, 3, 6, 8, 9, 11} : Finset ℕ),
          if i < n then (-u) ^ (n - 1 - i) *
            ((Nat.descFactorial (n - 1) i / Nat.factorial i : ℕ) : ℤ) * cZ (i + 1) else 0 := by
        rw [he, ← sum_filter (fun i => i < n)]
        refine (sum_subset (fun i hi => r1.mpr (mem_filter.mp hi).2) fun i hi hni => ?_).symm
        have := r1.mp hi; simp only [mem_filter, mem_insert, mem_singleton] at hni
        rw [show cZ (i + 1) = 0 by
          rcases (show i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 10 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, mul_zero]
      rw [hs]
      repeat rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega)]
      rw [sum_singleton]
  have f6 : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map a355151 =
      [1, -1, 1, 0, -3, 9, -15, 6, 56, -222, 456, -322] :=
    (List.map_congr_left fun n hn => f4 1 n (h12 n hn).1 (h12 n hn).2).trans rfl
  have f7 : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map a354651 =
      [1, 1, 1, 2, 5, 11, 25, 64, 168, 434, 1136, 3046] :=
    (List.map_congr_left fun n hn => f4 (-1) n (h12 n hn).1 (h12 n hn).2).trans rfl
  refine ⟨f8, f5, f6, f7, yZ, fun j hj => ?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨16, y6 rfl, rfl, ?_, ?_⟩ <;> rw [hJ 16 le_rfl]
    · exact ⟨485, rfl⟩
    · exact fun ⟨q, h⟩ => by change (970 : ℤ) = 4 * q at h; omega
  · refine ⟨1, le_rfl, rfl, ⟨1, rfl⟩, ?_⟩; rw [hJ 1 (y6 rfl)]
    exact fun ⟨q, h⟩ => by change (1 : ℤ) = 2 * q at h; omega
  · refine ⟨10, y6 rfl, rfl, ?_, ?_⟩ <;> rw [hJ 10 (y6 rfl)]
    · exact ⟨11, rfl⟩
    · exact fun ⟨q, h⟩ => by change (22 : ℤ) = 4 * q at h; omega
  · have h := uX.mp (halfThetaRev_shift_congruences.2.2.2.2.2.2.1 0)
    rw [mul_zero, zero_add, zero_add, hJ 9 (y6 rfl), show cZ 9 = -1 from rfl] at h
    exact ⟨27, y6 rfl, rfl, by change (4 : ℤ) ∣ _; omega, by change ¬(8 : ℤ) ∣ _; omega⟩
  · refine ⟨4, y6 rfl, rfl, ?_, ?_⟩ <;> rw [hJ 4 (y6 rfl)]
    · exact ⟨1, rfl⟩
    · exact fun ⟨q, h⟩ => by change (1 : ℤ) = 2 * q at h; omega
  · have h := uX.mp (halfThetaRev_shift_congruences.2.2.2.2.2.2.2.2.2.1 0)
    rw [mul_zero, zero_add, zero_add, hJ 9 (y6 rfl), show cZ 9 = -1 from rfl] at h
    exact ⟨21, y6 rfl, rfl, by change (2 : ℤ) ∣ _; omega, by change ¬(4 : ℤ) ∣ _; omega⟩
  · have h := uX.mp yZ
    exact ⟨38, y6 rfl, rfl, by change (8 : ℤ) ∣ _; omega, by change ¬(16 : ℤ) ∣ _; omega⟩
  · refine ⟨7, y6 rfl, rfl, ?_, ?_⟩ <;> rw [hJ 7 (y6 rfl)]
    · exact ⟨1, rfl⟩
    · exact fun ⟨q, h⟩ => by change (4 : ℤ) = 8 * q at h; omega

/-- Proof of all three conjectures of Paul D. Hanna on OEIS A355151. -/
theorem a355151_hanna_conjectures : (∃! a : ℕ → ℤ, IsA355151Seq a) ∧ ∀ a : ℕ → ℤ, IsA355151Seq a →
        (∀ n : ℕ, a (4 * n) ≡ 0 [ZMOD 2]) ∧
        (∀ n : ℕ, a (4 * n + 1) ≡ a (4 * n + 2) [ZMOD 2] ∧ a (4 * n + 2) ≡ a (4 * n + 3) [ZMOD 2]) ∧
        (∀ n : ℕ, a (4 * n + 1) ≡ a (4 * n + 3) [ZMOD 4]) := by
  refine ⟨⟨a355151, a355151_and_a354651_spec.1, a355151_and_a354651_spec.2.1⟩, fun a ha => ?_⟩
  rw [a355151_and_a354651_spec.2.1 a ha]; exact ⟨mobiusTheta_mod_two_and_infinitude.2.1 1 odd_one,
    mobiusTheta_mod_two_and_infinitude.2.2.2.1 1 odd_one,
    (mobiusTheta_mod_four_hierarchy 1 odd_one).1⟩

/-- Proof of the companion conjectures of Paul D. Hanna on OEIS A354651. -/
theorem a354651_hanna_conjectures : (∃! b : ℕ → ℤ, IsA354651Seq b) ∧ ∀ b : ℕ → ℤ, IsA354651Seq b →
        (∀ n : ℕ, b (4 * n) ≡ 0 [ZMOD 2]) ∧
        (∀ n : ℕ, b (4 * n + 1) ≡ b (4 * n + 2) [ZMOD 2] ∧ b (4 * n + 2) ≡ b (4 * n + 3) [ZMOD 2]) ∧
        (∀ n : ℕ, b (4 * n + 1) ≡ b (4 * n + 3) [ZMOD 4]) ∧
        (∀ n : ℕ, b n ≡ a355151 n [ZMOD 2]) := by
  have j9 : Odd (-1 : ℤ) := ⟨-1, by ring⟩
  refine ⟨⟨a354651, a355151_and_a354651_spec.2.2.1, a355151_and_a354651_spec.2.2.2.1⟩,
    fun b hb => ?_⟩
  rw [a355151_and_a354651_spec.2.2.2.1 b hb]
  exact ⟨mobiusTheta_mod_two_and_infinitude.2.1 (-1) j9,
    mobiusTheta_mod_two_and_infinitude.2.2.2.1 (-1) j9, (mobiusTheta_mod_four_hierarchy (-1) j9).1,
    mobiusTheta_mod_two_and_infinitude.2.2.2.2.1 (-1) 1 j9 odd_one⟩
end OeisA355151

end
