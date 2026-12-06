module

public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

namespace OeisA355151

open Finset PowerSeries
noncomputable def thetaFour : PowerSeries ℤ := mk fun k => (if k = 0 then (1 : ℤ) else 0) +
      2 * ∑ n ∈ Icc 1 k, (-1 : ℤ) ^ n * (if n ^ 2 = k then 1 else 0)

noncomputable def halfTheta : PowerSeries ℤ := mk fun k =>
    ∑ n ∈ Icc 1 k, (-1 : ℤ) ^ (n - 1) * (if n ^ 2 = k then 1 else 0)

noncomputable def unsignedHalfTheta : PowerSeries ℤ := mk fun k =>
    ∑ n ∈ Icc 1 k, if n ^ 2 = k then (1 : ℤ) else 0

noncomputable def oddSquareTheta : PowerSeries ℤ := mk fun k =>
    ∑ m ∈ range k, if (2 * m + 1) ^ 2 = k then (1 : ℤ) else 0

noncomputable def ramanujanPsi : PowerSeries ℤ := mk fun k =>
    ∑ m ∈ range (k + 1), if m * (m + 1) = 2 * k then (1 : ℤ) else 0

noncomputable def thetaSumSeries (A : PowerSeries ℤ) : PowerSeries ℤ := mk fun k =>
    (if k = 0 then (1 : ℤ) else 0) + 2 * ∑ n ∈ Icc 1 k, (-1 : ℤ) ^ n * coeff k (A ^ (n ^ 2))

noncomputable def jacobiThetaFourProd : PowerSeries ℤ := mk fun k => coeff k
      (∏ n ∈ Icc 1 k, (1 - X ^ (2 * n)) * (1 - X ^ (2 * n - 1)) ^ 2)

noncomputable def eulerCubeProd : PowerSeries ℤ := mk fun k =>
    coeff k (∏ n ∈ Icc 1 k, (1 - X ^ n : PowerSeries ℤ) ^ 3)

noncomputable def lambertTwoSq : PowerSeries ℤ := mk fun k => (if k = 0 then (1 : ℤ) else 0) +
      4 * ∑ n ∈ Icc 1 k, if (2 * n - 1) ∣ k then (-1 : ℤ) ^ (n + k / (2 * n - 1) - 1) else 0

noncomputable def lambertFourSq : PowerSeries ℤ := mk fun k => (if k = 0 then (1 : ℤ) else 0) +
      8 * ∑ n ∈ Icc 1 k, if n ∣ k then (-1 : ℤ) ^ (n + k / n - 1) * (n : ℤ) else 0

def IsA355151Seq (a : ℕ → ℤ) : Prop := a 0 = 0 ∧ (1 - X : PowerSeries ℤ) =
      (1 + X) * thetaSumSeries (mk a)

def IsA354651Seq (b : ℕ → ℤ) : Prop := b 0 = 0 ∧ (1 - 3 * X : PowerSeries ℤ) =
      (1 - X) * thetaSumSeries (mk b)

noncomputable def ramanujanPsiInv : PowerSeries ℤ := mk fun k =>
    (Nat.rec (motive := fun _ => ℕ → ℤ) (fun j => if j = 0 then 1 else 0) (fun d go j =>
        if j ≤ d then go j
        else if j = d + 1 then -∑ i ∈ range (d + 1), go i * coeff (d + 1 - i) ramanujanPsi
        else 0) k) k

noncomputable def halfThetaRevCoeff (r : ℕ) : ℤ := (Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun d go j => if j ≤ d then go j else if j = d + 1 then if d = 0 then 1
        else -∑ m ∈ Icc 2 (d + 1), coeff m halfTheta * coeff (d + 1) (mk go ^ m)
      else 0) r) r

noncomputable def halfThetaRev : PowerSeries ℤ := mk halfThetaRevCoeff

noncomputable def a259938Coeff (r : ℕ) : ℤ :=
  if r = 0 then 0 else (-1 : ℤ) ^ (r + 1) * halfThetaRevCoeff r

noncomputable def oddSquareRevCoeff (m : ℕ) : ℤ := (Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun d go j => if j ≤ d then go j else if j = d + 1 then if d = 0 then 1
        else -∑ n ∈ Icc 2 (d + 1), coeff n oddSquareTheta * coeff (d + 1) (mk go ^ n)
      else 0) (8 * m + 1)) (8 * m + 1)

noncomputable def oddSquareRev : PowerSeries ℤ :=
  mk fun r => if r % 8 = 1 then oddSquareRevCoeff (r / 8) else 0

noncomputable def evenLiftSeries : PowerSeries ℤ := X + mk fun r =>
      ∑ k ∈ Icc 1 r, coeff r (halfThetaRev ^ (4 * k ^ 2))

noncomputable def mobiusThetaCoeff (u : ℤ) (n : ℕ) : ℤ := if n = 0 then 0
  else ∑ r ∈ Icc 1 n, (-u) ^ (n - r) * (Nat.choose (n - 1) (r - 1) : ℤ) * halfThetaRevCoeff r

noncomputable def mobiusThetaSeries (u : ℤ) : PowerSeries ℤ := mk (mobiusThetaCoeff u)

noncomputable def a355151 (n : ℕ) : ℤ := mobiusThetaCoeff 1 n

noncomputable def seriesA : PowerSeries ℤ := mobiusThetaSeries 1

noncomputable def a354651 (n : ℕ) : ℤ := mobiusThetaCoeff (-1) n

noncomputable def seriesB : PowerSeries ℤ := mobiusThetaSeries (-1)

noncomputable def parityBlock (m : ℕ) : ℤ := a355151 (8 * m + 1) % 2

def valBound8 (j : ℕ) : ℕ := match j % 8 with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 1
  | 6 => 3
  | _ => 2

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

theorem thetaFour_eq_and_subst : thetaFour = 1 - 2 * halfTheta ∧
      ∀ A : PowerSeries ℤ, coeff 0 A = 0 → subst A halfTheta = (mk fun k =>
              ∑ n ∈ Icc 1 k, (-1 : ℤ) ^ (n - 1) * coeff k (A ^ (n ^ 2))) ∧
          subst A thetaFour = thetaSumSeries A ∧
          thetaSumSeries A = 1 - 2 * subst A halfTheta := by sorry

theorem halfThetaRev_spec : halfThetaRevCoeff 0 = 0 ∧ halfThetaRevCoeff 1 = 1 ∧
      subst halfThetaRev halfTheta = X ∧
      subst halfTheta halfThetaRev = X ∧
      (∀ B : PowerSeries ℤ, coeff 0 B = 0 → subst B halfTheta = X → B = halfThetaRev) ∧
      subst (mk a259938Coeff) unsignedHalfTheta = X ∧
      subst unsignedHalfTheta (mk a259938Coeff) = X := by sorry

theorem mobiusTheta_functional_equation (u : ℤ) : ((1 + C u * X) *
        subst (mobiusThetaSeries u) halfTheta = X) ∧
      ((1 + C u * X) * thetaSumSeries (mobiusThetaSeries u) = 1 + C (u - 2) * X) ∧
      (∀ B : PowerSeries ℤ, coeff 0 B = 0 → (1 + C u * X) * thetaSumSeries B = 1 + C (u - 2) * X →
        B = mobiusThetaSeries u) ∧
      (∀ n : ℕ, 1 ≤ n → halfThetaRevCoeff n =
          ∑ k ∈ Icc 1 n, u ^ (n - k) * (Nat.choose (n - 1) (k - 1) : ℤ) * mobiusThetaCoeff u k) ∧
      (∀ v : ℤ, ∀ W : PowerSeries ℤ, (1 + C (v - u) * X) * W = X →
        subst W (mobiusThetaSeries u) = mobiusThetaSeries v) := by sorry

theorem a355151_and_a354651_spec : IsA355151Seq a355151 ∧
      (∀ a : ℕ → ℤ, IsA355151Seq a → a = a355151) ∧
      IsA354651Seq a354651 ∧
      (∀ b : ℕ → ℤ, IsA354651Seq b → b = a354651) ∧
      ((1 - X) * (1 + subst seriesB halfTheta) = 1) ∧
      (∃ Q : PowerSeries ℤ, coeff 0 Q = 0 ∧
        (1 + thetaFour) * Q = 1 - thetaFour ∧ subst Q seriesA = X) ∧
      thetaSumSeries seriesA * thetaSumSeries (subst (-X) seriesA) = 1 ∧
      (∀ W : PowerSeries ℤ, (1 - 2 * X) * W = X → subst W seriesA = seriesB) := by sorry

theorem oddSquareRev_and_lagrange : oddSquareTheta =
        X * subst (X ^ 8 : PowerSeries ℤ) ramanujanPsi ∧
      ramanujanPsi * ramanujanPsiInv = 1 ∧
      subst oddSquareRev oddSquareTheta = X ∧
      subst oddSquareTheta oddSquareRev = X ∧
      halfThetaRev = subst evenLiftSeries oddSquareRev ∧
      (∀ m : ℕ, ((8 * m + 1 : ℕ) : ℤ) * oddSquareRevCoeff m =
          coeff m (ramanujanPsiInv ^ (8 * m + 1))) ∧
      (∀ m : ℕ, oddSquareRevCoeff m ≡ coeff m (ramanujanPsiInv ^ (8 * m + 1)) [ZMOD 2]) := by sorry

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
      (∀ q : ℕ, 1 ≤ q → (8 : ℤ) ∣ coeff (16 * q + 13) evenLiftSeries) := by sorry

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
      (∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ valBound16Mod8 r ∣ halfThetaRevCoeff r) := by sorry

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
    {m : ℕ | Odd (oddSquareRevCoeff m)}.Infinite := by sorry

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
        mobiusThetaCoeff u (16 * j + 10) - mobiusThetaCoeff u (16 * j + 14) [ZMOD 4]) := by sorry

theorem mobiusTheta_mod_eight_supercongruences (u : ℤ) (hu : Odd u) : (∀ m : ℕ,
      mobiusThetaCoeff u (8 * m + 1) + mobiusThetaCoeff u (8 * m + 3) +
        mobiusThetaCoeff u (8 * m + 5) + mobiusThetaCoeff u (8 * m + 7) ≡ 0 [ZMOD 8]) ∧
    (∀ m : ℕ, (mobiusThetaCoeff u (8 * m + 1) - mobiusThetaCoeff u (8 * m + 3)) +
        (mobiusThetaCoeff u (8 * m + 5) - mobiusThetaCoeff u (8 * m + 7)) ≡
      2 * u * (mobiusThetaCoeff u (8 * m + 2) - mobiusThetaCoeff u (8 * m + 6)) [ZMOD 8]) ∧
    (∀ m : ℕ, ∑ j ∈ range 4, (mobiusThetaCoeff u (16 * m + 4 * j + 1) -
          mobiusThetaCoeff u (16 * m + 4 * j + 3)) ≡ 0 [ZMOD 8]) ∧
    (∀ m : ℕ, mobiusThetaCoeff u (16 * m + 1) + mobiusThetaCoeff u (16 * m + 5) +
        mobiusThetaCoeff u (16 * m + 9) + mobiusThetaCoeff u (16 * m + 13) ≡ 0 [ZMOD 4]) := by sorry

theorem halfThetaRev_and_mobiusTheta_mod_three :
    (∀ m : ℕ, halfThetaRevCoeff (3 * m + 2) ≡ 0 [ZMOD 3]) ∧
    halfThetaRevCoeff 3 ≡ 0 [ZMOD 3] ∧
    halfThetaRevCoeff 6 ≡ 0 [ZMOD 3] ∧
    (∀ m : ℕ, 3 ≤ m → halfThetaRevCoeff (3 * m) ≡ -halfThetaRevCoeff (3 * m - 8) [ZMOD 3]) ∧
    (∀ u : ℤ, ¬((3 : ℤ) ∣ u) →
      (∀ n : ℕ, mobiusThetaCoeff u (3 * n + 2) ≡ -u * mobiusThetaCoeff u (3 * n + 1) [ZMOD 3]) ∧
      (∀ n : ℕ, 2 ≤ n → mobiusThetaCoeff u (3 * n) - u * mobiusThetaCoeff u (3 * n - 3) +
          mobiusThetaCoeff u (3 * n - 6) ≡
        mobiusThetaCoeff u (3 * n - 2) - u * mobiusThetaCoeff u (3 * n - 5) [ZMOD 3])) := by sorry

theorem jacobi_product_and_lambert_identities : thetaFour = jacobiThetaFourProd ∧
    (eulerCubeProd = mk fun k => ∑ m ∈ range (k + 1),
        if m * (m + 1) = 2 * k then (-1 : ℤ) ^ m * (2 * m + 1 : ℤ) else 0) ∧
    (∀ k : ℕ, coeff k ramanujanPsi ≡ coeff k eulerCubeProd [ZMOD 2]) ∧
    thetaFour ^ 2 = lambertTwoSq ∧
    thetaFour ^ 4 = lambertFourSq ∧
    (∀ u : ℤ, (1 + C u * X) * subst (mobiusThetaSeries u) jacobiThetaFourProd = 1 + C (u - 2) * X ∧
      (1 + C u * X) ^ 2 * subst (mobiusThetaSeries u) lambertTwoSq = (1 + C (u - 2) * X) ^ 2 ∧
      (1 + C u * X) ^ 4 * subst (mobiusThetaSeries u) lambertFourSq = (1 + C (u - 2) * X) ^ 4) := by
  sorry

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
        ¬((2 : ℤ) ^ (valBound8 j + 1) ∣ halfThetaRevCoeff r)) := by sorry

theorem a355151_hanna_conjectures : (∃! a : ℕ → ℤ, IsA355151Seq a) ∧ ∀ a : ℕ → ℤ, IsA355151Seq a →
        (∀ n : ℕ, a (4 * n) ≡ 0 [ZMOD 2]) ∧
        (∀ n : ℕ, a (4 * n + 1) ≡ a (4 * n + 2) [ZMOD 2] ∧ a (4 * n + 2) ≡ a (4 * n + 3) [ZMOD 2]) ∧
        (∀ n : ℕ, a (4 * n + 1) ≡ a (4 * n + 3) [ZMOD 4]) := by sorry

theorem a354651_hanna_conjectures : (∃! b : ℕ → ℤ, IsA354651Seq b) ∧ ∀ b : ℕ → ℤ, IsA354651Seq b →
        (∀ n : ℕ, b (4 * n) ≡ 0 [ZMOD 2]) ∧
        (∀ n : ℕ, b (4 * n + 1) ≡ b (4 * n + 2) [ZMOD 2] ∧ b (4 * n + 2) ≡ b (4 * n + 3) [ZMOD 2]) ∧
        (∀ n : ℕ, b (4 * n + 1) ≡ b (4 * n + 3) [ZMOD 4]) ∧
        (∀ n : ℕ, b n ≡ a355151 n [ZMOD 2]) := by sorry

end OeisA355151

end
