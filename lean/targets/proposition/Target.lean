import Mathlib

open scoped BigOperators

abbrev LszJointBasis (dA dB dC : ℕ) := Fin dA × Fin dB × Fin dC

/-- Definition 1, specialized to the three unordered cuts of three parties. -/
def LszIsGenuineTripartite {dA dB dC : ℕ} (ψ : LszJointBasis dA dB dC → ℂ) : Prop :=
  (¬ ∃ (u : Fin dA → ℂ) (v : Fin dB → Fin dC → ℂ),
    ∀ i j k, ψ (i, j, k) = u i * v j k) ∧
  (¬ ∃ (u : Fin dB → ℂ) (v : Fin dA → Fin dC → ℂ),
    ∀ i j k, ψ (i, j, k) = u j * v i k) ∧
  (¬ ∃ (u : Fin dC → ℂ) (v : Fin dA → Fin dB → ℂ),
    ∀ i j k, ψ (i, j, k) = u k * v i j)

/-- A finite family of POVMs. Within one party, zero effects can pad the outcome sets. -/
structure LszLocalPOVM (d settings outcomes : ℕ) where
  effect : Fin settings → Fin outcomes → Matrix (Fin d) (Fin d) ℂ
  effect_positive : ∀ x a, ∃ R : Matrix (Fin d) (Fin d) ℂ,
    effect x a = R.conjTranspose * R
  effect_sum : ∀ x, (∑ a : Fin outcomes, effect x a) = 1

abbrev LszBellTable (sA sB sC oA oB oC : ℕ) :=
  Fin sA → Fin sB → Fin sC → Fin oA → Fin oB → Fin oC → ℝ

/-- Born probabilities for the product of three local effects on one copy of the state. -/
noncomputable def lszBornTable {dA dB dC sA sB sC oA oB oC : ℕ}
    (ψ : LszJointBasis dA dB dC → ℂ) (A : LszLocalPOVM dA sA oA)
    (B : LszLocalPOVM dB sB oB) (C : LszLocalPOVM dC sC oC) :
    LszBellTable sA sB sC oA oB oC :=
  fun x y z a b c =>
    Complex.re (∑ i : LszJointBasis dA dB dC, ∑ j : LszJointBasis dA dB dC,
      star (ψ i) * A.effect x a i.1 j.1 * B.effect y b i.2.1 j.2.1 *
        C.effect z c i.2.2 j.2.2 * ψ j)

/-- A subnormalized deterministic mixture for a singleton versus a pair.
Both outputs of the pair may depend on both settings in that pair. -/
structure LszCutMixture (s₁ s₂ s₃ o₁ o₂ o₃ : ℕ) where
  size : ℕ
  weight : Fin size → ℝ
  weight_nonneg : ∀ h, 0 ≤ weight h
  singletonResponse : Fin size → Fin s₁ → Fin o₁
  pairResponse : Fin size → Fin s₂ → Fin s₃ → Fin o₂ × Fin o₃

noncomputable def lszCutMass {s₁ s₂ s₃ o₁ o₂ o₃ : ℕ}
    (model : LszCutMixture s₁ s₂ s₃ o₁ o₂ o₃) : ℝ :=
  ∑ h : Fin model.size, model.weight h

noncomputable def lszCutValue {s₁ s₂ s₃ o₁ o₂ o₃ : ℕ}
    (model : LszCutMixture s₁ s₂ s₃ o₁ o₂ o₃)
    (x : Fin s₁) (y : Fin s₂) (z : Fin s₃) (a : Fin o₁) (b : Fin o₂) (c : Fin o₃) : ℝ :=
  ∑ h : Fin model.size,
    if model.singletonResponse h x = a ∧ model.pairResponse h y z = (b, c)
    then model.weight h else 0

/-- Definition 2(ii), Eq. (1), after deterministic refinement within each cut.
The three cut mixtures share one total mass. -/
def LszIsS2Local {sA sB sC oA oB oC : ℕ} (p : LszBellTable sA sB sC oA oB oC) : Prop :=
  ∃ (cutA : LszCutMixture sA sB sC oA oB oC)
    (cutB : LszCutMixture sB sA sC oB oA oC)
    (cutC : LszCutMixture sC sA sB oC oA oB),
    lszCutMass cutA + lszCutMass cutB + lszCutMass cutC = 1 ∧
    ∀ x y z a b c,
      p x y z a b c =
        lszCutValue cutA x y z a b c + lszCutValue cutB y x z b a c +
          lszCutValue cutC z x y c a b

/-- Li–Scholin–Zhang, arXiv:2612.27125v1, PDF page 10, §5.
This is the affirmative proposition of the open existence question. -/
def wishpool_target_prop : Prop :=
  ∃ (dA dB dC : ℕ) (ψ : LszJointBasis dA dB dC → ℂ),
    0 < dA ∧ 0 < dB ∧ 0 < dC ∧
    (∑ i : LszJointBasis dA dB dC, Complex.normSq (ψ i)) = 1 ∧
    LszIsGenuineTripartite ψ ∧
    ∀ (sA sB sC oA oB oC : ℕ),
      0 < sA → 0 < sB → 0 < sC →
      0 < oA → 0 < oB → 0 < oC →
      ∀ (A : LszLocalPOVM dA sA oA) (B : LszLocalPOVM dB sB oB) (C : LszLocalPOVM dC sC oC),
        LszIsS2Local (lszBornTable ψ A B C)
