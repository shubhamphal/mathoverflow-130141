module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace Mathoverflow130141

section

open MvPolynomial IsLocalRing Finset Module
open Submodule (span span_le subset_span span_mono mem_span_singleton mem_span_range_iff_exists_fun
  eq_top_of_finrank_eq eq_of_le_of_finrank_eq finrank_mono finrank_le finrank_eq_zero zero_mem
  mem_top finrank_sup_add_finrank_inf_eq finrank_map_le)
open Matrix (cons_val_zero cons_val_one)
open LinearMap (ker finrank_range_add_finrank_ker range_eq_bot)
open Derivation (leibniz)
open Pi (single single_apply)
open Quotient (exists_rep ind₂ map₂ mk sound)
open List (ofFn ofFn_succ)
open Option (map_eq_some_iff)
open Fin (isValue sum_univ_three sum_univ_two sum_univ_four)
open Function (ne_iff)
open Polynomial (IsRoot degree_eq_natDegree finsetSum_coeff leadingCoeff leadingCoeff_X_sub_C)
open Polynomial (leadingCoeff_mul natDegree_C_mul_X_pow natDegree_C_mul_le natDegree_add_le)

inductive MagmaTerm (α : Type) : Type
  | var : α → MagmaTerm α
  | op : MagmaTerm α → MagmaTerm α → MagmaTerm α
def MagmaTerm.subst {α β : Type} : MagmaTerm α → (α → MagmaTerm β) → MagmaTerm β
  | .var a, σ => σ a
  | .op s t, σ => .op (s.subst σ) (t.subst σ)
def MagmaTerm.mapVars {α β : Type} (g : α → β) (w : MagmaTerm α) : MagmaTerm β :=
  w.subst (fun a => .var (g a))
def MagmaTerm.nodeCount {α : Type} : MagmaTerm α → ℕ
  | .var _ => 0
  | .op s t => 1 + s.nodeCount + t.nodeCount
def MagmaTerm.evalTotal {α M : Type} (f : M → M → M) (v : α → M) : MagmaTerm α → M
  | .var a => v a
  | .op s t => f (s.evalTotal f v) (t.evalTotal f v)
def AxiomFamily : Type :=
  (k : ℕ) → MagmaTerm (Fin k) → MagmaTerm (Fin k) → Prop
inductive EquationalClosure (E : AxiomFamily) : MagmaTerm ℕ → MagmaTerm ℕ → Prop
  | refl (t : MagmaTerm ℕ) : EquationalClosure E t t
  | symm {s t : MagmaTerm ℕ} : EquationalClosure E s t → EquationalClosure E t s
  | trans {s t u : MagmaTerm ℕ} :
      EquationalClosure E s t → EquationalClosure E t u → EquationalClosure E s u
  | congr {s₁ s₂ t₁ t₂ : MagmaTerm ℕ} :
      EquationalClosure E s₁ s₂ → EquationalClosure E t₁ t₂ →
      EquationalClosure E (.op s₁ t₁) (.op s₂ t₂)
  | subst {k : ℕ} {u₁ u₂ : MagmaTerm (Fin k)} :
      E k u₁ u₂ → (σ : Fin k → MagmaTerm ℕ) →
      EquationalClosure E (u₁.subst σ) (u₂.subst σ)
def IsDerivedIdentity (E : AxiomFamily) {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) : Prop :=
  EquationalClosure E (w₁.mapVars Fin.val) (w₂.mapVars Fin.val)
def ModelsAxioms (E : AxiomFamily) (M : Type) (f : M → M → M) : Prop :=
  ∀ (k : ℕ) (u₁ u₂ : MagmaTerm (Fin k)), E k u₁ u₂ →
    ∀ v : Fin k → M, u₁.evalTotal f v = u₂.evalTotal f v
def freeAlgebraSetoid (E : AxiomFamily) (n : ℕ) : Setoid (MagmaTerm (Fin n)) where
  r := IsDerivedIdentity E
  iseqv := ⟨fun _ => .refl _, fun h => .symm h, fun h₁ h₂ => .trans h₁ h₂⟩
def FreeAlgebra (E : AxiomFamily) (n : ℕ) : Type :=
  Quotient (freeAlgebraSetoid E n)
def freeOp (E : AxiomFamily) (n : ℕ) :
    FreeAlgebra E n → FreeAlgebra E n → FreeAlgebra E n :=
  Quotient.map₂ MagmaTerm.op (fun _ _ h₁ _ _ h₂ => EquationalClosure.congr h₁ h₂)
def freeGen (E : AxiomFamily) {n : ℕ} (i : Fin n) : FreeAlgebra E n :=
  Quotient.mk (freeAlgebraSetoid E n) (.var i)

theorem birkhoff_completeness (E : AxiomFamily) {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) :
    IsDerivedIdentity E w₁ w₂ ↔
      ∀ (M : Type) [Nonempty M] (f : M → M → M), ModelsAxioms E M f →
        ∀ v : Fin r → M, w₁.evalTotal f v = w₂.evalTotal f v := by
  sorry

def ProjEq {K : Type*} [Field K] {m : ℕ} (x y : Fin m → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ y = c • x
def OnCubic {K : Type*} [Field K] {m : ℕ} (F : MvPolynomial (Fin m) K) (x : Fin m → K) : Prop :=
  x ≠ 0 ∧ MvPolynomial.eval x F = 0
def IsSmoothCubic {K : Type*} [Field K] {m : ℕ} (F : MvPolynomial (Fin m) K) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous 3 ∧
    ∀ (L : Type) [Field L] [Algebra K L] (x : Fin m → L),
      x ≠ 0 → MvPolynomial.aeval x F = 0 →
      ∃ i : Fin m, MvPolynomial.aeval x (MvPolynomial.pderiv i F) ≠ 0
noncomputable def polarCoeff {K : Type*} [CommRing K] {m : ℕ}
    (F : MvPolynomial (Fin m) K) (x y : Fin m → K) (k : ℕ) : K :=
  (MvPolynomial.aeval
    (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) F).coeff k
noncomputable def secantPoint {K : Type*} [Field K] {m : ℕ}
    (F : MvPolynomial (Fin m) K) (x y : Fin m → K) : Option (Fin m → K) :=
  @ite _ (ProjEq x y ∨ (polarCoeff F x y 1 = 0 ∧ polarCoeff F x y 2 = 0))
    (Classical.propDecidable _)
    none
    (some (polarCoeff F x y 2 • x - polarCoeff F x y 1 • y))
noncomputable def strictSecantPoint {K : Type*} [Field K] {m : ℕ}
    (F : MvPolynomial (Fin m) K) (x y : Fin m → K) : Option (Fin m → K) :=
  @ite _ (ProjEq x y ∨ polarCoeff F x y 1 = 0 ∨ polarCoeff F x y 2 = 0)
    (Classical.propDecidable _)
    none
    (some (polarCoeff F x y 2 • x - polarCoeff F x y 1 • y))
noncomputable def evalTerm {K : Type*} [Field K] {m : ℕ} {α : Type}
    (F : MvPolynomial (Fin m) K) (pts : α → Fin m → K) :
    MagmaTerm α → Option (Fin m → K)
  | .var a => some (pts a)
  | .op s t =>
      match evalTerm F pts s, evalTerm F pts t with
      | some x, some y => secantPoint F x y
      | _, _ => none
noncomputable def evalTermStrict {K : Type*} [Field K] {m : ℕ} {α : Type}
    (F : MvPolynomial (Fin m) K) (pts : α → Fin m → K) :
    MagmaTerm α → Option (Fin m → K)
  | .var a => some (pts a)
  | .op s t =>
      match evalTermStrict F pts s, evalTermStrict F pts t with
      | some x, some y => strictSecantPoint F x y
      | _, _ => none
def HoldsOnAllCubics (m : ℕ) {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) : Prop :=
  ∀ (K : Type) [Field K] (F : MvPolynomial (Fin m) K), F.IsHomogeneous 3 →
    ∀ pts : Fin r → Fin m → K, (∀ i, OnCubic F (pts i)) →
      ∀ q₁ q₂ : Fin m → K,
        evalTerm F pts w₁ = some q₁ → evalTerm F pts w₂ = some q₂ → ProjEq q₁ q₂
def IsSmoothRealizable (m : ℕ) {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) : Prop :=
  ∃ (K : Type) (_ : Field K) (F : MvPolynomial (Fin m) K) (pts : Fin r → Fin m → K),
    IsSmoothCubic F ∧ (∀ i, OnCubic F (pts i)) ∧
    evalTerm F pts w₁ ≠ none ∧ evalTerm F pts w₂ ≠ none
def IsStrictSmoothRealizable (m : ℕ) {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) : Prop :=
  ∃ (K : Type) (_ : Field K) (F : MvPolynomial (Fin m) K) (pts : Fin r → Fin m → K),
    IsSmoothCubic F ∧ (∀ i, OnCubic F (pts i)) ∧
    evalTermStrict F pts w₁ ≠ none ∧ evalTermStrict F pts w₂ ≠ none
def IsUniversallyUndefined (m : ℕ) {r : ℕ} (w : MagmaTerm (Fin r)) : Prop :=
  ∀ (K : Type) [Field K] (F : MvPolynomial (Fin m) K), F.IsHomogeneous 3 →
    ∀ pts : Fin r → Fin m → K, (∀ i, OnCubic F (pts i)) → evalTerm F pts w = none
def IsCubicIdentity (m : ℕ) {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) : Prop :=
  HoldsOnAllCubics m w₁ w₂ ∧ IsSmoothRealizable m w₁ w₂
def IsStrictCubicIdentity (m : ℕ) {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) : Prop :=
  HoldsOnAllCubics m w₁ w₂ ∧ IsStrictSmoothRealizable m w₁ w₂
def IsCubicSurfaceIdentity {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) : Prop :=
  IsCubicIdentity 4 w₁ w₂
def IsStrictCubicSurfaceIdentity {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)) : Prop :=
  IsStrictCubicIdentity 4 w₁ w₂
def ThreeVarCubicAxioms : AxiomFamily :=
  fun k u₁ u₂ => k ≤ 3 ∧ IsCubicSurfaceIdentity u₁ u₂
def PlaneCubicAxioms : AxiomFamily :=
  fun _ u₁ u₂ => IsCubicIdentity 3 u₁ u₂
def CubicSurfaceAxioms : AxiomFamily :=
  fun _ u₁ u₂ => IsCubicSurfaceIdentity u₁ u₂
def StrictCubicSurfaceAxioms : AxiomFamily :=
  fun _ u₁ u₂ => IsStrictCubicSurfaceIdentity u₁ u₂
def commLHS : MagmaTerm (Fin 2) :=
  .op (.var 0) (.var 1)
def commRHS : MagmaTerm (Fin 2) :=
  .op (.var 1) (.var 0)
def steinerLHS : MagmaTerm (Fin 2) :=
  .op (.var 0) (.op (.var 0) (.var 1))
def steinerRHS : MagmaTerm (Fin 2) :=
  .var 1
def threeVarMedialLHS : MagmaTerm (Fin 3) :=
  .op (.var 1) (.op (.op (.var 0) (.var 2)) (.op (.var 1) (.var 2)))
def threeVarMedialRHS : MagmaTerm (Fin 3) :=
  .op (.var 2) (.op (.op (.var 0) (.var 1)) (.op (.var 1) (.var 2)))
def medialLHS : MagmaTerm (Fin 4) :=
  .op (.op (.var 0) (.var 1)) (.op (.var 2) (.var 3))
def medialRHS : MagmaTerm (Fin 4) :=
  .op (.op (.var 0) (.var 2)) (.op (.var 1) (.var 3))
def tangentTerm {α : Type} (u a b : MagmaTerm α) : MagmaTerm α :=
  .op (.op a b) (.op (.op u a) (.op u b))
def tangentChordLHS : MagmaTerm (Fin 4) :=
  .op (.var 0) (.op (tangentTerm (.var 0) (.var 1) (.var 2))
    (tangentTerm (.var 0) (.var 1) (.var 3)))
def tangentChordRHS : MagmaTerm (Fin 4) :=
  .var 0
def tangentSecantTerm : MagmaTerm (Fin 4) :=
  .op (tangentTerm (.var 0) (.var 1) (.var 2)) (tangentTerm (.var 0) (.var 1) (.var 3))
def strictTangentLHS : MagmaTerm (Fin 4) :=
  .op (.op (.var 0) (.var 1)) (.op (.var 0) (.op tangentSecantTerm (.var 1)))
def strictTangentRHS : MagmaTerm (Fin 4) :=
  .op (.var 0) (.op (.op tangentSecantTerm (.var 1))
    (.op tangentSecantTerm (.op (.var 0) (.var 1))))
noncomputable def fermatCubic (K : Type*) [CommRing K] (m : ℕ) : MvPolynomial (Fin m) K :=
  ∑ i : Fin m, MvPolynomial.X i ^ 3

theorem polar_tangent_identity {K : Type} [Field K] {m : ℕ}
    (F : MvPolynomial (Fin m) K) (hF : F.IsHomogeneous 3)
    {u a b t : Fin m → K} (hu : OnCubic F u) (ha : OnCubic F a) (hb : OnCubic F b)
    (ht : evalTerm F ![u, a, b] (tangentTerm (.var 0) (.var 1) (.var 2)) = some t) :
    OnCubic F t ∧ polarCoeff F u t 1 = 0 ∧ LinearIndependent K ![u, a, b] ∧
      (polarCoeff F u a 1 ≠ 0 ∨ polarCoeff F u b 1 ≠ 0) := by
  sorry

theorem plane_tangent_collapse {K : Type} [Field K] {m : ℕ}
    (F : MvPolynomial (Fin m) K) (hF : F.IsHomogeneous 3)
    (W : Submodule K (Fin m → K)) (hW : Module.finrank K W ≤ 3)
    {u a₁ b₁ a₂ b₂ t₁ t₂ : Fin m → K}
    (hu : OnCubic F u) (ha₁ : OnCubic F a₁) (hb₁ : OnCubic F b₁)
    (ha₂ : OnCubic F a₂) (hb₂ : OnCubic F b₂)
    (huW : u ∈ W) (ha₁W : a₁ ∈ W) (hb₁W : b₁ ∈ W) (ha₂W : a₂ ∈ W) (hb₂W : b₂ ∈ W)
    (ht₁ : evalTerm F ![u, a₁, b₁] (tangentTerm (.var 0) (.var 1) (.var 2)) = some t₁)
    (ht₂ : evalTerm F ![u, a₂, b₂] (tangentTerm (.var 0) (.var 1) (.var 2)) = some t₂) :
    ProjEq t₁ t₂ := by
  sorry

theorem plane_cubic_medial {K : Type} [Field K] {m : ℕ}
    (F : MvPolynomial (Fin m) K) (hF : F.IsHomogeneous 3)
    (W : Submodule K (Fin m → K)) (hW : Module.finrank K W ≤ 3)
    (pts : Fin 4 → Fin m → K) (hpts : ∀ i, OnCubic F (pts i)) (hmem : ∀ i, pts i ∈ W)
    {q₁ q₂ : Fin m → K}
    (hq₁ : evalTerm F pts medialLHS = some q₁)
    (hq₂ : evalTerm F pts medialRHS = some q₂) :
    ProjEq q₁ q₂ := by
  sorry

theorem fundamental_threeVar_identities :
    (∀ m ≥ 3, IsStrictCubicIdentity m commLHS commRHS ∧
      IsStrictCubicIdentity m steinerLHS steinerRHS ∧
      IsStrictCubicIdentity m threeVarMedialLHS threeVarMedialRHS) ∧
    ThreeVarCubicAxioms 2 commLHS commRHS ∧
    ThreeVarCubicAxioms 2 steinerLHS steinerRHS ∧
    ThreeVarCubicAxioms 3 threeVarMedialLHS threeVarMedialRHS ∧
    IsStrictCubicIdentity 3 medialLHS medialRHS ∧
    PlaneCubicAxioms 4 medialLHS medialRHS ∧
    (∀ m ≥ 4, ¬ HoldsOnAllCubics m medialLHS medialRHS ∧
      ¬ IsCubicIdentity m medialLHS medialRHS) := by
  sorry

theorem tangentChord_isCubicIdentity :
    tangentChordLHS.nodeCount = 12 ∧
    tangentChordRHS.nodeCount = 0 ∧
    IsCubicSurfaceIdentity tangentChordLHS tangentChordRHS ∧
    (∀ m ≥ 4, IsCubicIdentity m tangentChordLHS tangentChordRHS) ∧
    IsUniversallyUndefined 3 tangentChordLHS := by
  sorry

theorem strictTangent_isStrictCubicIdentity :
    strictTangentLHS.nodeCount = 15 ∧
    strictTangentRHS.nodeCount = 27 ∧
    IsStrictCubicSurfaceIdentity strictTangentLHS strictTangentRHS ∧
    IsCubicSurfaceIdentity strictTangentLHS strictTangentRHS ∧
    (∀ m ≥ 4, IsStrictCubicIdentity m strictTangentLHS strictTangentRHS) ∧
    IsUniversallyUndefined 3 strictTangentLHS ∧
    IsUniversallyUndefined 3 strictTangentRHS := by
  sorry

def affineWeight {r : ℕ} : MagmaTerm (Fin r) → Fin r → ℤ
  | .var i => fun j => if j = i then 1 else 0
  | .op s t => fun j => -affineWeight s j - affineWeight t j
def constWeight {r : ℕ} : MagmaTerm (Fin r) → ℤ
  | .var _ => 0
  | .op s t => 1 - constWeight s - constWeight t
def IsWeightCollisionFree {r : ℕ} : MagmaTerm (Fin r) → Prop
  | .var _ => True
  | .op s t => IsWeightCollisionFree s ∧ IsWeightCollisionFree t ∧
      affineWeight s ≠ affineWeight t
def threeVarTangentLHS : MagmaTerm (Fin 3) :=
  .op (.var 0) (tangentTerm (.var 0) (.var 1) (.var 2))
def threeVarTangentRHS : MagmaTerm (Fin 3) :=
  .var 0
def ThreeVarBasisAxioms : AxiomFamily
  | 2, u₁, u₂ => (u₁ = commLHS ∧ u₂ = commRHS) ∨ (u₁ = steinerLHS ∧ u₂ = steinerRHS)
  | 3, u₁, u₂ => u₁ = threeVarTangentLHS ∧ u₂ = threeVarTangentRHS
  | _, _, _ => False
def PlaneCubicBasisAxioms : AxiomFamily
  | 2, u₁, u₂ => (u₁ = commLHS ∧ u₂ = commRHS) ∨ (u₁ = steinerLHS ∧ u₂ = steinerRHS)
  | 4, u₁, u₂ => u₁ = medialLHS ∧ u₂ = medialRHS
  | _, _, _ => False
noncomputable def foliumSurface (K : Type*) [CommRing K] : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 3 ^ 3 -
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3
def foliumPoint {K : Type*} [CommRing K] (t : K) : Fin 4 → K :=
  ![-t, t ^ 2, 1 - t ^ 3, 0]

theorem foliumSurface_smooth_and_secant :
    IsSmoothCubic (foliumSurface ℚ) ∧
    (∀ (K : Type) [Field K] {t : K}, t ≠ 0 → OnCubic (foliumSurface K) (foliumPoint t)) ∧
    (∀ (K : Type) [Field K] {t₁ t₂ : K}, t₁ ≠ 0 → t₂ ≠ 0 → t₁ ≠ t₂ →
      ∃ z : Fin 4 → K,
        secantPoint (foliumSurface K) (foliumPoint t₁) (foliumPoint t₂) = some z ∧
        ProjEq z (foliumPoint (t₁⁻¹ * t₂⁻¹))) := by
  sorry

def loopAdd {M : Type} (f : M → M → M) (e a b : M) : M :=
  f e (f a b)
def loopNeg {M : Type} (f : M → M → M) (e a : M) : M :=
  f (f e e) a
def loopNsmul {M : Type} (f : M → M → M) (e : M) : ℕ → M → M
  | 0, _ => e
  | n + 1, a => loopAdd f e a (loopNsmul f e n a)
def ThreeVarMedialAxioms : AxiomFamily
  | 2, w₁, w₂ => (w₁ = commLHS ∧ w₂ = commRHS) ∨ (w₁ = steinerLHS ∧ w₂ = steinerRHS)
  | 3, w₁, w₂ => w₁ = threeVarMedialLHS ∧ w₂ = threeVarMedialRHS
  | _, _, _ => False

theorem threeVar_and_plane_identity_iff :
    (∀ {m r : ℕ}, 3 ≤ m → r ≤ 3 → ∀ (w₁ w₂ : MagmaTerm (Fin r)),
      (IsCubicIdentity m w₁ w₂ ↔
        affineWeight w₁ = affineWeight w₂ ∧
          IsWeightCollisionFree w₁ ∧ IsWeightCollisionFree w₂) ∧
      (HoldsOnAllCubics m w₁ w₂ ↔
        affineWeight w₁ = affineWeight w₂ ∨
          ¬ IsWeightCollisionFree w₁ ∨ ¬ IsWeightCollisionFree w₂) ∧
      (IsCubicIdentity m w₁ w₂ ↔ IsCubicIdentity 3 w₁ w₂)) ∧
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)),
      (IsCubicIdentity 3 w₁ w₂ ↔
        affineWeight w₁ = affineWeight w₂ ∧
          IsWeightCollisionFree w₁ ∧ IsWeightCollisionFree w₂) ∧
      (HoldsOnAllCubics 3 w₁ w₂ ↔
        affineWeight w₁ = affineWeight w₂ ∨
          ¬ IsWeightCollisionFree w₁ ∨ ¬ IsWeightCollisionFree w₂)) := by
  sorry

theorem threeVar_and_plane_finite_basis :
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)),
      IsDerivedIdentity ThreeVarCubicAxioms w₁ w₂ ↔
        IsDerivedIdentity ThreeVarBasisAxioms w₁ w₂) ∧
    (∀ {r : ℕ}, r ≤ 3 → ∀ (w₁ w₂ : MagmaTerm (Fin r)),
      IsDerivedIdentity ThreeVarCubicAxioms w₁ w₂ ↔ affineWeight w₁ = affineWeight w₂) ∧
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)),
      IsDerivedIdentity PlaneCubicAxioms w₁ w₂ ↔
        IsDerivedIdentity PlaneCubicBasisAxioms w₁ w₂) ∧
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)),
      IsDerivedIdentity PlaneCubicAxioms w₁ w₂ ↔ affineWeight w₁ = affineWeight w₂) ∧
    IsCubicSurfaceIdentity threeVarTangentLHS threeVarTangentRHS ∧
    IsDerivedIdentity ThreeVarBasisAxioms threeVarMedialLHS threeVarMedialRHS ∧
    ¬ IsDerivedIdentity ThreeVarMedialAxioms threeVarTangentLHS threeVarTangentRHS := by
  sorry

theorem fourVar_not_implied_by_threeVar :
    IsCubicSurfaceIdentity tangentChordLHS tangentChordRHS ∧
    ¬ IsDerivedIdentity ThreeVarCubicAxioms tangentChordLHS tangentChordRHS ∧
    ¬ IsDerivedIdentity PlaneCubicAxioms tangentChordLHS tangentChordRHS ∧
    IsStrictCubicSurfaceIdentity strictTangentLHS strictTangentRHS ∧
    IsCubicSurfaceIdentity strictTangentLHS strictTangentRHS ∧
    ¬ IsDerivedIdentity ThreeVarCubicAxioms strictTangentLHS strictTangentRHS ∧
    ¬ IsDerivedIdentity PlaneCubicAxioms strictTangentLHS strictTangentRHS ∧
    ModelsAxioms PlaneCubicAxioms ℤ (fun a b => -a - b) ∧
    ModelsAxioms PlaneCubicAxioms ℤ (fun a b => 1 - a - b) := by
  sorry

end

theorem hyperplane_stabilization {m m' r : ℕ} (hm3 : 3 ≤ m) (hmm : m ≤ m') (hr : r ≤ m)
    (w₁ w₂ : MagmaTerm (Fin r)) :
    (HoldsOnAllCubics m w₁ w₂ ↔ HoldsOnAllCubics m' w₁ w₂) ∧
    (IsCubicIdentity m w₁ w₂ ↔ IsCubicIdentity m' w₁ w₂) ∧
    (IsStrictCubicIdentity m w₁ w₂ ↔ IsStrictCubicIdentity m' w₁ w₂) ∧
    (HoldsOnAllCubics m w₁ w₂ ↔
      ∀ (K : Type) [Field K] (F : MvPolynomial (Fin m) K), IsSmoothCubic F →
        ∀ pts : Fin r → Fin m → K, (∀ i, OnCubic F (pts i)) →
        ∀ q₁ q₂ : Fin m → K,
          evalTerm F pts w₁ = some q₁ → evalTerm F pts w₂ = some q₂ → ProjEq q₁ q₂) := by
  sorry

def surfaceCollapse4LHS : MagmaTerm (Fin 4) :=
  tangentTerm (tangentTerm (.var 0) (.var 1) (.var 2))
    (tangentTerm (.var 0) (.var 1) (.var 3)) (tangentTerm (.var 0) (.var 2) (.var 3))
def surfaceCollapse4RHS : MagmaTerm (Fin 4) :=
  tangentTerm (tangentTerm (.var 0) (.var 1) (.var 2))
    (tangentTerm (.var 0) (.var 1) (.var 3))
    (tangentTerm (.var 0) (.var 1) (.op (.var 2) (.var 3)))
def surfaceMedial4LHS : MagmaTerm (Fin 4) :=
  .op (.op (tangentTerm (.var 0) (.var 1) (.var 2)) (tangentTerm (.var 0) (.var 1) (.var 3)))
      (.op (tangentTerm (.var 0) (.var 2) (.var 3))
           (tangentTerm (.var 0) (.var 1) (.op (.var 2) (.var 3))))
def surfaceMedial4RHS : MagmaTerm (Fin 4) :=
  .op (.op (tangentTerm (.var 0) (.var 1) (.var 2)) (tangentTerm (.var 0) (.var 2) (.var 3)))
      (.op (tangentTerm (.var 0) (.var 1) (.var 3))
           (tangentTerm (.var 0) (.var 1) (.op (.var 2) (.var 3))))
def surfaceCollapse5LHS : MagmaTerm (Fin 5) :=
  tangentTerm (tangentTerm (.var 0) (.var 1) (.var 2))
    (tangentTerm (.var 0) (.var 1) (.var 3)) (tangentTerm (.var 0) (.var 2) (.var 3))
def surfaceCollapse5RHS : MagmaTerm (Fin 5) :=
  tangentTerm (tangentTerm (.var 0) (.var 1) (.var 2))
    (tangentTerm (.var 0) (.var 1) (.var 3)) (tangentTerm (.var 0) (.var 1) (.var 4))
def surfaceMedial5LHS : MagmaTerm (Fin 5) :=
  .op (.op (tangentTerm (.var 0) (.var 1) (.var 2)) (tangentTerm (.var 0) (.var 1) (.var 3)))
      (.op (tangentTerm (.var 0) (.var 2) (.var 3)) (tangentTerm (.var 0) (.var 1) (.var 4)))
def surfaceMedial5RHS : MagmaTerm (Fin 5) :=
  .op (.op (tangentTerm (.var 0) (.var 1) (.var 2)) (tangentTerm (.var 0) (.var 2) (.var 3)))
      (.op (tangentTerm (.var 0) (.var 1) (.var 3)) (tangentTerm (.var 0) (.var 1) (.var 4)))

theorem fourVar_surface_identities :
    IsStrictCubicSurfaceIdentity surfaceCollapse4LHS surfaceCollapse4RHS ∧
    IsCubicSurfaceIdentity surfaceCollapse4LHS surfaceCollapse4RHS ∧
    (∀ m ≥ 4, IsStrictCubicIdentity m surfaceCollapse4LHS surfaceCollapse4RHS) ∧
    IsUniversallyUndefined 3 surfaceCollapse4LHS ∧
    IsUniversallyUndefined 3 surfaceCollapse4RHS ∧
    IsStrictCubicSurfaceIdentity surfaceMedial4LHS surfaceMedial4RHS ∧
    IsCubicSurfaceIdentity surfaceMedial4LHS surfaceMedial4RHS ∧
    (∀ m ≥ 4, IsStrictCubicIdentity m surfaceMedial4LHS surfaceMedial4RHS) ∧
    IsUniversallyUndefined 3 surfaceMedial4LHS ∧
    IsUniversallyUndefined 3 surfaceMedial4RHS := by
  sorry

theorem sharp_fiveVar_surface_vs_threefold :
    IsStrictCubicSurfaceIdentity surfaceCollapse5LHS surfaceCollapse5RHS ∧
    IsCubicSurfaceIdentity surfaceCollapse5LHS surfaceCollapse5RHS ∧
    IsUniversallyUndefined 3 surfaceCollapse5LHS ∧
    IsStrictCubicSurfaceIdentity surfaceMedial5LHS surfaceMedial5RHS ∧
    IsCubicSurfaceIdentity surfaceMedial5LHS surfaceMedial5RHS ∧
    IsUniversallyUndefined 3 surfaceMedial5LHS ∧
    (∀ m ≥ 5,
      ∃ (F : MvPolynomial (Fin m) ℚ) (pts : Fin 5 → Fin m → ℚ)
        (k₁ k₂ m₁ m₂ : Fin m → ℚ),
        IsSmoothCubic F ∧ (∀ i, OnCubic F (pts i)) ∧
        evalTermStrict F pts surfaceCollapse5LHS = some k₁ ∧
        evalTermStrict F pts surfaceCollapse5RHS = some k₂ ∧ ¬ ProjEq k₁ k₂ ∧
        evalTermStrict F pts surfaceMedial5LHS = some m₁ ∧
        evalTermStrict F pts surfaceMedial5RHS = some m₂ ∧ ¬ ProjEq m₁ m₂) ∧
    (∀ m ≥ 5, ¬ HoldsOnAllCubics m surfaceCollapse5LHS surfaceCollapse5RHS ∧
      ¬ HoldsOnAllCubics m surfaceMedial5LHS surfaceMedial5RHS) ∧
    (∀ {r m : ℕ}, r ≤ 4 → 4 ≤ m → ∀ (w₁ w₂ : MagmaTerm (Fin r)),
      (IsCubicIdentity 4 w₁ w₂ ↔ IsCubicIdentity m w₁ w₂) ∧
      (IsStrictCubicIdentity 4 w₁ w₂ ↔ IsStrictCubicIdentity m w₁ w₂)) := by
  sorry

def iterQuad : (k : ℕ) → Fin 4 → MagmaTerm (Fin (2 * k + 4))
  | 0, j => .var j
  | k + 1, j =>
      (iterQuad k j).subst fun i =>
        tangentTerm (.var 0) (.var 1) (.var ⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩)
def iterCollapseLHS (k : ℕ) : MagmaTerm (Fin (2 * k + 4)) :=
  tangentTerm (iterQuad k 0) (iterQuad k 1) (iterQuad k 2)
def iterCollapseRHS (k : ℕ) : MagmaTerm (Fin (2 * k + 4)) :=
  tangentTerm (iterQuad k 0) (iterQuad k 1) (iterQuad k 3)
def iterMedialLHS (k : ℕ) : MagmaTerm (Fin (2 * k + 4)) :=
  .op (.op (iterQuad k 0) (iterQuad k 1)) (.op (iterQuad k 2) (iterQuad k 3))
def iterMedialRHS (k : ℕ) : MagmaTerm (Fin (2 * k + 4)) :=
  .op (.op (iterQuad k 0) (iterQuad k 2)) (.op (iterQuad k 1) (iterQuad k 3))

theorem infinite_dimension_hierarchy (k : ℕ) :
    IsStrictCubicIdentity (k + 3) (iterCollapseLHS k) (iterCollapseRHS k) ∧
    IsCubicIdentity (k + 3) (iterCollapseLHS k) (iterCollapseRHS k) ∧
    IsStrictCubicIdentity (k + 3) (iterMedialLHS k) (iterMedialRHS k) ∧
    IsCubicIdentity (k + 3) (iterMedialLHS k) (iterMedialRHS k) ∧
    (1 ≤ k → ∀ m ≤ k + 2,
      IsUniversallyUndefined m (iterCollapseLHS k) ∧
      IsUniversallyUndefined m (iterCollapseRHS k) ∧
      IsUniversallyUndefined m (iterMedialLHS k) ∧
      IsUniversallyUndefined m (iterMedialRHS k)) ∧
    (∀ m ≥ k + 4,
      ∃ (K : Type) (hK : Field K) (F : MvPolynomial (Fin m) K)
        (pts : Fin (2 * k + 4) → Fin m → K) (c₁ c₂ m₁ m₂ : Fin m → K),
        @IsSmoothCubic K hK m F ∧
        (∀ i, @OnCubic K hK m F (pts i)) ∧
        @evalTermStrict K hK m _ F pts (iterCollapseLHS k) = some c₁ ∧
        @evalTermStrict K hK m _ F pts (iterCollapseRHS k) = some c₂ ∧
        ¬ @ProjEq K hK m c₁ c₂ ∧
        @evalTermStrict K hK m _ F pts (iterMedialLHS k) = some m₁ ∧
        @evalTermStrict K hK m _ F pts (iterMedialRHS k) = some m₂ ∧
        ¬ @ProjEq K hK m m₁ m₂) ∧
    (∀ m ≥ k + 4,
      ¬ HoldsOnAllCubics m (iterCollapseLHS k) (iterCollapseRHS k) ∧
      ¬ HoldsOnAllCubics m (iterMedialLHS k) (iterMedialRHS k)) := by
  sorry

theorem cubicSurfaceVariety_structure :
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)),
      IsDerivedIdentity StrictCubicSurfaceAxioms w₁ w₂ →
        IsDerivedIdentity CubicSurfaceAxioms w₁ w₂) ∧
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)),
      IsDerivedIdentity ThreeVarCubicAxioms w₁ w₂ →
        IsDerivedIdentity StrictCubicSurfaceAxioms w₁ w₂) ∧
    IsDerivedIdentity StrictCubicSurfaceAxioms tangentChordLHS tangentChordRHS ∧
    (∀ (M : Type) (f : M → M → M),
      ModelsAxioms StrictCubicSurfaceAxioms M f →
        (∀ x y, f x y = f y x) ∧
        (∀ x y, f x (f x y) = y) ∧
        (∀ x, Function.Bijective (f x)) ∧
        (∀ u x y, f (f u x) (f u y) = f (f u u) (f x y)) ∧
        (∀ u a b, (tangentTerm (.var 0) (.var 1) (.var 2)).evalTotal f ![u, a, b] = f u u) ∧
        (∀ u, f (f u u) (f u u) = f u u) ∧
        (∀ e, loopNsmul f e 2 (f e e) = e) ∧
        (∀ e a, loopNsmul f e 6 a = e)) ∧
    (∀ (M : Type) (f : M → M → M),
      ModelsAxioms CubicSurfaceAxioms M f →
        ModelsAxioms StrictCubicSurfaceAxioms M f) := by
  sorry

noncomputable def anisoCubic4 (K : Type*) [CommRing K] : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.C 7 * MvPolynomial.X 1 ^ 3 +
    MvPolynomial.C 49 * MvPolynomial.X 2 ^ 3 + MvPolynomial.C 2 * MvPolynomial.X 3 ^ 3
noncomputable def degenCubic3 : MvPolynomial (Fin 4) (LaurentSeries ℚ) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.C (HahnSeries.single 1 1) * anisoCubic4 (LaurentSeries ℚ)
noncomputable def degenCubic2 : MvPolynomial (Fin 4) (LaurentSeries ℚ) :=
  MvPolynomial.X 0 *
      (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 -
        MvPolynomial.X 0 ^ 2) +
    MvPolynomial.C (HahnSeries.single 1 1) * anisoCubic4 (LaurentSeries ℚ)
noncomputable def phi3 (x : {v : Fin 4 → LaurentSeries ℚ // OnCubic degenCubic3 v}) : ZMod 3 :=
  @ite _ ((x.1 1).orderTop < (x.1 0).orderTop ∧ (x.1 2).orderTop < (x.1 0).orderTop)
    (Classical.propDecidable _) 0
    (@ite _ ((x.1 0).orderTop < (x.1 1).orderTop ∧ (x.1 2).orderTop < (x.1 1).orderTop)
      (Classical.propDecidable _) 1 2)
noncomputable def phi2 (x : {v : Fin 4 → LaurentSeries ℚ // OnCubic degenCubic2 v}) : ZMod 2 :=
  @ite _ ((x.1 1).orderTop < (x.1 0).orderTop ∨ (x.1 2).orderTop < (x.1 0).orderTop ∨
      (x.1 3).orderTop < (x.1 0).orderTop) (Classical.propDecidable _) 1 0

section

open Finset (mem_range mem_insert mem_univ sum_congr sum_eq_single sum_eq_zero sum_sub_distrib
  add_sum_erase ne_of_mem_erase dvd_sum prod_eq_zero univ)
open Matrix (cons_val_zero cons_val_one cons_val)
open Function (comp_apply Injective Surjective update update_self update_of_ne
  iterate_succ_apply')
open Option (map_eq_some_iff ne_none_iff_exists' isSome_iff_exists)
open HahnSeries (single orderTop single_mul_single single_ne_zero coeff_single_of_ne coeff_sum
  coeff_zero orderTop_eq_top orderTop_le_of_coeff_ne_zero coeff_orderTop_ne)
open Finsupp (sum_fintype mapDomain mapDomain_single)
open RatFunc (X_ne_zero algebraMap_C algebraMap_X algebraMap_eq_C)
open IsAlgClosed (instInfinite)
open MvPolynomial (IsHomogeneous C X map eval rename aeval aeval_X aeval_C aeval_rename
  eval_X eval_C eval_eq' eval_rename map_X map_C map_map map_id map_rename map_injective
  coeff_C_mul coeff_map coeff_rename_mapDomain rename_C rename_X X_pow_eq_monomial
  C_mul isHomogeneous_C isHomogeneous_X notMem_support_iff)
open Polynomial (eval₂ hom_eval₂ eval₂_add eval₂_mul eval₂_C eval₂_pow eval₂_X eval₂_eq_sum_range
  leadingCoeff_ne_zero C_mul_X_pow_eq_monomial induction_on' algebraMap_eq coeff_X_pow)
open MagmaTerm (evalTotal mapVars)
open ZMod (intCast_zmod_eq_zero_iff_dvd)
open Quotient (mk lift sound exact inductionOn inductionOn₂)
open EquationalClosure (subst)

theorem valued_cubic_surface_homomorphisms :
    IsSmoothCubic degenCubic3 ∧
    (∀ a b : {v : Fin 4 → LaurentSeries ℚ // OnCubic degenCubic3 v},
      ProjEq a.1 b.1 → phi3 a = phi3 b) ∧
    (∀ a b c : {v : Fin 4 → LaurentSeries ℚ // OnCubic degenCubic3 v},
      secantPoint degenCubic3 a.1 b.1 = some c.1 → phi3 c = -phi3 a - phi3 b) ∧
    Function.Surjective phi3 ∧
    IsSmoothCubic degenCubic2 ∧
    (∀ a b : {v : Fin 4 → LaurentSeries ℚ // OnCubic degenCubic2 v},
      ProjEq a.1 b.1 → phi2 a = phi2 b) ∧
    (∀ a b c : {v : Fin 4 → LaurentSeries ℚ // OnCubic degenCubic2 v},
      secantPoint degenCubic2 a.1 b.1 = some c.1 → phi2 c = 1 - phi2 a - phi2 b) ∧
    Function.Surjective phi2 ∧
    (∀ {r : ℕ} {w₁ w₂ : MagmaTerm (Fin r)},
      IsCubicIdentity 4 w₁ w₂ → ∀ i : Fin r, (6 : ℤ) ∣ (affineWeight w₁ i - affineWeight w₂ i))
    := by
  sorry

def MedializeAxioms (E : AxiomFamily) : AxiomFamily :=
  fun k u₁ u₂ => E k u₁ u₂ ∨
    match k, u₁, u₂ with
    | 4, u₁, u₂ => u₁ = medialLHS ∧ u₂ = medialRHS
    | _, _, _ => False
def FreeMedialAlgebra (E : AxiomFamily) (n : ℕ) : Type :=
  FreeAlgebra (MedializeAxioms E) n
def HallQuasigroup81 : Type :=
  Fin 4 → ZMod 3
def hallOp (x y : HallQuasigroup81) : HallQuasigroup81 :=
  ![-x 0 - y 0, -x 1 - y 1, -x 2 - y 2, -x 3 - y 3 - (x 2 - y 2) * (x 0 * y 1 - x 1 * y 0)]

theorem medial_subvariety_classification :
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)), IsCubicSurfaceIdentity w₁ w₂ →
        ∀ i : Fin r, (6 : ℤ) ∣ (affineWeight w₁ i - affineWeight w₂ i)) ∧
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)), IsStrictCubicSurfaceIdentity w₁ w₂ →
        ∀ i : Fin r, (6 : ℤ) ∣ (affineWeight w₁ i - affineWeight w₂ i)) ∧
    affineWeight tangentChordLHS 0 - affineWeight tangentChordRHS 0 = -6 ∧
    affineWeight strictTangentLHS 0 - affineWeight strictTangentRHS 0 = 6 ∧
    (∀ (G : Type) [AddCommGroup G] (c : G),
      (ModelsAxioms CubicSurfaceAxioms G (fun a b => c - a - b) ↔
        (∀ g : G, 6 • g = 0) ∧ 2 • c = 0) ∧
      (ModelsAxioms StrictCubicSurfaceAxioms G (fun a b => c - a - b) ↔
        (∀ g : G, 6 • g = 0) ∧ 2 • c = 0)) ∧
    (∀ (M : Type) [Nonempty M] (f : M → M → M), ((ModelsAxioms CubicSurfaceAxioms M f ∧
          ∀ a b c d, f (f a b) (f c d) = f (f a c) (f b d)) ↔
        ∃ (G : Type) (hG : AddCommGroup G) (c : G) (φ : M ≃ G),
          (∀ g : G, @SMul.smul ℕ G hG.toAddMonoid.toSMul 6 g = hG.toZero.zero) ∧
          @SMul.smul ℕ G hG.toAddMonoid.toSMul 2 c = hG.toZero.zero ∧
          ∀ x y : M, φ (f x y) = @HSub.hSub G G G instHSub
              (@HSub.hSub G G G instHSub c (φ x)) (φ y)) ∧
      ((ModelsAxioms StrictCubicSurfaceAxioms M f ∧
          ∀ a b c d, f (f a b) (f c d) = f (f a c) (f b d)) ↔
        ModelsAxioms CubicSurfaceAxioms M f ∧
          ∀ a b c d, f (f a b) (f c d) = f (f a c) (f b d))) ∧
    (∀ {r : ℕ} (w₁ w₂ : MagmaTerm (Fin r)),
      (IsDerivedIdentity (MedializeAxioms CubicSurfaceAxioms) w₁ w₂ ↔
        ∀ i : Fin r, (6 : ℤ) ∣ (affineWeight w₁ i - affineWeight w₂ i)) ∧
      (IsDerivedIdentity (MedializeAxioms StrictCubicSurfaceAxioms) w₁ w₂ ↔
        ∀ i : Fin r, (6 : ℤ) ∣ (affineWeight w₁ i - affineWeight w₂ i))) := by
  sorry

theorem free_cubicSurface_algebras :
    (∀ n ≥ 1, Nat.card (FreeMedialAlgebra CubicSurfaceAxioms n) = 2 * 6 ^ (n - 1) ∧
      Nat.card (FreeMedialAlgebra StrictCubicSurfaceAxioms n) = 2 * 6 ^ (n - 1)) ∧
    Nat.card (FreeAlgebra CubicSurfaceAxioms 1) = 2 ∧
    Nat.card (FreeAlgebra StrictCubicSurfaceAxioms 1) = 2 ∧
    Nat.card (FreeAlgebra CubicSurfaceAxioms 2) = 12 ∧
    Nat.card (FreeAlgebra StrictCubicSurfaceAxioms 2) = 12 ∧
    Nat.card (FreeAlgebra CubicSurfaceAxioms 3) = 72 ∧
    Nat.card (FreeAlgebra StrictCubicSurfaceAxioms 3) = 72 ∧
    (∀ n ≥ 1, Infinite (FreeAlgebra PlaneCubicAxioms n) ∧
      Infinite (FreeAlgebra ThreeVarCubicAxioms n)) ∧
    Nat.card HallQuasigroup81 = 81 ∧
    ModelsAxioms ThreeVarCubicAxioms HallQuasigroup81 hallOp ∧
    ¬ IsDerivedIdentity ThreeVarCubicAxioms medialLHS medialRHS ∧
    (∀ v, tangentChordLHS.evalTotal hallOp v = tangentChordRHS.evalTotal hallOp v) ∧
    (∀ v, strictTangentLHS.evalTotal hallOp v = strictTangentRHS.evalTotal hallOp v) ∧
    (∀ v, surfaceCollapse5LHS.evalTotal hallOp v = surfaceCollapse5RHS.evalTotal hallOp v) ∧
    (∀ v, surfaceMedial5LHS.evalTotal hallOp v = surfaceMedial5RHS.evalTotal hallOp v) ∧
    (∀ (k : ℕ) (v : Fin (2 * k + 4) → HallQuasigroup81),
      (iterCollapseLHS k).evalTotal hallOp v = (iterCollapseRHS k).evalTotal hallOp v) ∧
    (∀ k ≥ 1, ∀ (v : Fin (2 * k + 4) → HallQuasigroup81),
      (iterMedialLHS k).evalTotal hallOp v = (iterMedialRHS k).evalTotal hallOp v) := by
  sorry

end

end Mathoverflow130141

end
