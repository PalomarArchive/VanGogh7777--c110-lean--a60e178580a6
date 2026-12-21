module
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

@[expose] public section

/-! # C110 ordinary spectroscopy, joint independent five-target physical reference
All claims are statement holes. Only physical definitions, measurement semantics and elementary well-definedness are provided. No proof of a target and no candidate-specific solution module is imported. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate BigOperators
namespace AbphLean.GRR01.HolonomyReduction

abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

end AbphLean.GRR01.HolonomyReduction
namespace GRR01.PhysicalGramRepair

abbrev FullIndex (m : ℕ) := Fin m × Fin 2

abbrev FullGram (m : ℕ) := Matrix (FullIndex m) (FullIndex m) ℂ

end GRR01.PhysicalGramRepair
namespace C110.Resources

def targetR (κ δ : ℝ) : ℝ := δ^2/(((16 : ℕ).cast : ℝ)*κ)

def targetB (N R : ℝ) : ℝ :=
  min (1/((2 : ℕ).cast : ℝ)) (min (R/((8 : ℕ).cast : ℝ)) (min (R^2/(((384 : ℕ).cast : ℝ)*N)) (min (R^2/(((48 : ℕ).cast : ℝ)*((12884901891 : ℕ).cast : ℝ)))
    (R^3/(((512 : ℕ).cast : ℝ)*((3 : ℕ).cast : ℝ)^(((3 : ℕ).cast : ℝ)/((2 : ℕ).cast : ℝ))*((49152 : ℕ).cast : ℝ)*((307 : ℕ).cast : ℝ))))))

def targetU (ρ N R : ℝ) : ℝ :=
  min (R/((4 : ℕ).cast : ℝ)) (min (ρ*targetB N R/(((1152 : ℕ).cast : ℝ)*N)) (ρ/(((2304 : ℕ).cast : ℝ)*N)))

def ordinaryStrength (Δ u : ℝ) : ℝ := Δ*u/((6 : ℕ).cast : ℝ)

end C110.Resources
namespace C110.SingleStrength
open AbphLean.GRR01.HolonomyReduction (QMat)

abbrev Spin := Fin 2

abbrev Pair := Fin 2

abbrev PairAmbient := Spin × Pair

def errorBudget (h Δ η β : ℝ) : ℝ := 2*h/Δ + η/h + β

def clipRadius (ρ x : ℝ) : ℝ := max ρ (min 1 x)

def decodedRadius (ρ h y : ℝ) : ℝ := clipRadius ρ (-y/h)

def cyclicNext (n : ℕ) : Equiv.Perm (ZMod n) where
  toFun i := i+1
  invFun i := i-1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

section
variable {d : Type*} [Fintype d] [DecidableEq d]

def IsGround (A : Matrix d d ℂ) (e : ℝ) : Prop :=
  (A - e • 1).PosSemidef ∧ ∃ v : d → ℂ, v ≠ 0 ∧ (A - e • 1) *ᵥ v = 0

theorem ground_of_shift [Nonempty d] (A : Matrix d d ℂ) (hA : A.IsHermitian) :
    ∃ e, IsGround A e := by
  obtain ⟨i, _, hi⟩ := Set.exists_min_image (Set.univ : Set d) hA.eigenvalues
    Set.finite_univ Set.univ_nonempty
  let e := hA.eigenvalues i
  let W : Matrix d d ℂ := hA.eigenvectorUnitary
  let shifted : d → ℂ := fun j => (hA.eigenvalues j - e : ℝ)
  have hd : (Matrix.diagonal shifted).PosSemidef := Matrix.PosSemidef.diagonal (by
    intro j
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hi j (Set.mem_univ j))))
  have hdiag : Matrix.diagonal shifted =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - e • 1 := by
    ext j k
    by_cases hjk : j = k
    · subst k
      simp [shifted, Matrix.diagonal]
    · simp [shifted, Matrix.diagonal, hjk]
  have hunit : W * Wᴴ = (1 : Matrix d d ℂ) := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hshift : A - e • 1 = W * Matrix.diagonal shifted * Wᴴ := by
    rw [hdiag, mul_sub, sub_mul]
    have hspec : A = W * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Wᴴ := by
      simpa [W, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
    rw [← hspec]
    simp only [mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hunit]
  refine ⟨e, ?_, WithLp.ofLp (hA.eigenvectorBasis i), ?_, ?_⟩
  · rw [hshift]
    exact hd.mul_mul_conjTranspose_same W
  · exact (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA.mulVec_eigenvectorBasis]
    simp [e]

def minimum [Nonempty d] (A : Matrix d d ℂ) (hA : A.IsHermitian) : ℝ :=
  Classical.choose (ground_of_shift A hA)

end

section
variable {κ p : Type*} [Fintype κ] [DecidableEq κ] [Fintype p] [DecidableEq p]

def complexController (K : Matrix κ κ ℝ) : Matrix κ κ ℂ := K.map Complex.ofReal

def routedPerturbation (K : Matrix κ κ ℝ) : Matrix (p × κ) (p × κ) ℂ :=
  (1 : Matrix p p ℂ) ⊗ₖ complexController K

def physicalOperator (H : κ → Matrix p p ℂ) (K : Matrix κ κ ℝ) (h : ℝ) :
    Matrix (p × κ) (p × κ) ℂ :=
  Matrix.blockDiagonal H + h • routedPerturbation K

omit [Fintype p] [Fintype κ] [DecidableEq κ] in

theorem routed_hermitian (K : Matrix κ κ ℝ) (hK : ∀ i j, K i j = K j i) :
    (routedPerturbation (p := p) K).IsHermitian := by
  change _ᴴ = _
  rw [routedPerturbation, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  congr 1
  ext a b
  simp [complexController, Matrix.conjTranspose_apply, hK b a]

omit [Fintype p] [Fintype κ] in

theorem physicalOperator_hermitian (H : κ → Matrix p p ℂ) (K : Matrix κ κ ℝ) (h : ℝ)
    (hH : ∀ i, (H i).IsHermitian) (hK : ∀ i j, K i j = K j i) :
    (physicalOperator H K h).IsHermitian := by
  change _ᴴ = _
  rw [physicalOperator, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
    (routed_hermitian (p := p) K hK).eq, Matrix.blockDiagonal_conjTranspose]
  congr 1
  congr 1
  exact funext (fun i => (hH i).eq)

end

def pairController : Matrix Pair Pair ℝ := !![(0:ℝ), -1; -1, 0]

theorem pairController_symmetric (i j : Pair) : pairController i j = pairController j i := by
  fin_cases i <;> fin_cases j <;> rfl

def pairTarget (δ : ℝ) : ℝ := min 1 (δ^2/((16 : ℕ).cast : ℝ))

def pairStrength (Δ δ : ℝ) : ℝ := Δ * pairTarget δ / ((6 : ℕ).cast : ℝ)

def pairBlock (r : ℝ) : Matrix (Spin × Pair) (Spin × Pair) ℂ :=
  r • routedPerturbation pairController

def pairGram (r : ℝ) : Matrix PairAmbient PairAmbient ℂ := 1 - pairBlock r

def pairSelector (i : Pair) : Matrix PairAmbient Spin ℂ :=
  fun a b => if a.2 = i then (1 : Matrix Spin Spin ℂ) a.1 b else 0

def canonicalPairFrame (r : ℝ) (i : Pair) : Matrix PairAmbient Spin ℂ :=
  CFC.sqrt (pairGram r) * pairSelector i

def pairProjector (r : ℝ) (i : Pair) : Matrix PairAmbient PairAmbient ℂ :=
  canonicalPairFrame r i * (canonicalPairFrame r i)ᴴ

section
variable {p : Type*} [Fintype p] [DecidableEq p]

def pairBundle (Q : Pair → Matrix p Spin ℂ) : Matrix p PairAmbient ℂ :=
  fun a b => Q b.2 a b.1

end



theorem two_label_achieves_requested_accuracy
    {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    (H : Pair → Matrix p p ℂ) (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hHherm : ∀ i, (H i).IsHermitian)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    (ρ r Δ δ η β y : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ r ∧ r ≤ 1)
    (hov : (Q 0)ᴴ * Q 1 = (r : ℂ) • U)
    (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgap : ∀ i, (H i - Δ • (1-Q i * (Q i)ᴴ)).PosSemidef)
    (hη : 0 ≤ η ∧ η ≤ Δ * (pairTarget δ)^2/18)
    (hβ : 0 ≤ β ∧ β ≤ pairTarget δ/3)
    (hy : |y - minimum (physicalOperator H pairController (pairStrength Δ δ))
      (physicalOperator_hermitian H pairController (pairStrength Δ δ)
        hHherm pairController_symmetric)| ≤ η + pairStrength Δ δ * β) :
    let rhat := decodedRadius ρ (pairStrength Δ δ) y
    (∀ i, (pairProjector rhat i).IsHermitian ∧ IsIdempotentElem (pairProjector rhat i) ∧
      (pairProjector rhat i).rank = 2) ∧
    ∃ J : Matrix PairAmbient p ℂ,
      (∀ x : EuclideanSpace ℂ p, x ∈ (pairBundle Q).toEuclideanLin.range →
        ‖J.toEuclideanLin x‖ = ‖x‖) ∧
      ∀ i, ‖pairProjector rhat i - J * (Q i * (Q i)ᴴ) * Jᴴ‖ ≤ δ := by sorry


section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def scalarForward (σ : Equiv.Perm κ) (w : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal w * σ.permMatrix ℝ

def ringWeight (ρ : ℝ) (rhat : κ → ℝ) (i : κ) : ℝ := -(ρ/2)/rhat i

def ringController (σ : Equiv.Perm κ) (ρ : ℝ) (rhat : κ → ℝ) : Matrix κ κ ℝ :=
  scalarForward σ (ringWeight ρ rhat) + (scalarForward σ (ringWeight ρ rhat))ᴴ

theorem ringController_symmetric (σ : Equiv.Perm κ) (ρ : ℝ) (rhat : κ → ℝ) (i j : κ) :
    ringController σ ρ rhat i j = ringController σ ρ rhat j i := by
  simp [ringController, add_comm]

end

abbrev UpperPair (α : Type*) [LT α] := {x : α × α // x.1 < x.2}

def sortedPair {α : Type*} [LinearOrder α] (a b : α) (h : a ≠ b) : UpperPair α :=
  ⟨(min a b,max a b),min_lt_max.mpr h⟩

theorem upperPair_card (α : Type*) [Fintype α] [LinearOrder α] :
    Fintype.card (UpperPair α) = (Fintype.card α).choose 2 := by
  rw [Fintype.card_subtype]
  exact Fintype.card_product_filter_lt

abbrev NonanchorId (k : ℕ) := Fin (k.choose 2)

def nonanchorEnum (k : ℕ) : NonanchorId k ≃ UpperPair (Fin k) :=
  (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_fin] using upperPair_card (Fin k))).symm

def edgeL {k : ℕ} (i : NonanchorId k) : Fin (k+1) := ((nonanchorEnum k i).1.1).succ

def edgeR {k : ℕ} (i : NonanchorId k) : Fin (k+1) := ((nonanchorEnum k i).1.2).succ

theorem edgeL_ne_zero {k : ℕ} (i : NonanchorId k) : edgeL i ≠ 0 := Fin.succ_ne_zero _

theorem edgeR_ne_zero {k : ℕ} (i : NonanchorId k) : edgeR i ≠ 0 := Fin.succ_ne_zero _

theorem edgeL_lt_edgeR {k : ℕ} (i : NonanchorId k) : edgeL i < edgeR i :=
  Fin.succ_lt_succ_iff.mpr (nonanchorEnum k i).2

theorem edgeL_ne_edgeR {k : ℕ} (i : NonanchorId k) : edgeL i ≠ edgeR i := (edgeL_lt_edgeR i).ne

abbrev EdgeCount (k : ℕ) := k.choose 2

abbrev BaseQuery (k : ℕ) :=
  UpperPair (Fin (k+1)) ⊕ (NonanchorId k ⊕ UpperPair (NonanchorId k))

def baseCount (k : ℕ) : ℕ := (k+1).choose 2 + k.choose 2 + (k.choose 2).choose 2

abbrev QueryWithOrientation (k : ℕ) (extra : Fin 2) := BaseQuery k ⊕ Fin extra.val

def wordOfFin {α : Type*} {n : ℕ} [NeZero n] (w : Fin n → α) : ZMod n → α :=
  fun i => w ⟨i.val,ZMod.val_lt i⟩

def triangleSlots {α : Type*} (o a b : α) : ZMod 3 → α := wordOfFin ![o,a,b]

def dotSlots {α : Type*} (o a b c d : α) : ZMod 6 → α := wordOfFin ![o,a,b,o,c,d]

def triWord {k : ℕ} (i : NonanchorId k) : ZMod 3 → Fin (k+1) :=
  triangleSlots 0 (edgeL i) (edgeR i)

def dotWord {k : ℕ} (i j : NonanchorId k) : ZMod 6 → Fin (k+1) :=
  dotSlots 0 (edgeL i) (edgeR i) (edgeL j) (edgeR j)

theorem triangle_slots_cyclic {α : Type*} (o a b : α) (hoa : o ≠ a) (hab : a ≠ b) (hbo : b ≠ o) :
    ∀ i, triangleSlots o a b i ≠ triangleSlots o a b (i+1) := by
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hi with (rfl|rfl|rfl)
  · exact hoa
  · exact hab
  · exact hbo

theorem dot_slots_cyclic {α : Type*} (o a b c d : α) (hoa : o ≠ a) (hab : a ≠ b) (hbo : b ≠ o)
    (hoc : o ≠ c) (hcd : c ≠ d) (hdo : d ≠ o) :
    ∀ i, dotSlots o a b c d i ≠ dotSlots o a b c d (i+1) := by
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact hoa
  · exact hab
  · exact hbo
  · exact hoc
  · exact hcd
  · exact hdo

theorem triWord_legal {k : ℕ} (i : NonanchorId k) : ∀ a, triWord i a ≠ triWord i (a+1) :=
  triangle_slots_cyclic _ _ _ (edgeL_ne_zero i).symm (edgeL_ne_edgeR i) (edgeR_ne_zero i)

theorem dotWord_legal {k : ℕ} (i j : NonanchorId k) : ∀ a, dotWord i j a ≠ dotWord i j (a+1) :=
  dot_slots_cyclic _ _ _ _ _ (edgeL_ne_zero i).symm (edgeL_ne_edgeR i) (edgeR_ne_zero i)
    (edgeL_ne_zero j).symm (edgeL_ne_edgeR j) (edgeR_ne_zero j)

section
variable {κ p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]

def sourcePairRoute (i j : κ) (b : Pair) : κ := if b.val=0 then i else j

def sourcePairMinimum (H : κ → Matrix p p ℂ) (hH : ∀ i, (H i).IsHermitian)
    (i j : κ) (h : ℝ) : ℝ :=
  minimum (physicalOperator (H ∘ sourcePairRoute i j) pairController h)
    (physicalOperator_hermitian _ _ _ (fun b => hH (sourcePairRoute i j b)) pairController_symmetric)

end

structure NativeMenu (k : ℕ) (p : Type*) [Fintype p] [DecidableEq p] where
  H : Fin (k+1) → Matrix p p ℂ
  Q : Fin (k+1) → Matrix p Spin ℂ
  U : Fin (k+1) → Fin (k+1) → QMat
  r : Fin (k+1) → Fin (k+1) → ℝ
  rho : ℝ
  Δ : ℝ
  h : ℝ
  η : ℝ
  β : ℝ
  hρ : 0 < rho
  hΔ : 0 < Δ
  hh : 0 < h
  hsmall : h ≤ Δ/4
  hη : 0 ≤ η
  hβ : 0 ≤ β
  hHerm : ∀ i, (H i).IsHermitian
  hQ : ∀ i, (Q i)ᴴ*Q i = 1
  hH : ∀ i, H i*(Q i*(Q i)ᴴ) = 0
  hGap : ∀ i, (H i - Δ • (1-Q i*(Q i)ᴴ)).PosSemidef
  hU : ∀ i j, (U i j)ᴴ*U i j = 1
  hdet : ∀ i j, (U i j).det = 1
  hRev : ∀ i j, U j i = (U i j)ᴴ
  hDiag : ∀ i, U i i = 1
  hr : ∀ i j, i ≠ j → rho ≤ r i j ∧ r i j ≤ 1
  hOverlap : ∀ i j, i ≠ j → (Q i)ᴴ*Q j = r i j • U i j

structure OrientationWord (k : ℕ) where
  n : ℕ
  hmin : 3 ≤ n
  hmax : n ≤ 6
  slots : ZMod n → Fin (k+1)
  cyclic : ∀ i, slots i ≠ slots (i+1)

/-- Legal auxiliary words have positive length, since the minimum legal length is three. -/
theorem ordinaryWordLengthNonzero {k : ℕ} (w : OrientationWord k) : NeZero w.n :=
  ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ 2) w.hmin)⟩

instance {k : ℕ} (w : OrientationWord k) : NeZero w.n := ordinaryWordLengthNonzero w

/-- Explicit nonzero evidence for the length-three observed cycle. -/
theorem ordinaryTriangleLengthNonzero : NeZero (3 : ℕ) := ⟨Nat.succ_ne_zero 2⟩
/-- Explicit nonzero evidence for the length-six observed cycle. -/
theorem ordinaryDotLengthNonzero : NeZero (6 : ℕ) := ⟨Nat.succ_ne_zero 5⟩
/-- The indexed dot word obeys the same cyclic condition at every edge. -/
theorem ordinaryPairDotLegal {k : ℕ} (e : UpperPair (NonanchorId k)) :
    ∀ a, dotWord e.1.1 e.1.2 a ≠ dotWord e.1.1 e.1.2 (a+1) :=
  dotWord_legal e.1.1 e.1.2
/-- The absence flag lies in the two-valued flag set. -/
theorem ordinaryAbsentBound : (0 : ℕ) < 2 := Nat.zero_lt_succ 1
/-- The presence flag lies in the two-valued flag set. -/
theorem ordinaryPresentBound : (1 : ℕ) < 2 := Nat.lt_succ_self 1
/-- No extra orientation word was requested. -/
def ordinaryAbsent : Fin 2 := ⟨0, ordinaryAbsentBound⟩
/-- Exactly one extra orientation word was requested. -/
def ordinaryPresent : Fin 2 := ⟨1, ordinaryPresentBound⟩

namespace NativeMenu
open C110.Resources
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

def ordinaryResourceTarget (S : NativeMenu k p) (δ : ℝ) : ℝ :=
  targetU S.rho (EdgeCount k : ℝ) (targetR (k:ℝ) δ)

def noiseBudget (S : NativeMenu k p) : ℝ := 72 * errorBudget S.h S.Δ S.η S.β / S.rho

omit [Nonempty p] in

theorem noiseBudget_nonneg (S : NativeMenu k p) : 0 ≤ S.noiseBudget := by
  have hh := S.hh
  have hΔ := S.hΔ
  have hη := S.hη
  have hβ := S.hβ
  have hρ := S.hρ
  unfold noiseBudget errorBudget
  positivity

structure SharedRadii (S : NativeMenu k p) where
  y : UpperPair (Fin (k+1)) → ℝ
  valid : ∀ e, |y e-sourcePairMinimum S.H S.hHerm e.1.1 e.1.2 S.h| ≤ S.η+S.h*S.β

namespace SharedRadii

def directed (A : S.SharedRadii) (i j : Fin (k+1)) (hij : i ≠ j) : ℝ :=
  A.y (sortedPair i j hij)

def wordPairRead (A : S.SharedRadii) {n : ℕ} (w : ZMod n → Fin (k+1))
    (hw : ∀ i, w i ≠ w (i+1)) (i : ZMod n) : ℝ :=
  A.directed (w i) (w (i+1)) (hw i)

def calibratedWord (A : S.SharedRadii) {n : ℕ} [NeZero n] (w : ZMod n → Fin (k+1))
    (hw : ∀ i, w i ≠ w (i+1)) : Matrix (ZMod n) (ZMod n) ℝ :=
  ringController (cyclicNext n) S.rho (fun i => decodedRadius S.rho S.h (A.wordPairRead w hw i))

def wordMinimum (A : S.SharedRadii) {n : ℕ} [NeZero n] (w : ZMod n → Fin (k+1))
    (hw : ∀ i, w i ≠ w (i+1)) : ℝ :=
  minimum (physicalOperator (S.H ∘ w) (A.calibratedWord w hw) S.h)
    (physicalOperator_hermitian _ _ _ (fun i => S.hHerm (w i)) (ringController_symmetric _ _ _))

structure WordRead (A : S.SharedRadii) {n : ℕ} [NeZero n] (word : ZMod n → Fin (k+1))
    (hword : ∀ i, word i ≠ word (i+1)) where
  y : ℝ
  valid : |y-A.wordMinimum word hword| ≤ S.η+S.h*S.β

end SharedRadii

structure BaseTranscript (S : NativeMenu k p) where
  radii : S.SharedRadii
  triangle : ∀ i : NonanchorId k, radii.WordRead (triWord i) (triWord_legal i)
  dot : ∀ e : UpperPair (NonanchorId k), radii.WordRead (dotWord e.1.1 e.1.2) (dotWord_legal e.1.1 e.1.2)

namespace BaseTranscript

def rawObservation (R : S.BaseTranscript) : BaseQuery k → ℝ
  | Sum.inl e => R.radii.y e
  | Sum.inr (Sum.inl i) => (R.triangle i).y
  | Sum.inr (Sum.inr e) => (R.dot e).y

def tailFlag (R : S.BaseTranscript) (select : (BaseQuery k → ℝ) → Option (OrientationWord k)) : Fin 2 :=
  Option.elim (select R.rawObservation) ordinaryAbsent (fun _ => ordinaryPresent)

end BaseTranscript
end NativeMenu

namespace PrivatePreflight
open GRR01.PhysicalGramRepair (FullIndex FullGram)

abbrev Selector (k : ℕ) := (ρ h τ : ℝ) → 0 ≤ τ → (BaseQuery k → ℝ) → Option (OrientationWord k)

abbrev Decoder (k : ℕ) := ℝ → ℝ → (BaseQuery k → ℝ) → Option (OrientationWord k × ℝ) →
  Fin (k+1) → FullGram (k+1)

def OutputOK {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (Q : Fin (k+1) → Matrix p (Fin 2) ℂ) (E : Fin (k+1) → FullGram (k+1)) (δ : ℝ) : Prop :=
  let A : Matrix p (FullIndex (k+1)) ℂ := fun a s => Q s.1 a s.2
  ∃ J : Matrix (FullIndex (k+1)) p ℂ,
    (∀ x ∈ A.toEuclideanLin.range, ‖J.toEuclideanLin x‖ = ‖x‖) ∧
    (∀ x ∈ A.toEuclideanLin.rangeᗮ, J.toEuclideanLin x = 0) ∧
    (∀ i, (E i).IsHermitian ∧ E i * E i = E i ∧ (E i).rank = 2) ∧
    Finset.univ.sup' Finset.univ_nonempty (fun i => ‖E i-J*(Q i*(Q i)ᴴ)*Jᴴ‖) ≤ δ

open NativeMenu
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p] {S : NativeMenu k p}

def ObservedGuarantee (select : Selector k) (decode : Decoder k) (R : S.BaseTranscript) (δ : ℝ) : Prop :=
  letI : NeZero (3 : ℕ) := ordinaryTriangleLengthNonzero
  letI : NeZero (6 : ℕ) := ordinaryDotLengthNonzero
  let pick := select S.rho S.h S.noiseBudget S.noiseBudget_nonneg
  let y := R.rawObservation
  let q := R.tailFlag pick
  Fintype.card (QueryWithOrientation k q) = baseCount k + q.val ∧
    Fintype.card (QueryWithOrientation k q) ≤ (k+1).choose 2 + k.choose 2 + (k.choose 2).choose 2 + 1 ∧
    ‖pairController‖ = 1 ∧
    (∀ i : NonanchorId k, ‖@NativeMenu.SharedRadii.calibratedWord k p _ _ _ S R.radii 3 ordinaryTriangleLengthNonzero (triWord i) (triWord_legal i)‖ ≤ 1) ∧
    (∀ e : UpperPair (NonanchorId k),
       ‖@NativeMenu.SharedRadii.calibratedWord k p _ _ _ S R.radii 6 ordinaryDotLengthNonzero (dotWord e.1.1 e.1.2) (ordinaryPairDotLegal e)‖ ≤ 1) ∧
    ((pick y = none ∧ q=ordinaryAbsent ∧ OutputOK S.Q (decode S.rho S.h y none) δ) ∨
      ∃ w : OrientationWord k, pick y = some w ∧ q=ordinaryPresent ∧
        ‖R.radii.calibratedWord w.slots w.cyclic‖ ≤ 1 ∧ Nonempty (R.radii.WordRead w.slots w.cyclic) ∧
        ∀ O : R.radii.WordRead w.slots w.cyclic, OutputOK S.Q (decode S.rho S.h y (some (w,O.y))) δ)

universe u

theorem uniform_ordinary_raw_protocol (k : ℕ) :
    ∃ select : Selector k, ∃ decode : Decoder k,
    ∀ (p : Type u) [Fintype p] [DecidableEq p] [Nonempty p] (S : NativeMenu k p)
      (δ : ℝ) (_ : 0<δ) (_ : 0<EdgeCount k) (η β : ℝ) (_ : 0≤η) (_ : 0≤β)
      (_ : η≤S.Δ*(S.ordinaryResourceTarget δ)^2/18) (_ : β≤S.ordinaryResourceTarget δ/3),
      ∃ T : NativeMenu k p, T.H=S.H ∧ T.Q=S.Q ∧ T.U=S.U ∧ T.r=S.r ∧
        T.rho=S.rho ∧ T.Δ=S.Δ ∧ T.h=C110.Resources.ordinaryStrength S.Δ (S.ordinaryResourceTarget δ) ∧
        T.η=η ∧ T.β=β ∧ 0<T.h ∧ T.h≤T.Δ/4 ∧ Nonempty T.BaseTranscript ∧
        (∀ R : T.BaseTranscript, ObservedGuarantee select decode R δ) := by sorry

end PrivatePreflight
end C110.SingleStrength

/-! Literal six-label model for C110. This reference imports no candidate proofs. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Kronecker
open Matrix
namespace C110.MatchingFixture

abbrev Label := Fin 6

abbrev Spin := Fin 2

abbrev Ambient := Label × Spin

abbrev Block := Matrix Spin Spin ℂ

def ix : Block := !![(0 : ℂ), Complex.I; Complex.I, 0]

def iy : Block := !![(0 : ℂ), 1; -1, 0]

def iz : Block := !![Complex.I, (0 : ℂ); 0, -Complex.I]

/-- Finite label literals here range over six distinct sites. -/
theorem ordinaryFixtureLabelsNonzero : NeZero (6 : ℕ) := ⟨Nat.succ_ne_zero 5⟩

def gain (plus : Bool) (i j : Label) : Block :=
  letI : NeZero (6 : ℕ) := ordinaryFixtureLabelsNonzero
  if i = 0 ∧ j = 1 then ix
  else if i = 1 ∧ j = 0 then -ix
  else if i = 2 ∧ j = 3 then iy
  else if i = 3 ∧ j = 2 then -iy
  else if i = 4 ∧ j = 5 then (if plus then iz else -iz)
  else if i = 5 ∧ j = 4 then (if plus then -iz else iz)
  else 1

def gblock (plus : Bool) (i j : Label) : Block :=
  if i = j then 1 else (1 / 8 : ℂ) • gain plus i j

def gram (plus : Bool) : Matrix Ambient Ambient ℂ :=
  fun a b => gblock plus a.1 b.1 a.2 b.2

/-- Use the Hermitian-matrix functional calculus, rather than a different search route. -/
theorem ordinaryFixtureMatrixUnital :
    ContinuousFunctionalCalculus ℝ (Matrix Ambient Ambient ℂ) IsSelfAdjoint :=
  Matrix.IsHermitian.instContinuousFunctionalCalculus

attribute [local instance] ordinaryFixtureMatrixUnital in
/-- Its standard restriction to non-unital functional calculus. -/
theorem ordinaryFixtureMatrixCFC :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix Ambient Ambient ℂ) IsSelfAdjoint :=
  ContinuousFunctionalCalculus.toNonUnital

/-- Nonnegative self-adjoint matrices in the physical space have nonnegative spectrum. -/
theorem ordinaryFixtureMatrixSpectrum : NonnegSpectrumClass ℝ (Matrix Ambient Ambient ℂ) :=
  inferInstance

attribute [local instance] ordinaryFixtureMatrixCFC ordinaryFixtureMatrixSpectrum in
def gramRoot (s : Bool) : Matrix Ambient Ambient ℂ := CFC.sqrt (gram s)

def frame (s : Bool) (i : Label) : Matrix Ambient Spin ℂ :=
  (gramRoot s).submatrix id (fun a => (i, a))

def projector (s : Bool) (i : Label) : Matrix Ambient Ambient ℂ :=
  frame s i * (frame s i)ᴴ

def nativeHamiltonian (s : Bool) (i : Label) : Matrix Ambient Ambient ℂ :=
  1 - projector s i

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def routed (s : Bool) (ℓ : κ → Label) (T : Matrix κ κ ℂ) :
    Matrix (Ambient × κ) (Ambient × κ) ℂ :=
  (1 : Matrix Ambient Ambient ℂ) ⊗ₖ T - Matrix.blockDiagonal (fun a => projector s (ℓ a))

def actualMeasurement (s : Bool) (ℓ : κ → Label) (C : Matrix κ κ ℂ) :
    Matrix (Ambient × κ) (Ambient × κ) ℂ :=
  Matrix.blockDiagonal (fun a => nativeHamiltonian s (ℓ a)) +
    (1 : Matrix Ambient Ambient ℂ) ⊗ₖ C
end

structure Query5 where
  count : Fin 6
  labels : Fin count.val → Label
  controller : Matrix (Fin count.val) (Fin count.val) ℂ

def spectrumReadout (s : Bool) (q : Query5) : Polynomial ℂ :=
  (routed s q.labels q.controller).charpoly

def adaptiveTranscript (next : List (Polynomial ℂ) → Query5) (s : Bool) :
    ℕ → List (Polynomial ℂ)
  | 0 => []
  | n+1 => let hist := adaptiveTranscript next s n; hist ++ [spectrumReadout s (next hist)]

open scoped Matrix.Norms.L2Operator

section
variable {d : Type*} [Fintype d] [DecidableEq d]

def frameProjector (Q : Matrix d Spin ℂ) : Matrix d d ℂ := Q * Qᴴ
end

theorem adaptive_transcript_unchanged (next : List (Polynomial ℂ) → Query5) (n : ℕ) :
    adaptiveTranscript next true n = adaptiveTranscript next false n := by sorry

theorem actual_width_five_static_spectra {n : ℕ} (hn : n ≤ 5)
    (ℓ : Fin n → Label) (K : Matrix (Fin n) (Fin n) ℂ) (h : ℝ) (offset : Fin n → ℝ) :
    (actualMeasurement true ℓ ((h : ℂ) • K + Matrix.diagonal (fun i => (offset i : ℂ)))).charpoly =
    (actualMeasurement false ℓ ((h : ℂ) • K + Matrix.diagonal (fun i => (offset i : ℂ)))).charpoly := by sorry

theorem no_adaptive_width_five_uniform_accuracy.{uPM_e, uPM_p, uPM_m}
    {e : Type uPM_e} {dp : Type uPM_p} {dm : Type uPM_m}
    [Fintype e] [DecidableEq e] [Fintype dp] [DecidableEq dp] [Fintype dm] [DecidableEq dm]
    (next : List (Polynomial ℂ) → Query5) (count : ℕ)
    (estimate : List (Polynomial ℂ) → Label → Matrix e Spin ℂ)
    (hE : ∀ t i, (estimate t i)ᴴ * estimate t i = 1)
    (P₁ : Matrix dp Ambient ℂ) (P₂ : Matrix dm Ambient ℂ)
    (J₁ : Matrix dp e ℂ) (J₂ : Matrix dm e ℂ)
    (hP₁ : P₁ᴴ * P₁ = 1) (hP₂ : P₂ᴴ * P₂ = 1)
    (hJ₁ : J₁ᴴ * J₁ = 1) (hJ₂ : J₂ᴴ * J₂ = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hp : ∀ i, ‖frameProjector (P₁ * frame true i) -
      frameProjector (J₁ * estimate (adaptiveTranscript next true count) i)‖ ≤ ε)
    (hm : ∀ i, ‖frameProjector (P₂ * frame false i) -
      frameProjector (J₂ * estimate (adaptiveTranscript next false count) i)‖ ≤ ε) :
    (1 / 1572864 : ℝ) ≤ ε := by sorry
end C110.MatchingFixture

end
