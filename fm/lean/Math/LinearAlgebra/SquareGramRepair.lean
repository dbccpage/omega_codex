import RationalQubitCarrier
import WeightedFlipChannel
import ThreeIsNotARationalNorm
import Aleph.«1.2.0.0.3.AcceptanceLawCollision»

/-! An actual normalized Q4 square Gram can miss a channel output.
The concrete three-row repair has trace four and represents that output.
The rational two-square proof clears denominators into SpineGram.
The generic Q4 determinant identity was independently proved by Cosmos 1. -/
namespace OmegaCodex.Cosmos.SquareGramRepair
open WitnessedDifference.FiniteHermitianization WitnessedDifference.FiniteStateEffectReadout
open OmegaCodex.Cosmos.RationalQubitCarrier
open OmegaCodex.Cosmos.WeightedFlipChannel

theorem rat_num_times_den (x : _root_.Rat) : x * (x.den : _root_.Rat) = (x.num : _root_.Rat) := by
  have hd : (x.den : _root_.Rat) ≠ 0 := by
    intro h
    exact x.den_nz (Rat.natCast_eq_zero_iff.mp h)
  have hx : (x.num : _root_.Rat) / (x.den : _root_.Rat) = x := by
    have h := Rat.num_divInt_den x
    rw [Rat.divInt_eq_div] at h
    exact h
  calc
    x * (x.den : _root_.Rat) =
        ((x.num : _root_.Rat) / (x.den : _root_.Rat)) * (x.den : _root_.Rat) :=
      congrArg (fun v : _root_.Rat => v * (x.den : _root_.Rat)) hx.symm
    _ = (x.num : _root_.Rat) := Rat.div_mul_cancel hd

theorem no_rational_squares_three (x y : _root_.Rat) : x*x+y*y ≠ 3 := by
  intro eqn
  let a : Int := x.num * (y.den : Int)
  let b : Int := y.num * (x.den : Int)
  let c : Nat := x.den * y.den
  have cpos : 0 < c := Nat.mul_pos x.den_pos y.den_pos
  have hx : (a : _root_.Rat) = x * (c : _root_.Rat) := by
    dsimp [a,c]
    simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul]
    have h := rat_num_times_den x
    grind
  have hy : (b : _root_.Rat) = y * (c : _root_.Rat) := by
    dsimp [b,c]
    simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul]
    have h := rat_num_times_den y
    grind
  have ce : (a : _root_.Rat)*(a : _root_.Rat) + (b : _root_.Rat)*(b : _root_.Rat) =
      3*((c : _root_.Rat)*(c : _root_.Rat)) := by
    rw [hx,hy]
    grind
  have ie : a*a+b*b = 3*((c : Int)*(c : Int)) := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast]
    exact ce
  have ne : a.natAbs*a.natAbs+b.natAbs*b.natAbs = 3*(c*c) := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natAbs_mul_self']
    exact ie
  exact SpineGram.no_positive_denominator c a.natAbs b.natAbs cpos ne

def det (b : GMatrix2) : GaussianRat :=
  gadd (gmul b.a00 b.a11) (gneg (gmul b.a01 b.a10))

theorem gram_det_norm (b : GMatrix2) :
    scalar (det (gram b)).re = scalar (det b).re * scalar (det b).re +
      scalar (det b).im * scalar (det b).im := by
  simp only [det, gram, mmul, mdagger, gadd, gmul, gconj, gneg,
    scalar_add, scalar_neg, scalar_sub, scalar_mul]
  grind

theorem output_determinant_not_a_norm (x y : _root_.Rat) : x*x+y*y ≠ 3/16 := by
  intro h
  apply no_rational_squares_three (4*x) (4*y)
  grind

def divideEntry (z : GaussianRat) (t : Q) : GaussianRat := ⟨z.re/t,z.im/t⟩

def divideMatrix (g : GMatrix2) (t : Q) : GMatrix2 :=
  ⟨divideEntry g.a00 t, divideEntry g.a01 t, divideEntry g.a10 t, divideEntry g.a11 t⟩

theorem det_divided (g : GMatrix2) (t : Q) (hn : scalar t ≠ 0) :
    scalar (det (divideMatrix g t)).re * (scalar t*scalar t) = scalar (det g).re := by
  simp only [divideMatrix, divideEntry, det, gadd, gneg, gmul, scalar_add, scalar_neg, scalar_sub,
    scalar_mul, scalar_div]
  grind

theorem no_square_at_output (s : StateFactor) :
    divideMatrix (gram s.factor) (frobeniusSquare s.factor) ≠ matrix (diag (1/4) (3/4)) := by
  intro eqn
  let t := frobeniusSquare s.factor
  have hnq : t ≠ 0 := by
    intro ht
    have hp := s.positiveTrace
    change 0 < t at hp
    rw [ht] at hp
    exact (by decide +kernel : ¬ (0 : Q) < 0) hp
  have hn : scalar t ≠ 0 := fun h => hnq (scalar_injective _ _ (h.trans scalar_zero.symm))
  have scale := det_divided (gram s.factor) t hn
  change divideMatrix (gram s.factor) t = _ at eqn
  rw [eqn, gram_det_norm] at scale
  have target : scalar (det (matrix (diag (1/4) (3/4)))).re = 3/16 := by decide +kernel
  rw [target] at scale
  apply output_determinant_not_a_norm (scalar (det s.factor).re / scalar t)
    (scalar (det s.factor).im / scalar t)
  grind

structure Rows3x2 where
  a00 : GaussianRat
  a01 : GaussianRat
  a10 : GaussianRat
  a11 : GaussianRat
  a20 : GaussianRat
  a21 : GaussianRat

private def rowGramEntry (rows : List (GaussianRat × GaussianRat)) (i j : Bool) : GaussianRat :=
  let entry (row : GaussianRat × GaussianRat) (column : Bool) :=
    if column then row.2 else row.1
  rows.foldl (fun sum row => gadd sum (gmul (gconj (entry row i)) (entry row j))) ⟨0, 0⟩

def rowGram (a : Rows3x2) : GMatrix2 :=
  let rows := [(a.a00, a.a01), (a.a10, a.a11), (a.a20, a.a21)]
  ⟨rowGramEntry rows false false, rowGramEntry rows false true,
   rowGramEntry rows true false, rowGramEntry rows true true⟩

def repair : Rows3x2 := ⟨⟨1,0⟩,⟨0,0⟩, ⟨0,0⟩,⟨1,1⟩, ⟨0,0⟩,⟨1,0⟩⟩
theorem repair_gram : rowGram repair = matrix (diag 1 3) := by decide +kernel
theorem repair_normalized : mscale (1/4) (rowGram repair) = matrix (diag (1/4) (3/4)) := by
  have four : scalar (4 : Q) = 4 := by decide +kernel
  rw [repair_gram]
  apply matrix_ext <;> apply gaussian_ext <;> apply scalar_injective <;>
    simp only [mscale, matrix, diag, scalar_mul, scalar_div, scalar_one, scalar_zero,
      scalar_encode, scalar_neg, four] <;> grind

theorem channel_basis :
    weighted (3/4) (diag 1 0) = diag (1/4) (3/4) := by
  dsimp [weighted,diag]
  congr 1 <;> grind

theorem divided_eq_scaled (g : GMatrix2) (t : Q) :
    divideMatrix g t = mscale (1/t) g := by
  apply matrix_ext <;> apply gaussian_ext <;>
    simp [divideMatrix, divideEntry, mscale, Q.div_def, Q.mul_one, Q.mul_comm]

theorem repair_normalized_divided :
    divideMatrix (rowGram repair) 4 = matrix (diag (1/4) (3/4)) := by
  rw [divided_eq_scaled]
  exact repair_normalized

theorem repair_trace : mtrace (rowGram repair) = ⟨4,0⟩ := by decide +kernel
theorem input_basis :
    divideMatrix (gram basisState.factor) (frobeniusSquare basisState.factor) =
      matrix (diag 1 0) := by decide +kernel
theorem repair_normalized_by_trace :
    divideMatrix (rowGram repair) (mtrace (rowGram repair)).re =
      matrix (diag (1/4) (3/4)) := by
  rw [repair_trace]
  exact repair_normalized_divided

/-- The channel is applied to the valid density represented by the input
Q4 factor; its output matrix is the target of the obstruction. -/
theorem channel_basis_density :
    (channel (3/4) (by grind) (by grind)
      (diagDensity 0 (by grind) (by grind))).m = diag (1/4) (3/4) := by
  change weighted (3/4) (diag (1-0) 0) = _
  have h : (1 : _root_.Rat) - 0 = 1 := by grind
  rw [h]
  exact channel_basis

/-- The existing Q4 basis state enters the channel. Its output has no
normalized 2×2 Q4 factor, and this concrete three-row factor represents it. -/
theorem square_factor_channel_obstruction_and_repair :
    divideMatrix (gram basisState.factor) (frobeniusSquare basisState.factor) =
        matrix (diag 1 0) ∧
      (channel (3/4) (by grind) (by grind) (diagDensity 0 (by grind) (by grind))).m =
        diag (1/4) (3/4) ∧
      (∀ s : StateFactor,
        divideMatrix (gram s.factor) (frobeniusSquare s.factor) ≠
          matrix (diag (1/4) (3/4))) ∧
      divideMatrix (rowGram repair) (mtrace (rowGram repair)).re =
        matrix (diag (1/4) (3/4)) :=
  ⟨input_basis, channel_basis_density, no_square_at_output, repair_normalized_by_trace⟩

/-- Once the preparation input is the acceptance law alone, a fixed density
encoder, weighted channel and arbitrary admissible effect give one result. -/
theorem fixed_encoder_channel_effect_collision (side : Bool)
    (prepare : (Bool → _root_.Rat) → Density) (l : _root_.Rat)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (effect : Effect) :
    read (channel l hl0 hl1 (prepare (AcceptanceLawCollision.acceptanceLaw side .refuted))) effect =
      read (channel l hl0 hl1 (prepare (AcceptanceLawCollision.acceptanceLaw side .unresolved))) effect :=
  AcceptanceLawCollision.downstream_collision side (fun law => read (channel l hl0 hl1 (prepare law)) effect)


end OmegaCodex.Cosmos.SquareGramRepair
