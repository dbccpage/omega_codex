import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.LatticeInverseTranspose
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Main
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpectralGap
import Gln.GaussianModel.SteinbergForms.Sheets.CircleGenericPoint

noncomputable section
namespace SteinbergForms.Filling.FilledFibreOverMultiple
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set Stokes
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Setting Roots Rim)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {r : Rim}

private theorem isGeneric {P : Sheets.Power K 𝒦} {F : Sheets.Fibre P} {c} (e : r.centre = Roots.up c) (near : ∀ i, ‖F.pt i - c‖ ≤ Leaf.pw r.depth)
    (far : P.Spread F.pt (Leaf.pw r.depth)) (k x) : ∀ᶠ j in P.inner k, ‖Roots.up (F.pt (k, j)) - x‖₊ = r.size x := by
  have : ∀ᶠ j in P.inner k, Leaf.pw r.depth ≤ dist (Roots.up (F.pt (k, j))) x := by
    by_contra n; replace n := Ultrafilter.eventually_not.2 n
    obtain ⟨i, a⟩ := n.exists; obtain ⟨j, b, h⟩ := (n.and (far k (F.pt (k, i)))).exists
    rw [← Roots.norm_up, _root_.map_sub, ← dist_eq_norm] at h
    exact (le_max_iff.1 (h.trans (dist_triangle_max _ x _))).elim b (dist_comm _ x ▸ a)
  filter_upwards [this] with j b
  have a := near (k, j); rw [← Roots.norm_up, _root_.map_sub, ← dist_eq_norm] at a
  rw [← NNReal.coe_inj]; simp only [Rim.size, NNReal.coe_max, coe_nnnorm, ← dist_eq_norm, e]
  generalize Roots.up (F.pt (k, j)) = z at *
  exact ((dist_triangle_max z (Roots.up c) x).trans (max_le (le_max_of_le_right a) (le_max_of_le_left (dist_comm ..).le))).antisymm
    (max_le ((dist_triangle_max x z _).trans (max_le (dist_comm ..).le (a.trans b))) b)

section
variable {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G]
  [SigmaCompactSpace G] [m.AtLeastTwo] {S : Shared L}

variable (S) in
theorem exists_skew (free : (𝒦 : Filter ℕ) ≤ atTop) (t : ℝ) : ∃ (B : Built 𝒦 S) (r : Rim), B.IsGeneric r ∧ t < B.filled.toric.size 1 := by
  have one := Leaf.ell_gt; have pos := sub_pos.2 Leaf.ell_inv_lt
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt t one
  let r : Rim := ⟨0, ℓ ^ k / (1 - (ℓ : ℚ)⁻¹), by rify; positivity⟩
  have depth : (r.depth : ℝ) = ℓ ^ k / (1 - (ℓ : ℝ)⁻¹) := by simp [r]
  have e : ‖(ℓ : ℚ_[ℓ]) ^ k • Roots.unity (K := Cl)‖ = Leaf.pw r.depth := by
    have s : ((ℓ : ℚ_[ℓ]) ^ k • Roots.unity (K := Cl)).size = ℓ ^ k := by simp [Roots.size_smul, Roots.size_unity]
    rw [Limit.coe_power₂, depth, ← s, Roots.size, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ pos.ne', Real.rpow_logb (by positivity) one.ne']
    exact norm_pos_iff.2 fun z => by rw [z, Roots.size_zero] at s; exact s.not_lt (by positivity)
  obtain ⟨F, near, far⟩ := Sheets.exists_fibre (K := K) free (c := 0) (norm_pos_iff.1 ((NNReal.coe_pos.2 (Leaf.negPower_pos _)).trans_eq e.symm)) (by simp) <|
    (pow_le_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le two_ne_zero).trans <| by
      rw [e, Limit.coe_power₂, depth, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le one.le (neg_le_neg ((one_le_div (by rwa [Real.rpow_neg_one])).2 ((sub_le_self _ (by positivity)).trans (one_le_pow₀ one.le))))
  obtain ⟨X, Z, R, d, b, c⟩ := S.full.exists_areas S.back F
  obtain ⟨B, g⟩ : ∃ B : Built 𝒦 S, B.IsGeneric r := ⟨.of X Z R d b c, isGeneric (_root_.map_zero _).symm (e ▸ near) (e ▸ far)⟩
  refine ⟨B, r, g, big.trans_le (ge_of_tendsto B.filled.size_one ?_)⟩
  filter_upwards [(B.eventually_iff (p := fun _ y => ‖y - 0‖₊ = r.size 0)).2 (.of_forall (g · 0))] with i h
  replace h : ‖B.pt (B.out i)‖ = Leaf.pw r.depth := by
    rw [← Roots.norm_up, ← B.centre]; simpa [Rim.size, show r.centre = 0 from rfl] using congrArg NNReal.toReal h
  rw [Roots.size, h, Limit.coe_power₂, Real.logb_rpow (by positivity) one.ne', depth, neg_mul_neg, mul_div_cancel₀ _ pos.ne']

theorem denseFlags {B : Built 𝒦 S} (g : B.IsGeneric r) (free : (𝒦 : Filter ℕ) ≤ atTop) : ∀ δ > 0, B.fibre.DenseFlags δ := fun δ p => by
  obtain ⟨B', r', g', big⟩ := exists_skew S free δ⁻¹
  obtain ⟨hi, le⟩ := Finite.exists_le fun i => (![r, r'] i).size 0
  obtain ⟨A, ⟨geo⟩, -⟩ := exists_geometry (c := ![r, r']) (fun i => ⟨Make.size_pos .., (le i).trans_lt (lt_add_one _)⟩) finite_empty
  obtain ⟨Z, ruled, -⟩ := exists_ruled A S.back Nat.AtLeastTwo.prop (fun _ => ∅) (by simp) (by simp)
  obtain ⟨P⟩ := nonempty_passage (B := ![B, B']) geo free (Fin.forall_fin_two.2 ⟨g, g'⟩) ruled
  exact P.stokes.denseFlags (j := 1) B'.filled.toric (B'.filled.size_zero.trans_lt ((inv_lt_iff_one_lt_mul₀' p).1 big)) 0

end

open Cover.Points (leafLattice)
variable [Datum] {P : SplitPrime D ℓ} {Λ : Leaves P K} {S : Shared Λ.setting} (B : Built 𝒦 S)

instance : IsArith (Cover.Points.flip.toMonoidHom.comp P.diag) :=
  let ⟨e, h⟩ := IsArith.exists_equiv (d := P.diag); ⟨e.trans Cover.Points.flip, fun γ => congrArg Cover.Points.flip (h γ)⟩

variable (P) in
theorem gap : IsLattice.Gap (Cover.Points.flip.toMonoidHom.comp P.diag) fun s : P.G => (s, 1) := DirectFactor.fst.gap _

abbrev filled : Filled (leafLattice P) B.V B.out B.pt := B.filled

theorem filled_fibre : (filled B).toFibre = B.fibre := rfl
theorem stationary : (filled B).Stationary := B.stationary
theorem bumps : (filled B).Bumps := B.bumps

theorem irreducible : (filled B).Irreducible := B.orders.irreducible B.centre B.V
  ((Function.Involutive.surjective SplitPrime.Left.dual_dual).denseRange.comp P.denseRange_toSL SplitPrime.Left.continuous_dual)

theorem ergodic : (filled B).toric.Ergodic := (stationary B).ergodic (d := Cover.Points.flip.toMonoidHom.comp P.diag) (irreducible B) (gap P)

theorem flags (g : B.IsGeneric r) (free : (𝒦 : Filter ℕ) ≤ atTop) : (filled B).toric.Flags := (ergodic B).flags (denseFlags g free)

theorem rules : Atom.Circles (filled B) ∧ Atom.Bernstein (filled B) ∧ Atom.Tubular (filled B) ∧ Atom.Level (filled B) :=
  B.orders.rules B.V B.centre (Atom.nonempty_spectralGapData (gap P)).some

end SteinbergForms.Filling.FilledFibreOverMultiple
