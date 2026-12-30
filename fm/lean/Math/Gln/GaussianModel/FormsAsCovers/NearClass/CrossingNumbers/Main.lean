import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Bands
import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.LatticeMeasure
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SatakePowerSums
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Main

noncomputable section
namespace FormsAsCovers.Near.Cross
open Filter Topology Tests Tests.Space Tests.Global Grand Grand.Limit NumberField IsDedekindDomain RamanujanBound.Statement
open FormsAsCovers.Graph (graph band step PairPlaces pair pole leg IsDivisor deg cl)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open MvPolynomial (X)
variable {n N j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {P : Type} [PairPlaces n P] {S : Set P}
  {v : HeightOneSpectrum (𝓞 (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} {ψ ψ' ρ ρ' : ℝ → ℝ} {σ : ℝ}
  (K : Charts S (fun p => (pair p).chain) (fun p => graph (pair p).det) N)

def Counts {T : Sheaves S} (χ : T.Ob → ℝ) (O : T.Ob) (v : HeightOneSpectrum (𝓞 (Fld n))) (κ : ℝ) : Prop :=
  ∀ U : Fin (2 * frank n - 1) → P → ℝ, (∀ i, IsDivisor (U i) ∧ U i ∘ Subtype.val ∈ T.Div) →
    T.op (∏ i, X (U i ∘ Subtype.val)) χ O = κ * deg (cl (leg v) * ∏ i, cl (U i))

theorem op_top (all : ∀ p, pole p = 0 → p ∈ S) (f l) : ∀ᶠ T : Sheaves S in (space S).rich, ∀ χ O κ, Counts χ O v κ →
    T.op (top (K.atlas.patch (K.net.chart l)) (K.atlas.weight (K.net.chart l) (K.net.part l * f))) χ O = κ * (step v / fdeg n) * mass K f l := by
  have d := (@weigh_e P _ _ _ _ _ S (K.patch (K.net.chart l)) (K.atlas.weight (K.net.chart l) (K.net.part l * f))).1
  have d' := (K.patch (K.net.chart l)).isLabel.div
  obtain ⟨⟨U, a, u⟩, E, b, e⟩ := And.intro (Flat.mem_div_iff.1 d) (Flat.mem_div_iff.1 d')
  filter_upwards [eventually_div d, eventually_div d'] with T d d' χ O κ h
  have {d} (e : d = 2 * frank n - 1) (U : Fin d → P → ℝ) : (∀ i, IsDivisor (U i) ∧ U i ∘ Subtype.val ∈ T.Div) →
    T.op (∏ i, X (U i ∘ Subtype.val)) χ O = κ * deg (cl (leg v) * ∏ i, cl (U i)) := by subst e; exact h U
  have := this (d := 2 * (frank n - 1) + 1) (by have := fieldRank_pos n; omega) (Fin.cons U fun _ => E)
    (Fin.cases ⟨a, by rwa [funext u] at d⟩ fun _ => ⟨b, by rwa [funext e] at d'⟩)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const, cl_leg, smul_mul_assoc, map_smul, smul_eq_mul] at this
  rw [mass_eq K all a b e u, mul_assoc, ← this]
  exact congrArg₂ (fun u e => T.op (X u * X e ^ (2 * (frank n - 1))) χ O) (funext u) (funext e)

variable (N φ) in
def square (ρ : ℝ → ℝ) (z : Lattices n N) : ℝ := ρ (spot z) * Complex.normSq (Cusp.value N φ z)

theorem lipschitz_turn (l : LocallyLipschitz ρ) (c : ℂ) : LocallyLipschitz fun t => c * ρ t :=
  (lipschitzWith_smul c).locallyLipschitz.comp (Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp l)

theorem isWeight_turn (tame : IsTame N φ) (l : LocallyLipschitz ρ) (k : HasCompactSupport ρ) (c : ℂ) : Cusp.IsWeight (weight N φ fun t => c * ρ t) :=
  tame.isWeight (lipschitz_turn l c) (k.comp_left (g := fun r : ℝ => c * r) (by simp))

theorem smooth_square (tame : IsTame N φ) (l : LocallyLipschitz ρ) (k : HasCompactSupport ρ) : square N φ ρ ∈ K.atlas.smooth := by
  obtain ⟨r, pos, sub⟩ := k.isCompact.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : ℝ) := ⟨r, r + 1, pos, by simp⟩
  have s (c) := mul_mem ((isWeight_turn tame l k c).smooth K) ((isWeight_turn tame (b.contDiff (n := 1)).locallyLipschitz b.hasCompactSupport c).smooth K)
  convert add_mem (s 1) (s .I) using 1; ext z
  by_cases e : ρ (spot z) = 0; · simp [square, weight, e]
  simp [square, weight, b.one_of_mem_closedBall (sub (subset_tsupport _ e)), Complex.normSq_apply]; ring

variable [FormsAsCovers.Graph.IsGauss (Fld n)]

open scoped Matrix.Norms.Operator in
theorem exists_square_pos (all : ∀ p, pole p = 0 → p ∈ S) (Y : Shtukas n) (h : HasNumbers P Y.numbers) (tame : IsTame N φ) (l : LocallyLipschitz ρ)
    (k : HasCompactSupport ρ) (nn : ∀ t, 0 ≤ ρ t) {g} (ne : φ g ≠ 0) (pos : 0 < ρ (-RamanujanBound.Change.detPos g)) : ∃ l, 0 < mass K (square N φ ρ) l := by
  obtain ⟨x, m, e, ne⟩ := tame.exists_ne ne
  refine exists_mass_pos K all Y h (smooth_square K tame l k) (fun _ => mul_nonneg (nn _) (Complex.normSq_nonneg _)) ⟨x, m⟩ ?_
  obtain ⟨C, lip⟩ := (isWeight_turn tame l k (Cusp.value N φ (span N x))⁻¹).frames x m
  have small : ∀ᶠ a : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, C * ‖1 - a‖ < ρ (-RamanujanBound.Change.detPos g) :=
    (show Continuous fun a : Matrix (Fin n) (Fin n) ℝ => C * ‖1 - a‖ by fun_prop).continuousAt.eventually_lt_const (by simpa)
  filter_upwards [small, eventually_norm_sub_lt 1 (by norm_num : (0 : ℝ) < 2⁻¹)] with _ a b y eq lin
  subst eq
  have := lip 1 y (one_mem _) lin (by simp) b.le
  rw [Prod.mk_one_one, mul_one, weight, mul_right_comm, inv_mul_cancel₀ ne, one_mul, Complex.ofReal_re, e, Units.val_one] at this
  refine (mul_nonneg (nn _) (Complex.normSq_nonneg _)).lt_of_ne' fun z => a.not_ge ?_
  obtain z | z := (mul_eq_zero.1 z).imp_right Complex.normSq_eq_zero.1 <;> simpa [weight, z] using this

omit [NeZero n] [NeZero N] in
theorem atPrime (sharp : ∀ p ∈ S, pole p = 0) (trop : ∀ p ∈ S, FormsAsCovers.Tube.Tropical (pair p).chain (graph (pair p).det)) (good : (N : 𝓞 (Fld n)) ∉ v.asIdeal) :
    AtPrime N S (fun p => (pair p).chain) (fun p => (pair p).det) v :=
  ⟨PairPlaces.chains P, PairPlaces.dets P, fun p m => ⟨sharp p m, .inl ((FormsAsCovers.Graph.z_eq_of_fieldAnomaly (pair p).first).trans (sharp p m))⟩, trop,
    ⟨v, rfl, fun p _ => ⟨(pair p).zFin_det v, (pair p).zFin_det' v⟩⟩, good⟩

theorem crossing_number (sharp : ∀ p, p ∈ S ↔ pole p = 0) (trop : ∀ p ∈ S, FormsAsCovers.Tube.Tropical (pair p).chain (graph (pair p).det)) (three : 3 ≤ frank n)
    (good : (N : 𝓞 (Fld n)) ∉ v.asIdeal) (tame : IsTame N φ) (cusp : IsCuspForm φ) (satake : HasSatake v φ α) (pos : j ≠ 0)
    (near : IsProfile ψ σ) (mem : ∀ t, ψ t ∈ Set.Icc 0 1) (far : IsProfile ψ' (σ - j * step v)) (r : IsProfile ρ σ) (r' : IsProfile ρ' (σ - j * step v)) :
    letI W := strict N S (fun p => (pair p).chain) (fun p => (pair p).det) ψ
    letI B (p : S) := band (pair p.1).det ψ'
    letI z := fibre S (fun p => (pair p).chain) v
    ∀ Ω, Tests.Below z Ω → Tests.Below B Ω → (space S).Formally z Ω W fun T F => F.In (T.LiesOn (W ⊓ z)) → ∀ a χ x y O κ,
      T.IsTest (T.LiesOn z) a χ → Restricts F z W x y O → Counts (T.act y χ) O v κ →
      HasSum (fun l => factor (frank n - 1) * κ * (step v / fdeg n) * √v.asIdeal.absNorm ^ ((frank n - 1) * j) * (∑ i, α i ^ j).re *
          mass K (square N φ fun t => ψ t * (ρ t * ψ' (t - j * step v) * ρ' (t - j * step v))) l)
        (∑ c ∈ {1, Complex.I}, F.signed B (T.act x (K.net.test T (weight N φ (c * ρ' ·)) (W ⊓ z) (K.net.test T (weight N φ (c * ρ ·)) (W ⊓ z) χ)))) := by
  intro Ω big big'
  have all (p) := (sharp p).2
  have h := atPrime (fun p => (sharp p).1) trop good
  have lip {ρ σ} (r : IsProfile ρ σ) : LocallyLipschitz ρ := (r.smooth.of_le (by simp)).locallyLipschitz
  have supp {ρ σ} (r : IsProfile ρ σ) (c : ℂ) (t) (n : c * ρ t ≠ 0) := r.near t (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul n))
  have rapid {ρ σ} (r : IsProfile ρ σ) (c) := (isWeight_turn tame (lip r) r.compact c).rapid K (Z := {x | |spot x - σ| ≤ 1 / 5})
    (Cusp.support_weight.trans fun x => supp r c _)
  have shift {ρ} (r : IsProfile ρ (σ - j * step v)) : IsProfile (fun t => ρ (t - j * step v)) σ := ⟨r.smooth.comp (by fun_prop), fun t n => by simpa using r.near _ n⟩
  obtain ⟨A, hA⟩ : ∃ A : ℂ, ((√v.asIdeal.absNorm : ℝ) : ℂ) ^ ((frank n - 1) * j) * ∑ i, α i ^ j = A := ⟨_, rfl⟩
  have each (c : ℂ) := hasNumber h K three pos (rapid r c) (rapid r' c) (rapid (shift r') (A * c)).smooth near mem far big big' <| by
    simpa only [hA, mul_assoc A] using h.power_sums K tame cusp satake pos (lipschitz_turn (lip r') c) (supp r' c) (rapid r c) near.smooth
      (fun t => (mem t).2) near.near far.smooth far.near big big'
  let w (c : ℂ) (x) := ψ (spot x) * (ψ' (spot x - j * step v) * (weight N φ (fun t => A * c * ρ' (t - j * step v)) x * weight N φ (c * ρ ·) x))
  have s (c) : w c ∈ K.atlas.smooth := mul_mem (K.smooth_profile (near.smooth.of_le (by simp)))
    (mul_mem (K.smooth_profile ((shift far).smooth.of_le (by simp))) (mul_mem (rapid (shift r') (A * c)).smooth (rapid r c).smooth))
  have sq := smooth_square K tame ((near.smooth.mul ((r.smooth.mul (shift far).smooth).mul (shift r').smooth)).of_le (by simp)).locallyLipschitz near.compact.mul_right
  have sum (l) := (mass_linear K all (s 1) (s .I) 1 1 l).symm.trans <| .trans (congrArg (mass K · l) (by
    ext x; simp [w, weight, square, Complex.normSq_apply]; ring)) (mass_linear K all sq sq A.re 0 l)
  refine (formally_and (each 1) (each .I)).mp ?_
  filter_upwards [eventually_countable_forall.2 (op_top (v := v) K all (w 1)), eventually_countable_forall.2 (op_top (v := v) K all (w .I))]
    with T e₁ e₂ F both on a χ x y O κ test res counts
  rw [Finset.sum_pair (by simp [Complex.ext_iff])]
  refine ((both.1 on a χ x y O test res).add (both.2 on a χ x y O test res)).congr_fun fun l => ?_
  have := sum l
  rw [← hA, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at this
  linear_combination -factor (frank n - 1) * (e₁ l _ _ _ counts + e₂ l _ _ _ counts + κ * (step v / fdeg n) * this)

open GaussianFoundations in
theorem exists_places {L : Lin} [World L] [Arith L] (J : FormsAsCovers.Graph.Joined L n) (two : 2 ≤ frank n) : ∃ (P : Type) (_ : PairPlaces n P),
    FormsAsCovers.Graph.Realises P J.numbers (FormsAsCovers.Graph.tropical n) ∧ HasNumbers P (J.𝓖.shtukas two).numbers ∧
    Nonempty (Charts {p : P | pole p = 0} (fun p => (pair p).chain) (fun p => graph (pair p).det) N) := by
  obtain ⟨-, P, _, h⟩ := J.equation two
  exact ⟨P, _, h, hasNumbers_joined h two, (exists_charts (isUnits_pair P) two (fun p _ => (pair p).fixed) (fun _ => id) (fun p _ => h.mem p) one_pos).nonempty⟩

end FormsAsCovers.Near.Cross
