import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.FixedPrime

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss base)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations.Ideles (Place)

def shorts : Submodule ℝ (ℝ → ℂ) where
  carrier := {ρ | LocallyLipschitz ρ ∧ ∀ t, 1 / 4 < |t| → ρ t = 0}
  zero_mem' := ⟨.const 0, fun _ _ => rfl⟩
  add_mem' a b := ⟨a.1.add b.1, fun t l => by simp [a.2 t l, b.2 t l]⟩
  smul_mem' c _ a := ⟨(lipschitzWith_smul c).locallyLipschitz.comp a.1, fun t l => by simp [a.2 t l]⟩

theorem exists_short {ρ : ℝ → ℂ} (lip : LocallyLipschitz ρ) {η A : ℝ} (pos : 0 ≤ η) (small : η ≤ 1 / 10) (le : ∀ t, |t| ≤ η → ‖ρ t‖ ≤ A) :
    ∃ ρ' ∈ shorts, (∀ t, ‖ρ' t‖ ≤ A) ∧ ∀ t, |t| ≤ η → ρ t = ρ' t := by
  have cut : LocallyLipschitz Period.plateau :=
    (((LocallyLipschitz.const 2).sub ((lipschitzWith_smul (8 : ℝ)).comp (lipschitzWith_one_norm (E := ℝ))).locallyLipschitz).const_min 1).const_max 0
  refine ⟨fun t => Period.plateau t • ρ (max (-η) (min η t)), ⟨(contDiff_smul (𝕜 := ℝ) (𝕜' := ℝ) (F := ℂ) (n := 1)).locallyLipschitz.comp
    (cut.prodMk (lip.comp ((LocallyLipschitz.id.const_min η).const_max (-η)))), fun t l => smul_eq_zero_of_left (by unfold Period.plateau; grind) _⟩,
    fun t => ?_, fun t l => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by unfold Period.plateau; grind)).trans (le _ (by grind))
  · dsimp only
    rw [show Period.plateau t = 1 by unfold Period.plateau; grind, one_smul, show max (-η) (min η t) = t by grind]

variable {P : Type} [Divisors P] {n N : ℕ} (d : ℕ) [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)]
  {pr : P → Pair n} {𝔮 : Place (Fld n)} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {f : Lattices n N → ℝ} {Z : P → ℝ} {𝓛 : Submodule ℚ ((P → ℝ) × ℝ)}

set_option linter.unusedSectionVars false

theorem exists_fibre_le (ℓ : ℝ) : ∃ C ≥ 0, ∀ ⦃fast z V : P → ℝ⦄, IsLeg fast Z z V 𝓛 ℓ → ∀ᶠ T in theories P d, ∀ s ∈ Set.Ioc (0 : ℝ) 1, T.Dom s fast →
    ∀ ⦃a t M⦄, T.IsTest (T.LiesOn Z) a t → T.LiesOn V M → |T.res z t M| ≤ C * a * T.mass M * s := by
  obtain ⟨e, price⟩ := price_exists_degreeNormBound_eq_pow (Cox.const d 0)
  refine ⟨((2 * (2 * |ℓ| + 1)) ^ e) ^ 2, by positivity, fun fast z V h => ?_⟩
  filter_upwards [eventually_true, eventually_theories_of_rich h.meetOn, eventually_theories_of_rich (dominates_unit (h.unit h.mem)).eventually, eventually_theories_of_rich (eventually_div (h.div h.mem))]
    with T real meet unit div s ⟨pos, le⟩ dom a t M test on
  have part (k : ℕ) : T.Eff (k • z) ∧ Below (k • z) z := ⟨⟨nsmul_mem div k, nsmul_nonneg h.nonneg k⟩, below_of_le (nsmul_nonneg h.nonneg k) k (by simp)⟩
  have mul (k : ℕ) : T.res (k • z) t M = k * T.res z t M := by
    induction k with
    | zero => simpa using meet.res_add test.1 on (part 0) (part 0)
    | succ k ih => rw [add_smul, meet.res_add test.1 on (part k) (part 1), ih, one_smul, Nat.cast_succ, add_one_mul]
  have big : T.Dom (2 * |ℓ| + 1) (⌈s⁻¹⌉₊ • z) := by
    convert (dom.smul (c := ⌈s⁻¹⌉₊ * ℓ) (a := 2 * s⁻¹ * |ℓ|) ?_).add (((unit 0 (by simp)).smul (c := ⌈s⁻¹⌉₊) le_rfl).mono (R' := 1) (by simp)) using 1
    · field_simp
    · ext p; simp; ring
    · grw [abs_mul, Nat.abs_cast, Nat.ceil_le_two_mul (by grw [le]; norm_num)]
  have := ((thick_liesOn V).isTest_res (part _).1 (test.mono fun N n => meet N n.1 (n.2.of_isBelow (part _).2)) (by simp) big).le on
  grw [mul, abs_mul, Nat.abs_cast, ← Nat.le_ceil, price T (by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := real; rfl)] at this
  exact (inv_mul_le_iff₀' pos).1 this

theorem exists_short_le (h : IsSpecial Z N pr) : ∃ H, IsConvex H ∧ ∃ (e : ℕ) (E : ℝ), ∀ ⦃f K R⦄, IsShort f 0 → h.charts.net.Decays f e K → (1 : ℝ) ≤ R →
    ∀ᶠ T in theories P d, R • T.H - H ∈ T.Nef → ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) (E * (2 * R) ^ e * K * a) (test pr T f Z χ) := by
  obtain ⟨⟨_, m, b⟩, _, adm⟩ := And.intro h.charts.net_bounded (h.fibre.admits h.charts 0)
  obtain ⟨H, c, rfl⟩ := b.convex
  obtain ⟨e, E, le⟩ := h.charts.net.exists_bound b (Infinity.True.Finite.const d 0)
  refine ⟨H, c, e, E, fun f K R w decays one => ?_⟩
  have r := w.rapid h.charts
  filter_upwards [h.node.exists_inner ((h.inner_test r.1 r.2).and (eventually_inner_of_rich (le adm h.fibre.convexOn r.1 r.2 decays))) c] with T k nef a χ t
  obtain ⟨I, rfl, nef, eq, le⟩ := k R (by positivity) nef
  exact I.isTest_iff.1 ((funext (eq t) : test pr I.S f Z χ ∘ I.ι = _) ▸ (le I.const _ a _ (by linarith) nef (I.isTest_iff.2 t)).2)

variable (tame : IsTame N φ)
include tame

theorem isShort_of_mem {ρ} (m : ρ ∈ shorts) : IsShort (weight N φ ρ) 0 :=
  have supp t (ne : ρ t ≠ 0) : |t - 0| ≤ 1 / 4 := (sub_zero t).symm ▸ not_lt.1 (mt (m.2 t) ne)
  ⟨tame.isWeight m.1 (.of_support_subset_isCompact (isCompact_closedBall 0 _) supp), fun z => supp _ (Cusp.support_weight z)⟩

theorem test_shorts (h : IsSpecial Z N pr) {ι : Type} (s : Finset ι) (a : ι → ℝ) {ρ : ι → ℝ → ℂ} (m : ∀ i ∈ s, ρ i ∈ shorts) :
    ∀ᶠ T in theories P d, ∀ ⦃b χ⦄, T.IsTest (T.LiesOn Z) b χ → ∀ M, T.LiesOn Z M →
      test pr T (weight N φ (∑ i ∈ s, a i • ρ i)) Z χ M = ∑ i ∈ s, a i * test pr T (weight N φ (ρ i)) Z χ M := by
  have eq (x y : ℝ) (ρ ρ') : weight N φ (x • ρ + y • ρ') = x • weight N φ ρ + y • weight N φ ρ' := funext fun z => by simp [weight]; ring
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [h.linear (isShort_of_mem tame (zero_mem _)) (isShort_of_mem tame (zero_mem _)) 0 0] with T k b χ t M on
    rw [← eq] at k; simpa using k t M on
  | cons i s out ih =>
    rw [Finset.forall_mem_cons] at m
    filter_upwards [ih m.2, h.linear (isShort_of_mem tame m.1) (isShort_of_mem tame (sum_mem fun i k => shorts.smul_mem (a i) (m.2 i k))) (a i) 1] with T ih k b χ t M on
    rw [← eq, one_smul] at k
    rw [Finset.sum_cons, Finset.sum_cons, k t M on, ih t M on, one_mul]

theorem exists_near_le (h : IsFamily pr) (rank : 2 ≤ frank n) (good : ↑N ∉ 𝔮.asIdeal) (F : Summit.Cover.AreFibres (n := base n) (fun p => (pr p).det) 𝔮 𝓛)
    (w : IsShort f 0) : ∃ H, IsConvex H ∧ ∀ R ≥ (1 : ℝ), ∃ C : ℝ, ∀ ⦃η W⦄, OnBand pr η W → 0 ≤ η → ∀ ⦃ι : Type⦄ (u : Finset ι) (a : ι → ℝ) (ρ : ι → ℝ → ℂ),
      (∀ i ∈ u, ρ i ∈ shorts) → ∀ A > 0, (∀ t, |t| ≤ η → ‖∑ i ∈ u, a i * ρ i t‖ ≤ A) → ∀ᶠ T in theories P d, R • T.H - H ∈ T.Nef →
        ∀ s ∈ Set.Ioc (0 : ℝ) 1, T.Dom s (fastPencil pr) → ∀ ⦃χ M⦄, T.IsTest (T.LiesOn (special pr 𝔮)) 1 χ → T.LiesOn W M →
          |∑ i ∈ u, a i * T.res (leg pr 𝔮) (profileNearTestProduct pr φ f 𝔮 (ρ i) T χ) M| ≤ C * A * s * T.mass M := by
  have sp := isSpecial h rank good
  obtain ⟨H, c, e, E, norm⟩ := exists_short_le d sp
  obtain ⟨⟨K, first⟩, k, B, second⟩ := And.intro ((w.rapid sp.charts).decays e) (tame.net_decays sp.charts e)
  obtain ⟨C, -, fibre⟩ := exists_fibre_le (Z := special pr 𝔮) (𝓛 := 𝓛) d (step 𝔮)
  refine ⟨H, c, fun R one => ⟨C * (E * (2 * R) ^ e) ^ 2 * B * Real.exp (1 / 4) ^ k * K, fun η W band pos ι u a ρ mem A hA le => ?_⟩⟩
  have sum := sum_mem fun i k => shorts.smul_mem (a i) (mem i k)
  obtain ⟨ρ', m, small, eq⟩ := exists_short sum.1 pos band.small (A := A) (by simpa using le)
  have l := band.isLeg h F
  filter_upwards [norm w first one, norm (isShort_of_mem tame m) (second ρ' A (1 / 4) hA fun t ne => ⟨small t, not_lt.1 (mt (m.2 t) ne)⟩) one, fibre l,
    test_shorts d tame sp u a mem, eventually_theories_of_rich l.meetOn, eventually_theories_of_rich (eventually_div (l.div l.mem)),
    band.profile_congr h rank good (isShort_of_mem tame sum) (isShort_of_mem tame m) fun t j near => (le_or_gt |t - j * step 𝔮| (1 / 4)).elim
      (fun l => eq _ (by simpa [band.period_eq near l])) fun l => (sum.2 _ l).trans (m.2 _ l).symm]
    with T first second fibre linear meet div congr nef s hs dom χ M t on
  replace first := first nef t
  refine le_of_eq_of_le (congrArg _ ?_) ((fibre s hs dom (second nef first) on).trans_eq (by ring))
  refine .trans (by simp) ((thick_liesOn W).res_congr (t := ∑ i ∈ u, a i • profileNearTestProduct pr φ f 𝔮 (ρ i) T χ) ⟨div, leg_nonneg⟩ (fun X x y => ?_) on)
  rw [← congr first X (meet X x y) x, linear first X (meet X x y), Finset.sum_apply]; rfl

end FormsAsCovers.Summit.Near
