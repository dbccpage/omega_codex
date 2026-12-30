import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.Lifts
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.Inertia
import Gln.GaussianModel.SteinbergRankThree.Frobenius.LimitOverPrimes

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss Hodge
open scoped NNReal
noncomputable section

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {ζ : B.Pt} {s t e : ℝ}

theorem exists_pow_vanishing_small_error (ζ : B.Pt) (t0 : 0 ≤ t) (lt : t < s) : ∃ e > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ h U c, 0 ≤ c → GeneratesAndVanishes ζ h U (c * s) e → GeneratesAndVanishes ζ h (U ^ n) (n * (c * t)) ε := by
  have s0 := t0.trans_lt lt
  obtain ⟨q, q0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 lt)).eventually_ge_atTop (3 * s))).exists
  refine ⟨4⁻¹ ^ q, by positivity, fun ε p => ?_⟩
  filter_upwards [eventually_ge_atTop q, (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 * 4⁻¹ : ℝ)) (by norm_num) (by norm_num)).eventually_le_const p] with n l small h U v v0 d
  have a : 1 ≤ n / q := Nat.div_pos l q0
  have b : (q * (n / q : ℕ) : ℝ) ≤ n := mod_cast Nat.mul_div_le n q
  have c : 3 * s * (n / q : ℕ) ≤ n * (s - t) := by have := sub_pos.2 lt; grw [big, ← b]; exact le_of_eq (by ring)
  have m : 3 * (n / q) ≤ n := mod_cast (le_of_mul_le_mul_right (by linarith [mul_nonneg n.cast_nonneg t0]) s0 : (3 * (n / q : ℕ) : ℝ) ≤ n)
  refine (d.pow (by positivity) (i := n - 3 * (n / q)) (j := n / q + 1) (by omega)).mono (by positivity)
    (by rw [Nat.cast_sub m, Nat.cast_mul, Nat.cast_ofNat]; nlinarith) (le_trans ?_ small)
  rw [mul_pow, ← pow_mul]; gcongr _ * ?_
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_mul_div_succ n q0).le

variable (ζ) in
def Near (l : Filter (Set (B.Arc × ℝ≥0))) : Prop := ∀ O ∈ 𝓝 ζ.type, ∀ᶠ h in l, ∀ p ∈ h, p.1.type ∈ O ∧ p.1.centre.type ∈ O

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {η : Valuation 𝒞 x} {I : Type} {old : I → SitedFieldEmbedding 𝓕.Fn F} (ℒ : ∀ i, Link η (old i) ζ) (l : Filter (Set (B.Arc × ℝ≥0))) {X Y : η.Metric}

def Packs (X : η.Metric) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ i, ∀ g ∈ inertia η, ∀ U, (ℒ i).Reps (g • X) U → ∀ᶠ h in l, GeneratesAndVanishes ζ h (U ^ n) (n * s) e

def ρ (X : η.Metric) : ℝ := sSup {s | Packs ℒ l X s}

theorem packs_zero (X) : Packs ℒ l X 0 :=
  ⟨le_rfl, fun _ p => .of_forall fun n _ _ _ _ u => .of_forall fun _ => (GeneratesAndVanishes.zero (u.isOver.pow n)).mono (by simp) (by simp) p.le⟩

theorem ρ_nonneg (X) : 0 ≤ ρ ℒ l X := Real.sSup_nonneg fun _ h => h.1

theorem ρ_smul {g} (m : g ∈ inertia η) (X) : ρ ℒ l (g • X) = ρ ℒ l X := by
  have k {g X s} (m : g ∈ inertia η) (h : Packs ℒ l X s) : Packs ℒ l (g • X) s :=
    ⟨h.1, fun e p => (h.2 e p).mono fun _ k i u a => mul_smul u g X ▸ k i _ (mul_mem a m)⟩
  exact congrArg sSup (Set.ext fun s => ⟨fun h => by simpa using k (inv_mem m) h, k m⟩)

variable {l} (near : Near ζ l)
include near

theorem exists_generatesAndVanishes_of_enters (p : 0 < e) : ∃ δ > 0, ∀ ⦃i X Y U U' s⦄, (ℒ i).Reps X U → (ℒ i).Reps Y U' → X.Enters δ Y → 0 ≤ s →
    (∀ᶠ h in l, GeneratesAndVanishes ζ h U s δ) → ∀ᶠ h in l, GeneratesAndVanishes ζ h U' s e := by
  obtain ⟨γ, g, a⟩ := exists_pos_mul_lt (lt_min p one_pos) 45
  rw [lt_min_iff] at a
  refine ⟨γ ^ 2, by positivity, fun _ X Y U U' s u v i s0 d => ?_⟩
  obtain ⟨O, o, k⟩ := u.generatesAndVanishes_of_lift v g (by linarith) i
  filter_upwards [d, near O o] with h d m using (k h s s0 m (d.mono s0 le_rfl (by nlinarith))).mono s0 le_rfl (by linarith)

theorem packs_of (s0 : 0 ≤ s) (h : ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ i, ∀ g ∈ inertia η, ∃ U, (ℒ i).Reps (g • X) U ∧ ∀ᶠ h in l, GeneratesAndVanishes ζ h (U ^ n) (n * s) e) :
    Packs ℒ l X s := ⟨s0, fun _ p =>
  let ⟨δ, d, k⟩ := exists_generatesAndVanishes_of_enters ℒ near p
  (h δ d).mono fun n h i g m _ v => let ⟨_, u, a⟩ := h i g m; k (u.pow n) (v.pow n) (.refl d) (by positivity) a⟩

theorem packs_plain {V : LocalActionSystems 𝒞 x} {U} (s0 : 0 ≤ s) (u : ∀ i, push (old i) V.1 = U)
    (h : ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ h in l, GeneratesAndVanishes ζ h (U ^ n) (n * s) e) : Packs ℒ l (η.plain V) s :=
  packs_of ℒ near s0 fun e p => (h e p).mono fun _ d i _ m => ⟨_, u i ▸ (ℒ i).reps_plain V m.1, d⟩

theorem packs_mul (a : Packs ℒ l X s) (b : Packs ℒ l Y t) : Packs ℒ l (X * Y) (s + t) := by
  have := add_nonneg a.1 b.1
  refine packs_of ℒ near this fun e p => ?_
  filter_upwards [a.2 _ (half_pos p), b.2 _ (half_pos p)] with n a b i g m
  obtain ⟨U, u⟩ := (ℒ i).exists_reps (g • X)
  obtain ⟨V, v⟩ := (ℒ i).exists_reps (g • Y)
  refine ⟨_, smul_mul' g X Y ▸ u.mul v, ?_⟩
  filter_upwards [a i g m U u, b i g m V v] with h a b
  simpa only [mul_pow, mul_add, mul_div_cancel₀ e two_ne_zero] using a.mul b (by rw [← mul_add]; positivity)

theorem ρ_congruence {g} (m : g ∈ inertia η) (X V) : ρ ℒ l (X * g • η.plain V) = ρ ℒ l (X * η.plain V) := by
  have k {g g' s} (m : g ∈ inertia η) (m' : g' ∈ inertia η) (h : Packs ℒ l (X * g • η.plain V) s) : Packs ℒ l (X * g' • η.plain V) s :=
    packs_of ℒ near h.1 fun e p => (h.2 e p).mono fun n k i u a => by
      obtain ⟨U, r⟩ := (ℒ i).exists_reps (u • X)
      have r {g} (m : g ∈ inertia η) : (ℒ i).Reps (u • (X * g • η.plain V)) (U * push (old i) V.1) := by
        rw [smul_mul', smul_smul]; exact r.mul ((ℒ i).reps_plain V (mul_mem a m).1)
      exact ⟨_, r m', k i u a _ (r m)⟩
  simpa only [ρ, one_smul] using congrArg sSup (Set.ext fun s => ⟨k m (one_mem _), k (one_mem _) m⟩ : {s | Packs ℒ l _ s} = {s | Packs ℒ l _ s})

variable [Inhabited I] (bdd : ∀ X, BddAbove {s | Packs ℒ l X s})
include bdd

theorem isRadius : (calculus η).IsRadius (ρ ℒ l) where
  nonneg := ρ_nonneg ℒ l
  concave X Y := le_sub_iff_add_le.1 <| csSup_le ⟨0, packs_zero ℒ l X⟩ fun _ a => le_sub_comm.1 <| csSup_le ⟨0, packs_zero ℒ l Y⟩ fun _ b =>
    le_sub_iff_add_le'.2 (le_csSup (bdd _) (packs_mul ℒ near a b))
  frobenius := ρ_smul ℒ l (S_mem (ℒ default).congruence)
  unipotent a := ρ_smul ℒ l (n_mem (ℒ default).congruence a)
  enters {X r} lt := by
    obtain r0 | r0 := le_total r 0
    · exact ⟨1, 1, one_pos, .of_forall fun m Y _ => (mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg r0).trans (ρ_nonneg ℒ l Y)⟩
    obtain ⟨s, ⟨s0, packs⟩, lt⟩ := exists_lt_of_lt_csSup ⟨0, packs_zero ℒ l X⟩ lt
    obtain ⟨e, e0, power⟩ := exists_pow_vanishing_small_error ζ r0 lt
    obtain ⟨δ, d, carry⟩ := exists_generatesAndVanishes_of_enters ℒ near e0
    refine ⟨1, δ, d, (packs δ d).mono fun m dies Y enters => le_csSup (bdd Y) ⟨by positivity, fun ε p => (power ε p).mono fun n power i g j V v => ?_⟩⟩
    obtain ⟨U, u⟩ := (ℒ i).exists_reps (g • X)
    filter_upwards [carry (u.pow m) v (by simpa using enters g j) (by positivity) (dies i g j U u)] with h a using power h V m m.cast_nonneg a

omit bdd in
theorem exists_reduction {δ ε : ℝ} (d : 0 ≤ δ) (le : δ ≤ ε) (small : (1 + δ) * δ * (𝒞.H ⬝ 𝒞.H) < √(𝒞.H ⬝ 𝒞.H))
    (upper : ∀ (X : η.Metric) s, Stable x.unif.K X → Packs ℒ l X s →
      s ≤ (1 + δ) * √((𝒞.V.cls X.base.1 + (δ * s) • 𝒞.H) ⬝ (𝒞.V.cls X.base.1 + (δ * s) • 𝒞.H))) :
    ∃ R : Reduction 𝒞 x ε, ∀ V s, Packs ℒ l (η.plain V) s → s ≤ R.ρ (R.plain V) := by
  have H := inForwardCone_of_timelike 𝒞.timelike
  have bdd (X) : BddAbove {s | Packs ℒ l X s} := by
    obtain ⟨Y, y⟩ := exists_stable X
    refine ⟨(1 + δ) * (𝒞.H ⬝ 𝒞.V.cls (X * Y).base.1) / _, fun s h => (le_div_iff₀ (sub_pos.2 small)).2 ?_⟩
    have a := mul_le_mul_of_nonneg_left (upper _ s y (by simpa using packs_mul ℒ near h (packs_zero ℒ l Y))) (Real.sqrt_nonneg (𝒞.H ⬝ 𝒞.H))
    grw [mul_left_comm, H.sqrt_mul_le ((inForwardCone_cls _).add (H.smul (mul_nonneg d h.1))), dot_add, dot_smul] at a
    linarith
  refine ⟨⟨η.Metric, calculus η, η.plain, η.plain_smul, fun X => congrArg (fun X : LocalActionSystems 𝒞 x => 𝒞.V.cls X.1) (η.base_plain X), fun _ => rfl, ρ ℒ l,
    isRadius ℒ near bdd, ρ_congruence ℒ near (S_mem (ℒ default).congruence), ?_⟩, fun _ _ h => le_csSup (bdd _) h⟩
  rintro X ξ f (rfl : 𝒞.V.cls X.base.1 = ξ)
  refine csSup_le ⟨0, packs_zero ℒ l X⟩ fun s h => (upper X s f h).trans ?_
  have c := inForwardCone_cls (𝒞 := 𝒞) X.base.1
  have := c.dot_nonneg H; have := H.dot_nonneg c; have := H.dot_nonneg H; have := h.1; have := d.trans le; have := ρ_nonneg ℒ l X
  have : s ≤ ρ ℒ l X := le_csSup (bdd X) h
  simp only [add_dot, dot_add, smul_dot, dot_smul]; gcongr

end
end SteinbergRankThree.Frobenius.Radius
