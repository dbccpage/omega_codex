import Gln.GaussianModel.SteinbergForms.Frames.NarrowSystems.Main
import Gln.GaussianModel.SteinbergForms.Frames.RationalTowers.Main
import Gln.GaussianModel.SteinbergForms.Frames.Width.JetWidth

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Variety.Var
open SteinbergRankThree.Pads (tower Mild)

open Finset in
theorem exists_tower_absorbs (M : Type*) [CommMonoid M] (c : ℕ) (f : Polynomial ℕ) {δ : ℝ} (d : 0 < δ) :
    ∃ g, ∀ {e : M → ℝ} {Z : ℝ → M}, (∀ w, Mild e c (Z w)) → ∀ w I, ∃ η ≤ δ, SteinbergRankThree.Pads.Absorbs e η (tower Z w I g) (tower Z w I f) := by
  have s := ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left (c : ℝ)
  obtain ⟨n, p, l⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (∑' i : ℕ, c * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹)).eventually_le_const d)).exists
  refine ⟨(f * (.C n * (.X + 1) ^ 2)) ^ 2, fun z w I => ⟨∑ i ∈ I, c / (n * (i + 1) ^ 2 : ℕ), ?_, ?_⟩⟩
  · grw [← l, ← s.sum_le_tsum I fun _ _ => by positivity, sum_div]
    exact sum_le_sum fun i _ => le_of_eq (by push_cast; field_simp)
  · simpa [tower, -Nat.cast_mul] using SteinbergRankThree.Pads.Absorbs.prod (fun i => (z (w / 2 ^ i)).absorbs (f.eval i) (n := n * (i + 1) ^ 2) (by positivity)) I

namespace Functions
variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {I : Type}

variable (𝓕 I) in
structure Atlas where
  ρ : I → 𝓕.Realisation
  τ : I → Scaling G
  base : I
  τ_base : τ base = 1
  agrees (i) : (ρ base).Agrees (ρ i) (τ i)
  aut_eq (i g) : (τ i).aut ((ρ base).aut g) = (ρ i).aut g
  {𝒯 : Set (Fn.Sub Unit)}
  {κ : ℝ}
  κ_pos : 0 < κ
  balls : HasBalls G
  rates (i) : (ρ i).HasRates 𝒯
  corrects (i) : (ρ i).v.Corrects
  wronskians (i) : (ρ i).v.HasWronskians κ

namespace Atlas
variable (𝒜 : 𝓕.Atlas I) {ε : ℝ}

@[simp] theorem app_base (ψ) : (𝒜.τ 𝒜.base).app ψ = ψ := by simp [𝒜.τ_base]

@[simp] theorem scale_base : (𝒜.τ 𝒜.base).scale = 1 := by rw [𝒜.τ_base]; rfl

variable [Finite I]

theorem thin_all {p : I → Cell G → Prop} (h : ∀ i, ∀ᶠ α in G.thin, p i α) : ∀ᶠ α in G.thin, ∀ i, p i ((𝒜.τ i).app α) :=
  eventually_all.2 fun i => (𝒜.τ i).tendsto_app_thin.eventually (h i)

variable [IsRich E]

theorem exists_tight (e : 0 < ε) : ∃ C > 0, ∀ s > (0 : ℝ), ∀ᶠ φ : Cell G in G.thin, φ.IsBlock → ∃ B : Fn.Sub Unit,
    (∀ i, (𝒜.ρ i).v.Has ε (s • (𝒜.τ i).scale) ((𝒜.τ i).app φ) (sys ⊤ ((𝒜.ρ i).emb B)) ∧ (𝒜.ρ i).v.NoFiner ((𝒜.τ i).app φ) ((𝒜.ρ i).emb B)) ∧
      ∀ T ∈ (𝒜.ρ 𝒜.base).v.frames, (∀ j, C * s ≤ T.width j) → (𝒜.ρ 𝒜.base).v.Absorbs ε T (sys ⊤ ((𝒜.ρ 𝒜.base).emb B)) := by
  have : Nonempty I := ⟨𝒜.base⟩
  choose d d0 tight using fun i => (𝒜.ρ i).v.thin_has_jets e
  obtain ⟨δ, le⟩ := (eventually_all.2 fun i => eventually_mem_set.2 (Ioc_mem_nhdsGT (d0 i))).exists
  have δ0 := (le 𝒜.base).1
  obtain ⟨η, η0, C, C0, absorbs⟩ := (𝒜.ρ 𝒜.base).v.exists_absorbs_jets e
  obtain ⟨N, ⟨⟨c, mild⟩, slim⟩, wide⟩ := exists_wide 𝒜.τ 𝒜.rates 𝒜.balls 𝒜.corrects
  obtain ⟨r, wide, small⟩ := (wide.and (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul
    9).eventually_le_const (u := δ) (by simpa))).exists
  generalize (.C r + .X : Polynomial ℕ) ^ 2 = f at wide
  obtain ⟨g, pad⟩ := exists_tower_absorbs (FullSys Fn) c f (half_pos δ0)
  obtain ⟨a, within, a0⟩ := (((slim _ (𝒜.rates 𝒜.base)).tower_bounded (g + f) (half_pos η0)).and (eventually_gt_atTop 0)).exists
  refine ⟨C * (a + 1), by positivity, fun s s0 => ?_⟩
  filter_upwards [𝒜.thin_all fun i => (𝒜.ρ i).S.thin_isCell, 𝒜.thin_all fun i => (𝒜.ρ i).S.thin_nhdsSet,
    𝒜.thin_all fun i => thin_peak_le (((𝒜.τ i).scale_pos.smul s0).smul (inv_pos.2 (mul_pos two_pos (𝒜.ρ i).S.bound_pos))),
    Cell.tendsto_star_thin.eventually (𝒜.ρ 𝒜.base).S.thin_nhdsSet, thin_peak_le (w := fun _ => (a + 1) * s) fun _ => by positivity]
    with φ cell nhd fits nhd' low block
  have cell₀ := 𝒜.app_base φ ▸ cell 𝒜.base
  have entropy := @Realisation.isEntropy_jetEnt _ _ _ _ _ _ _ _ _ _ _ _ _ cell₀
  obtain ⟨β, ⟨F, tame, has⟩, tight, β0⟩ := (wide.and ((thin_below (𝒜.thin_all fun i => tight i (w := s • (𝒜.τ i).scale) (nhd i) (cell i).2
    fun j => (le_inv_mul_iff₀ (mul_pos two_pos (𝒜.ρ i).S.bound_pos)).1 (fits i j))).and Cell.thin_ne_zero)).exists
  obtain ⟨c', foot⟩ := tame.mild
  obtain ⟨n, n0, gain⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (c' : ℝ)).eventually_le_const (half_pos δ0))).exists
  obtain ⟨D, narrow⟩ := (pow_mem tame (n ^ 2 + 1)).slim _ (𝒜.rates 𝒜.base)
  obtain ⟨x, x2, error⟩ := ((eventually_ge_atTop (2 : ℝ)).and (tendsto_inv_atTop_zero.eventually_le_const (half_pos η0))).exists
  obtain ⟨J, high⟩ := pow_unbounded_of_one_lt (max s (x ^ D)) one_lt_two
  rw [max_lt_iff] at high
  have u : 0 < s / 2 ^ J := by positivity
  obtain ⟨_, l, pad⟩ := pad (Z := 𝓕.level N) (fun _ => mild _ entropy _) s (Finset.range (J + 1))
  obtain ⟨P, dvd, gain⟩ := (pad.mul ((foot _ entropy (𝓕.flow fun _ => s / 2 ^ J)).absorbs 1 n0)).exists_dvd (δ' := δ) (by linarith)
  rw [_root_.pow_one, mul_comm] at gain
  replace has i := has i J _ u
  rw [div_mul_cancel₀ _ (by positivity)] at has
  replace within : (𝒜.ρ 𝒜.base).v.Within η ((a + 1) * s)
      (push (𝒜.ρ 𝒜.base).emb ↑(P * (tower (𝓕.level N) s (Finset.range (J + 1)) f * 𝓕.level F (s / 2 ^ J)))) := by
    refine Realisation.within_of_dvd (X := tower (𝓕.level N) s (Finset.range (J + 1)) (g + f) * 𝓕.level (F ^ (n ^ 2 + 1)) (s / 2 ^ J)) ?_
      ((mul_dvd_mul_right dvd _).trans (dvd_of_eq ?_))
    · simpa [tower] using ((within (Finset.range (J + 1)) s s0).mul (narrow x x2 _ u)).mono (δ := η) (b := (a + 1) * s) (by linarith)
        (by grw [high.2]; exact le_of_eq (by field))
    · simp only [tower, Polynomial.eval_add, _root_.pow_add, Finset.prod_mul_distrib, _root_.pow_one, level, map_mul, map_pow, one_mul]; ac_rfl
  generalize tower (𝓕.level N) s (Finset.range (J + 1)) f * 𝓕.level F (s / 2 ^ J) = X at has within gain
  obtain ⟨A, -, -, eq⟩ := (P * X).2
  obtain ⟨B, b⟩ := Realisation.exists_jets 𝒜.agrees block cell₀ cell A
  have jets i : (𝒜.ρ i).v.IsJetSys ((𝒜.τ i).app φ) (push (𝒜.ρ i).emb ↑(P * X)) (sys ⊤ ((𝒜.ρ i).emb B)) :=
    ⟨⊤, (𝒜.ρ i).emb A, _, by rw [← eq]; simp, by simpa using (b i).1, rfl⟩
  refine ⟨B, fun i => ⟨?_, (b i).2⟩, fun T m w => absorbs (𝒜.app_base φ ▸ nhd 𝒜.base) nhd' cell₀.2 low within (𝒜.app_base φ ▸ jets 𝒜.base) m
    (by simpa only [mul_assoc] using w)⟩
  simp only [← Realisation.Agrees.jetEnt_eq (𝒜.agrees i) block cell₀ (cell i)] at gain
  exact tight ((s / 2 ^ J) • β) (by simpa using Cell.smul_le_smul ((div_le_one (by positivity)).2 high.1.le) β)
    (area_pos.1 (by have := area_pos.2 β0; rw [Cell.area_smul]; positivity)) i (Scaling.app_smul .. ▸ (has i).mono (small.trans (le i).2))
    ((𝒜.ρ i).over_full P) (by grw [← (le i).2]; simpa using gain) (by simpa using jets i)

theorem exists_leaf (e : 0 < ε) (l : ε ≤ 20⁻¹) : ∃ C > 0, ∀ {s : ℝ} {Ψ : Cell G}, 0 < s → Ψ.IsBlock →
    (∀ i, (𝒜.ρ i).S.nhd ∈ 𝓝ˢ ((𝒜.τ i).app Ψ).supp ∧ (𝒜.τ i).app Ψ ≠ 0 ∧ ∀ T ∈ (𝒜.ρ i).v.frames, T.width = s • (𝒜.τ i).scale →
      (1 - ε / 2) * (T.unit * ((𝒜.τ i).app Ψ).area) ≤ exc T.space (T.K (𝒜.ρ i).v.pt ((𝒜.τ i).app Ψ))) →
    ∀ T ∈ (𝒜.ρ 𝒜.base).v.frames, (∀ j, C * s ≤ T.width j) → ∃ V : Sys Fn, V.Over 𝓕.const.range ⊤ ∧
      (∀ i, ∀ T ∈ (𝒜.ρ i).v.frames, T.width = s • (𝒜.τ i).scale → Into (𝒜.ρ i).v.const (24 * ε) ((𝒜.ρ i).v.pad T ((𝒜.τ i).app Ψ)) (push (𝒜.ρ i).emb V)) ∧
      letI v := (𝒜.ρ 𝒜.base).v
      ∃ X, Sys.Over X v.const v.field ∧ Into v.const (42 * ε) (push (𝒜.ρ 𝒜.base).emb V) X ∧ Bounds v.const (1 + 22 * ε) (v.pad T Ψ) X := by
  have : Nonempty I := ⟨𝒜.base⟩
  obtain ⟨C, C0, tight⟩ := 𝒜.exists_tight (pow_pos e 2)
  refine ⟨C * 2, by positivity, fun {s Ψ} p block h T m w => ?_⟩
  have cell i : (𝒜.ρ i).S.IsCell _ := ⟨subset_of_mem_nhdsSet (h i).1, (h i).2.1⟩
  have between i := (𝒜.corrects i).thin_between (h i).1 (h i).2.1 e l ((𝒜.τ i).scale_pos.smul p) (h i).2.2
  obtain ⟨f, tight, lower, upper⟩ := (tendsto_cube_thin.eventually ((tight (2 * s) (by positivity)).and
    ((𝒜.thin_all fun i => (between i).1).and ((between 𝒜.base).2 T m)))).exists
  obtain ⟨B, b, absorbs⟩ := tight ⟨1, f, one_scale _⟩
  simp only [mul_smul] at b
  obtain ⟨Y, y⟩ := Realisation.exists_shades 𝒜.agrees block (𝒜.app_base Ψ ▸ cell 𝒜.base) cell B 0
  have b₀ := 𝒜.app_base _ ▸ b 𝒜.base
  obtain ⟨X, x, into, bounds⟩ := upper _ b₀.1 b₀.2 (absorbs T m (by simpa only [mul_assoc] using w))
  rw [← y] at into
  exact ⟨sys ⊤ Y, Sys.over_sys.2 ⟨Class.top _, trivial, by simpa [exc] using into.rank_pos_iff.2 x.pos⟩,
    fun i => by simpa [y] using lower i _ (b i).1 (b i).2, X, x, by simpa, by simpa using bounds⟩

theorem thin_sharp {δ : ℝ} (d : 0 < δ) : ∃ w > (1 : ℝ), ∀ᶠ α : Cell G in G.thin, α.IsBlock → ∃ Y : Sys Fn, Y.Over 𝓕.const.range ⊤ ∧
    (∀ i, (𝒜.ρ i).v.Has δ (w • (𝒜.τ i).scale) ((𝒜.τ i).app α) (push (𝒜.ρ i).emb Y)) ∧
      ∀ Λ ≥ 0, Y.hull 𝓕.const.range Λ ≤ (1 + δ) / α.area + δ * Λ := by
  have small {f : ℝ → ℝ} {a b} (c : ContinuousAt f 0) (l : f 0 < a) (p : 0 < b) : ∃ x, f x ≤ a ∧ 0 < x ∧ x < b :=
    (((c.tendsto.eventually_le_const l).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT p)).exists
  have κ := 𝒜.κ_pos
  obtain ⟨ε, volume, e, l⟩ := small (f := fun ε => Real.exp (22 * ε) * (1 + 22 * ε) * ((1 + ε) ^ 2) ^ (2 * G.m)) (a := 1 + δ) (b := min 20⁻¹ (δ / 84))
    (by fun_prop) (by simpa) (by positivity)
  rw [lt_min_iff] at l
  obtain ⟨C, C0, root⟩ := 𝒜.exists_leaf e l.1.le
  obtain ⟨h, width, h0, hl⟩ := small (f := fun h => (h + 𝒜.κ + h + C * h) / (𝒜.κ - h)) (a := 1 + ε) (by fun_prop (disch := simp [κ.ne']))
    (by simpa [κ.ne']) (lt_min κ e)
  rw [lt_min_iff] at hl
  obtain ⟨m, m1, lower, upper⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)).and
    ((eventually_all.2 fun i => (𝒜.wronskians i).lower h0 hl.1).and ((𝒜.wronskians 𝒜.base).upper h0))).exists
  have e' : 0 < ε / m := by positivity
  obtain ⟨D, D0, leaf⟩ := 𝒜.exists_leaf e' ((div_le_self e.le m1).trans l.1.le)
  have gap := sub_pos.2 hl.1
  obtain ⟨t, ht⟩ : ∃ t, t = (1 + ε) / (m * (𝒜.κ - h)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have pos i := (𝒜.τ i).scale_pos.smul t0
  have all {p : I → Cell G → Prop} (h : ∀ i, ∀ᶠ ψ in G.plateau (t • (𝒜.τ i).scale), p i ψ) : ∀ᶠ ψ in G.plateau fun _ => t, ∀ i, p i ((𝒜.τ i).app ψ) :=
    eventually_all.2 fun i => (𝒜.τ i).tendsto_app_plateau.eventually (by rw [mul_comm]; exact h i)
  obtain ⟨ψ, block, onto, lower, upper⟩ := ((eventually_plateau (p := IsBlock).2 (.of_forall fun _ => ⟨_, _, rfl⟩)).and <|
    (all fun i => (plateau_nhdsSet (𝒜.ρ i).S.nhd_mem).and ((plateau_ne_zero (pos i)).and ((𝒜.wronskians i).onto (pos i) (div_pos h0 D0) (half_pos e')))).and <|
      (all fun i => lower i (pos i) (div_pos h0 D0)).and (upper (s' := C * h * m) (fun _ => t0) h0 (by positivity))).exists
  have s0 : 0 < h * m * t := by positivity
  refine ⟨1 + ε, by simpa, ?_⟩
  filter_upwards [𝒜.thin_all lower, upper, Cell.thin_ne_zero, 𝒜.thin_all fun i => (𝒜.ρ i).S.thin_nhdsSet.and
    (Cell.thin_ne_zero.and (thin_fits_all (v := (𝒜.ρ i).v) ((𝒜.τ i).scale_pos.smul s0)))] with α lower ⟨T, mT, T', mT', w, w', upper⟩ z cell block'
  obtain ⟨V, v, lo, X, x, hi, b⟩ := leaf (s := h / D * t) (by positivity) block
    (fun i => ⟨(onto i).1, (onto i).2.1, fun T m w => (onto i).2.2 T m (by rw [w, mul_smul])⟩) T mT fun j => (w j).trans_eq' (by simp; field)
  obtain ⟨V', v', lo', X', x', hi', b'⟩ := root s0 block' (fun i => ⟨(cell i).1, (cell i).2.1, fun T m w => by
    rw [(𝒜.ρ i).S.exc_K ((cell i).2.2 T m w)]; exact mul_le_of_le_one_left (mul_nonneg T.unit_pos.le (Cell.area_nonneg _)) (by linarith)⟩) T' mT'
    fun j => (w' j).trans_eq' (by simp; ring)
  have y := (v.pow m).mul v'
  refine ⟨_, y, fun i => ?_, fun Λ q => ?_⟩
  · obtain ⟨U, u, wU⟩ := (𝒜.ρ i).v.exists_frame ((𝒜.τ i).scale_pos.smul s0)
    have has := has_of_into u ((cell i).2.2 U u wU) (cell i).2.1 ((𝒜.ρ i).over_push v') fun _ l => (lo' i U u wU).mono l.le
    rw [wU, mul_smul] at has
    have := lower i ((𝒜.ρ i).over_push v) (fun T m w => lo i T m (by rw [w, mul_smul])) has
    rw [_root_.smul_smul, ht, mul_div_cancel₀ _ (by positivity), ← map_pow, ← map_mul] at this
    exact this.mono (by field_simp; linarith)
  have := area_pos.2 z
  have covers := ((hi.pow m).mul hi').covers (𝒜.ρ _).v.rich ((((𝒜.ρ _).over_push v).pow m).mul ((𝒜.ρ _).over_push v')) ((x.pow m).mul x')
  have ov := (𝒜.ρ _).v.over_narrow mT (Ψ := ψ) (𝒜.app_base ψ ▸ ⟨subset_of_mem_nhdsSet (onto 𝒜.base).1, (onto 𝒜.base).2.1⟩)
  have exp : (1 + 22 * (ε / m)) ^ m ≤ Real.exp (22 * ε) := by
    grw [add_comm, Real.add_one_le_exp, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (le_of_eq (by field))
  have vol : G.vol ((m * (h + 𝒜.κ + h) + C * h * m) • fun _ => t) ≤ ((1 + ε) ^ 2) ^ (2 * G.m) := by
    rw [G.vol_smul, G.vol_const, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [ht]; linear_combination (norm := (apply le_of_eq; field)) (1 + ε) * width) _
  grw [← (𝒜.ρ 𝒜.base).hull_push y q, map_mul, map_pow, covers.hull_le q, ← mul_one (X ^ m * X'),
    (b.pow ov x m).mul b' (ov.pow m) x' 1 .one _ (by simpa only [mul_one] using upper) Λ q, vol, exp, ← mul_div_assoc, volume]
  gcongr; field_simp; linarith

end Atlas
end Functions
end SteinbergForms
