import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Grid
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.ResidueField

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Function 𝔸 Matrix NumberField Lifting
open Far hiding res
open GaussianFoundations.Integers (constants primesIn mem_primesIn)
open GaussianFoundations.Motives (Qbar)
open Growth (cube mem_cube Shaped Boxed)
open scoped BigOperators

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] [NeZero n] (t : FarTest L n) {ε : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {K : Set (Fin n → 𝔸)}

open RankTwoForms.Planes in
theorem exists_prime (pos : 0 < ε) (B s : ℝ) : ∃ D : ℝ, ∃ᶠ p : Nat.Primes in largeSplit n, ∃ g α, (∃ X ≥ 1, g = shrink n X ∧ s * X ^ n ≤ p ∧ p ≤ D * X ^ n) ∧
    FarPoint.count W ⟨g, intDir α⟩ t ≤ genericCount W t + ε ∧ Keeps W t g (intDir α) p 1 (2 * ε) ∧
    FarPoint.IsLinear ⟨g, intDir α⟩ ∧ ∀ 𝕜 : Residue W p, ∃ (c : Crossing n p) (k : ℤ), c.g = g ∧ resDir 𝕜 (intDir α) = k • c.α ∧
      c.Apart B ∧ c.swap.Apart B ∧ density c.h ≤ D ∧ (k : ZMod p) ≠ 0 := by
  classical
  obtain ⟨N, K, z, k, box⟩ := exists_boxed t
  obtain ⟨Z, z₁, z₂⟩ := ((eventually_ge_atTop (2 * K)).and (eventually_ge_atTop B)).exists
  have z₀ : 1 ≤ Z := by linarith
  obtain ⟨A, a0, short⟩ := exists_short W t pos z₀
  obtain ⟨δ, d0, thin⟩ := exists_pos_mul_lt pos (∑ s, 2 * K / (t.kind (t.frame s)).1)
  obtain ⟨κ, k0, many⟩ := FPrime.exists_le_sum_splits (Fld n)
  obtain ⟨D, ⟨D0, Ds⟩, two, large, deep⟩ := (((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop s)).and ((eventually_gt_atTop (Growth.smallConst n)).and ((eventually_gt_atTop ((n * A * Z) ^ fdeg n)).and
    ((tendsto_id.const_mul_atTop (mul_pos k0 (mul_pos pos d0))).eventually_gt_atTop
      (Fintype.card t.Slots * (Growth.smallConst n * K ^ 2 * (K ^ 2 + Real.log (2 + (n * A * K) ^ fdeg n)))))))).exists
  refine ⟨D * Real.exp 1, frequently_inf_principal.2 (frequently_iff_forall_eventually_exists_and.2 fun often => ?_)⟩
  have far := Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (NeZero.ne n)).const_mul_atTop D0)
  obtain ⟨X, one, big, ⟨α, lin, count, inj, size⟩, many, good⟩ := ((eventually_ge_atTop 1).and ((eventually_gt_atTop B).and (short.and (far.eventually
    ((many 1 one_pos).and (Integers.eventually_primesIn (often.and
      ((tendsto_prime.eventually_ge_atTop B).and ((eventually_unit (Nat.cast_ne_zero.2 z)).and
        (eventually_isLow_of_compact (isCompact_iUnion fun s => (t.label s).1.hasCompactSupport))))) 1)))))).exists
  have x0 := one_pos.trans_le one
  have r := density_shrink (n := n) x0
  let S := {q ∈ primesIn 1 (Real.log (D * X ^ n)) | SplitsIn (Fld n) (q : Nat.Primes)}
  have range p (m : p ∈ S) : D * X ^ n ≤ p ∧ p < D * X ^ n * Real.exp 1 := by
    have ⟨_, m⟩ := And.intro p.2.pos (mem_filter.1 m).1
    rwa [mem_primesIn, Set.mem_Ico, Real.log_le_log_iff, Real.log_lt_iff_lt_exp, Real.exp_add, Real.exp_log] at m <;> positivity
  replace good p (m : p ∈ S) := good p (mem_filter.1 m).1
  choose u bij small unit using Growth.exists_small_model W (s := univ.image fun s => (t.kind (t.frame s), t.label s)) (forall_mem_image.2 fun s _ => box s) z
    (shaped one) a0 size (fun x m => inj x (mem_cube.2 fun i => (mem_cube.1 m i).trans (by nlinarith))) (Real.log 1)
  have small s := hasSize_zero.1 (small _ _ (mem_image_of_mem _ (mem_univ s)))
  obtain ⟨p, mem, keeps⟩ := exists_keeps (W := W) (t := t) (g := shrink n X) (α := N • α) (ε := ε) (S := S) one_pos d0 bij
    (fun p m s x h => (good p m).2.2.2 _ _ (shaped one).integral (Set.mem_iUnion_of_mem s (subset_tsupport _ (mem_vectors.1 h)))) (fun _ m => (mem_filter.1 m).2)
    (fun p m w θ o => unit w p θ o ((range p m).1.trans_lt' (by gcongr))) (fun s => (small s).1)
    (le_trans (by
      rw [sum_mul, r]
      refine sum_le_sum fun s _ => ?_
      have w := (t.kind (t.frame s)).2
      grw [(box s).card_le (shaped one)]; exact le_of_eq (by field_simp)) thin.le)
    ((sum_le_sum fun s _ => (small s).2).trans_lt (by
      have : D * X ^ n * (κ * 1) ≤ ∑ p ∈ S, Real.log p := (mul_le_mul_of_nonneg_left many (by positivity)).trans (by
        rw [mul_sum]; exact sum_le_sum fun p m => by have := p.2.pos; grw [(range p m).1]; exact le_of_eq (by field_simp))
      grw [← this]; simp only [Real.log_one, Real.exp_zero, sum_const, card_univ, nsmul_eq_mul]
      exact lt_of_eq_of_lt (by ring) ((mul_lt_mul_of_pos_right deep (pow_pos x0 n)).trans_eq (by rw [id]; ring))))
  have scale : intDir (N • α) = (N : Qbar) • intDir α := by ext; simp [intDir]
  have split := (mem_filter.1 mem).2
  refine ⟨p, ⟨split, _, _, ⟨X, one, rfl, le_trans (by gcongr) (range p mem).1, by linarith [(range p mem).2]⟩,
    ?_, keeps, ⟨isStable_shrink X, scale ▸ Submodule.smul_mem _ _ lin⟩, fun 𝕜 => ?_⟩, (good p mem).1⟩
  · rw [scale]
    exact (SameCounts.of_alike _ (fun w => FarPoint.alike_smul ⟨_, _⟩ _ (l := id) (Nat.cast_ne_zero.2 z) (by simp) (by simp) (by simp)) t).trans_le count
  obtain ⟨ρ, has⟩ := split.exists_res (𝕜.num.comp (embeddingInAlgebraicClosure₂ n))
  have val i : (resDir 𝕜 (intDir (N • α)) i : ZMod p) = ρ (N • α i) :=
    has_unique (has_resDir 𝕜 split _ i) (by rw [Residue.Has, map_sub, map_natCast]; exact (has _).2)
  generalize resDir 𝕜 (intDir (N • α)) = β at val
  have apart x (m : x ∈ cube n (Z * X)) (d : (p : ℤ) ∣ β ⬝ᵥ x) : x = 0 :=
    inj x m (Growth.site_eq_zero (ρ := ρ) size m ((range p mem).1.trans_lt' (by gcongr)) ((mul_eq_zero_iff_left (good p mem).2.2.1).1 (by
      rw [← (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 d]; simp [dotProduct, val, mul_sum, mul_assoc])))
  have ne : ¬(p : ℤ) ∣ β ⬝ᵥ 1 := fun d => one_ne_zero (apart 1 (mem_cube.2 fun _ => by simpa using one_le_mul_of_one_le_of_one_le z₀ one) d)
  obtain ⟨c, k, e, rfl⟩ := exists_crossing_of p (shaped (n := n) one).integral (α := β) fun e => ne (by simp [e])
  refine ⟨c, k, e, rfl, c.apart_iff.2 ⟨(good p mem).2.1, fun x b d => apart x (mem_cube.2 fun i => ?_) (by rw [smul_dotProduct]; exact d.mul_left k)⟩,
    ⟨(good p mem).2.1, fun x b => funext fun i => ?_⟩, ?_, fun d => ne (by rw [smul_dotProduct]; exact ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 d).mul_right _)⟩
  · simpa [e, address_shrink x0.ne', abs_of_pos x0, div_le_iff₀ x0] using ((PiLp.norm_apply_le _ i).trans b).trans z₂
  · have := ((PiLp.norm_apply_le _ i).trans b).trans_lt big
    rw [c.swap_h, e, address_apply, show (dualGL (shrink n X)).1 = diagonal fun _ => (X, 1) from (congrArg transpose
      (by simp only [shrink, x0.ne', dite_false, ← map_inv]; rfl)).trans (diagonal_transpose _)] at this
    exact Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 (by simpa [mulVec_diagonal, abs_of_pos x0, x0] using this))
  have := c.density_mul.trans_lt (range p mem).2
  rw [e, r] at this; nlinarith [pow_pos x0 n]

omit [NeZero n] in
variable {W t} in
theorem genericityDefect_le (sub : ∀ s, tsupport (t.label s).1 ⊆ K) (k : IsCompact K) {p} {𝕜 : Residue W p} {g} (low : ∀ x, address g x ∈ K → IsLow p x) {s : ℝ} (s0 : 0 < s) (z : 0 ≤ ε)
    {α : Fin n → ℤ} {u : ℤ} (ne : (u : ZMod p) ≠ 0) (inj : Set.InjOn (res p α) (address g ⁻¹' K))
    (l : t.value 𝕜.neutral (𝕜.farModel g (u • α) s) ≤ genericCount W t + ε) : genericityDefect t K 𝕜 g s (α ·) ≤ ε := by
  have e x (m : address g x ∈ K) : res p α x = res p (integerLift (α · : _ → ZMod p)) x := by simp [res_eq (low x m)]
  rw [𝕜.value_eq_countOn t (vectors_subset g sub k), 𝕜.countOn_congr t (mul_pos s0 (density_pos g)) ne (a := res p (integerLift (α · : _ → ZMod p))) fun x m => by
    rw [Set.Finite.mem_toFinset] at m; rw [(low x m).res_smul, e x m], ← 𝕜.value_eq_countOn t (vectors_subset g sub k)] at l
  rw [genericityDefect, ite_eq_left (inj.congr e)]; exact min_le_of_left_le (max_le (by linarith) z)

variable (n σ) in
structure Stage (β : Set (GL (Fin n) 𝔸)) (γ : GL (Fin n) 𝔸) (C R : ℝ) where
  p : Nat.Primes
  𝕜 : Residue W p
  valued : IsValued 𝕜
  (Y Z : Cycle n 𝕜 σ)
  (M B : ℕ)
  grid : Grid Y Z β M B
  X : ℝ
  one_le : 1 ≤ X
  lattice : Y.g = γ * shrink n X
  scale_left : Y.scale = 1
  scale_right : Z.scale = X ^ n
  density_right : X ^ n * density Z.g = p
  side : (M : ℝ) ∈ Set.Icc ((R * X) ^ n) ((2 * R * X) ^ n)
  many : M ^ Fintype.card σ ≤ C * Fintype.card grid.P
  box : p ≤ C * (B * M) ∧ B * M ≤ C * p
  lifts (j k) : ∃ x, 𝕜.Lifts (grid.cross j k).g (grid.cross j k).α x

variable {W} in
def Stage.flaws {β γ C R} (S : Stage W n σ β γ C R) (K : Set (Fin n → 𝔸)) (j : S.grid.P × (σ → Fin S.B)) : ℝ :=
  genericityDefect t K S.𝕜 S.Y.g S.Y.scale (chart S.Y.red (S.grid.dir j.1)) + genericityDefect t K S.𝕜 S.Z.g S.Z.scale (chart S.Z.red (S.grid.slide j.1 j.2))

set_option maxHeartbeats 1000000 in
theorem exists_stage [HasCopies L] (card : Fintype.card σ + 1 = frank n) {β : Set (GL (Fin n) 𝔸)} (cell : β ∈ 𝓝 1) : ∃ γ ∈ linearGL n, absDet γ = 1 ∧ ∃ C > 0,
    ∀ (t : FarTest L n) {K} (_ : ∀ s, tsupport (t.label s).1 ⊆ K) (_ : IsCompact K), ∀ 𝓡 ∈ recedingFilter n, ∀ b, ∀ ε > 0, ∀ᶠ R in atTop, ∀ s : ℝ, ∃ s' : ℝ, ∀ p : ℝ,
      ∃ S : Stage W n σ β γ C R, p ≤ S.p ∧ (S.p : ℝ) ∈ Set.Icc (s * S.X ^ n) (s' * S.X ^ n) ∧ S.Y.g ∈ 𝓡 ∧ S.Z.g ∈ 𝓡 ∧ (∀ j k, (S.grid.cross j k).Apart b) ∧
        𝔼 j, S.flaws t K j ≤ ε := by
  classical
  obtain ⟨γ, lin, det, C, C0, A, A0, grid⟩ := exists_grid W card cell
  obtain ⟨C', C1, C2, C3⟩ := ((eventually_ge_atTop C).and ((eventually_ge_atTop (2 ^ fdeg n * C)).and (eventually_ge_atTop C⁻¹))).exists
  have C0' := C0.trans_le C1
  refine ⟨γ, lin, det, C', C0', fun t K sub k 𝓡 far b₀ ε pos => ?_⟩
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt pos (C' * (24 + Fintype.card σ * 3) + C' ^ Fintype.card σ * C' * 84)
  obtain ⟨P, often, Q, large, grid⟩ := eventually_prod_iff.1 grid
  obtain ⟨T₀, large⟩ := eventually_atTop.1 large
  obtain ⟨ν, lines⟩ := exists_card_flaw_lt_le_density W sub k η0
  replace lines := lines.mono fun q h (i : finiteGL q.2 ∈ integralGL _) 𝕜 s (z : s > 0) a d =>
    (h i 𝕜 s z a d).trans (mul_le_mul_of_nonneg_right (le_abs_self ν) (density_pos _).le)
  have ν0 := abs_nonneg ν
  generalize |ν| = ν at lines ν0
  obtain ⟨P', often', Q', far', lines⟩ := eventually_prod_iff.1 lines
  obtain ⟨K', k', wide⟩ := exists_address_agree k
  obtain ⟨b, b1, bb, second, inj₁, inj₂, recede⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop b₀).and ((second_pencil W t (ε := 3 * η) (by positivity)).and
    ((Crossing.eventually_injOn (k.image (f := (γ⁻¹.1 *ᵥ ·)) (by fun_prop))).and ((Crossing.eventually_injOn k').and
      (eventually_far ((eventually_value_agree W t η0).and ((eventually_of_agree (far'.and far)).prod_inr _)))))))).exists
  obtain ⟨X₀, std⟩ := eventually_atTop.1 (((tendsto_mul_recedingFilter γ).comp (tendsto_shrink_stableRecedingFilter.mono_right stableRecedingFilter_le)).eventually (far'.and far))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (T₀ : ℝ), eventually_gt_atTop (A * b), eventually_ge_atTop (ν / η)] with R R1 RT RA Rν s₀
  obtain ⟨s, s1, ss, sν, sC, sM, sA⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop s₀).and ((eventually_ge_atTop (ν / η)).and
    ((eventually_ge_atTop (C * (2 * R) ^ n)).and ((eventually_ge_atTop ((2 * R) ^ n / min η 2⁻¹)).and
      (eventually_gt_atTop (((2 * R) ^ Fintype.card σ * (A * b)) ^ fdeg n))))))).exists
  obtain ⟨D, primes⟩ := exists_prime W (t.act γ⁻¹) η0 b s
  refine ⟨D, fun p₀ => ?_⟩
  obtain ⟨J, π, ν', second⟩ := second D
  obtain ⟨δ, d0, fine⟩ := exists_pos_mul_lt η0 #J
  obtain ⟨p, ⟨_, α, ⟨X, X1, rfl, lo, hi⟩, count, keeps, linear, cross⟩, split, lifts, second, often, all, often', low, big⟩ := (primes.and_eventually (eventually_splits.and
    ((eventually_lifts W).and (second.and (often.and ((J.eventually_all.2 fun h _ => eventually_keeps W t h (π h) (inv_pos.2 (density_pos h)) d0).and
      ((often'.and ((eventually_isLow_of_compact k).and (tendsto_prime.eventually_gt_atTop (p₀ ⊔ b ⊔ ν' ⊔ D * (X₀ ⊔ ν / η) ^ n)))).filter_mono largeSplit_le))))))).exists
  simp only [max_lt_iff] at big
  have X0 : 0 < X := by positivity
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  have Xbig : X₀ ⊔ ν / η ≤ X := not_lt.1 fun l => big.2.not_ge (hi.trans (by have := pos_of_mul_pos_left (p0.trans_le hi) (by positivity); gcongr))
  obtain ⟨𝕜, valued, small⟩ := exists_valued (W := W) (t := fun o => Option.elim o (t.act γ⁻¹) fun _ => t) (p := p) (J := Option J) (g := (·.elim (shrink n X) (↑)))
    (α := (·.elim α (π ·))) (s := (·.elim 1 fun h => (density h.1)⁻¹)) (ε := (·.elim (2 * η) fun _ => δ)) (η := 3 * η) split
    (Option.rec keeps fun h => all h h.2) (by simp; linarith)
  obtain ⟨T, T1, T2⟩ : ∃ T : ℕ, R * X ≤ T ∧ T ≤ 2 * R * X := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith)⟩
  have T0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) T1
  have Mp : (T : ℝ) ^ n ≤ min η 2⁻¹ * p := by grw [T2, ← lo, ← sM]; exact le_of_eq (by rw [mul_pow]; field_simp)
  obtain ⟨j, U1, U2⟩ := exists_nat_pow_near (x := p / (C * T ^ n)) ((one_le_div (by positivity)).2 (by grw [T2, ← lo, ← sC, mul_pow, mul_assoc]))
    (one_lt_pow₀ one_lt_two (show fdeg n ≠ 0 from Module.finrank_pos.ne'))
  rw [le_div_iff₀ (by positivity), pow_right_comm] at U1
  rw [div_lt_iff₀ (by positivity), pow_succ, pow_right_comm] at U2
  obtain ⟨Y, Z, c, G, Yg, Ys, Zs, dens, agree, ⟨y, ly⟩, same, many, apart⟩ := grid often (large T (Nat.cast_le.1 (RT.trans (by nlinarith)))) 𝕜 (U := 2 ^ j) X0 (by positivity)
    (by push_cast; linarith)
  replace apart : c.Apart b := apart b big.1.1.2.le (by dsimp only; nlinarith) <| by
    refine lt_of_le_of_lt ?_ ((mul_lt_mul_of_pos_right sA (pow_pos X0 n)).trans_le lo)
    grw [T2, show X ^ n = (X ^ (Fintype.card σ + 1)) ^ fdeg n by rw [card, ← pow_mul, fieldRank_mul_finrank], ← mul_pow]; exact le_of_eq (by congr 1; ring)
  have dh : X ^ n * density c.h = p := dens ▸ c.density_mul
  have dZ : X ^ n * density Z.g = p := by rw [← agree.density_eq, density_twist_mul, dh]
  have dY : density Y.g = X ^ n := by rw [Yg, density_mul, density_shrink X0, density, det]; simp
  have farY : Q' Y.g ∧ Y.g ∈ 𝓡 := Yg ▸ std X (le_of_max_le_left Xbig)
  have farZ := (recede _ c apart).2 _ _ agree
  have few (Y : Cycle n 𝕜 σ) (h : Q' Y.g) := lines often' h Y.integral 𝕜 _ Y.pos
  have mean (Y : Cycle n 𝕜 σ) h {a} (m : a ∈ linearResidues 𝕜 Y.g) := expect_chart_le (flaw_mem_Icc t K 𝕜 Y.g) η0.le (few Y h)
    (fun _ => genericityDefect_smul 𝕜 Y.g sub k (low _ · Y.integral) Y.pos) (Y.span_eq card ▸ m)
  have meanY : 𝔼 x : σ → ZMod p, genericityDefect t K 𝕜 Y.g Y.scale (chart Y.red x) ≤ 24 * η := by
    obtain ⟨c, u, hg, eq, one, -, -, unit⟩ := cross 𝕜
    have v := small none
    rw [← (universal W n).x.isGeneric, RankTest.value_act, (universal W n).x.isGeneric.act (inv_mem lin)] at count
    simp only [Option.elim_none, eq, RankTest.value_act, Residue.farModel_act, inv_inv, ← Yg] at v
    grw [mean Y farY.1 (a := (c.α ·)) ((Submodule.smul_mem_iff _ unit).1 ⟨_, by rw [Yg, linearAt_mul_left lin]; exact linear.mem, by simpa [eq] using has_resDir 𝕜 split α⟩),
      genericityDefect_le (𝕜 := 𝕜) sub k (low _ · Y.integral) Y.pos (ε := 4 * η) (by positivity) unit ((inj₁ _ c one).mono fun x m =>
        show ∃ y ∈ K, γ⁻¹.1 *ᵥ y = address c.g x from ⟨address Y.g x, m, by simp only [← address_mul, hg, Yg, inv_mul_cancel_left]⟩)
        (by rw [Ys]; linarith), ZMod.card, dY, (div_le_iff₀ p0).2 (show ν * X ^ n ≤ η * p by grw [← lo, ← sν]; exact le_of_eq (by field_simp))]
    linarith
  have meanZ : 𝔼 x : σ → ZMod p, genericityDefect t K 𝕜 Z.g Z.scale (chart Z.red x) ≤ 84 * η := by
    obtain ⟨e, d, bad, few, good⟩ := second 𝕜 (fun h m => small (some ⟨h, m⟩)) c y ly apart (le_of_mul_le_mul_left (by linarith) (pow_pos X0 n))
    obtain ⟨a, -, out⟩ := exists_mem_notMem_of_card_lt_card (s := bad) (t := univ) (by simpa using few.trans_lt big.1.2)
    obtain ⟨one, ⟨y, l⟩, v⟩ := good a out
    rw [← 𝕜.farModel_mul _ _ (inv_pos.2 (density_pos _)), ← dh, mul_comm (X ^ n), inv_mul_cancel_left₀ (density_pos _).ne', ← Zs] at v
    have near := neg_le_of_abs_le ((recede _ c apart).1 _ agree 𝕜 (c.shear d a).π Z.scale)
    grw [mean Z farZ.1 (a := ((c.shear d a).π ·)) ((linearResidues_eq (𝕜 := 𝕜) l.linear.stable Z.stable (l.agree.symm.trans agree)).le ⟨_, l.linear.mem, l.has⟩),
      genericityDefect_le (𝕜 := 𝕜) (α := (c.shear d a).π) sub k (low _ · Z.integral) Z.pos (ε := 19 * η) (u := 1) (by positivity) (by simp) ((inj₂ _ _ one.twisted).mono fun x m => wide agree m)
        (by rw [one_smul]; dsimp only at near; linarith), ZMod.card, (div_le_iff₀ p0).2 (show ν * density Z.g ≤ η * p by
          have := density_pos Z.g
          grw [← dZ, ← le_self_pow₀ X1 (NeZero.ne n), ← le_of_max_le_right Xbig]; exact le_of_eq (by field_simp))]
    linarith
  have box : (p : ℝ) ≤ C' * (((2 ^ j) ^ fdeg n : ℕ) * (T ^ n : ℕ)) := by grw [← C2]; push_cast; linarith
  replace many : ((T ^ n : ℕ) : ℝ) ^ Fintype.card σ ≤ C' * Fintype.card G.P := by grw [← C1]; exact mod_cast many
  refine ⟨⟨p, 𝕜, valued, Y, Z, _, _, G, X, X1, Yg, Ys, Zs, dZ, by push_cast; constructor <;> gcongr, many,
    ⟨box, by grw [← C3, ← U1]; exact le_of_eq (by push_cast; field_simp)⟩, fun i d => ?_⟩, big.1.1.1.le, ⟨le_trans (by gcongr) lo, hi⟩, farY.2, farZ.2,
    fun i d => ⟨bb.trans apart.le, fun z h => apart.out z (same i d ▸ h.trans bb)⟩, ?_⟩
  · obtain ⟨v, m, has⟩ : chart Z.red (G.slide i d) ∈ linearResidues 𝕜 Z.g :=
      add_mem ⟨_, Z.mem _, Z.has _⟩ (sum_mem fun _ _ => Submodule.smul_mem _ _ ⟨_, Z.mem _, Z.has _⟩)
    rw [← (G.link i d).dir] at has
    exact twist_cancel (G.cross i d).g ▸ lifts 𝕜 (G.cross i d).swap.twisted ⟨Z.g, v⟩ ⟨⟨Z.stable, m⟩, (G.link i d).second, has⟩
  have M0 : 0 < T ^ n := pow_pos (mod_cast T0) _
  have P0 : (0 : ℝ) < Fintype.card G.P := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) many) C0'.le
  have left := (onLines_chart (flaw_mem_Icc t K 𝕜 Y.g) η0.le (few Y farY.1) M0 Y.red).sum_simple_le (by rw [dY]; positivity)
    (by rw [ZMod.card, ← Nat.cast_lt (α := ℝ)]; push_cast; grw [Mp, min_le_right]; linarith) G.simple
  grw [meanY, ZMod.card, (div_le_iff₀ p0).2 (show ((T ^ n : ℕ) : ℝ) ≤ η * p by push_cast; grw [Mp, min_le_left]), dY,
    (div_le_iff₀ (by positivity)).2 (show ν * X ^ n ≤ η * (T ^ n : ℕ) by
      push_cast; grw [← T1, mul_pow, ← le_self_pow₀ R1 (NeZero.ne n), ← Rν]; exact le_of_eq (by field_simp)), many] at left
  have right := sum_le_univ_sum_of_nonneg (s := univ.map ⟨_, G.disjoint⟩) fun x => (flaw_mem_Icc t K 𝕜 Z.g (s := Z.scale) (chart Z.red x)).1
  grw [sum_map, ← Fintype.card_mul_expect fun x => genericityDefect t K 𝕜 Z.g Z.scale (chart Z.red x), meanZ, Fintype.card_fun, ZMod.card, Nat.cast_pow, box, mul_pow, mul_pow, many] at right
  simp only [Stage.flaws, Fintype.expect_eq_sum_div_card, sum_add_distrib]
  refine div_le_of_le_mul₀ (by positivity) pos.le ((add_le_add_right right _).trans ?_)
  simp only [Fintype.sum_prod_type_right, sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  grw [left, ← tiny]; exact le_of_eq (by push_cast; ring)

end FormsAsCovers.Blur.Gauss
