import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Petridis

noncomputable section
namespace FormsAsCovers.Blur.Bridge
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
open Grand.Volume (vol)
open Toric (points)
open scoped Pointwise

theorem excess_step {K F : Type} [OpField K] [OpField F] [Consts K F] {P P' : Set F} (Λ : ℝ) (a : F) (A B : Set F) :
    excess K Λ (tens (tens {a} A) B) (od '' P') ≤ excess K Λ (tens A B) (od '' P) + excess K Λ (tens {a} P) (od '' P') := by
  have single (s : F) (A) : tens {s} A = (ev s * ·) '' (od '' A) := by simp [tens_eq, image_image]
  have one : tens (1 : Set F) 1 = 1 := by simp [one_tens, singleton_one]
  obtain ⟨g, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even a
  have eq (A B) : excess K Λ (tens (tens {a} A) B) (od '' P') = excess K Λ (tens {a} (tens A B)) (tens 1 (tens 1 P')) := by rw [← excess_assoc, one, one_tens]
  rw [eq]
  refine (excess_triangle _ (tens {a} (tens 1 P)) _).trans (add_le_add ?_ ?_)
  · rw [single, single, one_tens]; exact (excess_lmul ..).trans (excess_image_le od od (fun a => (map_oddEmbedding (emb K F) a).symm) ..)
  · rw [← eq, tens_one, ← excess_tens_copy (g := g) (N := {a}), image_singleton, image_singleton, ← e]; rfl

namespace Total
variable {d : ℕ} (T : Total d) {Q : Val T.E → ℝ} {e : ℝ}

theorem finite_pad (Q M t j) : (T.pad Q M t j).Finite := (T.B.finite_pad ..).image _

theorem exists_inside {S : Set T.E} (f : S.Finite) (z : 0 ∈ S) (l : S ⊆ T.body) : ∃ Q, T.Inside Q ∧ S ⊆ points Q ∧ ∀ P, S ⊆ points P → Q ≤ P := by
  lift S to Finset T.E using f
  have le : ∀ ψ ∈ S, ∀ G : Val _, G ψ ≤ S.sup' ⟨0, z⟩ G := fun ψ m G => Finset.le_sup' G m
  exact ⟨_, ⟨⟨S, ⟨0, z⟩, rfl⟩, fun G => (map_zero G).ge.trans (le 0 z G), (Toric.points_eq le fun G => (Finset.exists_mem_eq_sup' ⟨0, z⟩ G).imp
    fun _ h => ⟨h.1, h.2.symm⟩).trans_subset (convexHull_min l T.convex)⟩, le, fun P h G => Finset.sup'_le _ _ fun _ m => h m G⟩

theorem mul_mem_pad {ψ M t j z} (m : ψ ∈ points Q) (g : ψ ∈ T.B.grid j) : z ∈ T.pad Q M t j → T.Θ 1 * T.B.x ψ * z ∈ T.pad Q M (1 + t) j := by
  rintro ⟨z, k, rfl⟩
  exact ⟨_, T.B.mul_mem g k fun G => by simp; linarith [show G ψ ≤ Q G from m G], by simp only [T.Θ.map_add_eq_mul, mul_assoc, ((T.scalar t).commute (T.B.x ψ)).left_comm]⟩

theorem raise_mem_pad {M t j z} {w : ℚ} (h : T.Inside Q) (p : 0 ≤ w) : z ∈ T.pad Q M t j → T.Θ w * z ∈ T.pad Q M (w + t) j := by
  rintro ⟨z, k, rfl⟩
  exact ⟨_, T.B.mul_mem (zero_mem _) k fun G => by simp; linarith [mul_nonneg (Rat.cast_nonneg (K := ℝ) |>.2 p) (h.nonneg G)], by simp [T.Θ.map_add_eq_mul, mul_assoc]⟩

set_option maxHeartbeats 400000 in
theorem exists_bounds (p : 0 < e) (le : e ≤ 1) : ∃ t₀ > (0 : ℚ), ∀ᶠ S in T.B.narrow, S.Finite ∧ ∀ t ∈ Icc 0 t₀, ∀ Ψ ⊆ T.body, Ψ.Finite → ∃ Q, T.Inside Q ∧ Ψ ⊆ points Q ∧ ∃ u : ℕ → ℝ,
    (∀ {s : ℚ} {r b : ℝ}, 0 < s → 0 < r → r < s ^ d → b < 1 → ∀ᶠ M in atTop, ∀ᶠ j in T.U, b ≤ excess T.K (T.B.κ j * u M * r) (T.pad Q M s j) ∅) ∧
      ∀ᶠ M in atTop, 0 < u M ∧ ∀ᶠ j in T.U, Close T.K e (T.B.κ j * u M * (1 + e)) (tens (1 ∪ S) (T.pad Q M (1 + t) j)) ∅ := by
  obtain ⟨δ, pδ, small⟩ : ∃ δ > (0 : ℚ), (1 + 2 * δ : ℝ) ^ d < 1 + e / 2 :=
    ((Continuous.tendsto' (by have := Rat.continuous_coe_real; fun_prop) (0 : ℚ) (1 : ℝ) (by simp)).eventually_lt_const (by linarith)).exists_gt
  obtain ⟨S₀, zero, sub, volume⟩ := T.volume
  obtain ⟨Q₀, in₀, sub₀, least⟩ := T.exists_inside S₀.finite_toSet zero sub
  have poly {Q} (h : T.Inside Q) {t : ℚ} (p : 0 < t) (M : ℕ) := (h.polytope.ratCast_smul p.le).add (T.polytope.natCast_smul M)
  obtain ⟨c₀, p₀, lim⟩ := volume Q₀ in₀.polytope sub₀
  obtain ⟨M₀, big⟩ := ((lim δ pδ).eventually_const_lt (u := 0) (by positivity)).exists
  refine ⟨δ, pδ, ?_⟩
  filter_upwards [T.B.eventually_tensor_le_vol_add T.narrow (poly in₀ pδ M₀) (pos_of_mul_pos_left big (by positivity)) (ε := e ^ 2 / 48) (by positivity),
    T.B.eventually_keeps T.polytope one_pos] with S few fin
  refine ⟨fin.1, fun t ⟨t0, tδ⟩ Ψ l f => ?_⟩
  obtain ⟨Q, inside, mem, -⟩ := T.exists_inside (S₀.finite_toSet.union f) (.inl zero) (union_subset sub l)
  rw [union_subset_iff] at mem
  obtain ⟨c, pc, lim⟩ := volume Q inside.polytope mem.1
  refine ⟨Q, inside, mem.2, fun M => c * M ^ 2, fun {s r b} ps pr lt lb => ?_, ?_⟩
  · filter_upwards [(lim s ps).eventually_const_le (mul_lt_mul_of_pos_left lt pc), eventually_gt_atTop 0] with M l pM
    refine (stable_lower (T.B.stable (poly inside ps M)) (by positivity) ((le_div_iff₀ (by positivity)).1 l) lb).mono fun j h => ?_
    rwa [← (T.scalar s).excess_eq, image_empty, mul_right_comm c, ← mul_assoc] at h
  have top := ((lim (1 + 2 * δ) (by positivity)).comp (tendsto_add_atTop_nat M₀)).mul (((tendsto_const_div_atTop_nhds_zero_nat (M₀ : ℝ)).const_add 1).pow 2)
  filter_upwards [top.eventually_le_const (u := c * (1 + e / 2)) (by simpa using mul_lt_mul_of_pos_left small pc), eventually_gt_atTop 0,
    ((((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop pc).atTop_mul_const (div_pos four_pos p)).eventually_ge_atTop 1] with M l pM one
  have pM' : (0 : ℝ) < M := by positivity
  have p1 : 0 < 1 + t := by positivity
  refine ⟨by positivity, (few _ (poly inside p1 M) _ one).mono fun j h => ?_⟩
  replace l : vol T.Y ((δ : ℝ) • Q₀ + (M₀ : ℝ) • T.base + (((1 + t : ℚ) : ℝ) • Q + (M : ℝ) • T.base)) ≤ c * (1 + e / 2) * M ^ 2 := by
    refine (Lower.vol_mono _ ((poly in₀ pδ M₀).add (poly inside p1 M)) (poly inside (t := 1 + 2 * δ) (by positivity) (M + M₀)) fun G => ?_).trans
      (le_of_eq_of_le (by dsimp; push_cast; field_simp) (mul_le_mul_of_nonneg_right l (sq_nonneg _)))
    simp; linarith [mul_le_mul_of_nonneg_left (least Q mem.1 G) (Rat.cast_nonneg.2 pδ.le), mul_le_mul_of_nonneg_right (Rat.cast_le (K := ℝ) |>.2 tδ) (inside.nonneg G)]
  rw [← (T.scalar (1 + t)).excess_eq, image_empty, ← (T.scalar _).tens_right, comp_apply] at h
  grw [l] at h
  rw [show c * (1 + e / 2) * M ^ 2 / (c * M ^ 2 * (4 / e)) = (1 + e / 2) * e / 4 by field_simp] at h
  exact (Close.of_excess (ε := (1 + e) * e / 4) (by positivity) (h.trans_lt (by nlinarith))).weaken (by nlinarith) (le_of_eq (by field_simp))

end Total

namespace Link
variable {K 𝔾 : Type} [OpField K] {d N : ℕ} [NeZero d] {T : Total d} {X : Polarised K Unit d} [Group 𝔾] [X.Acts 𝔾] (L : Link T X 𝔾 N) {w e : ℚ} {θ ε : ℝ}

set_option maxHeartbeats 800000 in
theorem eventually_keeps (pw : 0 < w) (pe : 0 < e) (pθ : 0 < θ) : ∀ᶠ i in late, ∀ a ∈ span Kᵐᵒᵖ (X.tower.pad (fun _ => w) i), ∃ k > 0, ∃ b Q M, T.Inside Q ∧ L.into k b = a ∧
    ∀ᶠ j in T.U, ∃ Λ > 0, excess T.K Λ (tens {b} (T.pad Q M (e / k) j)) (od '' T.pad Q M ((w + e) / k) j) < θ ∧ 1 - θ ≤ excess T.K Λ (T.pad Q M (e / k) j) ∅ := by
  have pv := L.large.v_pos
  obtain ⟨x, px, x1, xv, small⟩ : ∃ x > (0 : ℚ), (x : ℝ) < 1 ∧ x < L.large.v ∧
      (((w + e + x : ℝ) ^ d + x) / (1 - x) - (1 - x) * (w + e) ^ d * (1 - x - 8 * x)) / (e ^ d / 2) + 8 * x < θ :=
    ((Rat.continuous_coe_real.tendsto' 0 0 Rat.cast_zero).eventually ((eventually_lt_nhds one_pos).and <| (eventually_lt_nhds pv).and <|
      (ContinuousAt.tendsto (f := fun x : ℝ => (((w + e + x) ^ d + x) / (1 - x) - (1 - x) * (w + e) ^ d * (1 - x - 8 * x)) / (e ^ d / 2) + 8 * x)
        (by fun_prop (disch := simp))).eventually_lt_const (by simpa))).exists_gt
  have px' : (0 : ℝ) < x := by positivity
  have η : (0 : ℝ) < x ^ 2 / 5 := by positivity
  have pos {t : ℚ} (p : 0 < t) : Pos fun _ : Unit => t := fun _ => p
  obtain ⟨t₀, pt, bounds⟩ := T.exists_bounds (e := x ^ 2) (by positivity) (pow_le_one₀ px'.le x1.le)
  filter_upwards [L.narrow pw, L.above.terms (pos pw) (pos (add_pos pe px)) η] with i narrow keeps a ma
  obtain ⟨k, ⟨S, ⟨fS, bounds⟩, b, mb, rfl⟩, pk, short⟩ := ((narrow a ma _ bounds).and <| (eventually_gt_atTop 0).and <|
    (tendsto_const_div_atTop_nhds_zero_nat (w + e)).eventually_le_const pt).exists
  have pk' : (0 : ℚ) < k := by positivity
  obtain ⟨C, sub, fC, lo⟩ := L.large.generate (u := L.large.v * k ^ d) (pos pk') (pos px) (by positivity) (mul_lt_mul_of_pos_left (by
    simpa [monomial] using pow_lt_pow_left₀ (lt_add_of_pos_right (k : ℝ) px') k.cast_nonneg (NeZero.ne d)) pv)
  obtain ⟨Ψ, body, fΨ, rfl⟩ := fC.exists_subset_finite_image_eq (s := T.body) (f := fun ψ => L.into k (T.Θ 1 * T.B.x ψ)) fun c m => by
    simpa only [one_smul, mem_image] using L.scalars (c := c) pk one_pos (by simpa only [mul_one, L.scalars_eq] using sub m)
  obtain ⟨Q, inside, mem, u, low, high⟩ := bounds _ ⟨by positivity, short⟩ Ψ body fΨ
  obtain ⟨M, ⟨pu, high⟩, low₁, low₂, low₃⟩ := (high.and <|
    (low (s := 1 + (w + e) / k) (b := 1 - x ^ 2) (by positivity) one_pos (one_lt_pow₀ (by push_cast; exact lt_add_of_pos_right _ (by positivity)) (NeZero.ne d)) (by linarith)).and <|
    (low (s := (w + e) / k) (r := (1 - x) * ((w + e) / k) ^ d) (b := 1 - x) (by positivity) (mul_pos (sub_pos.2 x1) (by positivity))
      (by push_cast; exact mul_lt_of_lt_one_left (by positivity) (by linarith)) (by linarith)).and <|
    low (s := e / k) (r := (e / k) ^ d / 2) (b := 1 - θ) (by positivity) (by positivity) (by push_cast; exact half_lt_self (by positivity)) (by linarith)).exists
  refine ⟨k, pk, _, Q, M, inside, rfl, ?_⟩
  have terms {t : ℚ} (p : 0 < t) := mul_div_cancel₀ t pk'.ne' ▸ L.terms M pk inside (div_pos p pk') (pos px) η
  filter_upwards [high, low₁, low₂, low₃, terms pe, terms (add_pos pw pe), fΨ.eventually_all.2 fun ψ _ => T.B.mem_grid ψ] with j high low₁ low₂ low₃ t₁ t₂ grid
  have κ : (0 : ℝ) < T.B.κ j := Nat.cast_pos.2 (T.B.κ_pos j)
  refine ⟨_, by positivity, ?_, low₃⟩
  obtain ⟨n, keeps, t₁, t₂, lo, up⟩ := (keeps.and <| t₁.and <| t₂.and <| (lo (1 - x ^ 2) (by linarith)).and <|
    stable_close (isStable_odd_image (L.large.stable ((pos (add_pos pw pe)).add (pos px))) (L.large.finite _)) (mul_pos pv (((pos (add_pos pw pe)).add (pos px)).monomial d)).le η).exists
  have κ' : (0 : ℝ) < L.large.κ n := Nat.cast_pos.2 (L.large.κ_pos n)
  have f₁ := finite_tens (finite_singleton (T.Θ (w / k) * b)) (T.finite_pad Q M (e / k) j)
  have f₂ := (T.finite_pad Q M ((w + e) / k) j).image od
  have few : excess K (L.large.κ n) (tens (L.into k '' (od '' T.pad Q M ((w + e) / k) j ∪ tens {T.Θ (w / k) * b} (T.pad Q M (e / k) j))) (L.large.pad (fun _ => x) n))
      (od '' L.large.pad ((fun _ => w + e) + fun _ => x) n) < 4 * (x ^ 2 / 5) := by
    obtain ⟨g, eq⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd ((T.finite_pad Q M ((w + e) / k) j).image (L.into k)).countable
    rw [image_union, union_tens, image_tens, image_singleton, image_comm (map_oddEmbedding (L.into k)), image_congr (f := od) eq]
    replace keeps := (excess_le_of_span (tens_subset_span (singleton_subset_iff.2 ma) subset_span) subset_span).trans keeps
    rw [show ((fun _ => w) + fun _ => e + x : Unit → ℚ) = (fun _ => w + e) + fun _ => x from funext fun _ => (add_assoc ..).symm] at keeps
    refine (excess_union ..).trans_lt ((add_le_add ((excess_tens_copy ..).trans_le t₂) ((excess_step ..).trans (add_le_add t₁ keeps))).trans_lt (by linarith))
  have main := close_of_lift (L.into k) (L.const · pk) (C := (T.Θ 1 * T.B.x ·) '' Ψ) (ρ := 1 - x) (μ := L.large.κ n * (L.large.v * k ^ d))
    (r' := L.large.κ n * (L.large.v * ((w + e + x) ^ d + x)))
    (f₂.union f₁) (L.large.finite (fun _ => x) n) (fΨ.image _) (finite_tens (finite_one.union fS) (T.finite_pad ..))
    (forall_mem_image.2 fun ψ _ => (T.scalar 1).mul (T.B.scalar ψ)) (mul_subset_iff.2 (forall_mem_image.2 fun ψ m z h => by
      have c := (T.scalar 1).mul (T.B.scalar ψ)
      obtain ⟨z, h, rfl⟩ | h := h
      · exact subset_span (mem_tens.2 ⟨1, .inl rfl, _, T.mul_mem_pad (mem m) (grid ψ m) h, by rw [map_one, one_mul, map_mul, c.odd_eq_self]⟩)
      obtain ⟨_, rfl, z, mz, rfl⟩ := mem_tens.1 h
      refine tens_subset_span (singleton_subset_iff.2 (Submodule.span_mono subset_union_right mb)) subset_span (mem_tens.2 ⟨b, rfl, _,
        T.mul_mem_pad (mem m) (grid ψ m) (add_div w e k ▸ T.raise_mem_pad inside (by positivity) mz), ?_⟩)
      rw [map_mul, c.odd_eq_self, ← (c.commute _).left_comm, map_mul, map_mul, (T.scalar _).odd_eq_self, (T.scalar _).ev_eq, ← ((T.scalar (w / k)).commute (ev b)).left_comm, mul_assoc _ (ev b)]))
    (by positivity) (mul_pos κ pu) ⟨by linarith, by linarith⟩ (pow_pos px' 2) (by rwa [image_image]) (by
      rw [mul_one, ← excess_image_oddEmbedding (T.finite_pad ..) finite_empty, image_empty, ← one_tens] at low₁
      exact low₁.trans (excess_mono le_rfl (tens_mono subset_union_left subset_rfl) subset_rfl)) high
    (((Close.of_excess κ'.le few).trans up).weaken (by linarith) le_rfl) (by
      simp only [monomial, Finset.univ_unique, Finset.prod_singleton, Pi.add_apply, Rat.cast_add]; linarith [mul_lt_mul_of_pos_left xv (mul_pos κ' px')])
  rw [← excess_image_oddEmbedding (T.finite_pad ..) finite_empty, image_empty] at low₂
  have x0 := sub_pos.2 x1
  refine (excess_le_of_close (by positivity) (close_of_union f₁ f₂ (by positivity) main low₂)).trans_lt (lt_of_eq_of_lt ?_ small)
  simp only [div_pow, sub_sub_cancel]; field_simp

theorem eventually_ratio (pw : 0 < w) (pe : 0 < e) (pε : 0 < ε) : ∀ᶠ i in late, ∀ a ∈ span Kᵐᵒᵖ (X.tower.pad (fun _ => w) i), ∀ g : 𝔖, ∃ k > (0 : ℕ), ∃ s τ,
    T.IsSection ((w + e) / k) s ∧ T.IsSection (e / (k : ℕ)) τ ∧ ∀ᶠ n in late, IsUnit (s n) ∧ ‖g • a * L.into k (τ n) - L.into k (s n)‖ ≤ 2 * ε + (1 - ‖a‖) := by
  obtain ⟨θ, pθ, frac⟩ := exists_fraction pε
  refine (L.eventually_keeps pw pe pθ).mono fun i h a m g => ?_
  obtain ⟨k, pk, b, Q, M, inside, rfl, h⟩ := h a m
  obtain ⟨f, lim, h⟩ := exists_seq_forall_of_frequently (h.frequently.filter_mono T.le_fine)
  replace lim := lim.mono_left Nat.hyperfilter_le_atTop
  choose Λ pΛ x y using h
  choose τ mτ unit γ q mq near using fun n => frac (T.finite_pad ..) (T.finite_pad ..) (T.scalar (e / k)) (pΛ n) (x n) (y n)
  obtain ⟨π, eq⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even b
  have C := T.scalar ((w + e) / k)
  obtain ⟨u, U, inv⟩ := C.exists_inv
  rw [(U.commute _).eq] at inv
  choose c nc full using fun n => exists_isUnit_add T.K (u * q n)
  have copy {t : ℚ} {A z} (g : 𝔖) (h : z ∈ span T.Kᵐᵒᵖ (A ∪ {T.Θ t})) : ∃ h : 𝔖, g • z ∈ span T.Kᵐᵒᵖ ((h • ·) '' A ∪ {T.Θ t}) :=
    ⟨g, by simpa only [image_union, image_singleton, (T.scalar t).fixed] using copy_mem_span g h⟩
  refine ⟨k, pk, fun n => (g * π⁻¹ * γ n) • (q n + T.Θ ((w + e) / k) * emb _ _ (c n)), fun n => (g * π⁻¹) • od (τ n),
    ⟨Q, M, f, inside, lim, .of_forall fun n => copy _ (add_mem (Submodule.span_mono subset_union_left (mq n))
      (Submodule.smul_mem _ (MulOpposite.op (c n)) (subset_span (.inr rfl))))⟩,
    ⟨Q, M, f, inside, lim, .of_forall fun n => let ⟨h, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd (τ n); by
      simpa only [mul_smul, ← e] using! copy (g * π⁻¹ * h) (mτ n)⟩, .of_forall fun n => ⟨?_, ?_⟩⟩
  · exact isUnit_copy_iff.2 (by simpa only [mul_add, ← mul_assoc, inv, one_mul] using C.1.mul (full n))
  dsimp only
  rw [← map_smul, ← map_mul, ← map_sub, OpHom.rank_map, OpHom.rank_map, show g • b = (g * π⁻¹) • ev b by simp [show ev b = π • b from eq, mul_smul], mul_smul _ (γ n), ← smul_mul', ← smul_sub,
    rank_smul, smul_add, ← sub_sub]
  have x : ‖b‖ ≤ ‖ev b * od (τ n)‖ := by simpa [mul_assoc, norm_hom] using rank_mul_le_left (ev b * od (τ n)) ((unit n).map od).unit⁻¹.1
  have y : ‖q n‖ ≤ ‖u * q n‖ := by simpa only [← mul_assoc, inv, one_mul] using rank_mul_le_right (T.Θ ((w + e) / k)) (u * q n)
  grw [norm_sub_le, near, rank_smul, rank_mul_le_right, OpHom.rank_map, nc]
  linarith [near n, rank_smul (γ n) (q n), norm_sub_norm_le (ev b * od (τ n)) (γ n • q n)]

end Link
end FormsAsCovers.Blur.Bridge
