import Gln.GaussianModel.RankTwo.Planes.BoundedLines.ReducedCells
import Gln.GaussianModel.RankTwo.Planes.BoundedLines.BoundedLegPrimes

namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Lattices Pascal Codes Letters Filter Topology Finset Matrix
open Adele (cellSize cellSize_pos)
open scoped BigOperators MatrixGroups

theorem exists_fine {𝒮 : Set Leg} (c : IsCompact 𝒮) (R : ℝ) :
    ∃ a ≥ (1 : ℝ), ∀ r : Leg, a ≤ r ∧ r.skew ≤ Leg.maxSkew → ∀ y ∈ 𝒮, ∀ B, size B ≤ R → Fine (shrink (r * y) B) := by
  obtain ⟨t, le⟩ := c.exists_bound_of_continuousOn (f := (·⁻¹.val.1)) (by fun_prop)
  obtain ⟨a, a1, big⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_pow_atTop two_ne_zero).comp tendsto_fldRoot).eventually_ge_atTop (2 * Leg.maxSkew * t * R * cellSize))).exists
  refine ⟨a, a1, fun r l y m B b => fine_shrink ?_⟩
  have := (norm_nonneg _).trans (le y m); have := size_pos B; have := this.trans_le b; have := cellSize_pos; have := Leg.one_le_maxSkew
  replace big := big.trans (pow_le_pow_left₀ (by positivity) (fldRoot_le_fldRoot (by positivity) l.1) 2)
  grw [mul_inv, Leg.val_mul, Prod.fst_mul, norm_mul_le, le y m, b, ArchOf.norm_le_iff.2 fun v => (r⁻¹.norm_val_apply v).2, Leg.skew_inv, l.2,
    Leg.coe_inv, fldRoot_inv]
  field_simp; linarith

theorem exists_uniform (R C : ℝ) : ∃ l > 0, ∀ (s : Leg) z B, ‖s‖ ≤ R → size B ≤ R → (Board.free B s z).Bound l ∧ C * (s.skew * (s * Real.log (size B))) ≤ l := by
  have H {f : Leg × G → ℝ} (c : Continuous f) : ∀ᶠ l in atTop, ∀ s B, ‖s‖ ≤ R → size B ≤ R → f (s, B) ≤ l := by
    obtain ⟨a, h⟩ := ((isCompact_closedBall 1 R).prod (isCompact_size_le R)).bddAbove_image c.continuousOn
    exact (eventually_ge_atTop a).mono fun _ l s B x y => (h ⟨(s, B), ⟨by simpa, y⟩, rfl⟩).trans l
  refine ((eventually_gt_atTop 0).and ((H (f := fun z => (z.1 * Real.log (2 + column z.2 1 / fldRoot z.1) + Real.log (2 + column z.2 0 * fldRoot z.1)) * z.1.skew) ?_).and
    (H (f := fun z => C * (z.1.skew * (z.1 * Real.log (size z.2)))) ?_))).exists.imp fun l h => ⟨h.1, fun s z B x y =>
      ⟨(Board.bound_free z Problem.bound_ordinary).mono (by simpa using h.2.1 s B x y), h.2.2 s B x y⟩⟩
  · simp only [column, fldRoot, Leg.toReal, Real.log_exp]; fun_prop (disch := intro; positivity)
  · fun_prop (disch := exact fun _ => (size_pos _).ne')

instance [Basics] [Heights] [Congruences] [Spellings] : Alphabets := .mk fun {τ L} _ W marks => by
  have w0 := le_width; have c0 := cellSize_pos; have r0 := two_le_reach (ϱ := width) (by positivity)
  obtain ⟨κ, κ0, κ1, hκ⟩ : ∃ κ > 0, κ ≤ 1 / 10 ∧ κ * width ^ (2 * fldDeg) = 1 / 10 :=
    ⟨_, by positivity, div_le_self (by simp) (one_le_pow₀ (by linarith)), div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨A, A1, spell⟩ := Spellings.out width stableSide le_rfl
  obtain ⟨p, p0, p', marks⟩ := marks (κ ^ 2 / 100) (by positivity)
  obtain ⟨h, h0, h1, hp⟩ : ∃ h > 0, h ≤ 1 / 32 ∧ h ≤ κ ^ 2 / 100 * p := ⟨_, lt_min (by simp) (by positivity), min_le_left .., min_le_right ..⟩
  refine ⟨A, A1, κ ^ 2 / 10 * p, by positivity, fun R => ?_⟩
  obtain ⟨cost, polys⟩ := exists_polys τ width
  obtain ⟨l, l0, bound⟩ := exists_uniform (R * R) cost
  let C := (100 * A + 2) * l
  have roots := (isCompact_closedBall (1 : Leg) R).image (f := Leg.half) (by unfold Leg.half; fun_prop)
  obtain ⟨a, a1, fine⟩ := exists_fine roots (R * R)
  obtain ⟨𝒞, ratios, large, windows⟩ := exists_windows (area τ) W h0 (a := max a h⁻¹) (le_max_of_le_left a1) ((C + C + A * l + 1) / h)
  obtain ⟨b, b0, top⟩ := ((ratios.mul roots).image (f := (·.val.1)) (by fun_prop)).isBounded.exists_pos_norm_le
  obtain ⟨𝒦, N, compact, det, mem⟩ := exists_compact (ratios.mul roots) (R * R) (reach width)
  obtain ⟨D, marks⟩ := marks (h / (#(square N) + 1) / 2) (by positivity) ⌈R * N⌉₊
  refine ⟨D, fun η η0 n _ => ?_⟩
  obtain ⟨S, Y, E, E', ϱ, ϱ0, countable, y, cont, marks⟩ := marks (η / b) (by positivity) n 𝒦 compact det
  let Γ : Grid := ⟨width, ⌈2 * cellSize * width / ϱ⌉₊, by positivity, by positivity⟩
  have : Nonempty (Γ.Tile n) := ⟨fun _ => ⟨0, Γ.n_pos⟩, 0⟩
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ε * reach Γ.side = min 1 (ϱ / 2) := ⟨min 1 (ϱ / 2) / reach width, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have mesh : cellSize * Γ.mesh + ε * reach Γ.side ≤ ϱ := by
    have := Γ.side_pos
    grw [hε, min_le_right, Grid.mesh, ← show 2 * cellSize * width / ϱ ≤ Γ.n from Nat.le_ceil _]; exact le_of_eq (by simp only [Γ]; field)
  obtain ⟨F, fresh⟩ := Frame.exists_fresh (area τ) W countable
  obtain ⟨X⟩ := spell F Γ ⟨stableSide, 1, two_pos.trans_le two_le_stableSide, one_pos⟩ (Y ∘ corner Γ) rfl rfl countable fresh fun _ => (y _).symm
  refine ⟨X.alphabet, fun (ρ : Reader W (Γ.Tile n) S X.J) s cls s1 sR Z B k ⟨ne, hZ⟩ hB => ?_⟩
  have := ne.to_subtype
  have R2 := (two_le_size B).trans hB
  have RR : R ≤ R * R := by nlinarith only [R2]
  obtain ⟨Λ, _, φ, Δ, T, liou, total, windows⟩ := windows F n {σ | (σ : ℝ) ∈ Set.Icc (1 - h) (1 + h) ∧ ‖σ.val.1 - 1‖ ≤ ε} <| inter_mem
    (Continuous.tendsto' (f := Leg.toReal) (by fun_prop) 1 1 (by simp) (Icc_mem_nhds (by simpa) (by simpa)))
    ((Continuous.tendsto' (f := fun σ : Leg => ‖σ.val.1 - 1‖) (by fun_prop) 1 0 (by simp)).eventually_le_const ε0)
  let x (j : Leg × (Residue n)ˣ) := j.1 * s.half
  have root := Set.mem_image_of_mem Leg.half (mem_closedBall_one_iff.2 sR)
  have range j (m : j ∈ T) := Set.mul_mem_mul (windows j m).1 root
  let P {Z : Finset SL(2, FldInt)} (B : G) (γ : Z) : Board := .free (B * ofSL γ) s cls
  let cell {Z : Finset SL(2, FldInt)} B (k : Level n) (γ : Z) := ρ.cell (X.word (P B γ) (k * reduce γ))
  let u (Z : Finset SL(2, FldInt)) B (k : Level n) := 𝔼 γ : Z, X.unstable.count (P B γ) (k * reduce γ)
  have big {Z : Finset SL(2, FldInt)} (hZ : ∀ γ ∈ Z, size (ofSL γ) ≤ R) {B} (hB : size B ≤ R) (γ : Z) : size (B * ofSL γ) ≤ R * R :=
    (size_mul_le ..).trans (mul_le_mul hB (hZ γ γ.2) (size_pos _).le (by positivity))
  have sz {Z} hZ {B} (hB : size B ≤ R) γ := bound s cls _ (sR.trans RR) (big (Z := Z) hZ hB γ)
  replace s1 := Leg.coe_one.trans_le s1
  have line {Z : Finset SL(2, FldInt)} [Nonempty Z] (hZ : ∀ γ ∈ Z, size (ofSL γ) ≤ R) {B} (hB : size B ≤ R) k : ∃ e, HasTotalErrorLe T Δ e C ∧ ∀ j ∈ T,
      κ * p ≤ 𝔼 t, 𝔼 γ : Z, rk (φ j (cell B k γ t) ⊓ φ j (E (shrink (x j) B) (j.2 • k) (corner Γ t))) + (h + u Z B k + e j) ∧
      𝔼 t, 𝔼 γ : Z, exc (φ j (cell B k γ t)) (φ j (E' (shrink (x j) B) (j.2 • k) (corner Γ t))) ≤ κ ^ 2 / 100 * p + (h + u Z B k + e j) := by
    replace big := @big Z hZ; replace sz := @sz Z hZ
    choose e c H using fun γ : Z => exists_errors (R := N) (h := h) (δ := h / (#(square N) + 1) / 2) (p := p) (p' := p') (k * reduce γ) X ρ rfl rfl hκ
      ⟨κ0.le, by linarith only [κ1]⟩ y fresh (hε ▸ ⟨by positivity, min_le_left ..⟩) mesh (by positivity) (le_of_eq (by field)) liou (sz hB γ).1
      (polys (P B γ) l rfl (Board.pts_free ..) (by simp [P]) s1 l0 (sz hB γ).2).some
    refine ⟨_, (HasTotalErrorLe.expect c).mono (Fintype.expect_const _).le, fun j m => ?_⟩
    obtain ⟨r, M, hk, near⟩ := windows j m
    obtain ⟨a₁, a₂, a₃, a₄, a₅, -⟩ := marks _ (mem B (hB.trans RR) _ (range j m)).1 (j.2 • k)
    have suits (γ : Z) := Suits.turn (R := N) ⟨y, cont, a₁, a₂, a₃, a₄, thin_of_sparse a₅⟩ γ (by grw [hZ γ γ.2]; exact Nat.le_ceil _)
    simp only [Matrix.smul_mul, ← map_mul arch] at suits
    have eq (γ : Z) : j.1⁻¹.val.1 • axes (P B γ) = shrink (x j) (B * ofSL γ) := by
      rw [axes, smul_smul, ← Prod.fst_mul, left_inv_eq_right_inv s.root_inv_mul (Leg.val_half cls ▸ s.half.val_mul_inv), ← Leg.val_mul, ← mul_inv]
    have H γ := H γ j m (M := M) (k' := j.2 • k * reduce γ) (E := E (shrink (x j) B) (j.2 • k)) (E' := E' (shrink (x j) B) (j.2 • k)) (r := j.1)
      ⟨h1, by simpa using (inv_le_iff_one_le_mul₀' h0).1 (le_of_max_le_right (large _ r).1), s1, by simpa using hk,
        fun i q o => (near i q o).imp_right fun e => by rw [← e]; exact smul_mul_assoc ..,
        eq γ ▸ fine _ ((large _ r).imp_left le_of_max_le_left) _ root _ (big hB γ)⟩ (eq γ ▸ (mem _ (big hB γ) _ (range j m)).2) (eq γ ▸ suits γ)
    simpa only [expect_add_distrib, Fintype.expect_const, expect_comm (univ : Finset Z) (univ : Finset (Γ.Tile n))] using
      And.intro (expect_le_expect (s := univ) fun γ _ => (H γ).1) (expect_le_expect (s := univ) fun γ _ => (H γ).2)
  choose V e o c own other using fun t =>
    exists_reference liou countable ρ.countable ρ.disjoint (fun γ : Z => cell B k γ t) (fun _ => ρ.on ..) fun _ => ρ.bdl ..
  have c := (HasTotalErrorLe.expect c).mono (C' := A * l) <| (expect_comm ..).trans_le <| expect_le univ_nonempty fun γ _ =>
    (ρ.ht_cell _).trans ((div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)).2 (X.size (k * reduce γ) (sz hZ hB γ).1).1)
  have u0 Z B k : 0 ≤ u Z B k := expect_nonneg fun _ _ => X.unstable_nonneg ..
  have uA Z B k := le_mul_of_one_le_left (u0 Z B k) A1
  suffices H : ∀ (Z' : Finset SL(2, FldInt)) B' k', (Z'.Nonempty ∧ ∀ γ ∈ Z', size (ofSL γ) ≤ R) → size B' ≤ R →
      8 * (κ ^ 2 / 10 * p) ≤ 𝔼 t, 𝔼 γ : Z, rk (cell B k γ t ⊓ V t) + A * u Z B k ∧
      (Foreign D η (arch B) (arch B') k k' → 𝔼 t, 𝔼 γ : Z', rk (cell B' k' γ t ⊓ V t) ≤ κ ^ 2 / 10 * p + A * u Z B k + A * u Z' B' k') by
    have sub (Z : Finset SL(2, FldInt)) (f : _ → ℝ) : 𝔼 γ ∈ Z, f γ = 𝔼 γ : Z, f γ := by simp [Finset.expect, sum_attach]
    simp only [sub, meet, fun Z : Finset SL(2, FldInt) => expect_comm (M := ℝ) (univ : Finset Z) (univ : Finset (Γ.Tile n))]
    exact ⟨V, o, (H Z B k ⟨ne, hZ⟩ hB).1, fun Z' B' k' z b => (H Z' B' k' z b).2⟩
  intro Z' B' k' ⟨ne', hZ'⟩ hB'
  have := ne'.to_subtype
  obtain ⟨e₁, c₁, H₁⟩ := line hZ hB k
  obtain ⟨e₂, c₂, H₂⟩ := line hZ' hB' k'
  obtain ⟨j, m, z, good⟩ := ((c₁.add c₂).add c).exists_le liou.nonneg (a := h) (by rw [div_le_iff₀ h0] at total; linarith only [total])
  have := c.nonneg j; have := c₁.nonneg j; have := c₂.nonneg j
  have inside {B} (hB : size B ≤ R) : shrink (x j) B ∈ 𝒦 := (mem B (hB.trans RR) _ (range j m)).1
  obtain ⟨hE, hE', -, -, -, apart⟩ := marks _ (inside hB) (j.2 • k)
  refine ⟨?_, fun f => ?_⟩
  · have a := expect_le_expect (s := univ) fun t _ => own t j _ (hE (corner Γ t)).2.1 κ κ0.le
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, (hE _).2.2.1, Fintype.expect_const] at a
    linarith [mul_le_mul_of_nonneg_left (H₁ j m).1 κ0.le, u0 Z B k, uA Z B k,
      mul_le_mul_of_nonneg_right κ1 (add_nonneg (add_nonneg h0.le (u0 Z B k)) ((c₁.add c).nonneg j))]
  · have f := apart _ (inside hB') _ (foreign_smul f j.2 b0 (top _ ⟨_, range j m, rfl⟩))
    have a t (γ : Z') : rk (cell B' k' γ t ⊓ V t) ≤ κ ^ 2 / 100 * p + exc (φ j (cell B' k' γ t)) (φ j (E' (shrink (x j) B') (j.2 • k') (corner Γ t))) +
        𝔼 γ : Z, exc (φ j (cell B k γ t)) (φ j (E' (shrink (x j) B) (j.2 • k) (corner Γ t))) + e t j := by
      grw [other t j _ (hE' (corner Γ t)).2.1 _ (ρ.on ..), ← excess_inf_right_le (φ j (cell B' k' γ t)) _ (φ j (E' (shrink (x j) B) (j.2 • k) (corner Γ t)))]
      gcongr
      refine (rk_le_rk_add_excess ..).trans (add_le_add ?_ le_rfl)
      rw [inf_comm, ← (Shadow.obeysLiouville_of_ne_zero liou m z).inf_eq (hE' _).1 ((marks _ (inside hB') _).2.1 _).1, Spec.rk_eq]
      exact f _
    have a := expect_le_expect (s := univ) fun t _ => expect_le_expect (s := univ) fun γ _ => a t γ
    simp only [expect_add_distrib, Fintype.expect_const] at a
    linarith [(H₁ j m).2, (H₂ j m).2, uA Z B k, uA Z' B' k']

end RankTwoForms.Planes.Bounded
