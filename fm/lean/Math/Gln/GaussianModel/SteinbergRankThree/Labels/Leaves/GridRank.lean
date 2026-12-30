import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteGrid
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.PencilRanks

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Topology
open MvPowerSeries (coeff)
open Fintype (card)
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {y z : P} {ρ : ℕ}

theorem Hermite.norm_monomialAt (m : z ∈ region P ρ) (h : y ∈ region P ρ) (d) : ‖monomialAt z d y‖ ≤ ℓ ^ (ρ * Finsupp.degree d) := by
  rw [monomialAt, norm_prod, pow_mul, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j
  rw [norm_pow, sub_eq_add_neg]
  gcongr
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (mod_cast h.1 j) (by rw [norm_neg]; exact mod_cast m.1 j))

theorem Pencil.rank_le_grid (a : Pencil P K) {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [HasChart V]
    {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} (h : Acts μ) (d : ∀ i, V i → Var P →₀ ℕ) (e : ∀ i 𝕜 f, IsFn 𝕜 f → μ i f = mulMat (d i) (d i) z f)
    (D q q' : ℕ) [NeZero q] [NeZero q'] {n} (G : Finset (Box P n)) {C ε : ℝ} (p : 0 < ε) (deg : ∀ i u, (d i u).degree ≤ D * σ.N i)
    (cover : ∀ᶠ i in σ.𝒰, ∀ u, ∃ top : Box P n, (∀ b : Box P n, b.exp ≤ top.exp → b ∈ G) ∧ ∀ j, d i u j + σ.N i / q' ≤ (top.exp j + 1) * (σ.N i / q))
    (l : ∀ᶠ i in σ.𝒰, card (Box P (σ.N i / q)) ≤ C * card (V i)) : ∃ δ > 0, ∀ y, IsGrid y → (∀ b, y b ∈ disc z δ) →
      a.rank μ ≤ C * ∑ b ∈ G, (a.rank fun i => boxMul (σ.N i / q) (y b)) + ε := by
  obtain ⟨ρ, m⟩ := exists_region z
  obtain ⟨θ, H⟩ := a.exists_rank_le h ρ p
  have one := one_le_ell_real
  have pos := ell_pos
  have pos' := NeZero.pos q'
  let s := q' * (⌈θ⌉₊ + 1 + (2 * ρ + 1) * D)
  refine ⟨(ℓ : ℝ≥0)⁻¹ ^ (ρ + 1 + s), by positivity, fun y g near => ?_⟩
  have my (b) : y b ∈ region P ρ := by
    rwa [mem_region_iff_height, height_eq_of_mem_disc (inv_pow_mul_height_lt m (by omega)) (near b), ← mem_region_iff_height]
  obtain ⟨𝕜, A, W⟩ := g.exists_weights m (by positivity) near
  have ex : ∀ᶠ i in σ.𝒰, ∀ x, ∃ u : Box P n → Box P (σ.N i / q) → Cl,
      (∀ b e, u b e ∈ 𝕜 ∧ ‖u b e‖ ≤ (|A| + 1) ^ σ.N i) ∧ ∀ 𝕜' f (B : ℝ), IsFn 𝕜' f → (∀ x ∈ region P ρ, ‖f x‖ ≤ B) →
        ‖coeff (d i x) (taylor z f) - ∑ b ∈ G, ∑ e, u b e * coeff e.exp (taylor (y b) f)‖ ≤
          B * ℓ ^ ((ρ + 1) * (d i x).degree) * (ℓ : ℝ)⁻¹ ^ (s * (σ.N i / q')) := by
    filter_upwards [cover, σ.tendsto_N.eventually_ge_atTop q'] with i c l x
    obtain ⟨top, t, c⟩ := c x
    obtain ⟨u, o, z, w⟩ := W top _ _ _ (Nat.div_pos l pos') c
    refine ⟨u, fun b e => (o b e).imp_right fun h => ?_, fun 𝕜' f B h l => ?_⟩
    · grw [h, le_abs_self (A ^ _), abs_pow]; exact le_trans (by gcongr; simp) (pow_le_pow_right₀ (by simp) (Nat.div_le_self _ q))
    · rw [Finset.sum_subset G.subset_univ fun b _ n => by simp [z b (mt (t b) n)]]; exact w 𝕜' f B h l
  obtain ⟨u, hu⟩ := Filter.skolem.1 (ex.mono fun _ => Classical.skolem.1)
  let U b i : Matrix (V i) (Box P (σ.N i / q)) Cl := .of (u i · b)
  let v b i : Matrix (Box P (σ.N i / q)) (V i) Cl := .of fun e x => coeff e.exp (taylor (y b) (monomialAt z (d i x)))
  have ou (b) : Ordinary (U b) := .of_le 𝕜 (hu.mono fun i h x => (h x).1 b)
  have ov (b) : Ordinary (v b) := by
    obtain ⟨𝕜, hz, hy⟩ := ((Coef.eventually_has z).and (Coef.eventually_has (y b))).exists
    refine .of_le (r := ℓ ^ (ρ * D + (ρ + 1) * card (Var P))) 𝕜 (.of_forall fun i e x => ⟨(isFn_monomialAt hz _).coeff_mem hy _, ?_⟩)
    refine (norm_coeff_le (isFn_monomialAt hz _) (fun _ h => Hermite.norm_monomialAt m h _) (my b) _).trans ?_
    rw [← pow_add, ← pow_mul]
    refine pow_le_pow_right₀ one ?_
    grw [deg, e.degree_le, Nat.div_le_self]; linarith
  refine (H (fun i f => ∑ b ∈ G, U b i * boxMul (σ.N i / q) (y b) f * v b i) (.sum fun b => ((Acts.boxMul _).mul_left (ou b)).mul_right (ov b))
    (.mono (θ := (⌈θ⌉₊ + 1 : ℕ)) (fun 𝕜' => ⟨1, ?_⟩) le_rfl ((Nat.le_ceil θ).trans (by simp)))).trans ?_
  · filter_upwards [hu, AdicField.dvd K ⟨q', pos'⟩] with i h (dv : q' ∣ _) f hf B pB l x x'
    obtain ⟨𝕜, hz, le⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜')).exists
    have mon := isFn_monomialAt hz (d i x')
    have k := (h x).2 𝕜 _ (B * ℓ ^ (ρ * (D * σ.N i))) ((hf.mono le).mul mon) fun y h => by
      grw [norm_mul, l y h, Hermite.norm_monomialAt m h, deg]
    have mul (b e) : (boxMul (σ.N i / q) (y b) f * v b i) e x' = coeff e.exp (taylor (y b) fun w => f w * monomialAt z (d i x') w) := by
      simpa [mul_apply, mulMat, boxMul, v] using
        congr_fun₂ (mulMat_mul (e := fun _ : Unit => 0) (z := y b) Box.exp_injective Box.lower hf mon) e ()
    convert k.trans _ using 2
    · simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_assoc, mul_apply (M := U _ _), mul]
      rw [e i _ f hf, mulMat_apply, Jet.taylor_mul hf mon, taylor_monomialAt]; rfl
    grw [pow_le_pow_right₀ one (Nat.mul_le_mul_left _ (deg i x))]
    rw [mul_right_comm q', Nat.mul_div_cancel' dv, neg_mul, Real.rpow_neg (by positivity), ← Nat.cast_mul, Real.rpow_natCast, inv_pow]
    field_simp; exact le_of_eq (by ring)
  · grw [a.rank_sum_le G fun b => ((Acts.boxMul _).mul_left (ou b)).mul_right (ov b), Finset.mul_sum]
    gcongr with b
    exact a.rank_mul_le l (ou b) (ov b)

end SteinbergRankThree
