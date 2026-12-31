import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.ZariskiDenseOrbits
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.TestValue
import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.DiagonalWeight
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Peaks

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half hiding slash canon gap spread decayingWeightFunction
open Maass SteinbergRankThree.Lam SteinbergForms.Lam Filter Finset Topology
open SteinbergRankThree (Jet)
open scoped NNReal MatrixGroups

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {m R : ℕ} {V : σ → Type} {w η : ι → ℝ}

theorem hasse_le_disc {P : Type} [Leaf P] {f : P → Cl} {z ρ B ω} (h : f ∈ Sec 𝕜 (region P R) ω) (r : z ∈ region P R) (p : 0 < ρ) (l : ρ * height z < 1)
    (b : ∀ y ∈ disc z ρ, ω y ≤ B) (d) : ‖hasse d f z‖₊ ≤ B / ρ ^ d.degree := by
  rw [hasse_eq h.1, le_div_iff₀ (pow_pos p _)]
  exact (h.1.cauchy l).1 (fun y m => (h.2 y (disc_subset_region r l m)).trans (b y m)) d

theorem hasse_le_dist {P : Type} [Leaf P] {f : P → Cl} {y z n} (h : f ∈ Sec 𝕜 (region P R) fun z => ‖coord z - coord y‖₊ ^ n) (a : y ∈ region P R)
    (r : z ∈ region P R) {d K} (l : Finsupp.degree d ≤ K) : ‖hasse d f z‖₊ ≤ (ℓ ^ (R + 1)) ^ (3 * K) * ‖coord z - coord y‖₊ ^ (n - K) := by
  have pl := ell_pos
  have top {z} (r : z ∈ region P R) : ‖coord z - coord y‖₊ < ℓ ^ (R + 1) :=
    (pi_nnnorm_le_iff.2 fun i => nnnorm_sub_le_of_le (r.1 i) (a.1 i)).trans_lt (pow_lt_pow_right₀ one_lt_ell R.lt_add_one)
  have one : 1 ≤ (ℓ : ℝ≥0) ^ (R + 1) := one_le_pow₀ one_lt_ell.le
  obtain s | s := le_total n K
  · refine ((hasse_mem (Sec_mono le_rfl (fun z r => pow_le_pow_left' (top r).le _) h) d).2 z r).trans ?_
    simpa [Nat.sub_eq_zero_of_le s, ← pow_add] using pow_le_pow_right₀ one (by omega)
  refine ge_of_tendsto (((continuous_const.mul (continuous_pow (n - K))).tendsto _).mono_left (nhdsWithin_le_nhds (s := .Ioi ‖coord z - coord y‖₊))) ?_
  filter_upwards [Ioo_mem_nhdsGT (top r)] with δ ⟨u, v⟩
  have p := pos_of_gt u
  have b : δ / ℓ ^ (R + 1) ≤ 1 := div_le_one_of_le₀ v.le zero_le
  refine (hasse_le_disc (ρ := δ / ℓ ^ (R + 1) * (ℓ : ℝ≥0)⁻¹ ^ (R + 1)) (B := δ ^ n) h r (by positivity)
    (by grw [b, one_mul]; exact inv_pow_mul_height_lt r R.lt_add_one) (fun x m => pow_le_pow_left' ?_ _) d).trans ?_
  · rw [← sub_add_sub_cancel _ (coord z)]
    exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (pi_nnnorm_le_iff.2 fun i =>
      (m i).trans (mul_le_of_le_of_le_one (div_le_self zero_le one) (pow_le_one' inv_ell_le _))) u.le)
  refine (div_le_div_of_nonneg_left zero_le (by positivity) (pow_le_pow_right_of_le_one' (mul_le_one' b (pow_le_one' inv_ell_le _)) l)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (pow_le_pow_right₀ one (show 2 * K ≤ _ by omega)) _)
  rw [← pow_sub_mul_pow δ s]; simp only [mul_pow, div_pow, inv_pow]; field_simp; ring

theorem movingJetCombination_mem {k K : ι → ℕ} {h Y μ ν} {q : (∀ s, Jet (Hs m) (K s)) → _} {f : (ι → Hs m) → Cl} (a : ∀ d, q d ∈ Sec 𝕜 Y μ)
    (b : ∀ d : ∀ s, Jet (Hs m) (K s), hasseDerivMulti (d · |>.1) (slashes k h f) ∈ Sec 𝕜 Y ν) : movingJetCombination k K h q f ∈ Sec 𝕜 Y fun z => μ z * ν z := by
  rw [movingJetCombination, LinearMap.sum_apply]; exact sum_mem fun d _ => mul_mem_Sec (a d) (b d)

theorem slashes_le (w : ι → ℝ) (h : ι → SL(m + 1, ℚ_[ℓ])) (R) : ∃ R' t, ∀ᶠ i : σ in σ.𝒰, ∀ 𝕜 ρ, ∀ f ∈ Sec 𝕜 (region _ R') ρ,
    slashes (fun s => expo (w s) i) h f ∈ Sec 𝕜 (region _ R) fun z => size t i * ρ (h • z) := by
  obtain ⟨R', maps⟩ := (isFn_smuls (𝕜 := ⊥) h).exists_mapsTo R
  obtain ⟨t, l⟩ := (IsMult.prod (s := univ) fun s _ => ((isFn_slash (𝕜 := ⊥) isFn_one 1 (h s).toGL).comp (isFn_apply (A := fun _ => Hs m) s)).isMult_pow
    (.expo (σ := σ) (w s))).le R
  exact ⟨R', t, l.mono fun i l 𝕜 ρ f a => ⟨isFn_slashes a.1 _ _, fun z r => le_of_eq_of_le (by simp [slashes, outer, slash]) (mul_le_mul' (l z r) (a.2 _ (maps r)))⟩⟩

variable {q : ∀ i : σ, V i → (∀ s, Jet (Hs m) (expo (η s) i)) → (ι → Hs m) → Cl}

theorem IsBoundedFunctionFamily.movingJetCombination_mem_sec (a : IsBoundedFunctionFamily q) (w : ι → ℝ) (h) : ∃ 𝕜₀, ∀ R, ∃ R' t, ∀ 𝕜 ≥ 𝕜₀, ∀ᶠ i : σ in σ.𝒰, ∀ v, ∀ f ∈ Sec 𝕜 (region _ R') 1,
    movingJetCombination (fun s => expo (w s) i) _ h (q i v) f ∈ Sec 𝕜 (region _ R) fun _ => size t i := a.imp fun _ a R => by
  obtain ⟨R', t, b⟩ := slashes_le (σ := σ) w h R
  obtain ⟨u, c⟩ := (isCount_sum (σ := σ) η).pow_le_size ((ℓ : ℝ≥0) ^ (R + 1))
  obtain ⟨s, a⟩ := a R
  refine ⟨R', s + (t + u), fun 𝕜 l => ?_⟩
  filter_upwards [a, b, c] with i a b c v f k
  exact Sec_mono le_rfl (fun _ _ => by grw [c]; simp [size_add])
    (movingJetCombination_mem (fun d => sec_enlarge (a v d) l) fun d => hasseDerivMulti_mem (L := size t i * 1) (b _ _ f k) (sum_le_sum fun s _ => (d s).2.le))

theorem hasseDerivMulti_continuous (𝕜 d) {z} (r : z ∈ region (ι → Hs m) R) : ∃ B, ∀ f ∈ Sec 𝕜 (region _ R) 1, ‖(.proj z ∘ₗ hasseDerivMulti d : _ →ₗ[Cl] Cl) f‖₊ ≤ B :=
  ⟨_, fun _ k => (hasseDerivMulti_mem (L := 1) k le_rfl).2 z r⟩

theorem IsBoundedFunctionFamily.vanish (a : IsBoundedFunctionFamily q) (w : ι → ℝ) (h : ι → SL(m + 1, ℚ_[ℓ])) (y : Hs m) {s t} (pt : 0 ≤ t) (p : 0 < η s) : ∀ᶠ 𝕜 in atTop, ∀ R, ∃ R', ∀ u, ∃ u',
    ∀ᶠ i : σ in σ.𝒰, ∀ v, ∀ f ∈ Sec 𝕜 (region (ι → Hs m) R') fun z => size u i * gap (h s • y) (z s) ^ expo (t + 2 * η s) i,
      Forms.movingJetCombination (fun s => expo (w s) i) _ h (q i v) f ∈ Sec 𝕜 (region _ R) fun z => size u' i * gap y (z s) ^ expo t i := by
  obtain ⟨𝕜₀, a⟩ := a
  filter_upwards [eventually_ge_atTop 𝕜₀, Coef.eventually_has y] with 𝕜 sub has R₀
  obtain ⟨R, le, ry⟩ : ∃ R ≥ R₀, y ∈ region _ R := ⟨_, le_sup_left, level_le.1 le_sup_right⟩
  obtain ⟨R', t₁, b⟩ := slashes_le (σ := σ) w h R
  obtain ⟨t₂, a⟩ := a R
  obtain ⟨A, cmp⟩ := exists_gap_le (m := m) R
  have e (z : Hs m) : ‖y.vec - z.vec‖₊ = ‖coord z - coord y‖₊ :=
    eq_of_forall_ge_iff fun c => by rw [← nnnorm_neg]; simp [pi_nnnorm_le_iff, Fin.forall_fin_succ' (n := m), Hs.coord_eq]
  replace cmp (z r) := e z ▸ cmp y ry z r
  obtain ⟨C, c, pure⟩ := exists_le_of_outer 𝕜 R (ω := fun (_ : ι) z => ‖coord z - coord y‖₊) fun _ =>
    (NefOn.finsetSup (s := univ) fun i _ => ((isFn_coord i).sub (isFn_const (has i))).nefOn).congr fun z _ => by simp [Pi.nnnorm_def]
  obtain ⟨t₃, b₃⟩ := (IsCount.expo (σ := σ) (t + 2 * η s)).pow_le_size (1 ⊔ A)
  obtain ⟨t₄, b₄⟩ := ((isCount_sum (σ := σ) η).const_mul 3).pow_le_size ((ℓ : ℝ≥0) ^ (R + 1))
  refine ⟨R', fun u => ⟨t₂ + (1 + t₄ + t₃ + (t₁ + u + t₃)), ?_⟩⟩
  filter_upwards [a, b, b₃, b₄, const_le_size (C * ℓ) one_pos, scaledExponent_add pt p.le, eventually_exponent_add_le (s := t + η s) (t := t + 2 * η s) (by positivity) (by linarith) c]
    with i a b b₃ b₄ const add room v f k
  refine sec_anti (Sec_mono le_rfl (fun z _ => by rw [size_add t₂, mul_assoc (size t₂ i)]) (movingJetCombination_mem (ν := fun z => size (1 + t₄ + t₃ + (t₁ + u + t₃)) i * gap y (z s) ^ expo t i)
    (fun d => sec_enlarge (a v d) sub) fun d => ⟨?_, fun z r => ?_⟩)) le
  · rw [hasseDerivMulti, hasse_eq (b _ _ f k).1]; exact (b _ _ f k).1.coeff_taylor _
  refine (linear_le (.proj z ∘ₗ hasseDerivMulti (d · |>.1) : _ →ₗ[Cl] Cl) (size_pos (t₁ + u + t₃) i) (pure _ (hasseDerivMulti_continuous 𝕜 _ r) (Pi.single s (expo (t + 2 * η s) i))
    (size t₄ i * (size t₃ i * gap y (z s) ^ expo t i)) fun n x₀ x₂ x o => ?_) (Sec_mono le_rfl (fun z r => ?_) (b _ _ f k))).trans ?_
  · have x₁ := x₀ s; replace x₂ := x₂ s; rw [Pi.single_eq_same] at x₁ x₂
    rw [LinearMap.comp_apply, LinearMap.proj_apply, hasseDerivMulti_outer (o · |>.1), nnnorm_prod]
    refine (prod_le_prod fun a _ => hasse_le_dist (o a) ry (mem_region_pi.1 r a) (d a).2.le).trans ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum, Fintype.prod_eq_single s fun a ne => by simp [show n a = 0 by simpa [ne] using x₀ a]]
    grw [b₄, (cmp _ (mem_region_pi.1 r s)).2, mul_pow, ← b₃]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow le_sup_right le_sup_left ((Nat.sub_le ..).trans x₁)) (pow_le_pow_right_of_le_one' (by simp) (by omega))) _
  · rw [Fintype.prod_eq_single s fun a ne => by simp [ne], Pi.smul_apply', gap_sl_smul]
    grw [(cmp _ (mem_region_pi.1 r s)).1, mul_pow, le_sup_right (a := 1) (b := A), b₃]; simp [size_add, mul_assoc]
  simp only [size_add]; grw [← const]; exact le_of_eq (by ring)

def rates (k : ι → ℕ) (z : ι → Hs m) : ℝ≥0 := ∏ s, (ℓ * height (z s)) ^ ((m + 2) * k s)

theorem trial_le (l : η ≤ w) (h : ι → SL(m + 1, ℚ_[ℓ])) (𝕜 R) : ∀ᶠ R' in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ (q : (∀ s, Jet (Hs m) (expo (η s) i)) → (ι → Hs m) → Cl) μ,
    (∀ d, q d ∈ Sec 𝕜 .univ μ) →
    ∀ f ∈ Sec 𝕜 (region _ R') (canonicalWeightNorm fun s => expo (w s) i), movingJetCombination (fun s => expo (w s) i) (fun s => expo (η s) i) h q f ∈
      Sec 𝕜 (region _ R) fun z => μ z * (size 1 i * rates (fun s => expo (w s) i) z) := by
  obtain ⟨C, pure⟩ := exists_le_of_sect ι 𝕜 m R
  refine (eventually_slashes h R).mono fun R' maps => ?_
  filter_upwards [const_le_size C one_pos, eventually_all.2 fun s => scaledExponent_mono (l s)] with i const l q μ a f k
  replace k := maps _ _ f k
  refine movingJetCombination_mem (μ := μ) (ν := fun z => size 1 i * rates (fun s => expo (w s) i) z) (fun d => Sec_mono (Set.subset_univ _) (fun _ _ => le_rfl) (a d)) fun d => ?_
  have b (f) (k : f ∈ Sec 𝕜 (region (ι → Hs m) R) (canonicalWeightNorm fun s => expo (w s) i)) := hasseDerivMulti_mem (d := fun s => (d s).1) (canonicalWeightNorm_le k) le_rfl
  refine ⟨(b _ k).1, fun z r => le_trans ?_ (mul_le_mul_left const _)⟩
  have := pure (.proj z ∘ₗ hasseDerivMulti fun s => (d s).1) (fun s => expo (w s) i) (rates (fun s => expo (w s) i) z)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply] at this
  refine this ⟨(ℓ ^ (R * (m + 1))) ^ (∑ s, expo (w s) i) * (ℓ ^ (R + 1)) ^ ∑ s, (d s).1.degree, fun f k => (b f k).2 z r⟩ (fun x o => ?_) _ k
  rw [hasseDerivMulti_outer (o · |>.1), nnnorm_prod]
  refine prod_le_prod fun s _ => ?_
  have p := mul_pos ell_pos (height_pos (z s))
  refine (hasse_le_disc (B := ((ℓ * height (z s)) ^ (m + 1)) ^ expo (w s) i) (o s) (mem_region_pi.1 r s) (inv_pos.2 p) ?lt (fun y n => ?_) _).trans ?_
  case lt => exact (inv_mul_lt_one₀ p).2 (lt_mul_of_one_lt_left (by simp) one_lt_ell)
  · grw [Lam.canon_le, height_eq_of_mem_disc ((inv_mul_lt_one₀ p).2 (lt_mul_of_one_lt_left (by simp) one_lt_ell)) n]
    gcongr; exact le_mul_of_one_le_left' one_lt_ell.le
  rw [inv_pow, div_inv_eq_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (one_le_mul one_lt_ell.le (by simp)) (by linarith [(d s).2, l s])

def movingJetFactor (k : ι → ℕ) (z : ι → Hs m) : Cl := ∏ s, standardVertexPeak (z s) ^ ((m + 4) * k s)

theorem spikes_le {k : ι → ℕ} {e : ℕ} (l : ∀ s, e ≤ k s) (z : ι → Hs m) :
    ‖movingJetFactor k z‖₊ * height z ^ e * rates k z ≤ (ℓ ^ (m + 2)) ^ (∑ s, k s) * (height z)⁻¹ ^ e * canonicalWeightNorm (fun s => peakDeg m * (m + 4) * k s) z := by
  have : height z ^ e ≤ ∏ s, height (z s) ^ k s := by
    refine (pow_le_pow_left' (b := ∏ s, height (z s)) (height_le.2 ⟨one_le_prod (by simp), fun g h => ?_⟩) _).trans
      ((prod_pow ..).ge.trans (prod_le_prod fun s _ => pow_le_pow_right₀ (by simp) (l s)))
    obtain ⟨s, f, h, rfl⟩ := mem_generators_pi.1 h
    exact (le_height ‹f ∈ _› _).trans (single_le_prod (f := fun s => height (z s)) (by simp) (mem_univ s))
  rw [mul_right_comm _ ((height z)⁻¹ ^ e), inv_pow, le_mul_inv_iff₀ (by simp)]
  grw [this]
  simp only [movingJetFactor, rates, canonicalWeightNorm, nnnorm_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, nnnorm_pow]
  refine prod_le_prod fun s _ => ?_
  have := spike_mul_height (z s)
  rw [div_mul_eq_mul_div, div_le_one (by simp)] at this
  rw [mul_assoc (peakDeg m), pow_mul (canon _)]
  grw [← this]; exact le_of_eq (by ring)

end

end SteinbergForms.Factor.Forms
