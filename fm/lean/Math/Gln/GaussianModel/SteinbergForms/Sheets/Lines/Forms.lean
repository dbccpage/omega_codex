import Gln.GaussianModel.SteinbergForms.Sheets.Lines.Matching
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.MatrixLimits

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Polynomial
open SteinbergRankThree.Half (Cl Coef)
open SteinbergForms.Leaf (Roots)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {k j d q n : ℕ} {ε δ r t θ : ℝ} {z ζ : Cl} {α β I : Type} [Fintype α] [Fintype β]

theorem norm_ell : ‖(ℓ : Cl)‖ = (ℓ : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap', Padic.norm_p]
theorem root_mem (h : ζ ^ ℓ ^ n = 1) : ζ ∈ integers := (isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, h⟩).norm_eq_one.le

theorem norm_root_sub (h : ζ ^ ℓ ^ n = 1) (l : n ≤ k) (c : ℕ) [NeZero c] : ‖ζ - 1‖ ^ (c * ℓ ^ k) ≤ (ℓ : ℝ)⁻¹ := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq (Fact.out : Nat.Prime ℓ) (⟨ζ, root_mem h⟩ - 1 : integers) 1 n
  have := norm_le_of_dvd (a := ℓ) (b := (⟨ζ, root_mem h⟩ - 1) ^ ℓ ^ n) ⟨-((⟨ζ, root_mem h⟩ - 1) * r), by
    rw [sub_add_cancel, show (⟨ζ, root_mem h⟩ : integers) ^ ℓ ^ n = 1 from Subtype.ext h] at e; linear_combination -e⟩
  refine (pow_le_pow_of_le_one (norm_nonneg _) (sub_mem (root_mem h) (one_mem _))
    ((Nat.pow_le_pow_right (NeZero.pos _) l).trans (Nat.le_mul_of_pos_left _ (NeZero.pos c)))).trans ?_
  rwa [← norm_ell, ← norm_pow]

theorem level_pow (k) (y : Roots Cl) (n : ℕ) : level k y ^ n = level k ((n : ℚ_[ℓ]) • y) := (y.apply_nat_mul ..).symm
theorem level_mem_integers (k y) : level k y ∈ integers := (Roots.norm_apply ..).le

theorem isPrimitiveRoot_level (k) : IsPrimitiveRoot (level k .unity) (ℓ ^ k) := by
  suffices ∀ n, level k .unity ^ n = 1 ↔ ℓ ^ k ∣ n from ⟨(this _).2 dvd_rfl, fun n => (this n).1⟩
  intro n
  rw [level_pow, level, Roots.smul_apply, Roots.unity_eq_one, inv_pow, ← div_eq_mul_inv, norm_div, Padic.norm_p_pow, div_le_one (zpow_pos (one_pos.trans one_lt) _)]
  exact_mod_cast Padic.norm_int_le_pow_iff_dvd (p := ℓ) n k

theorem norm_apply_sub (x y : Roots Cl) (a) : ‖x a - y a‖ = ‖(a • (x - y)) 1 - 1‖ := by simp [div_sub_one]

theorem norm_smul_apply {y : Roots Cl} {a : ℚ_[ℓ]} (h : a ≠ 0 → ‖y‖ ^ ‖a‖⁻¹ ≤ (ℓ : ℝ)⁻¹ ^ ℓ ^ n) : ‖(a • y) 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ n := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  have := le_of_pow_le_pow_left₀ (NeZero.ne _) (by positivity)
    ((le_max_left ..).trans ((max_norm_level n (a • y)).le.trans (max_le ((y.norm_smul z).trans_le (h z)) le_rfl)))
  replace this := norm_le_of_dvd ((pow_dvd_pow _ n.le_succ).trans (dvd_sub_pow_of_dvd_sub (p := ℓ) (a := (⟨_, level_mem_integers n (a • y)⟩ : integers)) (b := 1)
    ⟨⟨(level n (a • y) - 1) / ℓ, (norm_div ..).trans_le (div_le_one_of_le₀ (this.trans norm_ell.ge) (norm_nonneg _))⟩,
      Subtype.ext (mul_div_cancel₀ _ (NeZero.ne (ℓ : Cl))).symm⟩ n))
  rw [← norm_ell, ← norm_pow]
  refine le_trans (le_of_eq ?_) this
  change _ = ‖level n (a • y) ^ ℓ ^ n - 1 ^ ℓ ^ n‖
  rw [level_pow]; simp [level, NeZero.ne]

theorem agree_cyclotomic {ζ : integers} (h : IsPrimitiveRoot ζ.1 (ℓ ^ k)) (z) : Agree k (ℓ ^ k) ((cyclotomic (ℓ ^ k) _).eval z) z ζ := fun r => by
  let G : ℤ[X][X] := newtonBasisPolynomial₂ (nodes k X) (ℓ ^ k) - (X ^ ℓ ^ k - 1)
  have e {R : Type} [CommRing R] (z : R) (n) : (newtonBasisPolynomial₂ (nodes k z) (ℓ ^ k) - (X ^ ℓ ^ k - 1)).coeff n = aeval z (G.coeff n) := by
    refine .trans ?_ (coeff_map (aeval z).toRingHom n)
    rw [Polynomial.map_sub, map_newtonBasis, comp_nodes]; simp
  rw [show (fun b => nodes k z (ℓ ^ k * r + b)) = nodes k z by ext1; simp [nodes], (isCyclic_nodes (IsPrimitiveRoot.coe_submonoidClass_iff.1 h) (mul_one _)).newton_eq₂]
  refine Ideal.mem_map_C_iff.2 fun n => Ideal.mem_span_singleton.2 ?_
  have := _root_.map_dvd (aeval z) (minpoly.isIntegrallyClosed_dvd (h.isIntegral (NeZero.pos _)) (p := G.coeff n) (by
    rw [← e, (isCyclic_nodes h (mul_one _)).newton_eq₂]; simp))
  rwa [← cyclotomic_eq_minpoly h (NeZero.pos _), ← e, ← eval_map_algebraMap, map_cyclotomic] at this

theorem norm_cyclotomic_disc (h : z ∈ disc k) : ‖(cyclotomic (ℓ ^ k) Cl).eval z‖ ≤ (ℓ : ℝ) ^ (-8⁻¹ : ℝ) := by
  have p := isPrimitiveRoot_level k
  have this (ζ) (m : ζ ∈ primitiveRoots (ℓ ^ k) Cl) : ‖z - ζ‖ ^ (4 * ℓ ^ k) ≤ (ℓ : ℝ)⁻¹ := by
    have := IsUltrametricDist.norm_add_le_max (z - 1) (1 - ζ)
    rw [sub_add_sub_cancel, norm_sub_rev 1, le_max_iff] at this
    obtain l | l := this <;> grw [l]
    exacts [h, norm_root_sub (isPrimitiveRoot_of_mem_primitiveRoots m).1 le_rfl 4]
  replace this := Finset.prod_le_prod₀ (fun _ _ => by positivity) this
  rw [Finset.prod_pow, Finset.prod_const, p.card_primitiveRoots] at this
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots p]
  simp only [eval_prod, norm_prod, eval_sub, eval_X, eval_C]
  refine le_of_pow_le_pow_left₀ (NeZero.ne _) (by positivity) (this.trans ?_)
  have : ((ℓ ^ k : ℕ) : ℝ) ≤ 2 * (ℓ ^ k).totient := by
    norm_cast; cases k; simp
    have := (Fact.out : Nat.Prime ℓ).two_le
    rw [Nat.totient_prime_pow_succ Fact.out, pow_succ, mul_left_comm]; gcongr; omega
  rw [← Real.rpow_neg_one, ← Real.rpow_mul_natCast (by simp), ← Real.rpow_mul_natCast (by simp)]
  exact Real.rpow_le_rpow_of_exponent_le one_lt.le (by push_cast at this ⊢; linarith)

theorem norm_cyclotomic_circle {y : Roots Cl} {M : ℝ} (h : ‖y - .unity‖ ≤ radius M) (l : n + 1 ≤ M) (k) :
    ‖(cyclotomic (ℓ ^ k) Cl).eval (level k y)‖ ≤ (ℓ : ℝ)⁻¹ ^ n := by
  obtain ⟨i, j, le, rfl, e⟩ : ∃ i j, j ≤ 1 ∧ k = i + j ∧ cyclotomic (ℓ ^ k) Cl = (cyclotomic (ℓ ^ j) Cl).comp (X ^ ℓ ^ i) := by
    obtain _ | k := k
    exacts [⟨0, 0, by simp⟩, ⟨k, 1, by simp [cyclotomic_prime_pow_eq_geom_sum (Fact.out : Nat.Prime ℓ), cyclotomic_prime]⟩]
  have k (y) : level (i + j) y ^ ℓ ^ i = level j y := by rw [level_pow]; simp [level, pow_add, NeZero.ne]
  have := norm_le_of_dvd (sub_dvd_eval_sub ⟨_, level_mem_integers j y⟩ ⟨_, level_mem_integers j .unity⟩ (cyclotomic (ℓ ^ j) integers))
  rw [← sub_zero (eval ..), ← ((isPrimitiveRoot_level (i + j)).isRoot_cyclotomic (NeZero.pos _)).eq_zero]
  simp only [← Subring.subtype_apply, map_sub, ← cyclotomic.eval_apply] at this
  simp only [e, eval_comp, eval_pow, eval_X, k]
  refine this.trans ((norm_apply_sub ..).trans_le (norm_smul_apply fun _ => ?_))
  grw [h, radius, ← Real.rpow_mul (by simp), ← Real.rpow_neg_one ℓ, ← Real.rpow_mul_natCast (by simp)]
  refine Real.rpow_le_rpow_of_exponent_le one_lt.le ?_
  simp only [norm_pow, norm_inv, Padic.norm_p, inv_inv, neg_mul, one_mul, neg_le_neg_iff, Nat.cast_pow]
  rw [le_mul_inv_iff₀ (pow_pos (one_pos.trans one_lt) _), ← pow_add, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_lt.le (by grw [le]; simpa)

theorem exists_power {c : ℚ_[ℓ]} (z : c ≠ 0) (v : c.valuation = n) (k) (p : 0 < r) : ∃ m : ℕ,
    (∀ j (ζ : Cl), IsPrimitiveRoot ζ (ℓ ^ (n + j)) → IsPrimitiveRoot (ζ ^ m) (ℓ ^ j)) ∧ ∀ y : Roots Cl, ‖y‖ ^ 2 ≤ (ℓ : ℝ)⁻¹ → ‖level k (c • y) - level k y ^ m‖ ≤ r := by
  obtain ⟨e, l⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ one_lt)
  have pos := one_pos.trans one_lt
  obtain ⟨m, h⟩ := Metric.denseRange_iff.1 (PadicInt.denseRange_natCast (p := ℓ)) ⟨c, (Padic.norm_le_one_iff_val_nonneg c).2 (by omega)⟩
    (min ‖c‖ (ℓ ^ k * (2 * ℓ ^ e) : ℝ)⁻¹) (by positivity)
  obtain ⟨a, b⟩ : ‖c - m‖ < _ ∧ ‖c - m‖ < _ := lt_min_iff.1 (dist_eq_norm c m ▸ h)
  clear h
  refine ⟨m, fun j ζ h => ?_, fun y h => ?_⟩
  · have := Padic.norm_eq_of_norm_sub_lt_left a
    obtain ⟨i, u, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m) (by rintro rfl; simp at a) ℓ (Fact.out : Nat.Prime ℓ).ne_one
    have cop := (Fact.out : Nat.Prime ℓ).coprime_iff_not_dvd.2 nd
    rw [Padic.norm_eq_zpow_neg_valuation z, Nat.cast_mul, norm_mul, Padic.norm_natCast_eq_one_iff.2 cop, mul_one, Nat.cast_pow, Padic.norm_p_pow,
      zpow_right_inj₀ pos one_lt.ne'] at this
    obtain rfl : n = i := by omega
    rw [pow_mul]; exact (h.pow (NeZero.pos _) (pow_add ..)).pow_of_coprime _ (cop.symm.pow_right _)
  rw [level_pow, level, level, norm_apply_sub, ← sub_smul, smul_smul]
  refine (norm_smul_apply fun z => ?_).trans l.le
  grw [← h, ← pow_mul, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) y.norm_lt_one.le (by positivity) ((le_inv_comm₀ (by push_cast; positivity) (norm_pos_iff.2 z)).2 ?_)
  grw [norm_mul, b]; simp; field_simp; rfl

def Close (ε r : ℝ) (a b : Bop K) : Prop := ∃ x : Bop K, ‖x‖ ≤ 1 ∧ x.rank ≤ ε ∧ ‖a - b - x‖ ≤ r

namespace Close
variable {a b a' b' c : Bop K}

theorem of_norm (p : 0 ≤ ε) (h : ‖a - b‖ ≤ r) : Close ε r a b := ⟨0, by simpa using ⟨p, h⟩⟩
theorem mono (h : Close ε r a b) (l : ε ≤ δ) (k : r ≤ t) : Close δ t a b := h.imp fun _ h => ⟨h.1, h.2.1.trans l, h.2.2.trans k⟩
theorem add : Close ε r a b → Close δ r a' b' → Close (ε + δ) r (a + a') (b + b')
  | ⟨_, a, b, c⟩, ⟨_, d, e, f⟩ => ⟨_, Zeros.add_le a d, rank_add b e, le_trans (le_of_eq (by abel_nf)) (Zeros.add_le c f)⟩
theorem mul (n : ‖c‖ ≤ 1) : Close ε r a b → Close ε r (c * a) (c * b)
  | ⟨_, a, b, e⟩ => ⟨_, Zeros.mul_le n a, rank_left b c, by simpa only [mul_sub] using Zeros.mul_le n e⟩

theorem matLen_le {M N : Matrix α β (Bop K)} (h : ∀ u v, Close ε (ℓ ^ (-θ)) (M u v) (N u v)) (p : 0 ≤ θ) :
    matLen M θ ≤ matLen N θ + Fintype.card (α × β) * θ * ε := by
  choose x a b c using h
  obtain ⟨P, e⟩ : ∃ P : Matrix α β (Bop K), ∀ u v, P u v = N u v + x u v := ⟨.of _, fun _ _ => rfl⟩
  have := Zeros.matLen_add_le (M - P) P θ
  rw [sub_add_cancel] at this
  linarith [Zeros.matLen_eq_zero (M := M - P) (θ := θ) fun u v => by rw [Matrix.sub_apply, e, ← sub_sub]; exact c u v,
    Zeros.matLen_le_add_rank (M := P) (N := N) (d := ε) (by simpa [e] using a) (by simpa [e] using b) p]

end Close

variable {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K)

theorem limOp_eq_of_close {a b : terms I K} (h : ∀ ε > 0, ∀ᶠ i in 𝒰, Close ε ε (a.1 i) (b.1 i)) : limOp V a = limOp V b := by
  rw [← sub_eq_zero, ← map_sub, ← rank_eq_zero]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_) (rank_nonneg _)
  have := le_of_tendsto (Zeros.tendsto_matLen _) ((eventually_gt_atTop 0).mono fun θ q =>
    le_of_tendsto (b := ε) (tendsto_matLen_limOp V (.of fun _ _ : Unit => a - b) q) ((h _ (lt_min p (Real.rpow_pos_of_pos (one_pos.trans one_lt) (-θ)))).mono fun i h => by
      grw [Close.matLen_le (N := 0) (ε := ε) (fun _ _ => by simpa [Close] using h.mono inf_le_left inf_le_right) q.le,
        Zeros.matLen_eq_zero (by simp; positivity)]
      simp [q.ne']))
  rwa [toMap_unit] at this

theorem norm_limOp {a : terms I K} (p : 0 < θ) (h : ∀ i, ‖a.1 i‖ ≤ ℓ ^ (-θ)) : ‖limOp V a‖ ≤ ℓ ^ (-θ) := by
  have := le_of_tendsto' (b := 0) (tendsto_matLen_limOp V (.of fun _ _ : Unit => a) p) fun i => by rw [Zeros.matLen_eq_zero, zero_div]; exact fun _ _ => h i
  rw [div_le_iff₀ p, zero_mul, matLen, toMap_unit] at this
  exact norm_le_iff.2 (le_of_len (Within.trans (lattice_within _) (by within)) this)

theorem val_limOp {a : terms I K} {c} (h : ∀ i, a.1 i = c) : val (limOp V a) = (V.diag one_pos).onMap (val c) :=
  Lin.Map.graph_injective (by simp only [graph_limOp, h, ← Hom.map_graph]; rfl)

variable [AdicField σ K] {𝒦 : Ultrafilter ℕ}

theorem _root_.SteinbergForms.Sheets.Power.tendsto_fst (P : Power K 𝒦) : Tendsto Prod.fst (uiter 𝒦 P.inner : Filter (ℕ × P.J)) 𝒦 := fun _ h =>
  eventually_uiter.2 (mem_of_superset h fun _ h => .of_forall fun _ => h)

def stage (c : ℕ → Bop K) (h : ∀ k, ‖c k‖ ≤ 1) : Form K := fun k => ⟨_, const_mem_holo (h k)⟩

def Steady (a : ℕ → Cl → Bop K) : Prop := ∀ ε > 0, ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ j k, j ≤ k → ∀ ζ z, ζ ^ ℓ ^ (k - j) = 1 → ‖z‖ ≤ 1 →
  Close ε (‖z - ζ‖ ^ (c * ℓ ^ j)) (a k z) (a k ζ)

namespace Steady
omit [AdicField σ K]
variable {a b : ℕ → Cl → Bop K}

theorem zero : Steady fun _ _ => (0 : Bop K) := fun _ p => .of_forall fun _ _ _ _ _ _ _ _ => .of_norm p.le (by simp; positivity)
theorem mul {c : ℕ → Bop K} (n : ∀ k, ‖c k‖ ≤ 1) (h : Steady a) : Steady fun k z => c k * a k z :=
  fun ε p => (h ε p).mono fun _ h j k l ζ z e m => (h j k l ζ z e m).mul (n k)
theorem add (h : Steady a) (k : Steady b) : Steady (a + b) := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with _ a b j k l ζ z e m using add_halves ε ▸ (a j k l ζ z e m).add (b j k l ζ z e m)
theorem sum {a : α → ℕ → Cl → Bop K} (h : ∀ x, Steady (a x)) : Steady fun k z => ∑ x, a x k z := by
  simpa only [Finset.sum_fn] using Finset.sum_induction (s := .univ) a Steady (fun _ _ => add) zero fun x _ => h x

end Steady

namespace Shape
variable (S : Shape) (T : Chart (S.ToricModelIndex (σ := σ) k)) (R : ∀ k, Chart (S.ToricModelIndex (σ := σ) k)) (s c : ℕ)

theorem norm_toric (h : ‖z‖ ≤ 1) : ‖ordOp K T (S.toric k s c z)‖ ≤ 1 := norm_ordOp_le_one T (C := 1) (.of_forall (S.toric_mem (A := integers) h k s c))

variable (K) in
theorem exists_cutoff {y : integers} (p : (nodes k y.1).Periodic d) (e : d * q = ℓ ^ k) (ε0 : 0 < ε) : ∃ π : Bop K, ‖π‖ ≤ 1 ∧ (1 - π).rank ≤ ε ∧
    ∀ {t z}, Agree k d t z y → ‖π * (ordOp K T (S.toric k s c z.1) - ordOp K T (S.toric k s c y.1))‖ ≤ ‖t.1‖ ^ (ε * S.β / 64 * q) := by
  obtain ⟨𝕜, π, -, m, small, h⟩ := S.exists_norm_le σ s c y p e ε0
  have int (i) := (𝕜.int.matrix (n := S.ToricModelIndex k i)).sub_mem (one_mem _) (m i)
  refine ⟨1 - ordOp K T fun i => 1 - π i, ((aux K ∅).sub_mem (one_mem _)
    ⟨norm_ordOp_le_one T (C := 1) (.of_forall fun i u v => (int i u v).2), (on_ordOp ..).mono (by simp)⟩).1, by simpa using small.rank_le T, fun {t z} a => ?_⟩
  have oz := S.ordinary_toric (σ := σ) z.2 k s c; have oy := S.ordinary_toric (σ := σ) y.2 k s c
  have o : Ordinary fun i => 1 - π i := .of_int 𝕜 int
  rw [← ordOp_sub T oz oy, sub_mul, one_mul, ← ordOp_mul T o (oz.sub oy), ← ordOp_sub T (oz.sub oy) (o.mul (oz.sub oy))]
  exact norm_ordOp_le T (by positivity) (.of_forall fun i => by rw [sub_mul, one_mul, sub_sub_cancel]; exact h a i)

variable (K) in
theorem close {y : Cl} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) (p : (nodes k y).Periodic d) (e : d * q = ℓ ^ k) (ε0 : 0 < ε) :
    Close ε (‖z - y‖ ^ (ε * S.β / 64 * q)) (ordOp K T (S.toric k s c z)) (ordOp K T (S.toric k s c y)) := by
  obtain ⟨π, n, r, h⟩ := S.exists_cutoff K T s c (y := ⟨y, hy⟩) p e ε0
  have sub {a b : Bop K} (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := sub_eq_add_neg a b ▸ Zeros.add_le h (by simpa)
  refine ⟨_, Zeros.mul_le (sub norm_one.le n) (sub (S.norm_toric T s c hz) (S.norm_toric T s c hy)), rank_right r _, ?_⟩
  rw [sub_mul, one_mul, sub_sub_cancel]
  exact (h (agree_of_dvd (R := integers) (z := ⟨z, hz⟩) (y := ⟨y, hy⟩) (fun b => Subtype.ext (p b)) dvd_rfl) :)

theorem exists_holo (ε0 : 0 < ε) {e e' : Bop K} (inv : e * e' = 1) (l : ‖e'‖ ≤ ℓ ^ (ε * S.β / 512)) : ∃ b ∈ holo K k, ∀ z, ‖z‖ ≤ 1 →
    (ordOp K T (S.toric k s c z) - ordOp K T (S.toric k s c (level k .unity)) - e * b z).rank ≤ ε := by
  obtain ⟨𝕜, π, my, m, small, h⟩ := S.exists_norm_le σ s c ⟨_, level_mem_integers k .unity⟩ (periodic_nodes k _) (mul_one _) ε0
  have pos := one_pos.trans one_lt; have := S.β_pos
  set θ := ε * S.β / 512
  refine ⟨_, mul_mem (const_mem_holo (c := e' * scalarOp K (ellPow θ)) (by grw [norm_mul_le, l]; simp [← Real.rpow_add pos]))
    (S.affine_mem (𝕜 := 𝕜) s c 1 T (Q := fun i => (ellPow θ i)⁻¹ • π i) (fun i u v => mul_mem (inv_mem (ellPow_mem ..)) (m i u v).1)
      (fun i u v => (S.toric_mem my k s c i u v).1) fun i z hz u v => ?_), fun z hz => ?_⟩
  · lift z to integers using (by
      simpa using Zeros.add_le ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (hz.out.trans (Nat.cast_inv_le_one _))) norm_one.le : ‖z‖ ≤ 1)
    have a : ‖(ellPow θ i)⁻¹‖ ≤ ℓ ^ (θ * σ.N i) := by
      rw [ellPow, norm_inv, norm_zpow, norm_ell, inv_zpow, inv_inv, ← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_lt.le (Int.floor_le _)
    have b : ‖((cyclotomic (ℓ ^ k) _).eval z).1‖ ≤ _ := (congrArg norm (cyclotomic.eval_apply z _ integers.subtype)).ge.trans (norm_cyclotomic_disc hz)
    rw [pow_one, smul_mul_assoc]
    refine (norm_mul_le_of_le a (h (agree_cyclotomic (isPrimitiveRoot_level k) z) i u v)).trans ?_
    grw [b, ← Real.rpow_mul pos.le, ← Real.rpow_mul_natCast pos.le, ← Real.rpow_add pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_lt.le (le_of_eq (by simp [θ]; ring))
  have oz := S.ordinary_toric (σ := σ) hz k s c; have oy := S.ordinary_toric (σ := σ) (level_mem_integers k .unity) k s c
  refine rank_of_eq ((small.imp fun i _ t => t.mul (S.toric k s c z i - S.toric k s c (level k .unity) i)).rank_le T) ?_
  simp only [Pi.mul_apply, pow_one]
  rw [← mul_assoc, ← mul_assoc, inv, one_mul, ← ordOp_smul T (.ellPow θ) (((Ordinary.of_int 𝕜 m).smul (.ellPow_inv θ)).mul (oz.sub oy))]
  simp only [smul_mul_assoc, smul_inv_smul₀ (ellPow_ne_zero _ _), sub_mul, one_mul]
  rw [← ordOp_sub T oz oy, ← ordOp_sub T (oz.sub oy) ((Ordinary.of_int 𝕜 m).mul (oz.sub oy))]

variable (K) in
def form (n : ℕ → ℕ) : Form K := fun k => ⟨fun z => ordOp K (R k) (S.toric k s c (z ^ n k)), by
  simpa using S.affine_mem (K := K) (𝕜 := ⊥) s c (n k) (R k) (Q := 1) (B := 0) (fun i u v => ((⊥ : Coef).int.matrix (n := S.ToricModelIndex k i) |>.one_mem u v).1) (by simp) fun i z hz => by
    simp only [Pi.one_apply, Pi.zero_apply, one_mul, sub_zero]
    exact S.toric_mem (integers.pow_mem (show ‖z‖ ≤ 1 by
      simpa using Zeros.add_le ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (hz.out.trans (Nat.cast_inv_le_one _))) norm_one.le) (n k)) k s c i⟩

theorem steady (n) : Steady fun k => (S.form K R s c n k).1 := fun ε ε0 => by
  have := S.β_pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε * S.β / 64 by positivity)] with t ⟨p, l⟩ j k le ζ z e m
  have eq := pow_sub_mul_pow ℓ le
  have root : (ζ ^ n k) ^ ℓ ^ (k - j) = 1 := by rw [pow_right_comm, e, one_pow]
  refine (S.close K (R k) s c (integers.pow_mem m (n k)) (root_mem root) (periodic_of_root root eq) eq ε0).mono le_rfl ?_
  grw [show ‖z ^ n k - ζ ^ n k‖ ≤ ‖z - ζ‖ from (norm_le_of_dvd (sub_dvd_pow_sub_pow (⟨z, m⟩ : integers) ⟨ζ, root_mem e⟩ (n k)) :)]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (integers.sub_mem m (root_mem e)) (by positivity) (by push_cast; gcongr)

theorem exists_smul {u : ℚ_[ℓ]} (z : u ≠ 0) (v : u.valuation = n) : ∃ m : ℕ → ℕ,
    (∀ k j (ζ : Cl), IsPrimitiveRoot ζ (ℓ ^ (n + j)) → IsPrimitiveRoot (ζ ^ m k) (ℓ ^ j)) ∧
      ∀ {𝒦} {P : Power K 𝒦} {F F' : Fibre P}, F'.pt = u • F.pt → ∀ s c, F'.value (S.form K R s c 1) = F.value (S.form K R s c m) := by
  have := S.β_pos
  choose m a b using fun k : ℕ => exists_power z v k (r := (1 / (k + 1)) ^ (1 / (k + 1) * S.β / 64)⁻¹) (by positivity)
  refine ⟨m, a, fun {_ P F F'} e s c => limOp_eq_of_close _ fun ε p => ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.comp (P.tendsto_fst.mono_right P.free)).eventually_le_const p] with i l
  refine (S.close K (R i.1) s c (pow_mem (level_mem_integers i.1 (F'.pt i)) 1) (pow_mem (level_mem_integers i.1 (F.pt i)) (m i.1))
    (periodic_nodes _ _) (mul_one _) Nat.one_div_pos_of_nat).mono l (le_trans ?_ l)
  rw [Function.comp, Nat.cast_one, mul_one, ← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (Nat.one_div_pos_of_nat).le (by positivity)]
  simpa [e] using b i.1 _ (F.small i)

end Shape
end SteinbergForms.Sheets.Lines
