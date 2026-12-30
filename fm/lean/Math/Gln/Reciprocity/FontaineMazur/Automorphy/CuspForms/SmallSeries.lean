import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.RestrictedWhittakerFunction
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.NearIdentity
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.LoweringOperator

open NumberField Filter Real
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)

namespace FontaineMazurTheory.Automorphy

open Bridges

variable {K : Type} [Field K] [NumberField K] {n k : ℕ} {τ : Place K → Fin n → ℂ}

theorem Bridges.schurPolynomial_congr {α γ : Fin n → ℂ} (h : AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms γ) (μ : Fin n → ℤ) : LocalHarmonicAnalysis.Sph.dominantSchur μ α = LocalHarmonicAnalysis.Sph.dominantSchur μ γ := by
  classical
  have e (z : ℂ) : {i // α i = z} ≃ {i // γ i = z} := Fintype.equivOfCardEq <| by
    have := congrArg (Multiset.count z) h
    simp only [Multiset.count_map, eq_comm (a := z)] at this
    simp only [Fintype.card_subtype]
    exact this
  rw [← show γ ∘ Equiv.ofFiberEquiv e = α from funext (Equiv.ofFiberEquiv_map e), LocalHarmonicAnalysis.Sph.dominantSchur, LocalHarmonicAnalysis.Sph.dominantSchur, SymplecticTransfer.PolynomialSectionFamilies.schur_perm]

theorem Bridges.modulus_ext (le : k ≤ n) (v : Place K) (μ : Fin k → ℤ) :
    exp ((n - k) / 2 * ((∑ i, μ i : ℤ) * log (RamanujanSelberg.q v))) * SymplecticTransfer.δnh v (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n μ) = SymplecticTransfer.δnh v μ := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [SymplecticTransfer.δnh, show SymplecticTransfer.qv v = RamanujanSelberg.q v from rfl, rpow_def_of_pos (Hecke.q_pos v), ← exp_sum, ← exp_add, Fin.sum_univ_add]
  simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Bridges.IsVector.restricted_single {le : k ≤ n} {N φ f W} (h : IsVector le N τ φ f W) (pos : 0 < N) {v : Place K}
    (hv : ¬Divides v N) (μ : Fin k → ℤ) {g : G K k} (hg : component v g = 1) :
    restricted le φ (single v (SymplecticTransfer.tμ k v μ) * g) = SymplecticTransfer.δnh v μ * LocalHarmonicAnalysis.Sph.dominantSchur (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n μ) (τ v) * restricted le φ g := by
  obtain ⟨α, hα, cs⟩ := h.spherical v hv
  have loc := shintani_formula_emb cs le (unitriangular_iff_mem_unipotent.2 (one_mem _)) (one_mem _) μ
  rw [one_mul, mul_one, superdiagonalSum_eq_superSum, superSum_one, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, schurPolynomial_congr hα] at loc
  have prod (x) : ∏ᶠ w, W w (emb le (component w (g * single v x))) = W v (emb le x) * ∏ᶠ w, W w (emb le (component w g)) := by
    rw [← mul_finprod_cond_ne v (h.finite pos _), ← mul_finprod_cond_ne v (h.finite pos g)]
    simp +contextual [hg, h.one, Hecke.component_single, Hecke.component_single_ne]
  rw [(Hecke.commute_single hg _).eq, restricted, restricted, h.eq, h.eq, prod, loc, fst_modelTransfer_mul (Hecke.infinite_single _),
    degree_mul, Hecke.degree_single, ← Hecke.torusAt_eq, Hecke.order_torusAt, ← modulus_ext le v μ, mul_add, exp_add]
  simp only [Complex.ofReal_mul]
  ring

theorem Bridges.IsVector.isSpherical {le : k ≤ n} {N φ f W} (h : IsVector le N τ φ f W) :
    Hecke.IsSpherical N (restricted le φ) := fun v hv κ hκ g => by
  have (w : Place K) : W w (emb le (component w (g * single v κ))) = W w (emb le (component w g)) := by
    rw [map_mul (component w)]
    rcases eq_or_ne w v with rfl | ne
    · rw [Hecke.component_single, h.fixed hv (mem_integralGLSubgroup_iff.2 hκ)]
    · rw [Hecke.component_single_ne ne, mul_one]
  simp only [restricted, h.eq, this, fst_modelTransfer_mul (Hecke.infinite_single _), degree_mul, Hecke.degree_single,
    (Hecke.mem_maximalCompact_iff_order_eq_zero.1 hκ).2, Int.cast_zero, zero_mul, add_zero]

theorem Bridges.IsVector.seed_eq {le : k ≤ n} {N φ f W} (h : IsVector le N τ φ f W) (pos : 0 < N) {g : G K k}
    (hg : g ∈ Hecke.unitsOff K k N) : seed le φ g = restricted le φ g := by
  by_cases ne : restricted le φ g = 0
  · simp [seed, ne]
  refine if_pos fun v => ?_
  by_cases hv : Divides v N
  · obtain ⟨u, hu, κ, hκ, e⟩ := h.support v hv _ ((h.factors_ne_zero pos ne).2 v)
    rw [e, Hecke.order_mul, order_eq_zero_of_unitriangular hu, order_of_mem hκ, add_zero]
  · exact (Hecke.mem_maximalCompact_iff_order_eq_zero.1 (hg v hv)).2

theorem Bridges.IsVector.lower_seed {N φ f W} (lt : k < n) (h : IsVector lt.le N τ φ f W) (pos : 0 < N)
    (disc : (discr K).natAbs ∣ N) : lower (off N τ) (seed lt.le φ) = restricted lt.le φ := by
  obtain ⟨e, level⟩ := (h.eventually_level pos).exists
  have unit : Hecke.HasCells N (0 : Place K → Fin n → ℂ) (seed lt.le φ) := Hecke.hasCells_of_support h.isWhittaker_seed
    (Hecke.isSpherical_of_level fun u hu d => level u hu (Hecke.displacement_eq_zero.1 d)).of_pow
    fun g ne => (h.seed_support pos lt ne).imp fun _ k => Hecke.mem_unitsOff_of_hasLevel k.1
  refine unit.lower_eq_of (Hecke.omits_off N τ) disc
    ⟨h.isSpherical, fun _ _ _ => Hecke.left_of_isWhittaker h.isWhittaker_restricted, fun v hv μ g hg => ?_⟩ fun _ => h.seed_eq pos
  rw [Hecke.torusAt_eq, h.restricted_single pos hv μ hg, Hecke.delta_eq, Hecke.schurPolynomial_extend_eq_schur lt, off, if_neg hv]

theorem IsCuspidal.smallNearSeries (h : IsCuspidal τ) (lt : k < n) (θ : ℝ) : SmallNearSeries τ k θ := by
  obtain ⟨N, ⟨φ, f, W, vec⟩, two, disc⟩ := ((eventually_exists_vector h lt).and
    ((eventually_ge_nat 2).and (eventually_dvd (Int.natAbs_pos.2 (discr_ne_zero K))))).exists
  have restore := vec.lower_seed lt (by omega) disc
  obtain ⟨d, d0, nd⟩ : ∃ d : ℕ, 0 < d ∧ RankinSelbergTheory.nd K (Fin n) = d :=
    ⟨n * AutomorphicRepresentationsGL.dK K, Nat.mul_pos (by omega) (by exact_mod_cast AutomorphicRepresentationsGL.dK_pos (K := K)), by simp [RankinSelbergTheory.nd]⟩
  refine ⟨4 * d, fun B m _ => ⟨N, two, disc, ?_⟩⟩
  obtain ⟨c, hc⟩ := vec.exists_isSeed two lt m
  obtain ⟨C, C0, hC⟩ := exists_norm_series_le vec.smooth lt (2 * d * (B + n + 1))
  filter_upwards [hc, (tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (x := N) (mod_cast two))).eventually_ge_atTop
    (‖c‖ * C)] with e isSeed large
  refine ⟨_, isSeed, fun u g M hM norm den small high _ _ => ?_⟩
  have eq : series (lower (off N τ) fun g => c * seed lt.le φ g) u g =
      c * exp ((n - k) / 2 * degree g) * series (fun g => coeff 1 φ (emb lt.le g)) u g := by
    simp only [series, Hecke.lower_const_mul, restore, restricted, degree_mul, degree_rat, zero_add, mul_assoc,
      tsum_mul_left]
  have deg : 0 ≤ degree g := le_trans (by positivity) high
  have ratio : (exp (-degree g / RankinSelbergTheory.nd K (Fin n)) * (M * M)) ^ (2 * d * (B + n + 1)) ≤ exp (-degree g) ^ (B + n + 1) := by
    rw [pow_mul]
    gcongr ?_ ^ _
    rw [nd, ← exp_log (x := M) (by positivity), ← exp_add, ← exp_add, ← exp_nat_mul, exp_le_exp]
    have : d * (-degree g / d) = -degree g := by field_simp
    push_cast at small ⊢
    linarith
  have const : ‖c‖ * C ≤ exp (degree g) := by linarith [add_one_le_exp (degree g)]
  rw [eq, norm_mul, norm_mul, Complex.norm_of_nonneg (exp_nonneg _)]
  grw [hC u g M hM norm den, ratio, mul_mul_mul_comm, const]
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  push_cast
  nlinarith [mul_nonneg n.cast_nonneg deg, mul_nonneg k.cast_nonneg deg]

end FontaineMazurTheory.Automorphy
