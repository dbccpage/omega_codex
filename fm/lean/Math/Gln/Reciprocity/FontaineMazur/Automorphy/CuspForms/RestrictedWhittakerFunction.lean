import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.KirillovVector
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Global

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (jG tG jG_tG_eq_self)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb emb_val upperLeftEmbedMatrix_apply)
open SymplecticTransfer (UniT IntegralGLSubgroup)
open FontaineMazurTheory.Automorphy.Hecke (infinite order ext_components)

namespace FontaineMazurTheory.Automorphy.Bridges

variable {K : Type} [Field K] [NumberField K] {n k N N' m : ℕ} {v : Place K} {τ : Place K → Fin n → ℂ} {M : ℝ}

theorem mem_integralGLSubgroup_iff {g : GL (Fin n) (v.adicCompletion K)} : g ∈ IntegralGLSubgroup v (Fin n) ↔ g ∈ RamanujanSelberg.KO v n :=
  SymplecticTransfer.mem_integralGLSubgroup.trans Hecke.mem_maximalCompact_iff_integral_inv.symm

theorem component_mem_integralGLSubgroup {u : G K n} (hu : HasLevel N u) (v : Place K) : component v u ∈ IntegralGLSubgroup v (Fin n) :=
  SymplecticTransfer.mem_integralGLSubgroup.2 ⟨hu.integral v, hu.inv v⟩

theorem at_sub_one (g : G K n) (i j : Fin n) : at_ v ((g.val - 1) i j) = ((component v g).val - 1) i j := by
  simp [component, one_apply]

theorem hasLevel_congr {g h : G K n} (hg : HasLevel N g) (eq : ∀ v, component v h = component v g) : HasLevel N h :=
  ⟨fun v i j => by rw [at_sub_one, eq, ← at_sub_one]; exact hg.le v i j,
    fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 ((eq v).symm ▸ component_mem_integralGLSubgroup hg v : component v h ∈ _)).2⟩

theorem order_eq_zero_of_unitriangular {u : GL (Fin n) (v.adicCompletion K)} (hu : UniT u) : order u = 0 := by
  have : u.val.det = 1 := by rw [← upper_val (unitriangular_iff_mem_unipotent.1 hu)]; exact det_upper _
  simp [order, this]

theorem order_of_mem {κ : GL (Fin n) (v.adicCompletion K)} (h : κ ∈ IntegralGLSubgroup v (Fin n)) : order κ = 0 :=
  (Hecke.mem_maximalCompact_iff_order_eq_zero.1 (mem_integralGLSubgroup_iff.1 h)).2

theorem order_iwasawa {u κ : GL (Fin n) (v.adicCompletion K)} (hu : UniT u) (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) (μ : Fin n → ℤ) :
    order (u * SymplecticTransfer.tμ n v μ * κ) = ∑ i, μ i := by
  rw [Hecke.order_mul, Hecke.order_mul, order_eq_zero_of_unitriangular hu, order_of_mem hκ, ← Hecke.torusAt_eq, Hecke.order_torusAt,
    zero_add, add_zero]

theorem oscillation_of_level {F : G K n → ℂ} (hF : HasOscillation N m M F) (le : N ≤ N')
    (fix : ∀ u, HasLevel N' u → infinite u = 1 → ∀ g, F (g * u) = F g) : HasOscillation N' m M F := by
  induction m generalizing F M with
  | zero => exact hF
  | succ m ih =>
    refine ⟨hF.1, fun u hu => ?_⟩
    obtain ⟨a, d, inf, fin⟩ : ∃ a : G K n, displacement a = displacement u ∧ infinite a = infinite u ∧ ∀ v, component v a = 1 :=
      ⟨jG ((tG u).1, 1), rfl, Units.ext rfl, fun v => map_one (GeneralLinearGroup.map (n := Fin n) (AutomorphicRepresentationsGL.ev v))⟩
    have step : N * displacement a ≤ N' * displacement u := by have := displacement_nonneg u; grw [d, le]
    refine (ih (hF.2 a ⟨hasLevel_congr (.one N) (by simp [fin]), step.trans hu.2⟩) fun y hy one g => ?_).congr (fun g => ?_)
      (mul_le_mul_of_nonneg_right step hF.nonneg)
    · rw [mul_assoc, show y * a = a * y from ext_components (by simp [one]) (by simp [fin]), ← mul_assoc, fix y hy one,
        fix y hy one]
    · rw [← fix (a⁻¹ * u) (hasLevel_congr hu.1 (by simp [fin])) (by simp [inf]) (g * a), mul_assoc, mul_inv_cancel_left]

theorem oscillation_coeff {φ : RankinSelbergTheory.G K n → ℂ} (cont : Continuous φ) (h : HasOscillation N m M fun g => φ (tG g)) : HasOscillation N m M (coeff k φ) := by
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) k).prob
  refine (HasOscillation.integral (μ := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K k).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K k)) (M := fun _ => M)
    (F := fun u g => φ (u.1.1 * tG g) * starRingEnd ℂ (psi K (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))) (.of_forall fun u => ?_) (integrable_const M)
    fun g => Continuous.aestronglyMeasurable ?_).mono (by rw [integral_const, probReal_univ, one_smul])
  · exact ((h.left (LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH u.1)).const_mul (starRingEnd ℂ (psi K (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)))).congr
      (fun g => by rw [modelTransfer_mul]; exact mul_comm ..) (by rw [Complex.norm_conj, norm_psi, one_mul])
  · exact (cont.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const)).mul
      (Complex.continuous_conj.comp (continuous_psi.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)))

theorem oscillation_comp_emb {F : G K n → ℂ} (h : HasOscillation N m M F) (le : k ≤ n) : HasOscillation N m M fun g => F (emb le g) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  refine (h.levi_left 1).congr (fun g => congrArg F (Units.ext (Matrix.ext fun i j => ?_))) le_rfl
  rw [val_levi, emb_val, upperLeftEmbedMatrix_apply]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [one_apply, Fin.ext_iff] <;> omega

theorem exists_upper (g : G K k) {u : RankinSelbergTheory.ArchimedeanGL₃ K k} (hu : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u)
    (h : ∀ v, ∃ y, UniT y ∧ ∃ κ ∈ IntegralGLSubgroup v (Fin k), component v g = y * κ) :
    ∃ x r, (tG (upper x)).1 = u ∧ HasLevel 1 r ∧ g = upper x * r := by
  choose y hy κ hκ eq using h
  have int (i j) : ∀ᶠ v in cofinite, (y v).val i j ∈ v.adicCompletionIntegers K := by
    filter_upwards [Hecke.eventually_component_mem g] with v hv
    rw [eq, mul_mem_cancel_right (mem_integralGLSubgroup_iff.1 (hκ v))] at hv
    obtain ⟨z, hz⟩ := hv
    rw [← hz]
    exact (z.val i j).2
  let x (i j : Fin k) : Adele K := ((fun w => (u.1 w).val i j, fun w => (u.2 w).val i j), ⟨fun v => (y v).val i j, int i j⟩)
  have mem (v) : component v ((upper x)⁻¹ * g) ∈ IntegralGLSubgroup v (Fin k) := by
    rw [map_mul, map_inv, eq, show component v (upper x) = y v from (map_upper _ x).trans (upper_val (unitriangular_iff_mem_unipotent.1 (hy v))),
      inv_mul_cancel_left]
    exact hκ v
  exact ⟨x, (upper x)⁻¹ * g, Prod.ext (funext fun w => (map_upper _ x).trans (upper_val (unitriangular_iff_mem_unipotent.1 (hu.1 w))))
    (funext fun w => (map_upper _ x).trans (upper_val (unitriangular_iff_mem_unipotent.1 (hu.2 w)))),
    hasLevel_one_iff.2 ⟨fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (mem v)).1, fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (mem v)).2⟩, (mul_inv_cancel_left ..).symm⟩

theorem antitone_ext_iff (lt : k < n) {μ : Fin k → ℤ} : Antitone (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n μ) ↔ Antitone μ ∧ 0 ≤ μ := by
  refine ⟨fun h => ⟨fun i j l => ?_, fun i => ?_⟩, fun h i j l => ?_⟩
  · simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext] using h (a := i.castLE lt.le) (b := j.castLE lt.le) l
  · simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext] using h (a := i.castLE lt.le) (b := ⟨k, lt⟩) i.2.le
  · simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
    split_ifs
    exacts [h.1 l, by omega, h.2 _, le_rfl]

theorem shintani_formula_emb {ψ α} {W : GL (Fin n) (v.adicCompletion K) → ℂ} (h : SymplecticTransfer.IsCasselmanShalika ψ α W) (le : k ≤ n) {u κ} (hu : UniT u)
    (hκ : κ ∈ IntegralGLSubgroup v (Fin k)) (μ : Fin k → ℤ) :
    W (emb le (u * SymplecticTransfer.tμ k v μ * κ)) = ψ (SymplecticTransfer.supA u.val) * (SymplecticTransfer.δnh v (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n μ) * LocalHarmonicAnalysis.Sph.dominantSchur (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n μ) α) := by
  rw [map_mul, map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_t, h _ _ _ (emb_mem_integralGLSubgroup le hκ) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni le hu), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup, LocalHarmonicAnalysis.Sph.dominantSchur]
  split_ifs <;> simp

def restricted (le : k ≤ n) (φ : RankinSelbergTheory.G K n → ℂ) (g : G K k) : ℂ := Real.exp ((n - k) / 2 * degree g) * coeff 1 φ (emb le g)

open Classical in
def seed (le : k ≤ n) (φ : RankinSelbergTheory.G K n → ℂ) (g : G K k) : ℂ := if ∀ v, order (component v g) = 0 then restricted le φ g else 0

theorem order_mul_level {u : G K k} (hu : HasLevel N u) (g : G K k) : order (component v (g * u)) = order (component v g) := by
  rw [map_mul, Hecke.order_mul, order_of_mem (component_mem_integralGLSubgroup hu v), add_zero]

theorem fst_modelTransfer_mul {u : G K k} (hu : infinite u = 1) (g : G K k) : (tG (g * u)).1 = (tG g).1 := by
  have e : infinite (g * u) = infinite g := by simp [hu]
  ext w i j
  exacts [congrArg (fun y : GL (Fin k) (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) => (y.val i j).1 w) e,
    congrArg (fun y : GL (Fin k) (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) => (y.val i j).2 w) e]

namespace IsVector

variable {le : k ≤ n} {φ : RankinSelbergTheory.G K n → ℂ} {f : RankinSelbergTheory.ArchimedeanGL₃ K k → ℂ} {W : ∀ v : Place K, GL (Fin n) (v.adicCompletion K) → ℂ}
  (h : IsVector le N τ φ f W)
include h

theorem fixed (hv : ¬Divides v N) {κ} (hκ : κ ∈ IntegralGLSubgroup v (Fin k)) (g) : W v (emb le (g * κ)) = W v (emb le g) := by
  obtain ⟨α, -, cs⟩ := h.spherical v hv
  rw [map_mul, RankinSelbergTheory.cs_K cs (emb_mem_integralGLSubgroup le hκ)]

theorem finite (pos : 0 < N) (g : G K k) : (Function.mulSupport fun v => W v (emb le (component v g))).Finite :=
  eventually_cofinite.1 <| ((eventually_not_divides pos).and (Hecke.eventually_component_mem g)).mono fun v hv => by
    simpa [h.one] using h.fixed hv.1 (mem_integralGLSubgroup_iff.2 hv.2) 1

theorem factors_ne_zero (pos : 0 < N) {g : G K k} (ne : restricted le φ g ≠ 0) :
    f (tG g).1 ≠ 0 ∧ ∀ v, W v (emb le (component v g)) ≠ 0 := by
  rw [restricted, h.eq, mul_ne_zero_iff, mul_ne_zero_iff] at ne
  exact ⟨ne.2.1, fun v zero => ne.2.2 (finprod_eq_zero _ v zero (h.finite pos g))⟩

theorem isWhittaker_restricted : IsWhittaker (restricted le φ) := fun x g => by
  simp only [restricted, isWhittaker_coeff h.smooth.toAu le x g, degree_mul, degree_upper, zero_add]
  ring

theorem isWhittaker_seed : IsWhittaker (seed le φ) := fun x g => by
  classical
  have (v : Place K) : order (component v (upper x)) = 0 := order_eq_zero_of_unitriangular (unitriangular_iff_mem_unipotent.2 (map_mem_unipotent _ (upper_mem x)))
  simp only [seed, h.isWhittaker_restricted x g, map_mul, Hecke.order_mul, this, zero_add, mul_ite, mul_zero]

theorem seed_one : seed le φ 1 = 1 := by
  rw [seed, restricted, h.eq]
  simp [modelTransfer_one, h.one, h.arch_one]

theorem seed_support (pos : 0 < N) (lt : k < n) {g : G K k} (ne : seed le φ g ≠ 0) :
    ∃ x, HasLevel 1 (upper x * g) ∧ displacement (upper x * g) ≤ 1 / 2 := by
  classical
  obtain ⟨zero, ne⟩ := ite_ne_right_iff.1 ne
  obtain ⟨arch, fin⟩ := h.factors_ne_zero pos ne
  obtain ⟨u, ρ, hu, small, e⟩ := h.arch_support _ arch
  obtain ⟨x, r, rfl, level, rfl⟩ := exists_upper g hu fun v => by
    by_cases hv : Divides v N
    · exact h.support v hv _ (fin v)
    obtain ⟨α, -, cs⟩ := h.spherical v hv
    obtain ⟨y, μ, κ, hκ, hy, eq⟩ := SymplecticTransfer.iwasawa_GL (component v g)
    have anti : Antitone (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n μ) := by_contra fun k => fin v <| by
      rw [eq, shintani_formula_emb cs le hy hκ, LocalHarmonicAnalysis.Sph.dominantSchur, if_neg k, mul_zero, mul_zero]
    obtain rfl : μ = 0 := (Fintype.sum_eq_zero_iff_of_nonneg ((antitone_ext_iff lt).1 anti).2).1
      (by rw [← order_iwasawa hy hκ, ← eq, zero])
    exact ⟨y, hy, κ, hκ, by rw [eq, SymplecticTransfer.tμ_zero, mul_one]⟩
  obtain ⟨x', hx'⟩ := mem_unipotent_iff_exists.1 (inv_mem (upper_mem x))
  rw [modelTransfer_mul, Prod.fst_mul, mul_right_inj] at e
  subst e
  exact ⟨x', by rw [hx', inv_mul_cancel_left]; exact ⟨level, small⟩⟩

theorem eventually_level (pos : 0 < N) :
    ∀ᶠ e : ℕ in atTop, ∀ u, HasLevel (N ^ e) u → infinite u = 1 → ∀ g, seed le φ (g * u) = seed le φ g := by
  classical
  choose j hj using h.level
  filter_upwards [(eventually_cofinite.1 (eventually_not_divides (K := K) pos)).eventually_all.2 fun v hv =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_natCast_lt_one_iff.2 (not_not.1 hv))).eventually_le_const
      (pow_pos (inv_pos.2 (Hecke.q_pos v)) (j v))] with e he u hu one g
  have (v : Place K) : W v (emb le (component v (g * u))) = W v (emb le (component v g)) := by
    rw [map_mul (component v)]
    by_cases hv : Divides v N
    · refine hj v _ (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.2 ⟨component_mem_integralGLSubgroup hu v, fun a b => ?_⟩) _
      refine le_trans ?_ (he v (not_not.2 hv))
      rw [← at_sub_one, ← norm_pow, ← Nat.cast_pow]
      exact hu.le v a b
    · exact h.fixed hv (component_mem_integralGLSubgroup hu v) _
  simp only [seed, restricted, h.eq, this, order_mul_level hu, fst_modelTransfer_mul one, degree_mul,
    hu.degree_eq (Hecke.displacement_eq_zero.2 one), add_zero]

theorem exists_abs_degree_le (pos : 0 < N) (lt : k < n) : ∃ R > 0, ∀ g, seed le φ g ≠ 0 → |degree g| ≤ R := by
  obtain ⟨R, R0, hR⟩ := ((isCompact_ball (K := K) (n := k) two_pos).image continuous_degree).isBounded.exists_pos_norm_le
  refine ⟨R, R0, fun g ne => ?_⟩
  obtain ⟨x, level, small⟩ := h.seed_support pos lt ne
  simpa only [degree_mul, degree_upper, zero_add, Real.norm_eq_abs] using hR _ ⟨_, level.mem_ball small le_rfl, rfl⟩

theorem exists_hasOscillation_restricted (pos : 0 < N) (lt : k < n) (m : ℕ) : ∃ N' M, HasOscillation N' m M (seed le φ) := by
  classical
  obtain ⟨R, R0, hR⟩ := h.exists_abs_degree_le pos lt
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, R0, lt_add_one R⟩
  have test : Weil.IsTest fun t => b t * Real.exp (-((n - k) / 2 * t)) :=
    ⟨b.contDiff.mul (by fun_prop), b.hasCompactSupport.mul_right⟩
  obtain ⟨A, hA⟩ := test.2.exists_bound_of_continuous test.1.continuous
  obtain ⟨B, osc⟩ := Bridges.exists_eventually_hasOscillation h.smooth m
  obtain ⟨N', osc, weight⟩ := (osc.and (divisible_le_atTop
    (eventually_oscillation_test (K := K) (n := k) test (lt_max_of_lt_right one_pos) (fun t => le_max_of_le_left (hA t)) m))).exists
  have cell : HasOscillation N' m 1 fun g : G K k => if ∀ v, order (component v g) = 0 then 1 else 0 :=
    .of_invariant (fun g => by split_ifs <;> simp) fun u hu g => by simp only [order_mul_level hu.1]
  refine ⟨N', _, (cell.mul ((weight 0).mul (oscillation_comp_emb (oscillation_coeff (k := 1) h.smooth.cont osc) le))).congr (fun g => ?_) le_rfl⟩
  have : seed le φ g = b (-degree g) * seed le φ g := by
    by_cases ne : seed le φ g = 0
    · simp [ne]
    · rw [b.one_of_mem_closedBall (by simpa using hR g ne)]; simp
  rw [this, seed, restricted]
  split_ifs <;> simp [mul_assoc]

theorem exists_isSeed (hN : 2 ≤ N) (lt : k < n) (m : ℕ) :
    ∃ c : ℂ, ∀ᶠ e : ℕ in atTop, IsSeed (N ^ e) m fun g => c * seed le φ g := by
  have pos : 0 < N := by omega
  obtain ⟨N', M, osc⟩ := h.exists_hasOscillation_restricted pos lt m
  have M0 : 0 < M := one_pos.trans_le (by simpa [h.seed_one] using osc.norm_le 1)
  refine ⟨(M : ℂ)⁻¹, ?_⟩
  filter_upwards [h.eventually_level pos, (tendsto_pow_atTop_atTop_of_one_lt (r := N) hN).eventually
    ((eventually_ge_atTop N').and ((eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop M)))]
    with e level large
  refine ⟨fun x g => by simp only [h.isWhittaker_seed x g]; ring, (oscillation_of_level osc large.1 level).normalize,
    fun g ne => (h.seed_support pos lt (right_ne_zero_of_mul ne)).imp fun _ k => k.1.mem_ball k.2 large.2.1, ?_⟩
  rw [h.seed_one, mul_one, norm_inv, Complex.norm_of_nonneg M0.le]
  exact (one_le_div M0).2 large.2.2

end IsVector

end FontaineMazurTheory.Automorphy.Bridges
