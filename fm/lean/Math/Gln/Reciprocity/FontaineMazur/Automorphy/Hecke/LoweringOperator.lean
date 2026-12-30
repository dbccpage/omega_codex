import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.SphericalWhittaker
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Unipotent
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree

noncomputable section

open NumberField Filter
open Science.SphericalFunctions (upperUnipotent twoRho torus_zero)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Hecke

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k N : ℕ} {a : Place K → Fin k → ℂ} {w W W' : G K n → ℂ} {g y : G K n}

open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.StrongMultiplicityOne₂ in
theorem unram (d : (discr K).natAbs ∣ N) (hv : ¬Divides v N) : Unram v (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) := by
  refine ⟨psi_triv v, ?_⟩
  by_contra! h
  obtain ⟨q, hq⟩ := exists_ap v (unif v).val⁻¹
  have big : ‖(unif v).val⁻¹‖ = RamanujanSelberg.q v := by rw [norm_inv, norm_unif, inv_inv]
  have e : ‖toV v q‖ = RamanujanSelberg.q v := by
    have lt := (hq.1.trans_lt (one_lt_q v)).trans_eq big.symm
    rw [← sub_add_cancel (toV v q) (unif v).val⁻¹, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, max_eq_right lt.le, big]
  have mem : q ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) := Submodule.mem_traceDual.2 fun b hb => by
    obtain ⟨b, rfl⟩ := Submodule.mem_one.1 hb
    refine (LocalHarmonicAnalysis.WeilRepresentationPresentation.eT_eq_one (q := q * b)).1 ?_ |>.imp fun m hm => hm.symm
    rw [← neg_neg (q * b), ← psi_eq (v := v) (x := toV v (-(q * b))) ⟨by simp, fun w hw => by
      simpa using mul_le_one₀ (hq.2 w hw) (norm_nonneg _) (norm_toCompletion_integer_le_one b)⟩]
    refine h _ ?_
    rw [map_neg, norm_neg, map_mul, norm_mul, e]
    exact mul_le_of_le_one_right (q_pos v).le (norm_toCompletion_integer_le_one b)
  have int := isIntegral_discr_mul_of_mem_traceDual (b := integralBasis K) 1
    (fun i => by rw [integralBasis_apply]; exact RingOfIntegers.isIntegral_coe _) (Submodule.one_le.1 le_rfl) mem
  rw [← coe_discr, Int.cast_smul_eq_zsmul, zsmul_one] at int
  have le : ‖toV v (discr K * q)‖ ≤ 1 := norm_toCompletion_integer_le_one (⟨_, int⟩ : 𝓞 K)
  rw [map_mul, norm_mul, map_intCast, ← norm_natAbs, norm_natCast_eq_one_iff.2 (mt (divides_of_dvd · d) hv), e, one_mul] at le
  exact (one_lt_q v).not_ge le

theorem mem_upperUnipotent_iff {u : Local v n} : u ∈ upperUnipotent _ n ↔ u ∈ unipotent n _ := by
  simp only [mem_upperUnipotent, mem_unipotent, SymplecticTransfer.UniT, Matrix.one_apply]

theorem component_upper (x : Fin n → Fin n → Adele K) : component v (upper x) ∈ upperUnipotent _ n :=
  mem_upperUnipotent_iff.2 (map_mem_unipotent _ (upper_mem x))

theorem exists_upper_eq {u : Local v n} (hu : u ∈ upperUnipotent _ n) :
    ∃ x, upper x = single v u ∧ psi K (superSum x) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (superSum u.val) := by
  let ι : v.adicCompletion K →+ Adele K := .mk' (fun y => (0, AutomorphicRepresentationsGL.upd v 0 y)) fun _ _ =>
    Prod.ext (add_zero _).symm <| AutomorphicRepresentationsGL.ext_ev fun w => by rcases eq_or_ne w v with rfl | ne <;> simp [AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.ev_update_ne, *]
  refine ⟨fun i j => ι (u.val i j), ext_components ?_ fun w => ?_, ?_⟩
  · rw [infinite_single, infinite, map_upper, ← upper_zero]; rfl
  · rcases eq_or_ne w v with rfl | ne
    · rw [component_single, component, map_upper]
      exact (upper_congr fun _ _ _ => AutomorphicRepresentationsGL.ev_update_self ..).trans (upper_val (mem_upperUnipotent_iff.1 hu))
    · rw [component_single_ne ne, component, map_upper, ← upper_zero]; exact upper_congr fun _ _ _ => AutomorphicRepresentationsGL.ev_update_ne ne 0 _
  rw [show superSum (fun i j => ι (u.val i j)) = ι (superSum u.val) by simp [superSum, apply_ite ι]]
  simp [ι, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update, LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI]

theorem lower_congr (h : ∀ r ∈ away K n 1, (∀ v, a v = 0 → component v r = 1) → W (g * r) = W' (y * r)) : lower a W g = lower a W' y := by
  induction k generalizing g y with
  | zero => simpa [lower] using h 1 (one_mem _)
  | succ k ih =>
    have succ (F : G K n → ℂ) : lower a F = lowerBy (a · 0) (lower (fun v i => a v i.succ) F) := by simp [lower]
    rw [succ, succ]
    refine finsum_mem_congr rfl fun r hr => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ih fun r' hr' one => ?_)
    obtain ⟨e, he⟩ := mem_cosets.1 hr
    have sh := shell_of_mem_cosetsOf he
    have ord (v : Place K) : (detOrder v r).toNat = e v := by simp [detOrder_eq, (sh.2 v).1.2]
    simp only [cosetWeight, ord] at ne
    rw [finprod_eq_prod_of_mulSupport_subset (s := e.support) _ (Function.mulSupport_subset_iff'.2 (by simp +contextual))] at ne
    rw [mul_assoc, mul_assoc]
    refine h _ (mul_mem (dual_mem_away (away_of_mem_shell sh fun v h => (v.isPrime.one_notMem (by simpa [Divides] using h)).elim)) hr')
      fun v hv => ?_
    simp [one v (congrArg (· ∘ Fin.succ) hv),
      (sh.2 v).2 (not_imp_comm.1 (power_eq_zero (b := (a · 0)) (congrFun hv 0)) (right_ne_zero_of_mul ne))]

structure HasCells (N : ℕ) (a : Place K → Fin k → ℂ) (W : G K n → ℂ) : Prop where
  spherical : IsSpherical N W
  left : ∀ v, ¬Divides v N → ∀ u ∈ upperUnipotent _ n, ∀ g, W (single v u * g) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (superSum u.val) * W g
  torus : ∀ v, ¬Divides v N → ∀ μ y, component v y = 1 → W (single v (torusAt v μ) * y) = (root v ^ twoRho μ)⁻¹ * schur (a v) μ * W y

theorem left_of_isWhittaker (h : IsWhittaker W) {u : Local v n} (hu : u ∈ upperUnipotent _ n) (g : G K n) :
    W (single v u * g) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (superSum u.val) * W g := by
  obtain ⟨x, e, e'⟩ := exists_upper_eq hu
  rw [← e, h, e']

theorem hasCells_of_support (h : IsWhittaker w) (sph : IsSpherical N w) (supp : ∀ g, w g ≠ 0 → ∃ x, upper x * g ∈ unitsOff K n N) :
    HasCells N (0 : Place K → Fin k → ℂ) w := by
  refine ⟨sph, fun _ _ _ => left_of_isWhittaker h, fun v hv μ y one => ?_⟩
  rw [Pi.zero_apply, zero_schur]; split_ifs with z
  · simp [z, torus_zero]
  rw [mul_zero, zero_mul]; contrapose! z
  obtain ⟨x, hx⟩ := supp _ z
  simpa [one, exponent_left (component_upper x)] using exponent_of_mem (hx v hv)

theorem hasCells_of_isSeed {m : ℕ} (h : IsSeed N m w) (hm : 0 < m) : HasCells N (0 : Place K → Fin k → ℂ) w :=
  hasCells_of_support h.whittaker (isSpherical_of_oscillation h.osc hm) fun g ne => (h.support g ne).imp fun _ => mem_unitsOff_of_ball

namespace HasCells

theorem mono {M : ℕ} {a' : Place K → Fin k → ℂ} (h : HasCells N a W) (eq : ∀ v, ¬Divides v M → ¬Divides v N ∧ a v = a' v) : HasCells M a' W :=
  ⟨fun v hv => h.1 v (eq v hv).1, fun v hv => h.2 v (eq v hv).1, fun v hv => (eq v hv).2 ▸ h.3 v (eq v hv).1⟩

theorem of_pow {c : ℕ} (h : HasCells (N ^ c) a W) : HasCells N a W := h.mono fun _ hv => ⟨mt divides_of_pow hv, rfl⟩

theorem apply (h : HasCells N a W) (hv : ¬Divides v N) {u c : Local v n} (hu : u ∈ upperUnipotent _ n) (hc : c ∈ RamanujanSelberg.KO v n) (μ)
    (one : component v y = 1) : W (single v (u * torusAt v μ * c) * y) =
      LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (superSum u.val) * ((root v ^ twoRho μ)⁻¹ * schur (a v) μ * W y) := by
  rw [map_mul, (commute_single one c).right_comm, h.1 v hv c hc, map_mul, mul_assoc, h.2 v hv u hu, h.3 v hv μ y one]

theorem norm_apply (h : HasCells N a W) (hv : ¬Divides v N) (x : Local v n) (one : component v y = 1) :
    ‖W (single v x * y)‖ = ‖(root v ^ twoRho (exponent x))⁻¹‖ * ‖schur (a v) (exponent x)‖ * ‖W y‖ := by
  obtain ⟨μ, u, hu, c, hc, rfl⟩ := exists_iwasawa x
  simp only [h.apply hv hu hc μ one, exponent_eq hu hc, norm_mul, Circle.norm_coe, one_mul]

theorem schur_ne_zero (h : HasCells N a W) (ne : W g ≠ 0) (hv : ¬Divides v N) : schur (a v) (exponent (component v g)) ≠ 0 := by
  obtain ⟨x, y, one, rfl⟩ := exists_single_mul v g
  rw [← norm_ne_zero_iff, h.norm_apply hv x one] at ne
  simpa [one] using right_ne_zero_of_mul (left_ne_zero_of_mul ne)

theorem detOrder_nonneg (h : HasCells N a W) (ne : W g ≠ 0) (hv : ¬Divides v N) : 0 ≤ detOrder v g := by
  rw [detOrder_eq, order_eq_sum]; exact Finset.sum_nonneg fun i _ => nonneg_of_schur_ne_zero (h.schur_ne_zero ne hv) i

theorem order_eq_zero (h : HasCells N a W) (ne : W g ≠ 0) (hv : ¬Divides v N) (z : a v = 0) : order (component v g) = 0 := by
  have := h.schur_ne_zero ne hv
  rw [z, zero_schur] at this
  simp [order_eq_sum, (ite_ne_right_iff.1 this).1]

theorem ext (h : HasCells N a W) (h' : HasCells N a W') (eq : ∀ g ∈ unitsOff K n N, W g = W' g) : W = W' := funext fun g => by
  refine places_induction (P := fun g => W g = W' g) (fun v x => ¬Divides v N → x ∈ RamanujanSelberg.KO v n) (fun _ _ => one_mem _) eq
    (fun v x y no one ih => ?_) ((eventually_component_mem g).mono fun _ h _ => h)
  obtain ⟨μ, u, hu, c, hc, rfl⟩ := exists_iwasawa x
  have hv := (Classical.not_imp.1 no).1
  simp only [h.apply hv hu hc μ one, h'.apply hv hu hc μ one, ih]

variable (h : HasCells N (0 : Place K → Fin k → ℂ) w) (ha : Omits N a)
include h ha

private theorem localise (g : G K n) : ∃ D w', DegreeGE D w' ∧ HasCells N (0 : Place K → Fin k → ℂ) w' ∧ w g = w' g ∧
    ∀ r ∈ away K n N, lower a w (g * r) = lower a w' (g * r) := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ r ∈ away K n N, w (g * r) ≠ 0 → D ≤ degree (g * r) := by
    by_cases ex : ∃ r ∈ away K n N, w (g * r) ≠ 0
    swap; exact ⟨0, fun r hr ne => (ex ⟨r, hr, ne⟩).elim⟩
    obtain ⟨s, hs, ne⟩ := ex
    refine ⟨degree (g * s), fun r hr ne' => ?_⟩
    have mem := mul_mem (inv_mem hs) hr
    rw [show g * r = g * s * (s⁻¹ * r) by group, degree_mul (g * s), degree_eq_sum mem.1 (s := ∅) fun v _ => ?_]
    · simp
    by_cases hv : Divides v N
    · rw [mem.2.1 v hv, order_one]
    have h1 := h.order_eq_zero ne hv rfl; have h2 := h.order_eq_zero ne' hv rfl
    simp only [map_mul, map_inv, order_mul, order_inv] at h1 h2 ⊢; omega
  have eq (r) (hr : r ∈ away K n N) : w (g * r) = if D ≤ degree (g * r) then w (g * r) else 0 :=
    (ite_eq_left_iff.2 fun no => (not_imp_comm.1 (hD r hr) no).symm).symm
  refine ⟨D, fun y => if D ≤ degree y then w y else 0, fun y ne => (ite_ne_right_iff.1 ne).1,
    ⟨fun v hv c hc y => ?_, fun v hv u hu y => ?_, fun v hv μ y one => ?_⟩, by simpa only [mul_one] using eq 1 (one_mem _),
    fun r hr => lower_congr fun s hs one => ?_⟩
  · simp [degree_mul, degree_single, (mem_maximalCompact_iff_order_eq_zero.1 hc).2, h.1 v hv c hc]
  · simp [degree_mul, degree_single, order_of_unipotent hu, h.2 v hv u hu]
  · rw [h.3 v hv μ y one]; by_cases z : μ = 0 <;> simp [z, zero_schur, torus_zero]
  · rw [mul_assoc]; exact eq _ (mul_mem hr ⟨hs.1, fun v hv => one v (ha v hv), hs.2.2⟩)

theorem detOrder_of_graded {e} (ne : act (push dual (graded n a e)) w g ≠ 0) (v : Place K) :
    (e v : ℤ) = if Divides v N then 0 else detOrder v g := by
  split_ifs with hv
  · contrapose! ne; simp [graded_eq_zero (ha v hv) (mod_cast ne : e v ≠ 0)]
  rw [act_push] at ne
  obtain ⟨r, hr, ne⟩ := (exists_hasMass_graded n a e).choose_spec.exists_ne_zero ne
  have := h.order_eq_zero ne hv rfl
  simp only [one_mul, map_mul, order_mul, component_dual, order_dual, (hr.2 v).1.2] at this
  rw [detOrder_eq]; omega

theorem lower_eq_graded {D : ℝ} (hD : DegreeGE D w) {e : Place K →₀ ℕ} (he : ∀ v, (e v : ℤ) = if Divides v N then 0 else detOrder v g) :
    lower a w g = act (push dual (graded n a e)) w g :=
  (hasSum_lower hD a g).unique <| hasSum_single e fun _ => not_imp_comm.1 fun ne =>
    Finsupp.ext fun v => Nat.cast_injective ((h.detOrder_of_graded ha ne v).trans (he v).symm)

theorem lower_eq_self (hg : ∀ v, ¬Divides v N → detOrder v g = 0) : lower a w g = w g := by
  obtain ⟨D, w', hD, h', e, eq⟩ := localise h ha g
  rw [e, ← mul_one g, eq 1 (one_mem _), mul_one, h'.lower_eq_graded ha hD (e := 0) fun v => by simp +contextual [hg]]
  simp

protected theorem lower (d : (discr K).natAbs ∣ N) : HasCells N a (lower a w) := by
  have left {w} (h : HasCells N (0 : Place K → Fin k → ℂ) w) (v hv u hu) (g : G K n) :=
    (lower_left a w _ g).trans ((congrArg (lower a · g) (funext (h.2 v hv u hu))).trans (lower_const_mul ..))
  refine ⟨fun v hv c hc y => ?_, left h, fun v hv μ y one => ?_⟩ <;> obtain ⟨D, w', hD, h', -, eq⟩ := localise h ha y <;>
    have eq1 : lower a w y = lower a w' y := (by simpa only [mul_one] using eq 1 (one_mem _))
  · rw [eq _ (single_mem_away hv c), h'.1.lower ha hD v hv c hc, eq1]
  rw [(commute_single one _).eq, eq _ (single_mem_away hv _), eq1]
  have wh : IsWhittakerAt fun x => lower a w' (y * single v x) := ⟨(h'.1.lower ha hD).fixed hv y, fun u hu x => by
    rw [map_mul, ← (commute_single one u).left_comm, left h' v hv u hu]⟩
  obtain ⟨B, hB⟩ := exists_nat_gt ((degree y - D) / Real.log (RamanujanSelberg.q v))
  have ne (μ : Fin n → ℤ) := zpow_ne_zero (twoRho μ) (root_ne_zero v)
  have key := wh.profile_eq_schur (unram d hv) (D := B) (z := a v) (c := lower (Function.update a v 0) w' y) (fun μ lt => ?_) fun μ => ?_
  · have zero := key 0
    simp only [profile, twoRho_zero, zpow_zero, one_mul, torusAt, torus_zero, map_one, mul_one, schur_zero] at zero
    rw [zero, mul_assoc, ← key, profile, inv_mul_cancel_left₀ (ne μ)]
  · refine mul_eq_zero_of_right _ (not_imp_comm.1 (hD.lower a _) ?_)
    have : ((∑ i, μ i : ℤ) : ℝ) < -B := mod_cast lt
    rw [div_lt_iff₀ (log_q_pos v)] at hB
    rw [degree_mul, degree_single, order_torusAt, not_le]; nlinarith [log_q_pos v]
  have remove (g) : act (push dual (push (single v) (eulerFactor v n (a v)))) (lower a w') g = lower (Function.update a v 0) w' g := by
    simp only [lower_eq, act_dual, dual_dual, act_eulerFactor hv ha hD.dual h'.1.dual]
  rw [profile, ← act_push_mul, ← push_dual_single, remove, ← lower_const_mul, ← lower_const_mul]
  refine lower_congr fun r _ hr => ?_
  rw [← (commute_single one _).eq, mul_assoc, h'.3 v hv μ _ (by simp [one, hr v]), mul_assoc, mul_inv_cancel_left₀ (ne μ),
    Pi.zero_apply, zero_schur]

theorem lower_eq_of (d : (discr K).natAbs ∣ N) (hW : HasCells N a W) (eq : ∀ g ∈ unitsOff K n N, w g = W g) : lower a w = W :=
  (h.lower ha d).ext hW fun g hg => (h.lower_eq_self ha fun v hv => (detOrder_eq g).trans (mem_maximalCompact_iff_order_eq_zero.1 (hg v hv)).2).trans (eq g hg)

end HasCells

structure IsCellSum (z : Fin k → ℂ) (W : Local v n → ℂ) : Prop extends IsWhittakerAt W where
  torus : ∀ μ, W (torusAt v μ) = (root v ^ twoRho μ)⁻¹ * schur z μ

theorem IsCellSum.of_mem {z : Fin k → ℂ} {W : Local v n → ℂ} (h : IsCellSum z W) {c} (hc : c ∈ RamanujanSelberg.KO v n) : W c = 1 := by
  rw [← one_mul c, h.fixed c hc]; simpa [torus_zero] using h.torus 0

theorem isCellSum_of_isCasselmanShalika (lt : k < n) {z : Fin k → ℂ} {W : Local v n → ℂ}
    (h : SymplecticTransfer.IsCasselmanShalika (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) (fun i : Fin n => if h : i < k then z ⟨i, h⟩ else 0) W) : IsCellSum z W := by
  have val {u c : Local v n} (hu : u ∈ upperUnipotent _ n) (hc : c ∈ RamanujanSelberg.KO v n) (μ) :
      W (u * torusAt v μ * c) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (superSum u.val) * ((root v ^ twoRho μ)⁻¹ * schur z μ) := by
    rw [torusAt_eq, h u μ c (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.le hc) (mem_upperUnipotent.1 hu), superdiagonalSum_eq_superSum_matrix, ← delta_eq, ← sch_zero_padded_eq_schur lt, LocalHarmonicAnalysis.Sph.dominantSchur]
    split_ifs <;> simp
  refine ⟨⟨fun c' hc' x => ?_, fun u' hu' x => ?_⟩, fun μ => ?_⟩
  · obtain ⟨μ, u, hu, c, hc, rfl⟩ := exists_iwasawa x
    rw [mul_assoc _ c, val hu (mul_mem hc hc'), val hu hc]
  · obtain ⟨μ, u, hu, c, hc, rfl⟩ := exists_iwasawa x
    rw [← mul_assoc, ← mul_assoc, val (mul_mem hu' hu) hc, val hu hc,
      superSum_mul (mem_upperUnipotent_iff.1 hu') (mem_upperUnipotent_iff.1 hu), AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
  · simpa only [one_mul, mul_one, superSum_one, AddChar.map_zero_eq_one, Circle.coe_one] using val (one_mem _) (one_mem _) μ

variable {f : G K n → ℂ} {V V₀ : ∀ v : Place K, Local v n → ℂ}

theorem hasCells_finprod (hf : ∀ v, ¬Divides v N → ∀ x g, f (g * single v x) = f g) (h : ∀ v, ¬Divides v N → IsCellSum (a v) (V v)) :
    HasCells N a fun g => f g * ∏ᶠ v, if Divides v N then 1 else V v (component v g) := by
  have split (v) (hv : ¬Divides v N) (x) {y : G K n} (one : component v y = 1) :
      f (single v x * y) * (∏ᶠ w, if Divides w N then 1 else V w (component w (single v x * y))) =
        V v x * (f y * ∏ᶠ w, if Divides w N then 1 else V w (component w y)) := by
    rw [(commute_single one x).eq, hf v hv, mul_left_comm]
    refine congrArg _ (Eq.trans (finprod_congr fun w => ?_) ((finprod_mul_distrib (f := Pi.mulSingle v (V v x))
      ((Set.finite_singleton v).subset Pi.mulSupport_mulSingle_subset)
      (eventually_cofinite.1 ((eventually_component_mem y).mono fun w hw => ite_eq_left_iff.2 fun no => (h w no).of_mem hw))).trans ?_))
    · rcases eq_or_ne w v with rfl | ne
      · simp [hv, one, (h w hv).of_mem (one_mem _)]
      · simp [ne, component_single_ne]
    · rw [finprod_eq_single _ v fun w ne => Pi.mulSingle_eq_of_ne ne _, Pi.mulSingle_eq_same]
  refine ⟨fun v hv c hc g => ?_, fun v hv u hu g => ?_, fun v hv μ y one => by rw [split v hv _ one, (h v hv).torus]⟩ <;>
    obtain ⟨x, y, one, rfl⟩ := exists_single_mul v g
  · rw [← (commute_single one c).right_comm, ← map_mul (single v)]; simp only [split v hv _ one, (h v hv).fixed c hc]
  · rw [← mul_assoc (single v u), ← map_mul (single v), split v hv _ one, split v hv _ one, (h v hv).left u hu, mul_assoc]

theorem lower_finprod (d : (discr K).natAbs ∣ N) (ha : Omits N a) (hf : ∀ v, ¬Divides v N → ∀ x g, f (g * single v x) = f g)
    (h₀ : ∀ v, ¬Divides v N → IsCellSum (0 : Fin k → ℂ) (V₀ v)) (h : ∀ v, ¬Divides v N → IsCellSum (a v) (V v)) :
    lower a (fun g => f g * ∏ᶠ v, if Divides v N then 1 else V₀ v (component v g)) =
      fun g => f g * ∏ᶠ v, if Divides v N then 1 else V v (component v g) :=
  (hasCells_finprod (a := 0) hf h₀).lower_eq_of ha d (hasCells_finprod hf h) fun g hg => congrArg _ <| finprod_congr fun v =>
    ite_congr rfl (fun _ => rfl) fun hv => by rw [(h₀ v hv).of_mem (hg v hv), (h v hv).of_mem (hg v hv)]

theorem lower_of_isCasselmanShalika (d : (discr K).natAbs ∣ N) (lt : k < n) (ha : Omits N a)
    (h₀ : ∀ v, ¬Divides v N → SymplecticTransfer.IsCasselmanShalika (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 (V₀ v))
    (h : ∀ v, ¬Divides v N → SymplecticTransfer.IsCasselmanShalika (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) (fun i : Fin n => if h : i < k then a v ⟨i, h⟩ else 0) (V v)) :
    lower a (fun g => ∏ᶠ v, if Divides v N then 1 else V₀ v (component v g)) =
      fun g => ∏ᶠ v, if Divides v N then 1 else V v (component v g) := by
  simpa only [one_mul] using lower_finprod (f := fun _ => 1) d ha (fun _ _ _ _ => rfl)
    (fun v hv => isCellSum_of_isCasselmanShalika lt (by simpa using! h₀ v hv)) fun v hv => isCellSum_of_isCasselmanShalika lt (h v hv)

end FontaineMazurTheory.Automorphy.Hecke
