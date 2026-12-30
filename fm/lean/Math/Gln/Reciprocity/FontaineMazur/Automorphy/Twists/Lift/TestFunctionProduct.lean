import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.ShintaniProduct
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Siegel
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements

open NumberField Matrix Filter Topology
open UnitaryLift (GG OddUnitaryBorelRadical LocalOddUnitary SemilocalCompletion pV archimedeanProjection mat mG rationalPointsToAdelic₂ whittakerArgument prA)
open LocalHarmonicAnalysis.FlathNumberField (eC φK)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Lift

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r M p q₁ A : ℕ} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {κ : ℝ} {m : UnitaryLift.BorelRadicalQuotientMeasure E r}
  {σ₀ : UnitaryLift.Sigma0 ψ r κ} {f : ∀ v : UnitaryLift.V E, UnitaryLift.LocalOddUnitary r v → ℂ} {v : UnitaryLift.V E}

private theorem exists_finset (E : Type) [Field E] [NumberField E] [IsCMField E] (hM : 0 < M) :
    ∃ S : Finset (UnitaryLift.V E), ∀ v, v ∈ S ↔ IsOver M v :=
  (finite_isOver hM).exists_finset

private theorem profile_eq {S : Finset (UnitaryLift.V E)} (hS : ∀ v, v ∈ S ↔ IsOver M v) (w : UnitaryLift.AdelicOddUnitary E r → ℂ) (g) :
    profile M w f g = w g * ∏ v ∈ S, f v (pV v g) := by
  rw [profile, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v h => (hS v).2 (ite_ne_right_iff.1 h).1,
    Finset.prod_ite_of_true fun v => (hS v).1]

private theorem exists_components (hM : 0 < M) (ν : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary r) (z : ∀ v : UnitaryLift.V E, LocalOddUnitary r v) :
    ∃ g : UnitaryLift.AdelicOddUnitary E r, (∀ x, archimedeanProjection x g = ν x) ∧ ∀ v, pV v g = if IsOver M v then z v else 1 := by
  obtain ⟨a, ha, ea⟩ := Outer.exists_glue archimedeanProjection (UnitaryLift.ArchimedeanUnitarySubgroup E r) (z := ν) (by simp) fun x =>
    ⟨_, UnitaryLift.complexIncl_mem_Ginf (w := x) (ν x), UnitaryLift.complexProj_complexIncl _, fun _ h => UnitaryLift.complexProj_complexIncl_of_ne h _⟩
  obtain ⟨b, hb, eb⟩ := Outer.exists_glue pV (UnitaryLift.FiniteAdelicSubgroup E r) (z := fun v => if IsOver M v then z v else 1)
    ((finite_isOver hM).eventually_cofinite_notMem.mono fun _ h => if_neg h) fun v =>
    ⟨UnitaryLift.finitePlaceInclusion v _, UnitaryLift.finiteIncl_mem_finiteAdelicSubgroup _, UnitaryLift.finiteProj_finiteIncl _, fun _ h => UnitaryLift.finiteProj_finiteIncl_of_ne h _⟩
  exact ⟨a * b, fun x => by rw [map_mul, ea, UnitaryLift.mem_finiteAdelicSubgroup.1 hb, mul_one], fun v => by rw [map_mul, eb, UnitaryLift.mem_archimedeanUnitarySubgroup_iff.1 ha, one_mul]⟩

private theorem pV_eq_one_of_components_eq_one {g : UnitaryLift.AdelicOddUnitary E r} (h : ∀ w : UnitaryLift.Ov v, GeneralLinearGroup.map (at_ w.1) g.1 = 1) : pV v g = 1 :=
  Subtype.ext (UnitaryLift.semilocalGL_ext fun w => (h w).trans (map_one _).symm)

private theorem w_congr (t : UnitaryWhittaker.ArchimedeanTestVectors σ₀) {g g' : UnitaryLift.AdelicOddUnitary E r} (h : ∀ x, archimedeanProjection x g = archimedeanProjection x g') : t.w g = t.w g' := by
  simp only [UnitaryWhittaker.ArchimedeanTestVectors.w, h]

private theorem exists_entries_le {C : Set (LocalOddUnitary r v)} (hC : IsCompact C) : ∃ B ≥ 0, ∀ g ∈ C, ∀ i j, ‖mat g i j‖ ≤ B := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (f := fun g (x : _ × _) => mat g x.1 x.2)
    (continuous_pi fun x : _ × _ => UnitaryLift.mat_entry_cont x.1 x.2).continuousOn
  exact ⟨|B|, abs_nonneg B, fun g hg i j => (pi_norm_le_iff_of_nonneg (abs_nonneg B)).1 ((hB g hg).trans (le_abs_self B)) (i, j)⟩

private theorem exists_bounds {χ : UnitaryLift.Psi v} {f : LocalOddUnitary r v → ℂ} (hf : IsCuspidalTest χ f) :
    ∃ B ≥ 0, ∀ g, f g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical r (SemilocalCompletion v), ‖f g‖ ≤ B ∧ ∀ i j, ‖mat (x * g) i j‖ ≤ B := by
  obtain ⟨C, hC, supp⟩ := hf.support
  obtain ⟨B, pos, hB⟩ := exists_entries_le hC
  obtain ⟨B', hB'⟩ := hC.exists_bound_of_continuousOn (UnitaryConverseTheorem.SectionFamilyProducts.continuous_of_fSmooth hf.smooth).continuousOn
  refine ⟨max B B', le_max_of_le_left pos, fun g ne => ?_⟩
  obtain ⟨x, hx, mem⟩ := supp g ne
  have := hB' _ mem
  rw [hf.whittaker _ (inv_mem hx), norm_mul, UnitaryLift.norm_semilocalAddChar, one_mul] at this
  exact ⟨_, inv_mem hx, le_max_of_le_right this, fun i j => le_max_of_le_left (hB _ mem i j)⟩

private theorem exists_ht_le (hM : 0 < M) (B : UnitaryLift.V E → ℝ) : ∃ C ≥ 0, ∀ T ≥ (1 : ℝ), ∀ g : UnitaryLift.AdelicOddUnitary E r,
    (∀ x i j, ‖eC x (mat g i j)‖ ≤ T) → (∀ v i j, ‖mat (pV v g) i j‖ ≤ if IsOver M v then B v else 1) → UnitaryWhittaker.ht g.1 ≤ C * T := by
  obtain ⟨S, hS⟩ := (finite_places (E := E) hM).exists_finset
  refine ⟨(1 + Fintype.card (UnitaryLift.OddUnitaryIndex r) ^ 2) * ∏ w ∈ S, max 1 (B (UnitaryLift.orb w)), by positivity, fun T hT g inf fin => ?_⟩
  have T0 : 0 ≤ T := by linarith
  have le (w : Place E) : ‖fun i j => AutomorphicRepresentationsGL.ev w (g.1.val i j).2‖ ≤ if w ∈ S then B (UnitaryLift.orb w) else 1 := by
    simp only [pi_norm_le_iff_of_nonempty]
    exact fun i j => (UnitaryLift.semilocalCompletion_norm_le_iff.1 (fin (UnitaryLift.orb w) i j) (UnitaryLift.atO w)).trans_eq
      (if_congr ((isOver_iff (UnitaryLift.atO w)).trans (hS w).symm) rfl rfl)
  have le' (i j) : ‖(g.1.val i j).1‖ ≤ T :=
    norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg T0).2 isEmptyElim, (pi_norm_le_iff_of_nonneg T0).2 fun x => inf x i j⟩
  rw [UnitaryWhittaker.ht, finprod_eq_prod_of_mulSupport_subset (s := S) _ (Function.mulSupport_subset_iff'.2 fun w hw =>
    max_eq_left ((le w).trans_eq (if_neg hw))), mul_right_comm]
  gcongr ?_ * ∏ w ∈ S, max 1 ?_ with w hw
  · grw [Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le' i j]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
  · exact (le w).trans_eq (if_pos hw)

private theorem norm_entry_le {t : Fin r → ℂˣ} {T : ℝ} (hT : 1 ≤ T) (le : ∀ i, max ‖(t i : ℂ)‖ ‖(t i : ℂ)‖⁻¹ ≤ T) (ε)
    {k : GG r ℂ} (hk : mat k * (mat k)ᴴ = 1) (i j) : ‖mat (mG (SymplecticTransfer.dg t) * UnitaryLift.anisotropicDiagonalElement ε * k) i j‖ ≤ T := by
  have mul (a b : GG r ℂ) : mat (a * b) = mat a * mat b := rfl
  rw [mul, mul]
  rw [UnitaryLift.mat_oddLevi, UnitaryLift.mat_anisotropicUnitary, show (SymplecticTransfer.dg t).val = diagonal fun i => (t i).val from rfl,
    show ((SymplecticTransfer.dg t)⁻¹).val = diagonal fun i => ((t i)⁻¹).val from rfl]
  simp only [diagonal_conjTranspose, ← diagonal_one, fromBlocks_diagonal, diagonal_mul_diagonal, diagonal_mul]
  grw [norm_mul, entry_norm_bound_of_unitary (mem_unitaryGroup_iff.2 hk)]
  rcases i with (i | i) | i
  · simpa using le_of_max_le_left (le i)
  · simpa using le_of_max_le_right (le i)
  · simpa

theorem isProfile_profile (hψ : ψ.χ = psi E) (hM : 0 < M) (h34 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ₀ A) (t : UnitaryWhittaker.ArchimedeanTestVectors σ₀)
    (hf : ∀ v, IsOver M v → IsCuspidalTest (ψ.at v) (f v)) : IsProfile M A (profile M t.w f) := by
  obtain ⟨S, hS⟩ := exists_finset E hM
  obtain ⟨wr, equivariant, -⟩ := h34.2 t
  have off {g : UnitaryLift.AdelicOddUnitary E r} (hg : IsInner M g.1) {v} (hv : ¬IsOver M v) : pV v g = 1 :=
    pV_eq_one_of_components_eq_one fun w => hg _ (mt (isOver_iff w).2 hv)
  rw [funext (profile_eq hS t.w)]
  refine ⟨wr.cont.mul (continuous_finsetProd _ fun v hv =>
    (UnitaryConverseTheorem.SectionFamilyProducts.continuous_of_fSmooth (hf v ((hS v).1 hv)).smooth).comp (UnitaryLift.continuous_finitePlaceProj v)), fun g k hk => ?_, fun u hu inner g => ?_, ?_⟩
  · have inf (x : AutomorphicRepresentationsGL.CP E) : archimedeanProjection x k = 1 := by
      let e : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) x).comp (RingHom.snd _ _)
      have := (congrArg (GeneralLinearGroup.map e) hk.infinite).trans (map_one _)
      exact Subtype.ext this
    refine congrArg₂ _ (w_congr t fun x => by rw [map_mul, inf, mul_one]) (Finset.prod_congr rfl fun v hv => ?_)
    rw [map_mul, pV_eq_one_of_components_eq_one (g := k) fun w => hk.finite _ ((isOver_iff w).1 ((hS v).1 hv)), mul_one]
  · obtain ⟨ν, inf, fin⟩ := exists_components hM (archimedeanProjection · u) fun _ => 1
    simp only [ite_self] at fin
    have mem := UnitaryLift.mem_adelic_unitaryRadical_iff.1 hu
    rw [w_congr t (g' := ν * g) fun x => by rw [map_mul, map_mul, inf], equivariant ν
      (UnitaryLift.mem_adelic_unitaryRadical_iff.2 ⟨fun v => fin v ▸ one_mem _, fun x => inf x ▸ mem.2 x⟩) (UnitaryLift.mem_archimedeanUnitarySubgroup_iff.2 fin), ← hψ, UnitaryWhittaker.Pl.character_unipotentArg_eq_prod,
      UnitaryWhittaker.Pl.character_unipotentArg_eq_prod, Finset.prod_congr (s₁ := S) rfl fun v hv =>
        (congrArg (f v) (map_mul ..)).trans ((hf v ((hS v).1 hv)).whittaker _ (mem.1 v) _), Finset.prod_mul_distrib]
    simp only [inf, fin, UnitaryLift.whittakerArg_one₂, UnitaryLift.semilocalAddChar_zero₂, finprod_one]
    rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (Function.mulSupport_subset_iff'.2 fun v hv => by
      rw [off inner (mt (hS v).2 hv), UnitaryLift.whittakerArg_one₂, UnitaryLift.semilocalAddChar_zero₂])]
    ring
  choose! B B0 x hx value entries using fun v hv => exists_bounds (hf v hv)
  obtain ⟨C, C0, hC⟩ := exists_ht_le (r := r) hM B
  obtain ⟨D, hD⟩ := wr.inf
  refine ⟨|D| * (∏ v ∈ S, |B v|) * C ^ A, fun g inner => ?_⟩
  by_cases zero : ∏ v ∈ S, f v (pV v g) = 0
  · exact ⟨1, one_mem _, by simp only [zero, mul_zero, norm_zero, zero_mul]; positivity⟩
  have ne (v) (hv : IsOver M v) := Finset.prod_ne_zero_iff.1 zero v ((hS v).2 hv)
  choose ν hν d ε k hk eq using fun x => UnitaryConverseTheorem.exists_iwasawa_complex_unitary (n := r) (archimedeanProjection x g)
  have decay := hD g d fun x => ⟨ν x, hν x, ε x, k x, hk x, eq x⟩
  have one (z : ℂˣ) : 1 ≤ max ‖(z : ℂ)‖ ‖(z : ℂ)‖⁻¹ := le_max_iff.2 ((le_total 1 _).imp_right (one_le_inv₀ (by simp)).2)
  rw [← Fintype.prod_prod_type'] at decay
  set T := ∏ y : AutomorphicRepresentationsGL.CP E × Fin r, max ‖(d y.1 y.2 : ℂ)‖ ‖(d y.1 y.2 : ℂ)‖⁻¹
  have sub (s : Finset (AutomorphicRepresentationsGL.CP E × Fin r)) : ∏ y ∈ s, max ‖(d y.1 y.2 : ℂ)‖ ‖(d y.1 y.2 : ℂ)‖⁻¹ ≤ T :=
    Finset.prod_le_prod_of_subset_of_one_le₀ s.subset_univ (fun _ _ => by positivity) fun _ _ _ => one _
  have hT : 1 ≤ T := sub ∅
  clear_value T
  obtain ⟨u, inf, fin⟩ := exists_components hM (fun x => ((ν x)⁻¹ : GG r ℂ)) fun v => x v (pV v g)
  refine ⟨u, UnitaryLift.mem_adelic_unitaryRadical_iff.2 ⟨fun v => ?_, fun x => inf x ▸ inv_mem (hν x)⟩, ?_⟩
  · rw [fin]; split_ifs with hv
    exacts [hx v hv _ (ne v hv), one_mem _]
  have height : UnitaryWhittaker.ht (u * g).1 ≤ C * T := by
    refine hC T hT _ (fun y i j => ?_) fun v i j => ?_
    · have e : (ν y)⁻¹ * (ν y * mG (SymplecticTransfer.dg (d y)) * UnitaryLift.anisotropicDiagonalElement (ε y) * k y) = mG (SymplecticTransfer.dg (d y)) * UnitaryLift.anisotropicDiagonalElement (ε y) * k y := by group
      have e' := ((map_mul (archimedeanProjection y) u g).trans (congrArg₂ _ (inf y) (eq y))).trans e
      exact (congrArg (‖·.1.val i j‖) e').trans_le (norm_entry_le hT (fun i => by simpa using sub {(y, i)}) _ (hk y) i j)
    · rw [map_mul, fin]; split_ifs with hv
      · exact entries v hv _ (ne v hv) i j
      · rw [off inner hv, mul_one]; exact UnitaryLift.one_int i j
  have values : ∏ v ∈ S, ‖f v (pV v g)‖ ≤ ∏ v ∈ S, |B v| := by
    gcongr with v hv; exact (value v ((hS v).1 hv) _ (ne v ((hS v).1 hv))).trans (le_abs_self _)
  have := ht_pos (u * g)
  grw [Real.rpow_neg (by linarith), Real.rpow_natCast, le_abs_self D] at decay
  grw [norm_mul, norm_prod, values, height, decay, mul_pow]
  exact le_of_eq (by field_simp)

private theorem mat_rat_central (ε : unitary E) : mat (rationalPointsToAdelic₂ (central r ε)) = diagonal fun _ => φK E ε.1 := by
  obtain ⟨z, hz, e⟩ := exists_rationalPoint_central (r := r) ε
  rw [e, mat_central, hz, smul_one_eq_diagonal]

private theorem finite_central (hM : 0 < M) (hf : ∀ v, IsOver M v → IsCuspidalTest (ψ.at v) (f v)) (w : UnitaryLift.AdelicOddUnitary E r → ℂ) (g) :
    {ε : unitary E | (∃ q, InLevel M q q (rationalPointsToAdelic₂ (central r ε))) ∧ profile M w f (rationalPointsToAdelic₂ (central r ε) * g) ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset E hM
  choose! B B0 bounded using fun v hv => exists_bounds (hf v hv)
  choose B' B0' hB' using fun v => exists_entries_le (isCompact_singleton (x := (pV v g)⁻¹))
  obtain ⟨C, -, hC⟩ := exists_ht_le (r := r) hM (B * B')
  obtain ⟨-, -, -, -, _, _, count⟩ := UnitaryWhittaker.tHt E (UnitaryLift.OddUnitaryIndex r)
  have inj : Function.Injective fun ε : unitary E => (central r ε).1 := fun a b e =>
    Subtype.ext (by rw [← middle_central (r := r), Subtype.ext e, middle_central])
  refine ((count (max 1 (C * 1)) (le_max_left ..)).1.preimage inj.injOn).subset fun ε ⟨⟨q, level⟩, ne⟩ =>
    le_max_of_le_right (hC 1 le_rfl (rationalPointsToAdelic₂ (central r ε)) (fun x i j => ?_) fun v i j => ?_)
  · rw [mat_rat_central, diagonal_apply]; split_ifs
    · refine (CStarRing.norm_of_mem_unitary (Unitary.mem_iff_star_mul_self.2 ?_)).le
      rw [← UnitaryLift.eC_map_star, ← UnitaryLift.φK_star, ← map_mul, ← map_mul, ε.2.1, map_one, map_one]
    · simp
  split_ifs with hv
  swap; · exact UnitaryLift.semilocalCompletion_norm_le_iff.2 fun w => level.integral _ (mt (isOver_iff w).2 hv) i j
  have diag : mat (pV v (rationalPointsToAdelic₂ (central r ε))) = diagonal fun _ => prA v (φK E ε.1) := by
    rw [UnitaryLift.mat_finitePlaceProj, mat_rat_central, diagonal_map (map_zero _)]
  rw [profile_eq hS] at ne
  obtain ⟨x, hx, -, le⟩ := bounded v hv _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) v ((hS v).2 hv))
  have mid : mat x (.inr ()) (.inr ()) = 1 := by simpa [middle] using middle_mul_central hx 1
  have e : mat (x * pV v (rationalPointsToAdelic₂ (central r ε) * g)) * mat (pV v g)⁻¹ = mat x * mat (pV v (rationalPointsToAdelic₂ (central r ε))) :=
    congrArg mat (show x * pV v (_ * g) * (pV v g)⁻¹ = x * _ by rw [map_mul, mul_assoc, mul_inv_cancel_right])
  have := UnitaryLift.norm_semilocal_matrix_mul_apply_le (B0 v hv) (B0' v) le (hB' v _ rfl) (.inr ()) (.inr ())
  rw [e, diag, mul_diagonal, mid, one_mul] at this
  refine le_trans ?_ this
  rw [diag, diagonal_apply]; split_ifs <;> simp

theorem exists_centralSum_ne_zero (hM : 0 < M) (hp : p.Prime) (hpM : ¬p ∣ M) {t : UnitaryWhittaker.ArchimedeanTestVectors σ₀} (ht : t.w ≠ 0)
    (hf : ∀ v, IsOver M v → IsCuspidalTest (ψ.at v) (f v)) (ne : ∀ v, IsOver M v → f v ≠ 0) :
    ∃ c₁, centralSum M (p ^ c₁) (profile M t.w f) ≠ 0 := by
  obtain ⟨g, hg⟩ : ∃ g, profile M t.w f g ≠ 0 := by
    obtain ⟨S, hS⟩ := exists_finset E hM
    obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 ht
    choose! z hz using fun v hv => Function.ne_iff.1 (ne v hv)
    obtain ⟨g, inf, fin⟩ := exists_components hM (archimedeanProjection · g₀) z
    refine ⟨g, ?_⟩
    rw [profile_eq hS, w_congr t inf]
    exact mul_ne_zero h₀ (Finset.prod_ne_zero_iff.2 fun v hv => by rw [fin, if_pos ((hS v).1 hv)]; exact hz v ((hS v).1 hv))
  obtain ⟨w, hw⟩ := exists_place (E := E) hp
  have deep (ε : unitary E) : ∀ᶠ c in atTop, ε ≠ 1 → ¬InLevel M (p ^ c) (p ^ c) (rationalPointsToAdelic₂ (central r ε)) := by
    refine eventually_imp_distrib_left.2 fun h => ?_
    have pos : 0 < ‖at_ w (φK E ε.1) - 1‖ := norm_sub_pos_iff.2 fun e =>
      h (Subtype.ext ((map_eq_one_iff _ ((at_ w).comp (φK E)).injective).1 e))
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_nat_lt_one hw)).eventually_lt_const pos]
      with c lt level
    have := level.middle w (not_divides_of_coprime hw (hp.coprime_iff_not_dvd.2 hpM))
    rw [mat_rat_central, diagonal_apply_eq, Nat.cast_pow, norm_pow] at this
    exact lt.not_ge this
  obtain ⟨c, hc⟩ := ((finite_central hM hf t.w g).eventually_all.2 fun ε _ => deep ε).exists
  refine ⟨c, Function.ne_iff.2 ⟨g, ?_⟩⟩
  have one : InLevel M (p ^ c) (p ^ c) (1 : UnitaryLift.AdelicOddUnitary E r) := by
    refine ⟨fun w _ i j => UnitaryLift.semilocalCompletion_norm_le_iff.1 (UnitaryLift.mem_oddUnitaryIntegralPoints_iff.1 (map_one (pV (n := r) (UnitaryLift.orb w)) ▸ one_mem _ :
      pV (UnitaryLift.orb w) 1 ∈ _) i j) (UnitaryLift.atO w), ?_, ?_, ?_⟩ <;> simp [mat]
  rwa [centralSum, tsum_eq_single 1 fun ε h => ite_eq_right_iff.2 fun level => not_not.1 fun ne => hc ε ⟨⟨_, level⟩, ne⟩ h level,
    map_one, map_one, one_mul, if_pos one]

theorem exists_summand (hM : 0 < M) {w : UnitaryLift.AdelicOddUnitary E r → ℂ} (I : UnitaryLift.V E → Finset ℂ) (F : ∀ v : UnitaryLift.V E, ℂ → UnitaryLift.LocalOddUnitary r v → ℂ)
    (hF : ∀ v, IsOver M v → ∀ x, IsCuspidalTest (ψ.at v) (F v x)) (sum : ∀ v, IsOver M v → ∑ x ∈ I v, F v x = f v)
    (ne : centralSum M q₁ (profile M w f) ≠ 0) : ∃ x : UnitaryLift.V E → ℂ, centralSum M q₁ (profile M w fun v => F v (x v)) ≠ 0 := by
  obtain ⟨S, hS⟩ := exists_finset E hM
  let e (x : S → ℂ) : UnitaryLift.V E → ℂ := Function.extend Subtype.val x 0
  have expand (g) : profile M w f g = ∑ x ∈ Fintype.piFinset fun v : S => I v, profile M w (fun v => F v (e x v)) g := by
    simp only [profile_eq hS, ← Finset.mul_sum, ← S.prod_coe_sort, e, Subtype.val_injective.extend_apply]
    rw [← Finset.prod_univ_sum _ fun (v : S) x => F v x (pV v.1 g)]
    exact congrArg _ (Finset.prod_congr rfl fun v _ => by rw [← sum v ((hS v).1 v.2), Finset.sum_apply])
  contrapose! ne
  ext g
  simp only [centralSum, expand, Finset.ite_sum_zero]
  rw [Summable.tsum_finsetSum fun x _ => summable_of_finite_support ((finite_central hM (fun v hv => hF v hv (e x v)) w g).subset
    fun ε h => (ite_ne_right_iff.1 h).imp_left fun level => ⟨_, level⟩)]
  exact Finset.sum_eq_zero fun x _ => congrFun (ne (e x)) g

end FontaineMazurTheory.Automorphy.Twists.Lift
