import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.DualFunctionSupport
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.DualFunctionSupport

noncomputable section

open Matrix SymplecticTransfer
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (IsWhittakerFunctionalGL WhittakerFunctionalData Wf emb)

namespace FontaineMazurTheory.Automorphy.Twists.Local

variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m f : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {y : V}

theorem q_pos (v : Pl F) : 0 < qv v := one_pos.trans (one_lt_residueCard₇ v)

theorem inv_q_pow_le_one (v : Pl F) (f : ℕ) : (qv v)⁻¹ ^ f ≤ 1 :=
  pow_le_one₀ (inv_pos.2 (q_pos v)).le (inv_le_one_of_one_le₀ (one_lt_residueCard₇ v).le)

theorem norm_mul_apply_le {x g : Matrix (Fin n) (Fin n) (Fv F v)} {δ : ℝ} {i : Fin n} (hx : ∀ j, ‖x i j‖ ≤ δ)
    (hg : IsIntegralMatrix₃ v g) (j : Fin n) : ‖(x * g) i j‖ ≤ δ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hx j)) fun k _ =>
    (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (hg k j)).trans (hx k))

theorem isIntegralMatrix_sub_one {g : Matrix (Fin n) (Fin n) (Fv F v)} : IsIntegralMatrix₃ v (g - 1) ↔ IsIntegralMatrix₃ v g := by
  have one (i j : Fin n) : ‖(1 : Matrix _ _ (Fv F v)) i j‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
  refine ⟨fun h i j => ?_, fun h i j => ?_⟩
  · simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (one i j))
  · rw [Matrix.sub_apply, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (by simpa using one i j))

theorem isIntegralMatrix_of_congruent {g : Matrix (Fin n) (Fin n) (Fv F v)} (h : Cong v f g) : IsIntegralMatrix₃ v g :=
  isIntegralMatrix_sub_one.1 fun i j => (h i j).trans (inv_q_pow_le_one v f)

variable (v) in
def rowLevel (i : Fin n) (f : ℕ) : Subgroup (GL (Fin n) (Fv F v)) where
  carrier := {g | g ∈ IntegralGLSubgroup v (Fin n) ∧ ∀ j, ‖(g.val - 1) i j‖ ≤ (qv v)⁻¹ ^ f}
  one_mem' := ⟨one_mem _, fun j => by have := q_pos v; simp; positivity⟩
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, fun j => by
    rw [show (g * h).val - 1 = (g.val - 1) * h.val + (h.val - 1) by rw [Units.val_mul]; noncomm_ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_mul_apply_le hg.2 (mem_integralGLSubgroup.1 hh.1).1 j) (hh.2 j))⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, fun j => by
    rw [show (g⁻¹).val - 1 = -((g.val - 1) * (g⁻¹).val) by rw [sub_mul, Units.mul_inv]; noncomm_ring, Matrix.neg_apply,
      norm_neg]
    exact norm_mul_apply_le hg.2 (mem_integralGLSubgroup.1 hg.1).2 j⟩

theorem mem_rowLevel_of_eq {i : Fin n} {g : GL (Fin n) (Fv F v)} (hg : g ∈ IntegralGLSubgroup v (Fin n))
    (h : ∀ j, (g.val - 1) i j = 0) : g ∈ rowLevel v i f :=
  ⟨hg, fun j => by have := q_pos v; rw [h, norm_zero]; positivity⟩

theorem conj_sub_one (t g : GL (Fin n) (Fv F v)) : (t⁻¹ * g * t).val - 1 = (t⁻¹).val * (g.val - 1) * t.val := by
  rw [mul_sub, sub_mul, mul_one, Units.inv_mul]; rfl

theorem det_conj (t g : GL (Fin n) (Fv F v)) : (t⁻¹ * g * t).val.det = g.val.det := det_units_conj' t g.val

theorem norm_conj (μ : Fin n → ℤ) (g : GL (Fin n) (Fv F v)) (a b : Fin n) :
    ‖(((tμ n v μ)⁻¹ * g * tμ n v μ).val - 1) a b‖ = ‖(g.val - 1) a b‖ * (qv v)⁻¹ ^ (μ b - μ a) := by
  rw [conj_sub_one]
  change ‖(diagonal _ * _ * diagonal _ : Matrix _ _ (Fv F v)) a b‖ = _
  rw [mul_diagonal, diagonal_mul, zpow_sub₀ (inv_pos.2 (q_pos v)).ne']
  simp only [norm_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, norm_inv, norm_zpow, norm_unif]
  ring

theorem conj_mem_integralGLSubgroup {t g : GL (Fin n) (Fv F v)} (hg : g ∈ IntegralGLSubgroup v (Fin n)) (h : IsIntegralMatrix₃ v ((t⁻¹ * g * t).val - 1)) :
    t⁻¹ * g * t ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGL_iff_norm_det.2 ⟨isIntegralMatrix_sub_one.1 h, by rw [det_conj, (mem_integralGL_iff_norm_det.1 hg).2]⟩

section

variable {π : Representation ℂ (GL (Fin n) (Fv F v)) V}

theorem act_mul (g h : GL (Fin n) (Fv F v)) (y : V) : π (g * h) y = π g (π h y) := by simp

theorem fixes_of_conj {t g : GL (Fin n) (Fv F v)} (h : π (t⁻¹ * g * t) y = y) : π g (π t y) = π t y := by
  conv_rhs => rw [← h]
  simp

theorem exists_rowLevel {c : ℕ} (i j : Fin n) (ne : y ≠ 0)
    (h : ∀ g ∈ rowLevel v i c, (∀ a, ‖(g.val - 1) a i‖ ≤ (qv v)⁻¹ ^ c) → π g y = y) :
    ∃ y ≠ 0, ∀ g ∈ rowLevel v j (2 * c), π g y = y := by
  have pos : 0 < (qv v)⁻¹ ^ c := pow_pos (inv_pos.2 (q_pos v)) c
  have one := inv_q_pow_le_one v c
  let t := tμ n v (Pi.single i c)
  have first (g) (hg : g ∈ rowLevel v i (2 * c)) : π g (π t y) = π t y := by
    have le (a b) : ‖((t⁻¹ * g * t).val - 1) a b‖ ≤ if a = i ∨ b = i then (qv v)⁻¹ ^ c else 1 := by
      have h1 := isIntegralMatrix_sub_one.2 (mem_integralGLSubgroup.1 hg.1).1 a b
      have h2 := hg.2 b
      rw [two_mul, pow_add] at h2
      rw [norm_conj, zpow_sub₀ (inv_pos.2 (q_pos v)).ne']
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        simp only [Pi.single_apply, ha, hb, if_true, if_false, or_true, true_or, or_self, zpow_natCast, zpow_zero] at h1 h2 ⊢ <;>
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)] <;> nlinarith [norm_nonneg ((g.val - 1) i i)]
    exact fixes_of_conj (h _ ⟨conj_mem_integralGLSubgroup hg.1 fun a b => (le a b).trans (by split_ifs; exacts [one, le_rfl]),
      fun b => (le i b).trans_eq (if_pos (.inl rfl))⟩ fun a => (le a i).trans_eq (if_pos (.inr rfl)))
  let s := GeneralLinearGroup.swap (Fv F v) i j
  refine ⟨π s (π t y), fun e => ne (by simpa using congrArg (π (t⁻¹ * s⁻¹)) e), fun g hg => fixes_of_conj (first _ ?_)⟩
  have eq (a b) : ((s⁻¹ * g * s).val - 1) a b = (g.val - 1) (Equiv.swap i j a) (Equiv.swap i j b) := by
    rw [conj_sub_one]
    change (Matrix.swap _ i j * _ * Matrix.swap _ i j : Matrix _ _ (Fv F v)) a b = _
    simp [Matrix.swap, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  exact ⟨conj_mem_integralGLSubgroup hg.1 fun a b => eq a b ▸ isIntegralMatrix_sub_one.2 (mem_integralGLSubgroup.1 hg.1).1 _ _,
    fun b => by rw [eq, Equiv.swap_apply_left]; exact hg.2 _⟩

theorem psi_eq_one (hΛ : IsWhittakerFunctionalGL π ψ Λ) {g : GL (Fin n) (Fv F v)} (ne : Λ (π g y) ≠ 0) (d : Fin n → Fv F v) {i j : Fin n}
    (hij : j.val = i + 1) (hd : ∀ a, j ≤ a → (g.val *ᵥ d) a = 0)
    (fix : ∀ k : GL (Fin n) (Fv F v), k.val.det = 1 → (∀ a b, (k.val - 1) a b = d a * g.val j b) → π k y = y) :
    ψ ((g.val *ᵥ d) i) = 1 := by
  let x := 1 + vecMulVec (g.val *ᵥ d) (Pi.single j 1)
  have uni (a b) (h : b ≤ a) : x a b = (1 : Matrix _ _ (Fv F v)) a b := by
    by_cases e : b = j
    · simp [x, vecMulVec_apply, hd a (e ▸ h)]
    · simp [x, vecMulVec_apply, e]
  have det : x.det = 1 := by
    rw [det_of_upperTriangular fun a b (h : b < a) => by simp [uni a b h.le, h.ne']]
    simp [uni]
  let u := GeneralLinearGroup.mkOfDetNeZero x (by simp [det])
  have val : u.val = x := rfl
  have sup : supA x = (g.val *ᵥ d) i := by
    classical
    have (a b : Fin n) : (if a ⋖ b then x a b else 0) = if b = j then if a = i then (g.val *ᵥ d) a else 0 else 0 := by
      simp only [x, Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Matrix.add_apply, one_apply, vecMulVec_apply,
        Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Eq.trans (by congr) (this a b)) ?_
    simp
  have h := hΛ u uni (π g y)
  rw [fixes_of_conj (fix _ ((det_conj _ _).trans det) fun a b => ?_), val, sup] at h
  · exact Circle.coe_eq_one.1 ((right_eq_mul₀ ne).1 h)
  · rw [conj_sub_one, val, add_sub_cancel_left, mul_vecMulVec, vecMulVec_mul, mulVec_mulVec, Units.inv_mul]
    simp [vecMulVec_apply]

theorem exists_fixed (hs : Smooth π) {J : Subgroup (GL (Fin n) (Fv F v))} (hJ : J ≤ IntegralGLSubgroup v (Fin n)) (y : V) :
    ∃ z, (∀ g ∈ J, π g z = z) ∧ ∀ (l : V →ₗ[ℂ] ℂ) (c : ℂ), (∀ g ∈ J, l (π g y) = c) → l z = c := by
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  have lc : IsLocallyConstant (π · y) := (IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(g⁻¹ * ·) ⁻¹' {h | π h y = y}, (hs y).preimage (by fun_prop), by simp, fun h e => by
      rw [← mul_inv_cancel_left g h, act_mul, show π (g⁻¹ * h) y = y from e]⟩
  have fin : ((π · y) '' J).Finite :=
    (lc.comp_continuous (continuous_subtype_val (p := (· ∈ IntegralGLSubgroup v (Fin n))))).range_finite.subset
      fun _ ⟨g, hg, e⟩ => ⟨⟨g, hJ hg⟩, e⟩
  have stable (g) (hg : g ∈ J) (x) (hx : x ∈ fin.toFinset) : π g x ∈ fin.toFinset := by
    obtain ⟨h, hh, rfl⟩ := fin.mem_toFinset.1 hx
    exact fin.mem_toFinset.2 ⟨g * h, mul_mem hg hh, act_mul ..⟩
  have card : (fin.toFinset.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (fin.mem_toFinset.2 ⟨1, one_mem J, rfl⟩))
  refine ⟨(fin.toFinset.card : ℂ)⁻¹ • ∑ x ∈ fin.toFinset, x, fun g hg => ?_, fun l c h => ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    exact Finset.sum_nbij' (π g) (π g⁻¹) (stable g hg) (stable _ (inv_mem hg)) (by simp) (by simp) (by simp)
  · rw [map_smul, map_sum, Finset.sum_eq_card_nsmul (b := c) fun x hx => by
      obtain ⟨g, hg, rfl⟩ := fin.mem_toFinset.1 hx; exact h g hg]
    rw [nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ card]

end

theorem emb_mem_rowLevel {k : ℕ} (h : k ≤ n) {i : Fin n} (hi : k ≤ i) {g : GL (Fin k) (Fv F v)} (hg : g ∈ IntegralGLSubgroup v (Fin k)) :
    emb h g ∈ rowLevel v i f :=
  mem_rowLevel_of_eq (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_K h hg) fun j => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, hi.not_gt]

variable {π : Representation ℂ (GL (Fin (m + 2)) (Fv F v)) V}

theorem exists_dominant (S : WhittakerFunctionalData π ψ Λ) (unr : Unram v ψ) (ne : y ≠ 0) (h : ∀ g ∈ rowLevel v (Fin.last _) f, π g y = y) :
    ∃ μ, Antitone μ ∧ Λ (π (tμ _ v μ) y) ≠ 0 := by
  obtain ⟨g, hg⟩ := not_forall.1 (mt (BaseChangeAndInduction.S1.kirillov_injective₂ m.succ_pos S) ne)
  obtain ⟨u, μ₀, k, hk, hu, rfl⟩ := iwasawa_GL g
  obtain ⟨μ, e⟩ : ∃ μ, emb (m + 1).le_succ (tμ _ v μ₀) = tμ (m + 2) v μ := by
    refine ⟨fun a => if h : a.val < m + 1 then μ₀ ⟨a, h⟩ else 0, Units.ext (Matrix.ext fun a b => ?_)⟩
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, tμ, dg, diagonal_apply, one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  have hu' : UniT (emb (m + 1).le_succ u) := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu
  rw [Wf, (emb _).map_mul, (emb _).map_mul, act_mul, h _ (emb_mem_rowLevel _ le_rfl hk), act_mul, S.w _ hu', e] at hg
  have hg := right_ne_zero_of_mul hg
  refine ⟨μ, CyclicBaseChange.L.ConductorLevelBounds.anti_of fun i j hij => not_lt.1 fun lt => ?_, hg⟩
  obtain ⟨z, hz, bad⟩ := unr.2
  have val : (tμ _ v μ).val *ᵥ Pi.single i (z / (unif v ^ μ i).val) = Pi.single i z := by
    simp only [tμ, dg, diagonal_mulVec_single, mul_div_cancel₀ _ (Units.ne_zero _)]
  have := psi_eq_one S.w hg (Pi.single i (z / (unif v ^ μ i).val)) hij
    (fun a ha => by rw [val, Pi.single_eq_of_ne (by omega)]) fun k det hk => h k <|
    mem_rowLevel_of_eq (mem_integralGL_iff_norm_det.2 ⟨isIntegralMatrix_sub_one.1 fun a b => by
      simp only [hk, tμ, dg, diagonal_apply, Pi.single_apply]
      split_ifs <;> try (simp; done)
      have pos := q_pos v
      simp only [norm_mul, norm_div, Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif, _root_.inv_zpow, div_inv_eq_mul]
      grw [mul_inv_le_iff₀ (by positivity), hz, one_mul, ← zpow_one_add₀ pos.ne']
      exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega), by simp [det]⟩)
      fun b => by rw [hk, Pi.single_eq_of_ne (by rw [Ne, Fin.ext_iff, Fin.val_last]; omega), zero_mul]
  exact bad (by rwa [val, Pi.single_eq_same] at this)

theorem exists_good (S : WhittakerFunctionalData π ψ Λ) (unr : Unram v ψ) (ne : y ≠ 0) (h : ∀ g ∈ rowLevel v (Fin.last _) f, π g y = y) :
    ∃ z, (∀ g ∈ PrincipalCongruenceSubgroupGL v _ 1, g ∈ rowLevel v (Fin.last _) f → π g z = z) ∧
      ∃ c ≠ 0, ∀ k ∈ IntegralGLSubgroup v (Fin 1), Λ (π (emb (by omega) k) z) = c := by
  obtain ⟨μ, anti, hμ⟩ := exists_dominant S unr ne h
  have low (g) (hg : g ∈ rowLevel v (Fin.last _) f) (tri : ∀ a b, a < b → g.val a b = 0) :
      π g (π (tμ _ v μ) y) = π (tμ _ v μ) y := by
    have le (a b) : ‖(((tμ _ v μ)⁻¹ * g * tμ _ v μ).val - 1) a b‖ ≤ ‖(g.val - 1) a b‖ := by
      rw [norm_conj]
      rcases lt_or_ge a b with l | l
      · simp [tri a b l, l.ne]
      · exact mul_le_of_le_one_right (norm_nonneg _) (zpow_le_one₀ (inv_pos.2 (q_pos v))
          (inv_le_one_of_one_le₀ (one_lt_residueCard₇ v).le) (sub_nonneg.2 (anti l)))
    exact fixes_of_conj (h _ ⟨conj_mem_integralGLSubgroup hg.1 fun a b => (le a b).trans (isIntegralMatrix_sub_one.2 (mem_integralGLSubgroup.1 hg.1).1 a b),
      fun b => (le _ b).trans (hg.2 b)⟩)
  obtain ⟨z, fix, mean⟩ := exists_fixed S.s (J := PrincipalCongruenceSubgroupGL v _ 1 ⊓ rowLevel v (Fin.last _) f) (fun _ h => h.2.1) (π (tμ _ v μ) y)
  refine ⟨z, fun g a b => fix g ⟨a, b⟩, _, hμ, fun k hk => mean (Λ ∘ₗ π _) _ fun g hg => ?_⟩
  have mem := emb_mem_rowLevel (f := f) (by omega : 1 ≤ m + 2) (i := Fin.last _) (by simp) hk
  obtain ⟨u, b, hu, hu1, -, tri, e⟩ := BaseChangeAndInduction.S3.exists_iwahori_factorization_congruence one_pos (principalCongruenceSubgroupGL_conj mem.1 hg.1)
  have huK : u ∈ IntegralGLSubgroup v _ := mem_integralGLSubgroup.2 ⟨isIntegralMatrix_of_congruent hu1.1, isIntegralMatrix_of_congruent hu1.2⟩
  have hu2 : u ∈ rowLevel v (Fin.last _) f := mem_rowLevel_of_eq huK fun j => sub_eq_zero.2 (hu _ _ (Fin.le_last j))
  have hb := (mul_mem_cancel_left hu2).1 (e ▸ mul_mem (mul_mem mem hg.2) (inv_mem mem))
  rw [LinearMap.comp_apply, ← act_mul, mul_inv_eq_iff_eq_mul.1 e, act_mul, low _ mem, act_mul, low b hb tri, S.w u hu,
    unr.1, Circle.coe_one, one_mul]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    split_ifs
    exacts [(mem_integralGLSubgroup.1 huK).1 i j, by simp]
  · intro a b l
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by omega), one_apply_ne l.ne]

end FontaineMazurTheory.Automorphy.Twists.Local
