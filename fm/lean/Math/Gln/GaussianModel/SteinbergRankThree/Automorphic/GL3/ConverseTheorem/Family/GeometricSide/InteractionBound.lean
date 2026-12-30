import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.InteractionTerms
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.TruncationRemoval

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  [IsImaginaryQuadratic k] {p₀ K q : ℕ} {ψ : AddChar (Adele k) Circle} {f : G k n → ℂ} {ℓ : ℕ → ℝ} {M X ε : ℝ}

theorem exists_finset_of_injOn {α β : Type} {t : Set β} {A : ℝ} (h : t.Finite ∧ t.ncard ≤ A) {P : α → Prop} (φ : α → β)
    (maps : ∀ a, P a → φ a ∈ t) (inj : ∀ a b, P a → P b → φ a = φ b → a = b) : ∃ s : Finset α, (∀ a, a ∈ s ↔ P a) ∧ s.card ≤ A := by
  replace inj : Set.InjOn φ {a | P a} := fun a ha b hb => inj a b ha hb
  have fin : {a | P a}.Finite := .of_injOn (t := t) maps inj h.1
  refine ⟨fin.toFinset, by simp, le_trans ?_ h.2⟩
  rw [← Set.ncard_eq_toFinset_card _ fin]
  exact_mod_cast Set.ncard_le_ncard_of_injOn φ maps inj h.1

omit [NumberField k] [IsImaginaryQuadratic k] in
variable (k n) in
theorem cast_lastVec : (fun i => ((lastVec ℚ n i : ℚ) : k)) = lastVec k n := funext fun i => by
  unfold lastVec
  split_ifs <;> simp

omit [IsImaginaryQuadratic k] in
theorem lastVec_vecMul {γ : GL (Fin n) k} {v} (h : HasRow (GeneralLinearGroup.map (principal k) γ) v) : lastVec k n ᵥ* γ.1 = v := by
  ext j
  obtain ⟨i, hi⟩ := exists_last j.pos
  exact (emb k).injective (congrArg Prod.fst (((principal k).map_vecMul γ.1 (lastVec k n) j).trans
    ((vec_of_lastVec (GeneralLinearGroup.map (principal k) γ) hi j).trans (h i j hi))))

omit [IsImaginaryQuadratic k] in
theorem box_mono {Y : ℝ} (pos : 0 < X) (le : X ≤ Y) : box k n X ⊆ box k n Y := fun g h =>
  ⟨shortVecs_mono le g h.1, top_mono h.2.1 le, (inv_anti₀ pos le).trans h.2.2⟩

theorem Setting.norm_rowTerm_zero_le (S : Setting p₀ ψ K f ℓ M X ε) (hψ : IsChar p₀ ψ) (hq : q ≠ 0) (hℓ : M / q ≤ ℓ 0) (b g) :
    ‖rowTerm f q 0 b g‖ ≤ ε := by
  by_cases ne : rowTerm f q 0 b g = 0
  · simpa [ne] using S.nonneg
  obtain ⟨mem, ne⟩ := Set.indicator_apply_ne_zero.1 ne
  obtain ⟨y, hf⟩ := S.test
  obtain ⟨γ, hγ, row⟩ := exists_hasRow (mixVec_ne_zero (k := k) 0 mem.1)
  have eq := rowSum_eq (hf.whittaker.isPeriodic hψ) hγ row g
  rw [rowTerm, Set.indicator_of_mem mem, eq]
  refine S.inside 0 _ ((Submodule.smul_mem_iff _ (inv_ne_zero (Nat.cast_ne_zero.2 hq : (q : k) ≠ 0))).1 (Submodule.subset_span fun j => ?_))
  rw [vec_of_smul]
  have h := ((exists_support k n).choose_spec.2 y f hf.support _ (eq.symm.trans_ne ne)).1 j
  refine (small_div hq ?_ (h.2.trans S.two_le)).mono (hℓ.trans (S.ℓ_le 0))
  obtain ⟨i, hi⟩ := exists_last j.pos
  rw [vec_of_lastVec _ hi, mul_apply_of_hasRow row g hi, vec_mixVec]
  exact .add (by simp [realRow, vec_eq_sum]) ((mem.2 j).mul_right (isInt_principal_iff.2 ⟨_, rfl⟩))

theorem eventually_sum_rowTerm (hψ : IsChar p₀ ψ) (K : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ C : ℕ in atTop, ∀ (f : G k n → ℂ) ℓ M X ε, Setting p₀ ψ K f ℓ M X ε → C ≤ M → ∀ q : ℕ, q ≠ 0 → M / q ≤ ℓ 0 →
      Integrable (fun g => ∑' b, rowTerm f q (lastVec ℚ n) b g) (mirabolicQuotMeasure k n) ∧
      ‖∫ g, ∑' b, rowTerm f q (lastVec ℚ n) b g ∂mirabolicQuotMeasure k n‖ ≤ X ^ C * ε := by
  obtain ⟨C₀, trunc⟩ := (eventually_splittings (n := n) fun r m e => eventually_all.2 (eventually_truncated hψ K e)).exists
  obtain ⟨C₁, one₁, cut⟩ := exists_cutting k n hn
  obtain ⟨C₂, vol⟩ := exists_volume_box k n hn
  obtain ⟨B, B0, supp⟩ := exists_rowTerm_support k
  choose L count using exists_count k
  obtain ⟨C₃, hL⟩ := ((eventually_all_finite (Set.finite_Iic n)).2 fun i _ => eventually_ge_atTop (L i)).exists
  have big (a : ℝ) : ∀ᶠ C : ℕ in atTop, a ≤ C := tendsto_natCast_atTop_atTop.eventually_ge_atTop a
  filter_upwards [big C₀, big C₁, big B, big (√n * B), eventually_ge_atTop (C₁ + (2 * n + 2) * 2 * C₃ + C₀)]
    with C h₀ h₁ hB hnB hC f ℓ M X ε S hM q hq hℓ
  have X0 := S.X_pos
  have X1 := S.one_le_X
  have ε0 := S.nonneg
  have BX := (hB.trans hM).trans S.le
  obtain ⟨y, hf⟩ := S.test
  have per := hf.whittaker.isPeriodic hψ
  replace supp := fun g hg => supp (q := q) hψ S g hg (lastVec ℚ n)
  have cond {b g} (ne : rowTerm f q (lastVec ℚ n) b g ≠ 0) := (Set.indicator_apply_ne_zero.1 ne).1
  have ex {g} (ne : ∑' b, rowTerm f q (lastVec ℚ n) b g ≠ 0) : ∃ b, rowTerm f q (lastVec ℚ n) b g ≠ 0 := by
    contrapose! ne
    simp [ne]
  have inBox {g b} (hg : g ∈ real k n) (ne : rowTerm f q (lastVec ℚ n) b g ≠ 0) : g ∈ box k n X :=
    ⟨fun j => cast_lastVec k n ▸ ((supp g hg b ne).1 j).1.mono BX, (supp g hg b ne).2⟩
  have len {s i} (h : s ≤ n) : √s * (B / q) ≤ ℓ i := by
    grw [← S.mono (Nat.zero_le i), ← hℓ, ← hM, ← hnB, h, mul_div_assoc]
  have fit (i) : C₁ * ℓ i ≤ M * ℓ i := mul_le_mul_of_nonneg_right (h₁.trans hM) (S.ℓ_pos i).le
  have meas : Measurable fun g => ∑' b, rowTerm f q (lastVec ℚ n) b g := .tsum (measurable_rowTerm hψ hf hq _)
  have sum {g} (hg : g ∈ real k n) {A : ℝ} (A0 : 0 ≤ A) (hA : ∀ b, rowTerm f q (lastVec ℚ n) b g ≠ 0 →
      ∀ γ ∈ global k n, HasRow γ (mixVec k (lastVec ℚ n) b) → ‖orbitSum (MirabolicSubgroup₄ k n) f (γ * g)‖ ≤ A) :
      ‖∑' b, rowTerm f q (lastVec ℚ n) b g‖ ≤ X ^ C₃ * A := by
    by_cases ne : ∑' b, rowTerm f q (lastVec ℚ n) b g = 0
    · rw [ne, norm_zero]
      positivity
    obtain ⟨-, top, low⟩ := inBox hg (ex ne).choose_spec
    obtain ⟨s, hs, card⟩ := exists_finset_of_injOn (count n X S.two_le_X g top low) (P := fun b => rowTerm f q (lastVec ℚ n) b g ≠ 0)
      (fun b i => (b i : k)) (fun b ne j => ((supp g hg b ne).1 j).2.mono BX) fun a b _ _ h => funext fun i => Rat.cast_injective (congrFun h i)
    rw [tsum_eq_sum (s := s) fun b => by simp [hs]]
    refine (norm_sum_le_of_le s (n := fun _ => A) fun b hb => (norm_indicator_le_norm_self _ _).trans ?_).trans ?_
    · obtain ⟨γ, hγ, row⟩ := exists_hasRow (mixVec_ne_zero (k := k) (lastVec ℚ n) (cond ((hs b).1 hb)).1)
      exact rowSum_eq per hγ row g ▸ hA b ((hs b).1 hb) γ hγ row
    · grw [Finset.sum_const, nsmul_eq_mul, card.trans (pow_le_pow_right₀ X1 (hL n (le_refl n)))]
  have bdd : ∃ A, ∀ g ∈ real k n, ‖∑' b, rowTerm f q (lastVec ℚ n) b g‖ ≤ A :=
    S.bounded.elim fun A hA => ⟨_, fun g hg => sum hg ((norm_nonneg _).trans (hA 1)) fun _ _ _ _ _ => hA _⟩
  have int : Integrable (fun g => ∑' b, rowTerm f q (lastVec ℚ n) b g) (mirabolicQuotMeasure k n) :=
    (Measure.integrableOn_of_bounded (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (vol X S.two_le_X)) meas.aestronglyMeasurable
      (ae_restrict_of_ae (ae_real.mono bdd.choose_spec))).integrable_of_ae_notMem_eq_zero
      (ae_real.mono fun g hg no => by_contra fun ne => no (inBox hg (ex ne).choose_spec))
  refine ⟨int, ?_⟩
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := (long k n (ℓ 0))ᶜ) (ae_real.mono fun g hg lo => by_contra fun ne =>
    (ex ne).elim fun b ne => (cond ne).1 (eq_zero_of_long hq B0 (not_not.1 lo) (len le_rfl) fun j =>
      ⟨(cond ne).2 j, ((supp g hg b ne).1 j).2.2⟩))]
  refine (cut X S.two_le_X ℓ S.mono S.pos ((S.ℓ_le _).trans (S.le_one _)) (((X ^ (2 * n + 2)) ^ 2) ^ C₃ * (X ^ C₀ * ε)) _
    (by positivity) meas bdd (fun γ hγ g => ?_) (fun a ha g => tsum_congr (rowTerm_mul_maximalCompact ha.2 (hf.real a ha) _))
    (fun g hg ne => inBox hg (ex ne).choose_spec) (fun g hg mem => ?_) fun r m e hr h hh top x hx => ?_).trans ?_
  · simp only [rowTerm_rationalGL_mul per, hγ]
    exact (Equiv.ofBijective _ ⟨vecMul_injective_of_isUnit γ.isUnit, vecMul_surjective_iff_isUnit.2 γ.isUnit⟩).tsum_eq
      fun b => rowTerm f q (lastVec ℚ n) b g
  · refine (sum hg ε0 ?_).trans ?_
    · rintro b ne _ ⟨γ, rfl⟩ row
      refine S.inside n _ ((mem_shortSpan_global_mul _ _ _).2 ?_)
      rw [lastVec_vecMul row]
      refine Submodule.add_mem _ (x := fun i => (lastVec ℚ n i : k)) (y := (intGen k : k) • fun i => (b i : k))
        (shortSpan_mono (fit n) _ ((cast_lastVec k n).symm ▸ mem)) (Submodule.smul_mem _ _ ?_)
      refine (Submodule.smul_mem_iff _ (inv_ne_zero (Nat.cast_ne_zero.2 hq : (q : k) ≠ 0))).1 (Submodule.subset_span fun j => ?_)
      rw [vec_of_smul]
      exact (small_div hq ((cond ne).2 j) (((supp g hg b ne).1 j).2.2.trans (hB.trans hM))).mono
        ((hℓ.trans (S.mono n.zero_le)).trans (S.ℓ_le n))
    · gcongr
      exacts [pow_mul X _ _ ▸ le_self_pow₀ X1 (by omega), le_mul_of_one_le_left ε0 (one_le_pow₀ X1)]
  · replace top := top_mono top (fit _)
    have re {g} (hg : g ∈ real k (m + 1)) := (block_mem_real e h x g).2 ⟨hh, hx, hg⟩
    let P (b) := ∃ g ∈ real k (m + 1), g ∈ long k (m + 1) (ℓ r) ∧ rowTerm f q (lastVec ℚ n) b (block e h x g) ≠ 0
    have tail (b) : P b → ∀ i, b (split e (.inr i)) = 0 := fun ⟨g, hg, lo, ne⟩ =>
      congrFun (eq_zero_of_long hq B0 lo (len (by omega)) (b := fun i => b (split e (.inr i))) fun j => by
        rw [show realRow _ g j = realRow b _ _ from (vec_block_inr e h x g (fun i => (b i : k)) j).symm]
        exact ⟨(cond ne).2 _, ((supp _ (re hg) b ne).1 _).2.2⟩)
    have row (b) (hb : P b) (g) : ∀ j, realRow b (block e h x g) (split e j) = Sum.elim (realRow (fun i => b (split e (.inl i))) h) 0 j := by
      rintro (j | j)
      · simp [realRow, vec_block_inl, tail b hb, vecMul, dotProduct]
      · rw [realRow, vec_block_inr]
        simp [vec_eq_sum, tail b hb]
    obtain ⟨s, hs, card⟩ : ∃ s : Finset (Fin n → ℚ), (∀ b, b ∈ s ↔ P b) ∧ s.card ≤ ((X ^ (2 * n + 2)) ^ 2) ^ L r := by
      by_cases! no : ∀ b, ¬P b
      · exact ⟨∅, by simpa using no, by rw [Finset.card_empty, Nat.cast_zero]; positivity⟩
      obtain ⟨b, g, hg, -, ne⟩ := no
      have le : X ≤ (X ^ (2 * n + 2)) ^ 2 := pow_mul X _ _ ▸ le_self_pow₀ X1 (by omega)
      refine exists_finset_of_injOn (count r _ (S.two_le_X.trans le) h (top_mono top (((S.le_one _).trans X1).trans le))
        (S.le_absDet e le_rfl (box_mono X0 (le_self_pow₀ X1 two_ne_zero) (inBox (re hg) ne))))
        (fun b i => (b (split e (.inl i)) : k)) (fun b hb j => ?_) fun a b ha hb eq => ?_
      · have ⟨g, hg, _, ne⟩ := hb
        have := ((supp _ (re hg) b ne).1 (split e (.inl j))).2.mono (BX.trans le)
        rwa [row b hb] at this
      · exact funext ((forall_split e).2 ⟨fun i => Rat.cast_injective (congrFun eq i), fun i => by rw [tail a ha, tail b hb]⟩)
    have term (b) (hb : P b) : ∃ x', ∀ g, rowTerm f q (lastVec ℚ n) b (block e h x g) = orbitSum (MirabolicSubgroup₄ k n) f (block e h x' g) := by
      have ⟨g₀, _, _, ne⟩ := hb
      refine (exists_rowSum_block per e (v := mixVec k (lastVec ℚ n) b) (fun i => ?_) h x).imp fun x' eq g => ?_
      · rw [mixVec, tail b hb, Rat.cast_zero, mul_zero, add_zero, congrFun (cast_lastVec k n)]
        exact if_congr (by rw [val_split_inr]; omega) rfl rfl
      · refine (Set.indicator_of_mem ?_ _).trans (eq g)
        refine ⟨(cond ne).1, (split e).surjective.forall.2 fun j => ?_⟩
        rw [row b hb, ← row b hb g₀]
        exact (cond ne).2 _
    choose! x' term using term
    rw [setIntegral_congr_ae (measurableSet_long _) (g := fun g => ∑ b ∈ s, orbitSum (MirabolicSubgroup₄ k n) f (block e h (x' b) g) * weight r g),
      integral_finsetSum _ fun b _ => (S.integrable e top _).restrict]
    · refine (norm_sum_le_of_le s fun b _ => trunc r m e hr f ℓ M X ε S (h₀.trans hM) h top _).trans ?_
      grw [Finset.sum_const, nsmul_eq_mul, card.trans (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ X1)) (hL r (show r ≤ n by omega)))]
    · refine ae_real.mono fun g hg lo => ?_
      rw [tsum_eq_sum (s := s) fun b no => by_contra fun ne => no ((hs b).2 ⟨g, hg, lo, ne⟩), Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb => by rw [term b ((hs b).1 hb), weight]
  · grw [← pow_le_pow_right₀ X1 hC]
    exact le_of_eq (by ring)

theorem exists_interaction_le (hψ : IsChar p₀ ψ) (K : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℕ, ∀ (f : G k n → ℂ) ℓ M X ε, Setting p₀ ψ K f ℓ M X ε → C ≤ M → ∀ q : ℕ, q ≠ 0 → M / q ≤ ℓ 0 →
      Integrable (interaction (intGen k : k) (cut q f)) (mirabolicQuotMeasure k n) →
      ‖∫ g, interaction (intGen k : k) (cut q f) g ∂mirabolicQuotMeasure k n‖ ≤ 2 * (X ^ C * ε) := by
  obtain ⟨C₂, vol⟩ := exists_volume_box k n hn
  obtain ⟨B, -, supp⟩ := exists_rowTerm_support k
  obtain ⟨C, H, hC, hB⟩ := ((eventually_sum_rowTerm hψ K hn).and
    ((eventually_ge_atTop C₂).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop B))).exists
  refine ⟨C, fun f ℓ M X ε S hM q hq hℓ int => ?_⟩
  obtain ⟨int', le⟩ := H f ℓ M X ε S hM q hq hℓ
  obtain ⟨y, hf⟩ := S.test
  have := S.X_pos
  refine (norm_le_insert' _ _).trans ((add_le_add le ?_).trans (two_mul _).ge)
  rw [← integral_sub int int']
  refine (norm_integral_le_of_norm_le (g := (box k n X).indicator fun _ => ε) ((integrable_indicator_iff (measurableSet_box _)).2
    (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (vol _ S.two_le_X)))) (ae_real.mono fun g hg => ?_)).trans ?_
  · have last : lastVec ℚ n ≠ 0 := (exists_last hn).elim fun i hi h => by simpa [lastVec, hi] using congrFun h i
    have mix (b : Fin n → ℚ) : (fun j => lastBasis j + (intGen k : k) * b j) = mixVec k (lastVec ℚ n) b :=
      funext fun j => congrArg (· + _) (congrFun (cast_lastVec k n) j).symm
    have mix' : (fun j => (intGen k : k) * lastBasis j) = mixVec k 0 (lastVec ℚ n) := funext fun j => by
      rw [mixVec, congrFun (cast_lastVec k n)]
      simp [lastVec, lastBasis]
    have : ∑' b : {b : Fin n → ℚ // b ≠ 0}, rowSum (cut q f) (mixVec k (lastVec ℚ n) b) g = ∑' b, rowTerm f q (lastVec ℚ n) b g :=
      (tsum_congr fun b => rowSum_cut hf hq hg _ b.2).trans (tsum_subtype_eq_of_support_subset (s := {b | b ≠ 0})
        (f := fun b => rowTerm f q (lastVec ℚ n) b g) fun b ne => (Set.indicator_apply_ne_zero.1 ne).1.1)
    simp only [interaction, mix, mix', this, add_sub_cancel_right, rowSum_cut hf hq hg _ last]
    by_cases ne : rowTerm f q 0 (lastVec ℚ n) g = 0
    · simpa [ne] using Set.indicator_nonneg (fun _ _ => S.nonneg) g
    have h := supp hψ S g hg _ _ ne
    rw [Set.indicator_of_mem (by exact ⟨fun j => cast_lastVec k n ▸ (h.1 j).2.mono ((hB.trans hM).trans S.le), h.2⟩)]
    exact S.norm_rowTerm_zero_le hψ hq hℓ _ _
  · rw [integral_indicator_const _ (measurableSet_box _)]
    exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_le_of_le_ofReal (by positivity) (vol _ S.two_le_X)).trans
      (pow_le_pow_right₀ S.one_le_X hC)) S.nonneg

end AutomorphicGLn.Family.GeometricSide₂
