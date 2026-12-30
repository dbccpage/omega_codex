import Gln.GaussianModel.SteinbergRankThree.Adic.Place.FieldAtPlace
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws
import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.DeepFields
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CompatiblePrimes

noncomputable section
namespace SteinbergForms.GroundFieldExtension
open GaussianFoundations.Galois Maass Maass.Adic RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology MeasureTheory NumberField
open GaussianFoundations hiding Admissible SizeLe
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {F : Type} [Field F] [NumberField F] {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {𝒱 : Ultrafilter ℕ}

section
open GaussianFoundations.Places GaussianFoundations.Sheaf GaussianFoundations.Motives Lin.Sub Remote

theorem one_le_rkAt (𝓦 : Wide τ F L) {w} {t s : ℝ} (o : HasOrder v (𝓦.div w) t) (p : 0 < t) {f : L.Map Unit Unit} (b : Bdl f.graph) {D : Spot F →₀ ℝ}
    (h : 0 ≤ D) (zero : D w = 0) (d : deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ 𝓦.div D) f.graph = 0) (z : 0 ≤ s) :
    1 ≤ rkAt v s .fst f.graph := by
  classical
  have k : HasOrder v (Finsupp.linearCombination ℝ 𝓦.div D) 0 := by
    refine (HasOrder.sum (t := fun u => D u * if u = w then t else 0) fun u _ => .smul ?_ (h u)).congr (by simp [zero])
    split_ifs with n
    · exact n ▸ o
    have := ordAt_inf (𝓦.div_nonneg u) (𝓦.div_nonneg w) v
    rw [𝓦.div_inf n, (HasOrder.zero v).ordAt, o.ordAt, eq_comm] at this
    exact hasOrder_iff.2 ⟨𝓦.div_nonneg u, le_rfl, by simpa [p.not_ge] using this⟩
  generalize Finsupp.linearCombination ℝ 𝓦.div D = P at k d
  have i : sheaf f.graph ⊓ .ker .fst ≤ ⊥ := le_bot_iff.2 <| sat_eq_bot.1 <| by simpa [sat_sheaf b] using rk_exact .fst f.graph
  have e : (sheaf f.graph ⊓ ideals (Sum.elim (fun _ => P) fun _ => 0)).map .fst = ideal P := by
    refine Sheaf.eq_of_le (by rw [map_le_iff]; intro x h; simpa using mem_ideals.1 h.2 (.inl ())) (by simp [sat_sheaf b]) ?_
    rw [height_map_eq (F := sheaf f.graph ⊓ _) fun x h z => i ⟨h.1, z⟩, height_inf_ideals (by simp [k.effective]) b, height_ideal k.effective]
    have := Degrees.vol_add (Sum.elim (fun _ => 0) fun _ => P) (-P) f.graph
    rw [show (fun i : Unit ⊕ Unit => Sum.elim (fun _ => 0) (fun _ => P) i + -P) = fun i => -Sum.elim (fun _ => P) (fun _ => 0) i by
      funext i; cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> abel] at this
    simp [deg, ddeg, this] at d ⊢; linarith
  grw [rkAt_eq _ _ _ b, tail_anti (e.ge.trans (map_mono _ inf_le_left)), k.tail_ideal z]
  simp [z.not_gt]

theorem one_le_rkAt_pow (𝓦 : Wide τ F L) {w} (o : 0 < ord (𝓦.div (some w)) v) {a : F} (h : Spot.abs (some w) a ≤ 1) {s : ℝ} (z : 0 ≤ s) :
    1 ≤ rkAt v s .fst (𝓦.act ((Chart.unit τ).kernel (asMatrix fun i => a ^ τ.N i))).graph := by
  classical
  have adm : Adic.Admissible (asMatrix fun i : τ => a ^ τ.N i) := .pow a (C := 1) (by simp)
  obtain ⟨D, p, d⟩ := adm.exists_sizeLe
  refine one_le_rkAt 𝓦 (hasOrder_ord (𝓦.div_nonneg _) o) o (𝓦.bdl_graph _ adm) (D := D.erase (some w)) (fun u => ?_) (by simp)
    (𝓦.deg_graph _ adm fun u => ?_) z <;> obtain rfl | n := eq_or_ne u (some w)
  · simp
  · simpa [n] using p u
  · refine fun c l => .of_forall fun i _ _ => le_trans ?_ (Real.one_le_exp (mul_nonneg (by simpa using l.le) (by simp)))
    simpa [Spot.abs] using pow_le_one₀ (n := τ.N i) (AbsoluteValue.nonneg ..) h
  · rw [Finsupp.erase_ne n]; exact d u

end

variable [SteinbergRankThree.Datum]

theorem exists_prime (φ : F →+* Cl) : ∃ p : Ideles.Place F, (ℓ : 𝓞 F) ∈ p.asIdeal ∧ ∀ a, ‖φ a‖ ≤ 1 → Spot.abs (some p) a ≤ 1 := by
  let Q : Ideal (𝓞 F) :=
    { carrier := {a | ‖φ a‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} h k => by simpa using (IsUltrametricDist.norm_add_le_max (φ a) (φ b)).trans_lt (max_lt h k)
      smul_mem' := fun a b h => by simpa using (mul_le_of_le_one_left (norm_nonneg _) (Decomposition.norm_le_one φ a)).trans_lt h }
  have mem a : a ∈ Q ↔ ‖φ a‖ < 1 := .rfl
  have m : (ℓ : 𝓞 F) ∈ Q := by simpa [mem] using inv_lt_one_of_one_lt₀ Bop.one_lt
  let p : Ideles.Place F := ⟨Q, ⟨by simp [Ideal.eq_top_iff_one, mem], fun {a b} h => by
    contrapose! h; simp only [mem, not_lt] at h ⊢; simpa using one_le_mul_of_one_le_of_one_le h.1 h.2⟩,
    (Submodule.ne_bot_iff _).2 ⟨_, m, mod_cast (Fact.out : ℓ.Prime).ne_zero⟩⟩
  refine ⟨p, m, fun a l => ?_⟩
  suffices p.valuation F a ≤ 1 from (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p)).2 this
  by_contra! k
  have z : a ≠ 0 := by rintro rfl; simp at k
  replace k := (Valuation.one_lt_val_iff _ z).1 k
  obtain ⟨n, d, e⟩ := p.exists_primeCompl_mul_eq_of_integer a⁻¹ k.le
  have small : ‖φ n‖ < 1 := (p.valuation_lt_one_iff_mem (K := F) n).1 (by
    change p.valuation F (algebraMap _ _ n) < 1
    rw [← e, map_mul]; exact mul_lt_of_lt_of_le_one k (p.valuation_le_one _))
  refine d.2 ((mem _).2 ?_)
  rw [show (d.1 : F) = a * n from (inv_mul_eq_iff_eq_mul₀ z).1 e, map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) l).trans_lt small

theorem exists_conj {φ ψ : F →+* Cl} (h : ∀ a, ‖φ a‖ ≤ 1 → ‖ψ a‖ ≤ 1) : ∃ σ : Cl ≃ₐ[ℚ_[ℓ]] Cl, ∀ a, σ (φ a) = ψ a := by
  have pos : (0 : ℝ) < ℓ := one_pos.trans Bop.one_lt
  have le a : ‖ψ a‖ ≤ ‖φ a‖ * ℓ := by
    obtain rfl | z := eq_or_ne a 0
    · simp
    obtain ⟨n, x, y⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 ((map_ne_zero φ).2 z)) Bop.one_lt
    have := h (a * ℓ ^ (n + 1))
    simp only [map_mul, map_zpow₀, map_natCast, norm_mul, norm_zpow, norm_ell, inv_zpow, mul_inv_le_iff₀ (zpow_pos pos _), one_mul] at this
    grw [this y, zpow_add_one₀ pos.ne', x]
  let B := Field.powerBasisOfFiniteOfSeparable ℚ F
  let m := minpoly ℚ_[ℓ] (φ B.gen)
  have : ‖m.aeval (ψ B.gen)‖ ≤ ‖m.aeval (φ B.gen)‖ * ℓ := by
    simp only [Polynomial.aeval_eq_sum_range]
    generalize m.coeff = c
    refine (DenseRange.piMap fun _ : ℕ => Padic.denseRange_ratCast ℓ).induction_on c (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
    simpa [Algebra.smul_def] using le (∑ i ∈ .range (m.natDegree + 1), q i * B.gen ^ i)
  obtain ⟨σ, e⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ_[ℓ]) (x := ψ B.gen) (Algebra.IsAlgebraic.isAlgebraic (φ B.gen)) (by simpa [m] using this)
  exact ⟨σ, AlgHom.congr_fun (B.algHom_ext (f := (σ.toRingHom.comp φ).toRatAlgHom) (g := ψ.toRatAlgHom) e)⟩

theorem norm_conj (σ : Cl ≃ₐ[ℚ_[ℓ]] Cl) (x : Cl) : ‖σ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv σ x).symm

theorem ordinary_conj (σ : Cl ≃ₐ[ℚ_[ℓ]] Cl) {ι : τ → Type} {a : ∀ i, Matrix (ι i) (ι i) Cl} : Ordinary a → Ordinary fun i => (a i).map σ
  | ⟨⟨C, b⟩, 𝕜, c⟩ => ⟨⟨C, by simpa [norm_conj] using b⟩, ⟨𝕜.field.map σ.toAlgHom⟩, c.mono fun _ h u v => ⟨_, h u v, rfl⟩⟩

theorem exists_twist (K : Lin) [Tensor K] [ValuedField K] (A : AdicField τ K) (σ : Cl ≃ₐ[ℚ_[ℓ]] Cl) : ∃ B : AdicField τ K,
    ∀ {ι : τ → Type} (R : Chart ι) (a), B.matrices.act (R.kernel a) = A.matrices.act (R.kernel fun i => (a i).map σ) := by
  have e {ι : τ → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) Cl) := (R.kernel_map a (fun _ => σ) fun _ => map_zero _).symm
  let 𝓜 := A.matrices
  have o := @ordinary_conj τ _ σ
  refine ⟨{
    matrices.act k := 𝓜.act fun i x y => σ (k i x y)
    matrices.act_unit := by rw [e, ← 𝓜.act_unit]; simp
    matrices.act_congr R a b h k c := by rw [e, e]; exact 𝓜.act_congr R (o h) (o k) (c.mono fun _ h => by rw [h])
    matrices.act_add R a b h k := by rw [e, e, e, ← 𝓜.act_add R (o h) (o k)]; simp only [Matrix.map_add _ (map_add σ)]
    matrices.act_mul R a b h k := by rw [e, e, e, ← 𝓜.act_mul R (o h) (o k)]; congr 2; ext; simp [Matrix.mul_apply]
    matrices.act_tens R R' d a b h k := by rw [e, e, e, ← 𝓜.act_tens R R' d (o h) (o k)]; congr 2; ext; simp
    matrices.perm_act R g a h := by rw [e, e]; exact 𝓜.perm_act R g (o h)
    act_null R a h n := (congrArg 𝓜.act (e R a)).trans (A.act_null R (o h) (nullMatrix_iff.2 (by simpa [norm_conj] using nullMatrix_iff.1 n)))
    dvd := A.dvd
    act_le R a t h l := by dsimp only; rw [e]; exact A.act_le R (o h) (by simpa [norm_conj] using l) }, fun R a => congrArg 𝓜.act (e R a)⟩

variable {W : AllFields τ L}

theorem exists_fieldAt_conj (A : FieldAt W 𝒱 v) (σ : Cl ≃ₐ[ℚ_[ℓ]] Cl) : ∃ B : FieldAt W 𝒱 v, ∀ a, σ (B.deep.num a) = A.deep.num a := by
  obtain ⟨V, ⟨free, hat, sup, num, act⟩, eq⟩ := A
  obtain ⟨B, e⟩ := exists_twist V.K ‹_› σ
  refine ⟨@FieldAt.mk _ _ _ _ _ _ _ _ _ V B ⟨free, hat, sup, σ.symm.toRingHom.comp num, fun j ι R a adm b => ?_⟩ eq, fun _ => σ.apply_symm_apply _⟩
  obtain ⟨𝕜, m⟩ := Limit.exists_coef ((σ.symm.toRingHom.comp num).comp j)
  have o : Ordinary _ := ⟨b, 𝕜, .of_forall fun _ _ _ => m _⟩
  have k i : ((a i).map ((σ.symm.toRingHom.comp num).comp j)).map σ = (a i).map (num.comp j) := by ext; exact σ.apply_symm_apply _
  have o' := ordinary_conj σ o
  simp only [k] at o'
  rw [act j R a adm o'.bounded, ordMap, ordMap, ite_eq_left o, ite_eq_left o', e]; simp only [k]

theorem norm_num_le (A : FieldAt W 𝒱 v) (j : F →+* Qbar) {w} (o : 0 < ord ((W.wide j).div (some w)) v) {a : F} (h : Spot.abs (some w) a ≤ 1) :
    ‖A.deep.num (j a)‖ ≤ 1 := by
  by_contra! big
  set c := A.deep.num (j a)
  have t := Real.logb_pos Bop.one_lt big
  have s : OrdScalar fun i : τ.outer 𝒱 => c ^ (τ.outer 𝒱).N i := by simpa using OrdScalar.zpow (σ := τ.outer 𝒱) c (n := fun i => (τ.outer 𝒱).N i) 1 (by simp)
  have e := A.deep.hat_act j (.unit _) (asMatrix fun i => a ^ (τ.outer 𝒱).N i) (fun _ => .pow a (C := 1) (by simp))
    (s.bounded.imp fun _ h => by simpa using h)
  have n := norm_scalarOp (K := A.K) (t := -Real.logb ℓ ‖c‖) (.of_forall fun _ => pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans big)))
    (tendsto_nhds_of_eventually_eq (((τ.outer 𝒱).tendsto_N.eventually_ne_atTop 0).mono fun i n => by
      rw [norm_pow, Real.logb_pow, neg_neg, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n)])) s
  have act := act_scalarOp n
  replace e : (A.lim fun _ => ((W.wide j).act ((Chart.unit τ).kernel (asMatrix fun i => a ^ τ.N i))).graph) =
      (Bop.val (scalarOp A.K fun i => c ^ (τ.outer 𝒱).N i)).graph := by
    rw [A.hat_eq] at e
    exact e.trans (congrArg (fun a => (ordMap A.K (.unit _) a).graph) (by ext; simp [c]))
  generalize Bop.val (scalarOp A.K fun i => c ^ (τ.outer 𝒱).N i) = g at e act
  have one : 1 ≤ test (Real.logb ℓ ‖c‖) .fst g.graph := e ▸ A.le_test_lim
    (.of_forall fun _ => le_testAt_of fun u k => one_le_rkAt_pow _ o h (mul_nonneg k.1 (mul_nonneg (ord_place_nonneg ..) t.le))) t
  have l : g.act ((lat g.graph).map .fst) ≤ ball 0 := act_le_iff.2 fun _ n => (mem_preact _).2 <| by
    obtain ⟨z, m, rfl⟩ := Lin.Sub.mem_map.1 n
    exact map_ball_le .snd 0 (Lin.Sub.mem_map.2 ⟨z, m.2, .symm (by simpa [Lin.Map.mem_graph, Hom.map_graph] using m.1)⟩)
  have : (lat g.graph).map .fst ≤ ball (Real.logb ℓ ‖c‖) := by simpa [act] using (twist (Real.logb ℓ ‖c‖)).mono l
  norm_num [test, len_of_le this] at one

omit [SteinbergRankThree.Datum] in
theorem le_measure_ord_pos {U V : L.Div} {μ} (h : PlaceLaw V μ) (z : 0 ≤ U) (le : U ≤ V) : ddeg U / ddeg V ≤ μ.real {v | 0 < ord U v} := by
  have m : MeasurableSet {v | 0 < ord U v} := measurableSet_lt measurable_const (measurable_ord_place U)
  rw [← integral_indicator_one m, h.integral_eq, ← GaussianFoundations.Places.integral_order z]
  simp only [← Set.indicator_mul_right _ (GaussianFoundations.Places.order V), Pi.one_apply, mul_one]
  refine div_le_div_of_nonneg_right (integral_mono_ae (GaussianFoundations.Places.integrable_order _) ((GaussianFoundations.Places.integrable_order _).indicator m) ?_) h.1.2.le
  filter_upwards [ae_ord_eq_order U, Motives.ae_hasOrder z, Motives.ae_hasOrder h.1.1] with v e a b
  have k := Motives.ordAt_inf z h.1.1 v
  rw [inf_eq_left.2 le, left_eq_inf, a.ordAt, b.ordAt, ENNReal.ofReal_le_ofReal_iff b.nonneg] at k
  by_cases o : 0 < ord U v
  · rwa [Set.indicator_of_mem (by exact o)]
  · rwa [Set.indicator_of_notMem (by exact o), ← e, ← not_lt]

variable (W) in
theorem exists_selecting [HasCopies L] (free : (𝒱 : Filter ℕ) ≤ atTop) (dvd : ∀ n : ℕ+, ∀ᶠ i in τ.𝒰, (n : ℕ) ∣ τ.N i) (j : F →+* Qbar) {φ : F →+* Cl}
    {p : Ideles.Place F} (h : (ℓ : 𝓞 F) ∈ p.asIdeal ∧ ∀ a, ‖φ a‖ ≤ 1 → Spot.abs (some p) a ≤ 1) :
    ∃ P, (Module.finrank ℚ F : ENNReal)⁻¹ ≤ placesOf (ellDiv W) P ∧ (∀ v : P, 0 < ord (ellDiv W) v ∧ 0 < ord ((W.wide j).div (some p)) v) ∧
      ∃ A : ∀ v : P, FieldAt W 𝒱 v, ∀ v a, (A v).deep.num (j a) = φ a := by
  have le : W.part j (some p) ≤ W.rat.div ellSpot := by
    rw [show W.rat.div ellSpot = _ from (W.part_rat (j.comp (Rat.castHom F)) _).symm, ← W.sum_part]
    exact Finset.single_le_sum (fun w _ => W.part_nonneg j w)
      ((mem_placesAbove₂ _).2 (congrArg some ((Motives.Fields.NumberFieldEmbedding.under_rat (p := ⟨ℓ, Fact.out⟩)).2 h.1)))
  have law := (placeLaw_ellDiv W).smul (inv_pos.2 Place.log_pos)
  rw [show (Real.log ℓ)⁻¹ • ellDiv W = _ from inv_smul_smul₀ Place.log_pos.ne' _] at law
  have big := le_measure_ord_pos law (W.part_nonneg j _) le
  rw [W.divisorDegree_part_eq_weight_div_finrank, Wide.divisorDegree_div, W.unit_rat, div_one] at big
  let P := {v | 0 < ord (ellDiv W) v ∧ 0 < ord ((W.wide j).div (some p)) v}
  have (v : P) : ∃ B : FieldAt W 𝒱 v, ∀ a, B.deep.num (j a) = φ a := by
    obtain ⟨A⟩ := nonempty_fieldAt W free dvd v.2.1
    obtain ⟨σ, s⟩ := exists_conj (ψ := A.deep.num.comp j) fun a k => norm_num_le A j v.2.2 (h.2 a k)
    exact (exists_fieldAt_conj A σ).imp fun B b a => σ.injective ((b _).trans (s a).symm)
  refine ⟨P, le_trans ?_ ((ENNReal.ofReal_le_of_le_toReal big).trans (measure_mono_ae ?_)), (·.2), Classical.skolem.1 this⟩
  · rw [ENNReal.ofReal_div_of_pos (mod_cast Module.finrank_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← one_div]
    gcongr; exact_mod_cast Motives.Fields.NumberFieldEmbedding.weight_pos _
  filter_upwards [(placeLaw_ellDiv W).ae_ord_pos] with v o (k : 0 < ord (_ • _) v)
  rw [ord_place_smul v ((W.wide j).div_nonneg _) (Nat.cast_nonneg _)] at k
  exact ⟨o, pos_of_mul_pos_right k (Nat.cast_nonneg _)⟩

end SteinbergForms.GroundFieldExtension
