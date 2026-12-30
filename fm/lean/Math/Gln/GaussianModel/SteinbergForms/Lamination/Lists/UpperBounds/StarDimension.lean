import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.FundamentalDomainReduction
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergForms.Lam.Lists

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Upper Filter Topology MeasureTheory Function MulOpposite Finset
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (L : Label K (ι → Hs₂) (ι → Γ) (ι → LeafGroup)) {j : Cocycle σ (ι → Hs₂) (ι → Γ)} {w p : ι → Width} {t : ι → Finset Width} {o : ι} {ψ : ι → Gd → Finset Width} {ε : ℝ}

theorem integral_thick (o : ι) {F : Set Gd} (f : MeasurableSet F) {ψ : ι → Gd → ℝ} (m : ∀ b, Measurable (ψ b)) :
    ∫ h : ι → Gd, F.indicator 1 (h o) * ∏ b ∈ univ.erase o, ψ b ((h b)⁻¹ * h o) = volume.real F * ∏ b ∈ univ.erase o, ∫ u, ψ b u := by
  let _ : Fintype {b // b = o} := Subtype.fintype _
  have a : MeasurePreserving fun h : {b // b = o} → Gd => h ⟨o, rfl⟩ := by convert! volume_preserving_funUnique {b // b = o} Gd
  replace a := (a.prod (.id volume)).comp (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => Gd) (· = o))
  have k : MeasurePreserving (fun h : ι → Gd => (h o, fun b : {b // ¬b = o} => (h b)⁻¹ * h o)) volume (volume.prod volume) :=
    ((MeasurePreserving.id volume).skew_product (g := fun x (y : {b // ¬b = o} → Gd) b => (y b)⁻¹ * x) (by unfold uncurry; fun_prop)
      (.of_forall fun x => (volume_preserving_pi fun _ => (measurePreserving_mul_right volume x).comp (Measure.measurePreserving_inv _)).map_eq)).comp a
  simp only [prod_subtype (p := (¬· = o)) (univ.erase o) (by simp)]
  rw [← integral_indicator_one f, ← integral_fintype_prod_volume_eq_prod, ← integral_prod_mul, ← k.map_eq, integral_map k.aemeasurable]
  exact (((measurable_const.indicator f).comp measurable_fst).mul (by fun_prop)).aestronglyMeasurable

@[irreducible] def cost : ℕ := (exists_span spans_chi).choose

theorem tendsto_card (o : ι) (t) : Tendsto (fun i : σ => (#(ord o t i) : ℝ) * σ.N i ^ Fintype.card (Var Hs₂) / σ.N i ^ Fintype.card (Var (ι → Hs₂))) σ.𝒰
    (𝓝 (∏ b ∈ univ.erase o, mass 𝔾 (t b) / m.factorial ^ 2)) := by
  refine (tendsto_finsetProd _ fun b _ => (isShape_stair (σ := σ) 𝔾 (t b)).2).congr fun i => ?_
  have n := σ.N_pos i
  rw [pow_card_pi (ι := ι), ord, card_piJets, ← prod_erase_mul univ _ (mem_univ o), ← prod_erase_mul univ _ (mem_univ o), mul_div_mul_right _ _ (by positivity),
    ite_eq_left rfl, card_singleton, mul_one, Nat.cast_prod, ← prod_div_distrib]
  exact prod_congr rfl fun b h => by rw [ite_eq_right (ne_of_mem_erase h)]

def starRank (w p : ι → Width) (o : ι) (t : ι → Finset Width) (ε : ℝ) : ℝ :=
  (∏ e, (chi + ε) * (∑ b, w b e + cost * (∑ b ∈ univ.erase o, p b e + ε)) ^ m) * ∏ b ∈ univ.erase o, mass 𝔾 (t b) / m.factorial ^ 2 + ε

variable (σ) in
theorem exists_spanning (q : ∀ b, (w b).Pos) (z : ∀ b ≠ o, 0 ≤ p b) (l : ∀ b ≠ o, ∀ a ∈ t b, a ≤ p b) (u : 0 < ε) : ∃ Δ : Finset D'ˣ, ∀ᶠ 𝕜 : Coef in atTop,
    ∀ᶠ i : σ in σ.𝒰, ∃ T : Finset ((ι → Hs₂) → Cl), ((∀ f ∈ T, IsFn 𝕜 f) ∧ #T ≤ starRank w p o t ε * σ.N i ^ Fintype.card (Var (ι → Hs₂))) ∧
      ∀ (δ : ι → D'ˣ) f, IsFn 𝕜 f → (∀ η ∈ Δ, ∀ z ∈ region _ 0, ‖jets w o (δ · * η) t i f z‖₊ ≤ 1) →
        jets w o δ t i f ∈ Submodule.span 𝕜.int T ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ expo ε i := by
  classical
  obtain ⟨R, h⟩ := (exists_span spans_chi).choose_spec
  rw [← cost.eq_1] at h
  obtain ⟨Δ, v⟩ := exists_finset_units R
  refine ⟨Δ⁻¹, (h ε u).mono fun 𝕜 ⟨n₀, h⟩ => ?_⟩
  have c := (tendsto_finsetProd univ fun e _ => (((tendsto_finsetSum univ fun b _ => tendsto_exponent_div (σ := σ) (q b e).le).add
    (((tendsto_finsetSum (univ.erase o) fun b k => tendsto_exponent_div (t := p b e) (z b (ne_of_mem_erase k) e)).add (tendsto_exponent_div u.le)).const_mul (cost : ℝ))).pow
      m).const_mul (chi + ε)).mul (tendsto_card o t)
  filter_upwards [c.eventually_le_const (lt_add_of_pos_right _ u), eventually_all.2 fun e => (tendsto_exponent_atTop (σ := σ) (q o e)).eventually_ge_atTop n₀,
    eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => Below.jets (σ := σ) (fun a k => ⟨_, mem_singleton_self _, l b n a k⟩) m] with i c big l
  obtain ⟨T, f, n, h⟩ := h ι (widthExponents w i) o _ (fun e => ∑ b ∈ univ.erase o, expo (p b e) i + expo ε i) (expo ε i) (isRooted_ord o t i)
    (fun e => (big e).trans (single_le_sum_of_canonicallyOrdered (f := (widthExponents w i · e)) (mem_univ o))) (by simp) fun d k e => by
      rw [mem_ord] at k
      rw [← sum_erase (a := o) _ (by simp [orders, k.1, Finsupp.degree_eq_sum, Finsupp.split_apply])]
      refine le_add_right (sum_le_sum fun b n => ?_)
      obtain ⟨a, x, y⟩ := mem_staircaseJets.1 (l b (ne_of_mem_erase n) (k.2 b (ne_of_mem_erase n)))
      exact mem_singleton.1 x ▸ (y e).le
  refine ⟨T, ⟨f, n.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right c (by positivity)))⟩, fun δ f k b => h _ (isFn_pull k _ _) fun x r y => ?_⟩
  · have := σ.N_pos i
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm (#(ord o t i) : ℝ), ← mul_assoc, pow_card_pi, ← prod_mul_distrib]
    congr! 2 with e
    rw [Fintype.card_fin, mul_assoc, ← mul_pow]; congr 2
    push_cast [← sum_div, widthExponents]; field_simp
  · obtain ⟨η, k, y⟩ := v x r y
    exact ⟨_, y, fun z r => by simpa only [pull_pull, jets, comp_def, Pi.mul_def (M := fun _ : ι => LocalGL₂), map_mul, map_inv] using b η⁻¹ (inv_mem_inv k) z r⟩

theorem exists_test (δ : ι → D'ˣ) {μ : ℝ} (q : ∀ b, (w b).Pos) (z : ∀ b ≠ o, 0 ≤ p b) (l : ∀ b ≠ o, ∀ a ∈ t b, a ≤ p b) (u : 0 < μ) :
    ∃ A, IsOper A ∧ RankLe A (starRank w p o t μ) ∧
      ∀ s, L.only .univ s = s → L.app A s = 0 → (∀ η, Small L.toCuts 0 (L.app (jets w o (δ · * η) t) s)) →
        Small L.toCuts (-(μ / 2)) (L.app (jets w o δ t) s) := by
  obtain ⟨⟨y, m⟩, Δ, h⟩ := And.intro exists_vertices (exists_spanning σ q z l u)
  obtain ⟨𝕜, k, h⟩ := ((Coef.eventually_has fun _ : ι => y).and h).exists
  obtain ⟨T, h⟩ := h.choice
  have : Nonempty (Var (ι → Hs₂)) := ⟨⟨o, 0, 0⟩⟩
  obtain ⟨A, a, r, d⟩ := exists_detect (t := T) (mem_region_pi.2 fun _ => m) k (h.mono fun i h => h.1)
  refine ⟨_, a.comp (isOper_jets w o δ t), fun r' l => (r r' l).mono fun 𝕜 h => (h.and (isFn_jets (𝕜 := 𝕜) w o δ t)).mono
    fun i ⟨⟨B, c, h⟩, k⟩ => ⟨B, c, fun f m => h _ (k f m)⟩, fun s e z b => ?_⟩
  refine small_app (𝕜 := 𝕜) (α := Option Δ) (A := fun k => k.elim (fun i f => A i (jets w o δ t i f)) fun η => jets w o (δ · * η.1) t)
    (u := fun k => k.elim (-(2 * μ)) 0) (Option.rec (a.comp (isOper_jets ..)) fun _ => isOper_jets ..) (isOper_jets ..)
    (Option.rec ((d.and (isFn_jets (𝕜 := 𝕜) w o δ t)).mono fun i h f m => h.1.1.isFn (h.2 f m)) fun _ => isFn_jets _ _ _ _) (isFn_jets _ _ _ _) e
    (Option.rec (by simpa only [Option.elim, z] using .zero) fun η => b η) ?_
  filter_upwards [h, d, size_le_inv_pow_exponent (s := -(2 * μ)) (t := μ) (by linarith) (by linarith),
    inv_pow_exponent_le_size (s := μ) (t := -(2 * μ / 3)) (by linarith), mul_size_le 2 (s := -(2 * μ / 3)) (t := -(μ / 2)) (by linarith)] with i h d u v x f m b z r
  exact (d.2 _ _ (h.2 δ f m fun η k z r => (b (some ⟨η, k⟩) z r).trans (size_zero i).le) (fun z r => (b none z r).trans u) z r).trans
    ((mul_le_mul_right v 2).trans x)

def starKer (w : ι → Width) (o : ι) (ψ : ι → Gd → Finset Width) : L.Sub := ⨅ (δ) (t) (Z) (_ : Inside o ψ δ t Z), LinearMap.ker (L.only Z * L.app (jets w o δ t))

theorem dim_star_le (k : j.Keeps (piWeight fun b => metric (w b))) (q : ∀ b, (w b).Pos) (h : ∀ b, IsStepFunctionCorners (G := 𝔾) (ψ b)) (pos : ∀ b ≠ o, 0 ≤ p b)
    (l : ∀ b ≠ o, ∀ u, ∀ a ∈ ψ b u, a ≤ p b) : dim ((L.sections j).map (starKer L w o ψ).mkQ) ≤ .ofReal (L.unit * (haarRatio / m.factorial ^ 2) ^ Fintype.card ι *
      𝔾.vol (rate • (∑ b, w b + (cost : ℝ) • ∑ b ∈ univ.erase o, p b)) * ∏ b ∈ univ.erase o, staircaseArea (G := 𝔾) (ψ b)) := by
  obtain ⟨F, d⟩ := exists_isDomain
  let S := {h : ι → Gd | h o ∈ F ∧ ∀ b ≠ o, (thick o ψ h b).Nonempty}
  have m (b) (f : Finset Width → Prop) : Measurable fun g => f (thick o ψ g b) := ((h b).measurable f).comp (by fun_prop)
  have s : MeasurableSet S := measurableSet_setOfPred.2 ((d.measurable.mem.comp (measurable_pi_apply o)).and
    (.forall fun b => .imp measurable_const (m b _)))
  choose C compact sub using fun b => (h b).bounded
  obtain ⟨κ, _, δ, Y, x, c, v, i⟩ := exists_charts L.isOpen_window L.nonempty s
    ((isCompact_univ_pi fun b => d.bounded.mul ((compact b).insert 1).inv).closure_of_subset fun g a b _ =>
      ⟨_, subset_closure a.1, ((g b)⁻¹ * g o)⁻¹, Set.inv_mem_inv.2 ((eq_or_ne b o).imp (by rintro rfl; simp) fun n => sub b _ (a.2 b n)), by simp⟩)
    (f := thick o ψ) ((Set.Finite.pi fun b => (h b).finite).subset (Set.image_subset_iff.2 fun _ _ _ _ => ⟨_, rfl⟩)) fun x =>
    measurableSet_setOfPred.2 (by simpa only [Set.mem_singleton_iff, funext_iff] using Measurable.forall fun b => m b (· = x b))
  have y (k) : Inside o ψ (δ k) (x k) (Y k) :=
    ⟨c.measurable k, fun g a b n => v k g a ▸ ⟨(c.union.le (Set.mem_iUnion.2 ⟨k, g, a, rfl⟩)).2 b n, .rfl⟩⟩
  choose g a using c.nonempty
  have := L.unit_pos; have := chi_pos
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
    (f := fun μ => ∑ k, L.unit * volume.real (Y k ∩ L.window) * starRank w p o (x k) μ) (by unfold starRank; fun_prop) _ _ ?_)))
    (eventually_nhdsWithin_of_forall fun μ (u : 0 < μ) => ?_)
  · specialize i fun x => ∏ b ∈ univ.erase o, mass 𝔾 (x b)
    rw [← integral_indicator s, integral_congr_ae (.of_forall fun g => ?_), integral_thick o d.measurable fun b => (h b).measurable (mass 𝔾), d.volume_eq] at i
    · have e (k) : L.unit * volume.real (Y k ∩ L.window) * starRank w p o (x k) 0 = L.unit * chi ^ 2 * 𝔾.vol (∑ b, w b + (cost : ℝ) • ∑ b ∈ univ.erase o, p b) /
          (SteinbergForms.m.factorial ^ 2) ^ #(univ.erase o) * (volume.real (Y k) * ∏ b ∈ univ.erase o, mass 𝔾 (x k b)) := by
        simp only [Set.inter_eq_left.2 (c.subset k), starRank, DimGroup.vol, Fin.prod_univ_two, prod_div_distrib, prod_const, add_zero, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul]
        ring
      simp only [e, ← mul_sum, i, vol_rate, staircaseArea, ← card_univ, ← card_erase_add_one (mem_univ o), div_pow]
      field_simp; ring
    by_cases n : g ∈ S
    · simp only [Set.indicator_of_mem n, Set.indicator_of_mem n.1, Pi.one_apply, one_mul, thick]
    by_cases f : g o ∈ F
    · obtain ⟨b, m, z⟩ : ∃ b ≠ o, thick o ψ g b = ∅ := by simpa [S, f] using n
      exact (Set.indicator_of_notMem n _).trans (mul_eq_zero_of_right _ (prod_eq_zero (i := b) (by simpa) ((congrArg _ z).trans mass_empty))).symm
    · simp [n, f]
  choose A op' r test using fun k => exists_test L (t := x k) (δ k) q pos (fun b n => v k _ (a k) ▸ l b n _) u
  refine (dim_map_le_dim_map (g := LinearMap.pi fun k => L.only (Y k) * L.app (A k)) fun s m z => ?_).trans <|
    (dim_mono (B := .pi .univ fun k => LinearMap.range (L.only (Y k) * L.app (A k))) (by rintro _ ⟨s, -, rfl⟩ k -; exact ⟨s, rfl⟩)).trans <|
    (dim_pi _).trans_le <| (sum_le_sum fun k _ => L.dim_range_le (c.measurable k) (op' k) (r k)).trans (ENNReal.ofReal_sum_of_nonneg fun k _ => ?_).ge
  swap
  · refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg (prod_nonneg fun e _ => ?_) (prod_nonneg fun b _ => div_nonneg (mass_nonneg ..) (sq_nonneg _))) u.le)
    have := sum_nonneg fun b (_ : b ∈ univ) => (q b e).le
    have : 0 ≤ ∑ b ∈ univ.erase o, p b e := sum_nonneg fun b k => pos b (ne_of_mem_erase k) e
    positivity
  replace z (k) : L.only (Y k) (L.app (A k) s) = 0 := congrFun z k
  have p := u
  have all (k s) : L.only .univ (L.only (Y k) s) = L.only (Y k) s := by rw [Cuts.only_only .univ (c.measurable k), Set.univ_inter]
  obtain ⟨u, b⟩ := (eventually_all.2 fun k => eventually_small (all k (L.app (jets w o (δ k) (x k)) s))).exists
  replace b (n : ℕ) : ∀ k, Small L.toCuts (u - n * (μ / 2)) (L.only (Y k) (L.app (jets w o (δ k) (x k)) s)) := by
    induction n with
    | zero => simpa using b
    | succ n b =>
      intro a
      have := (test a (L.only (Y a) (op (dilate K (-(u - n * (μ / 2)))) • s)) (all ..) (by rw [← Cuts.only_app _ (op' a), map_smul, map_smul, z, smul_zero])
        fun η => by
          rw [← Cuts.only_app _ (isOper_jets ..), map_smul, map_smul]
          exact ((small_of_charts k m d c v b ((y a).mul η)).dilate _).mono (by simp)).dilate (u - n * (μ / 2))
      rw [← Cuts.only_app _ (isOper_jets ..), map_smul, map_smul, smul_smul, ← op_mul, ← dilate_add, neg_add_cancel, dilate_zero, op_one, one_smul] at this
      exact this.mono (by push_cast; linarith)
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [starKer, Submodule.mem_iInf]
  refine fun δ t Z i => eq_zero_of_small (L := L.toCuts) (mem_region_pi.2 fun _ => exists_vertices.choose_spec) fun u' => ?_
  obtain ⟨n, l⟩ := exists_nat_ge ((u - u') / (μ / 2))
  exact (small_of_charts k m d c v (b n) i).mono (by linarith [(div_le_iff₀ (half_pos p)).1 l])

end SteinbergForms.Lam.Lists
