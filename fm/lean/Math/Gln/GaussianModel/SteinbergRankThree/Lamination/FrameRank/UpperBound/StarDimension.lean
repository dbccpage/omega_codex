import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.FundamentalDomain
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function MulOpposite Finset
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {j : Cocycle σ (ι → Hs) (ι → Γ)} {w t p : ι → ℝ} {o : ι} {ψ : ι → Gt → ℝ} {ε μ : ℝ}

theorem integral_thick (o : ι) {F : Set Gt} (f : MeasurableSet F) (m : ∀ b, Measurable (ψ b)) :
    ∫ h : ι → Gt, F.indicator 1 (h o) * ∏ b ∈ univ.erase o, thick o ψ h b = volume.real F * ∏ b ∈ univ.erase o, ∫ u, ψ b u := by
  have : (volume : Measure Gt).IsInvInvariant := Haar.isInvInvariant _
  let _ : Fintype {b // b = o} := Subtype.fintype _
  have a : MeasurePreserving fun h : {b // b = o} → Gt => h ⟨o, rfl⟩ := by convert! volume_preserving_funUnique {b // b = o} Gt
  replace a := (a.prod (.id volume)).comp (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => Gt) (· = o))
  have k : MeasurePreserving (fun h : ι → Gt => (h o, fun b : {b // ¬b = o} => (h b)⁻¹ * h o)) volume (volume.prod volume) :=
    ((MeasurePreserving.id volume).skew_product (g := fun x (y : {b // ¬b = o} → Gt) b => (y b)⁻¹ * x) (by unfold uncurry; fun_prop)
      (.of_forall fun x => (volume_preserving_pi fun _ => (measurePreserving_mul_right volume x).comp (Measure.measurePreserving_inv _)).map_eq)).comp a
  simp only [prod_subtype (p := (¬· = o)) (univ.erase o) (by simp)]
  rw [← integral_indicator_one f, ← integral_fintype_prod_volume_eq_prod, ← integral_prod_mul, ← k.map_eq, integral_map k.aemeasurable]
  · rfl
  · exact (((measurable_const.indicator f).comp measurable_fst).mul (by fun_prop)).aestronglyMeasurable

@[irreducible] def cost : ℕ := (exists_span spans_chi).choose

theorem tendsto_card (o : ι) (q : ∀ b ≠ o, 0 < t b) :
    Tendsto (fun i : σ => (∏ b, (Fintype.card (Jet Hs (ord o t i b)) : ℝ)) * σ.N i ^ 2 / σ.N i ^ Fintype.card (Var (ι → Hs))) σ.𝒰
      (𝓝 (∏ b ∈ univ.erase o, t b ^ 2 / 2)) := by
  have (b : ι) (m : b ∈ univ.erase o) : Tendsto (fun i : σ => (Fintype.card (Jet Hs (ord o t i b)) / σ.N i ^ 2 : ℝ)) σ.𝒰 (𝓝 (t b ^ 2 / 2)) := by
    have n := ne_of_mem_erase m
    simpa [ord, n] using tendsto_card_jet (σ := σ) (P := Hs) (tendsto_exponent_div (q b n).le) (q b n)
  refine (tendsto_finsetProd _ this).congr fun i => ?_
  have e : Fintype.card (Jet Hs 1) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨0, by simp⟩, fun d => Subtype.ext ((Finsupp.degree_eq_zero_iff _).1 (Nat.lt_one_iff.1 d.2))⟩
  have n := σ.N_pos i
  rw [show Fintype.card (Var (ι → Hs)) = ∑ _ : ι, 2 from Fintype.card_sigma, ← prod_pow_eq_pow_sum, ← prod_erase_mul _ _ (mem_univ o),
    ← prod_erase_mul univ _ (mem_univ o), mul_div_mul_right _ _ (by positivity), prod_div_distrib, ord_root, e, Nat.cast_one, mul_one]

variable (σ) in
def Spanning (w : ι → ℝ) (o : ι) (t : ι → ℝ) (μ r : ℝ) : Prop := ∀ 𝕜 : Coef,
  ∃ Δ : Finset Dˣ, ∀ᶠ i : σ in σ.𝒰, ∃ T : Finset ((ι → Hs) → Cl), ((∀ f ∈ T, IsFn 𝕜 f) ∧
    #T ≤ r * (∏ b ∈ univ.erase o, t b ^ 2 / 2) * σ.N i ^ Fintype.card (Var (ι → Hs))) ∧
      ∀ (δ : ι → Dˣ) f, IsFn 𝕜 f → (∀ η ∈ Δ, ∀ z ∈ region _ 0, ‖jets w o (δ · * η) t i f z‖₊ ≤ 1) →
        jets w o δ t i f ∈ Submodule.span 𝕜.int T ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ expo μ i

theorem Spanning.of_tendsto {Δ : Finset Dˣ} {x : σ → ℝ} {r r' : ℝ} (q : ∀ b ≠ o, 0 < t b) (c : Tendsto (fun i => x i / σ.N i ^ 2) σ.𝒰 (𝓝 r)) (l : r < r')
    (h : ∀ 𝕜 : Coef, ∀ᶠ i : σ in σ.𝒰, ∃ T : Finset ((ι → Hs) → Cl), (∀ f ∈ T, IsFn 𝕜 f) ∧ #T ≤ x i * ∏ b, (Fintype.card (Jet Hs (ord o t i b)) : ℝ) ∧
      ∀ f, IsFn 𝕜 f → (∀ δ ∈ Δ, ∀ z ∈ region _ 0, ‖star (ord o t i) o (pull (fun b => expo (w b) i) (fun _ => unitMat δ) f) z‖₊ ≤ 1) →
        star (ord o t i) o f ∈ Submodule.span 𝕜.int T ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ expo μ i) : Spanning σ w o t μ r' := fun 𝕜 => by
  use Δ
  filter_upwards [h 𝕜, (c.mul (tendsto_card o q)).eventually_le_const
    (mul_lt_mul_of_pos_right l (prod_pos fun b m => by have := q b (ne_of_mem_erase m); positivity))] with i ⟨T, f, n, h⟩ c
  refine ⟨T, ⟨f, n.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right c (by positivity)))⟩, fun δ f m b => h _ (isFn_pull m _ _) fun η k z r => ?_⟩
  · have := σ.N_pos i; field_simp
  · simpa [pull_pull, jets, comp_def, Pi.mul_def] using b η k z r

theorem cost_spanning_star_sq_bound (p : ∀ b, 0 < w b) (q : ∀ b ≠ o, 0 < t b) (l : ∑ b ∈ univ.erase o, t b < μ) (e : 0 < ε) :
    Spanning σ w o t μ ((chi + ε) * (∑ b, w b + cost * μ) ^ 2 + ε) := by
  have W : 0 < ∑ b, w b := sum_pos (fun b _ => p b) ⟨o, mem_univ o⟩
  have q' (b) (m : b ∈ univ.erase o) := q b (ne_of_mem_erase m)
  have u : 0 < μ := (sum_nonneg fun b m => (q' b m).le).trans_lt l
  obtain ⟨Δ, h⟩ := (exists_span spans_chi).choose_spec
  rw [← cost.eq_1] at h
  refine .of_tendsto (Δ := Δ) (x := fun i => (chi + ε) * (expo (∑ b, w b) i + cost * expo μ i) ^ 2) q
    (((((tendsto_exponent_div (σ := σ) W.le).add ((tendsto_exponent_div u.le).const_mul (cost : ℝ))).pow 2).const_mul (chi + ε)).congr fun _ => by ring)
    (lt_add_of_pos_right _ e) fun 𝕜 => ?_
  filter_upwards [(tendsto_exponent_atTop W).eventually (h ε e 𝕜), eventually_exponent_add_le u l 1, scaledExponent_sum fun b m => (q' b m).le,
    scaledExponent_sum (S := univ) fun b _ => (p b).le] with i h l e s
  exact h ι _ _ o _ s.symm (ord_root ..) (by rwa [ord, sum_update_of_mem (mem_univ o), sdiff_singleton_eq_erase, ← e, add_comm])

theorem exists_test (δ : ι → Dˣ) {r : ℝ} (h : Spanning σ w o t μ r) (u : 0 < μ) :
    ∃ A, IsOper A ∧ RankLe A (r * ∏ b ∈ univ.erase o, t b ^ 2 / 2) ∧
      ∀ s, L.only .univ s = s → L.app A s = 0 → (∀ η, Small L.toCuts 0 (L.app (jets w o (δ · * η) t) s)) →
        Small L.toCuts (-(μ / 2)) (L.app (jets w o δ t) s) := by
  obtain ⟨y, m⟩ := exists_vertex
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has fun _ : ι => y).exists
  obtain ⟨Δ, h⟩ := h 𝕜
  obtain ⟨T, h⟩ := h.choice
  have : Nonempty (Var (ι → Hs)) := ⟨⟨o, 0⟩⟩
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

def starKer (w : ι → ℝ) (o : ι) (ψ : ι → Gt → ℝ) : L.Sub := ⨅ (δ) (t) (Z) (_ : Inside o ψ δ t Z), LinearMap.ker (L.only Z * L.app (jets w o δ t))

theorem dim_star_of_spanning (k : j.Keeps (piWeight fun b => metric (w b))) (h : ∀ b, IsSimple (ψ b)) (l : ∀ b ≠ o, ∀ u, ψ b u ≤ p b) (u : 0 < μ)
    {r₀ : ℝ} (e : 0 ≤ r₀) (q : ∀ t : ι → ℝ, (∀ b ≠ o, 0 < t b) → (∀ b ≠ o, t b ≤ p b) → Spanning σ w o t μ r₀) :
    dim ((L.sections j).map (starKer L w o ψ).mkQ) ≤
      .ofReal (L.unit * r₀ * (haarRatio ^ Fintype.card ι * (vertexVolume * ∏ b ∈ univ.erase o, ∫ u, ψ b u ^ 2 / 2))) := by
  obtain ⟨F, d⟩ := exists_isDomain
  let S := {h : ι → Gt | h o ∈ F ∧ ∀ b ≠ o, 0 < thick o ψ h b}
  have m : Measurable (thick o ψ) := .of_eval fun b => (h b).measurable.comp (by fun_prop)
  have s : MeasurableSet S := measurableSet_setOfPred.2 ((d.measurable.mem.comp (measurable_pi_apply o)).and
    (.forall fun b => .imp measurable_const (measurable_const.lt m.eval)))
  obtain ⟨κ, _, δ, Y, x, c, v, i⟩ := exists_charts L.isOpen_window L.nonempty s
    ((isCompact_univ_pi fun b => d.bounded.mul ((h b).compact.insert 1).inv).closure_of_subset fun g a b _ =>
      ⟨_, subset_closure a.1, ((g b)⁻¹ * g o)⁻¹, Set.inv_mem_inv.2 ((eq_or_ne b o).imp (by rintro rfl; simp) fun n => subset_tsupport _ (a.2 b n).ne'), by simp⟩)
    (f := thick o ψ) ((Set.Finite.pi fun b => (h b).finite).subset (Set.image_subset_iff.2 fun _ _ _ _ => ⟨_, rfl⟩)) fun x => m (.singleton x)
  have y (k) : Inside o ψ (δ k) (x k) (Y k) :=
    ⟨c.measurable k, fun g a b n => v k g a ▸ ⟨(c.union.le (Set.mem_iUnion.2 ⟨k, g, a, rfl⟩)).2 b n, le_rfl⟩⟩
  choose g a using c.nonempty
  choose A op' r test using fun k => exists_test L (δ k) (q (x k) (fun b n => ((y k).2 _ (a k) b n).1) fun b n => v k _ (a k) ▸ l b n _) u
  have := L.unit_pos; have := chi_pos
  refine (dim_map_le_dim_map (g := LinearMap.pi fun k => L.only (Y k) * L.app (A k)) fun s m z => ?_).trans <|
    (dim_mono (B := .pi .univ fun k => LinearMap.range (L.only (Y k) * L.app (A k))) (by rintro _ ⟨s, -, rfl⟩ k -; exact ⟨s, rfl⟩)).trans <|
    (dim_pi _).trans_le <| (sum_le_sum fun k _ => L.dim_range_le (c.measurable k) (op' k) (r k)).trans ?_
  swap
  · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← d.volume_eq,
      ← integral_thick o d.measurable fun b => ((h b).measurable.pow_const 2).div_const 2]
    specialize i fun x => ∏ b ∈ univ.erase o, x b ^ 2 / 2
    rw [← integral_indicator s] at i
    refine ENNReal.ofReal_le_ofReal (le_of_eq (.trans ?_ (congrArg _ (i.trans (congrArg _ (integral_congr_ae (.of_forall fun g => ?_)))))))
    · rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [Set.inter_eq_left.2 (c.subset k)]; ring
    by_cases n : g ∈ S
    · simp only [Set.indicator_of_mem n, Set.indicator_of_mem n.1, Pi.one_apply, one_mul, thick]
    by_cases f : g o ∈ F
    · obtain ⟨b, m, z⟩ : ∃ b ≠ o, thick o ψ g b ≤ 0 := by simpa [S, f] using n
      exact (Set.indicator_of_notMem n _).trans (mul_eq_zero_of_right _ (prod_eq_zero (i := b) (by simpa)
        (by simpa [thick] using z.antisymm ((h b).nonneg _)))).symm
    · simp [n, f]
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
  refine fun δ t Z i => eq_zero_of_small (L := L.toCuts) (mem_region_pi.2 fun _ => exists_vertex.choose_spec) fun u' => ?_
  obtain ⟨n, l⟩ := exists_nat_ge ((u - u') / (μ / 2))
  exact (small_of_charts k m d c v (b n) i).mono (by linarith [(div_le_iff₀ (half_pos p)).1 l])

theorem dim_star_le (k : j.Keeps (piWeight fun b => metric (w b))) (q : ∀ b, 0 < w b) (h : ∀ b, IsSimple (ψ b)) (l : ∀ b ≠ o, ∀ u, ψ b u ≤ p b) :
    dim ((L.sections j).map (starKer L w o ψ).mkQ) ≤ .ofReal (L.unit * (haarRatio / 2) ^ Fintype.card ι *
      (rate * (∑ b, w b + cost * ∑ b ∈ univ.erase o, p b)) ^ 2 * ∏ b ∈ univ.erase o, ∫ u, ψ b u ^ 2) := by
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ ?_)))
    (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => dim_star_of_spanning (o := o) L k h l
      (add_pos_of_nonneg_of_pos (sum_nonneg fun b m => ((h b).nonneg 1).trans (l b (ne_of_mem_erase m) 1)) e) (by have := chi_pos; positivity)
      fun t a l => cost_spanning_star_sq_bound q a ((sum_le_sum fun b m => l b (ne_of_mem_erase m)).trans_lt (lt_add_of_pos_right _ e)) e)
  · fun_prop
  simp only [mul_pow, rate_sq, integral_div, prod_div_distrib, prod_const, ← card_univ, ← card_erase_add_one (mem_univ o), div_pow]
  field_simp; ring

end SteinbergRankThree.Lam.Upper
