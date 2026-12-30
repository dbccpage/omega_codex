import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.StarDimension

noncomputable section
namespace SteinbergForms.Lam.Lists.Sharp
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory Function MulOpposite Finset
open SteinbergRankThree.Lam.Upper
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (L : Label K (ι → Hs₂) (ι → Γ) (ι → LeafGroup)) {j : Cocycle σ (ι → Hs₂) (ι → Γ)} {w : ι → Width} {X : Width} {t : ι → Finset Width} {o : ι} {ψ : ι → Gd → Finset Width}

def sharpRank (X : Width) (o : ι) (t : ι → Finset Width) (ε : ℝ) : ℝ := (∏ e, (chi + ε) * X e ^ m) * ∏ b ∈ univ.erase o, mass 𝔾 (t b) / m.factorial ^ 2 + ε

def Spanning (σ : Scale) (w : ι → Width) (X : Width) (o : ι) (t : ι → Finset Width) (ε : ℝ) : Prop := ∃ Δ : Finset D'ˣ, ∀ᶠ 𝕜 : Coef in atTop,
  ∀ᶠ i : σ in σ.𝒰, ∃ T : Finset ((ι → Hs₂) → Cl), ((∀ f ∈ T, IsFn 𝕜 f) ∧ #T ≤ sharpRank X o t ε * σ.N i ^ Fintype.card (Var (ι → Hs₂))) ∧
    ∀ (δ : ι → D'ˣ) f, IsFn 𝕜 f → (∀ η ∈ Δ, ∀ z ∈ region _ 0, ‖jets w o (δ · * η) t i f z‖₊ ≤ 1) →
      jets w o δ t i f ∈ Submodule.span 𝕜.int T ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ expo ε i

theorem exists_test (δ : ι → D'ˣ) {μ : ℝ} (s : Spanning σ w X o t μ) (u : 0 < μ) :
    ∃ A, IsOper A ∧ RankLe A (sharpRank X o t μ) ∧
      ∀ s, L.only .univ s = s → L.app A s = 0 → (∀ η, Small L.toCuts 0 (L.app (jets w o (δ · * η) t) s)) →
        Small L.toCuts (-(μ / 2)) (L.app (jets w o δ t) s) := by
  obtain ⟨⟨y, m⟩, Δ, h⟩ := And.intro exists_vertices s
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

theorem dim_star_le (k : j.Keeps (piWeight fun b => metric (w b))) (q : 0 ≤ X) (h : ∀ b, IsStepFunctionCorners (G := 𝔾) (ψ b))
    (span : ∀ᶠ μ in 𝓝[>] 0, ∀ u : ι → Gd, (∀ b ≠ o, (ψ b (u b)).Nonempty) → Spanning σ w X o (fun b => ψ b (u b)) μ)
    : dim ((L.sections j).map (starKer L w o ψ).mkQ) ≤ .ofReal (L.unit * (haarRatio / m.factorial ^ 2) ^ Fintype.card ι *
      𝔾.vol (rate • X) * ∏ b ∈ univ.erase o, staircaseArea (G := 𝔾) (ψ b)) := by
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
    (f := fun μ => ∑ k, L.unit * volume.real (Y k ∩ L.window) * sharpRank X o (x k) μ) (by unfold sharpRank; fun_prop) _ _ ?_)))
    (span.mp (eventually_nhdsWithin_of_forall fun μ (u : 0 < μ) span => ?_))
  · specialize i fun x => ∏ b ∈ univ.erase o, mass 𝔾 (x b)
    rw [← integral_indicator s, integral_congr_ae (.of_forall fun g => ?_), integral_thick o d.measurable fun b => (h b).measurable (mass 𝔾), d.volume_eq] at i
    · have e (k) : L.unit * volume.real (Y k ∩ L.window) * sharpRank X o (x k) 0 = L.unit * chi ^ 2 * 𝔾.vol X /
          (SteinbergForms.m.factorial ^ 2) ^ #(univ.erase o) * (volume.real (Y k) * ∏ b ∈ univ.erase o, mass 𝔾 (x k b)) := by
        simp only [Set.inter_eq_left.2 (c.subset k), sharpRank, DimGroup.vol, Fin.prod_univ_two, prod_div_distrib, prod_const, add_zero]
        ring
      simp only [e, ← mul_sum, i, vol_rate, staircaseArea, ← card_univ, ← card_erase_add_one (mem_univ o), div_pow]
      field_simp; ring
    by_cases n : g ∈ S
    · simp only [Set.indicator_of_mem n, Set.indicator_of_mem n.1, Pi.one_apply, one_mul, thick]
    by_cases f : g o ∈ F
    · obtain ⟨b, m, z⟩ : ∃ b ≠ o, thick o ψ g b = ∅ := by simpa [S, f] using n
      exact (Set.indicator_of_notMem n _).trans (mul_eq_zero_of_right _ (prod_eq_zero (i := b) (by simpa) ((congrArg _ z).trans mass_empty))).symm
    · simp [n, f]
  choose A op' r test using fun k => exists_test L (t := x k) (δ k) 
    (by rw [← v k _ (a k)]; exact span _ (c.union.le (Set.mem_iUnion.2 ⟨k, _, a k, rfl⟩)).2) u
  refine (dim_map_le_dim_map (g := LinearMap.pi fun k => L.only (Y k) * L.app (A k)) fun s m z => ?_).trans <|
    (dim_mono (B := .pi .univ fun k => LinearMap.range (L.only (Y k) * L.app (A k))) (by rintro _ ⟨s, -, rfl⟩ k -; exact ⟨s, rfl⟩)).trans <|
    (dim_pi _).trans_le <| (sum_le_sum fun k _ => L.dim_range_le (c.measurable k) (op' k) (r k)).trans (ENNReal.ofReal_sum_of_nonneg fun k _ => ?_).ge
  swap
  · refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg (prod_nonneg fun e _ => ?_) (prod_nonneg fun b _ => div_nonneg (mass_nonneg ..) (sq_nonneg _))) u.le)
    have : 0 ≤ X e := q e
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

end SteinbergForms.Lam.Lists.Sharp
