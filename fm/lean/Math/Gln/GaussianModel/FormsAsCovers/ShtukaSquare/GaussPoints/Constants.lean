import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.MaassForms.Classes.Product.Basic
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open GaussianFoundations.Galois GaussianFoundations.Laurent Maass Filter Topology Function RankTwoForms RankTwoForms.ValuedField
open GaussianFoundations
open QuaternionForms (CField OpsIn consts)

variable {K : Lin} [Tensor K]

theorem exists_swap {k : SubField K} (r : k.Swaps ⊤) (g : Equiv.Perm Site) {R : Set Site} {ι : ℕ → Type} [∀ n, Finite (ι n)]
    (Y : ∀ n, (FieldUltrapower (hyperfilter ℕ) K).Sub (ι n)) (c : R.Countable) (f : ∀ s ∈ R, g s = s) : ∃ Θ : ℕ → K.Sub (Unit ⊕ Unit), (∀ i, k (Θ i)) ∧
      On Rᶜ (ulim (hyperfilter ℕ) Θ) ∧ IsPacking (ulim (hyperfilter ℕ) Θ) ∧ ∀ n, turn (ulim (hyperfilter ℕ) Θ) (Y n) = perm g (Y n) := by
  choose X _ e using fun n => exists_ultralimit_eq (Y n)
  have near (i : ℕ) : ∃ Θ, k Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ n < i, dist (turn Θ (X n i)) (perm g (X n i)) ≤ 1 / (i + 1) := by
    obtain ⟨Θ, m, o, p, d⟩ := r g R c f (X := Lin.Sub.sigma fun n : Fin i => X n i) trivial (1 / (i + 1)) (by positivity)
    obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
    rw [← Op.turnEmb_apply u, Lax.map_sigma, Lax.map_sigma, dist_sigma] at d
    exact ⟨θ.graph, m, o, p, fun n l => by
      simpa only [Op.turnEmb_apply] using (Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ ⟨n, l⟩)).trans d.le⟩
  choose Θ m o h d using near
  have eq {κ : Type} [Finite κ] {X Y : ℕ → K.Sub κ} (h : ∀ i, X i = Y i) : ulim (hyperfilter ℕ) X = ulim _ Y := congrArg _ (funext h)
  refine ⟨Θ, m, on_ultralimit (.of_forall o), ⟨⟨ulim _ fun i => packBase (Θ i), by simpa using eq fun i => (h i).packs.map_fst⟩,
    by simpa using eq fun i => (h i).target, by simpa using eq fun i => (h i).functional, by simpa using eq fun i => (h i).injective⟩, fun n => ?_⟩
  simpa [turn, pack, packAlong, e] using dist_eq_zero.1 (tendsto_nhds_unique (tendsto_dist_ultralimit (hyperfilter ℕ) (fun i => turn (Θ i) (X n i)) fun i => perm g (X n i))
    ((squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop n).mono fun i => d i n) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop))

variable (K) in
theorem exists_ops [ValuedField K] : ∃ (K' : Lin) (_ : Tensor K') (_ : ValuedField K') (_ : Products K') (σ : SitedFieldEmbedding K K') (E : Type) (_ : CField E) (ψ : OpsIn E K'),
    IsScalingEmbedding σ 1 ∧ Surjective ψ ∧ ∀ c ∈ consts E, ∃ b, QuaternionForms.HasValue (red (K := K')).toSpec (ψ c) b := by
  have r := const_isRich (K := K)
  have := r.isRich_lin
  have prod (K : Lin) [Tensor K] [IsRich K] : Products (FieldUltrapower (hyperfilter ℕ) K) := 
    ⟨rich_top.packings, fun g _ _ _ Y c f _ => let ⟨_, _, h⟩ := exists_swap rich_top.swaps g Y c f; ⟨_, trivial, h⟩⟩
  have := prod K
  have := prod (Data.const (K := K)).lin
  let i := SitedFieldEmbedding.uprod (hyperfilter ℕ) fun _ => (Data.const (K := K)).incl
  let φ := OpHom.ofFEmb i
  let _ : CField (Op (FieldUltrapower (hyperfilter ℕ) K)) := ⟨φ.toRingHom.range, φ.isometry.isClosedEmbedding.isClosed_range, fun g _ ⟨a, e⟩ => ⟨g • a, e ▸ φ.map_smul' g a⟩,
    fun ⟨a, e⟩ => let ⟨b, h⟩ := OpField.regular a; ⟨_, ⟨b, rfl⟩, by rw [← e, ← map_mul, ← map_mul, h]⟩,
    let ⟨y, h⟩ := OpField.exists_fraction (R := Op (FieldUltrapower (hyperfilter ℕ) (Data.const (K := K)).lin)); ⟨φ y, ⟨y, rfl⟩, by simpa using h⟩, fun g T x c f => by
      obtain ⟨Θ, m, o, p, h⟩ := exists_swap (r.swaps_of_rich_of_le_exchangeable fun _ _ X _ => const_compatibility X) g (x · |>.graph) c f
      obtain ⟨θ, u, e⟩ := Op.exists_unit p
      rw [← e] at o h
      choose Γ k using fun i => SubField.exists_incl _ (m i)
      exact ⟨θ, (range_graph_iff i).1 ⟨ulim _ Γ, trivial, by simp [i, e, k]⟩, u, Op.lies_iff.2 o, fun n => (Op.turn_graph u).1 (by simpa using h n)⟩⟩
  obtain ⟨A, -⟩ := exists_valuedProd (hyperfilter ℕ) (fun _ => K) (θ := fun _ => 1) (by simp)
  have test_const {X : K.Sub (Unit ⊕ Unit)} (f : Mat _ Unit) (m : Data.const X) {θ : ℝ} (z : 0 < θ) : test θ f X = rk (X.map f) := by
    obtain ⟨X, rfl⟩ := SubField.exists_incl _ m
    let j := (red.comp (Data.const (K := K)).incl.toPoint).toSitedFieldEmbedding fun _ _ X Y => by
      simp [← red_sup_const (SubField.incl_mem _ X) (SubField.incl_mem _ Y), ← Hom.map_sup]
    have : rk ((red (Data.const.incl X)).map f) = rk ((Data.const.incl X).map f) := (show rk ((j X).map f) = _ by simp only [← Hom.map_map, Emb.rk_eq])
    exact (test_le_rk_map f _ z).antisymm (this.ge.trans (rk_map_red_le_test f _ z))
  have test {c} (m : c ∈ consts (Op (FieldUltrapower (hyperfilter ℕ) K))) {θ} (z : 0 < θ) : 1 = test θ .fst (A.point c.graph) := by
    obtain ⟨a, e⟩ := m
    obtain ⟨Γ, _, k⟩ := exists_ultralimit_eq a.graph
    have e : c.graph = ulim _ fun j => Data.const.incl (Γ j) := by rw [← e]; exact (graph_ofFEmb ..).trans (by simp [← k, i])
    have := tendsto_rk_ultralimit (hyperfilter ℕ) fun j => (Data.const.incl (Γ j)).map .fst
    rw [ultralimit_map₂, ← e, (Op.exists_graph.1 ⟨c, rfl⟩).1] at this
    rw [e]
    exact (A.test_lim_eq (by simpa [Tests.of, test_const _ (SubField.incl_mem ..) z] using this) z).symm
  have top {Ω : Lin} [Ranked Ω] {X : Ω.Sub Unit} (h : rk X = 1) : X = ⊤ := eq_of_le_of_rk_le le_top (by simp [h])
  have val c m := QuaternionForms.HasValue.exists_iff_top (x := A.point.toSpec) (a := c) |>.2 <|
    top (tendsto_nhds_unique (tendsto_test_atTop ..) (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ => test m)))
  obtain ⟨E, _, z, ψ, h, -, const⟩ := QuaternionForms.Special.exists_of_point (.of (.id _)) A.point val
  have onto : Surjective ψ := fun b => by
    obtain ⟨Γ, e⟩ := A.surjective b.graph
    have t : Γ.map .fst = ⊤ := eq_of_le_of_rk_le le_top (by simpa [e, (Op.exists_graph.1 ⟨b, rfl⟩).1] using rk_mono (A.point.map_le Γ .fst))
    obtain ⟨a, rfl⟩ := Op.exists_graph.2 ⟨t, rk_eq_zero.1 (by have := rk_map_fst_add Γ; rw [t, ← A.point.rk_eq Γ, e] at this; simpa using this)⟩
    exact ⟨_, ((h a b).1 e).2⟩
  refine ⟨A.K, _, _, ⟨?_⟩, _, E, _, ψ, ValuedPow.isScalingEmbedding₂ A one_pos, onto, fun _ m => ?_⟩
  · obtain ⟨N, p, all⟩ := QuaternionForms.SpecialPoints.exists_products (A.point.comp (ofOp _).toSitedFieldEmbedding.toPoint) fun c m => (val c m).imp fun b e => by
      simpa [QuaternionForms.HasValue] using e
    convert p
    refine (top_unique ?_).symm
    intro ι fin Y _
    obtain ⟨X, rfl⟩ := A.surjective Y
    have : (ofOp (Op _)).toSitedFieldEmbedding ((toOp (Op _)).toSitedFieldEmbedding X) = X := by
      rw [← SitedFieldEmbedding.comp_apply, ← OpHom.toFEmb_comp, show (ofOp _).comp (toOp _) = .id _ from OpHom.ext ofOp_toOp, OpHom.toFEmb_id]; rfl
    rw [← this]; exact all _
  obtain ⟨c, rfl⟩ := const.le m
  have e : A.point _ = _ := h.hasValue (z.finite.const_mem c.mem)
  rw [z.const_apply, QuaternionForms.HasValue.exists_iff_top, ← e]
  exact top (tendsto_nhds_unique (tendsto_test_zero ..) (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ => test c.mem)))

end FormsAsCovers.Blur.Gauss
