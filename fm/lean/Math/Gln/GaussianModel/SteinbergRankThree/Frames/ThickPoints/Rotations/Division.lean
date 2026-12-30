import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.ConstantMaps
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames.Kernels
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Division.ThickGraph
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Division.OperatorLift

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology Function Set MulOpposite
open scoped Pointwise

theorem excess_le_of_injective_off {Ω : Lin} [Tensor Ω] {f : Ω.Map Unit Unit} {R : Set Site} {S N N' X X' Z : Ω.Sub Unit} (o : On Rᶜ f.graph) (s : On Rᶜ S)
    (n : On Rᶜ N) (z : On R Z) (h : S ⊓ f.preimage N ≤ N') (l : X ≤ S) (m : f.image X ≤ X') : exc X (N' ⊔ Z) ≤ exc X' (N ⊔ Z) := by
  refine le_trans ?_ (Including.excess_preimage_le₆ m _)
  have p := Class.HasMap.preimage o n
  rw [Including.preimage_sup (On.indep_compl z o).symm (On.indep_compl z n).symm]
  have e : exc S (S ⊓ f.preimage N ⊔ Z) = exc S (f.preimage N ⊔ Z) := by
    have k {A} (a : On Rᶜ A) : exc S (A ⊔ Z) = exc ⊤ Z * exc S A := by simpa [sup_comm] using excess_inf_sup_of_on_compl₂ (Class.top _) z s a
    rw [k p, k (Class.inf _ s p)]; simp [excess_eq_rank_sub_rank_inf₂]
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at e ⊢
  have : S ⊓ (S ⊓ f.preimage N ⊔ Z) = S ⊓ (f.preimage N ⊔ Z) := eq_of_le_of_rk_le (by order) (by linarith)
  exact sub_le_sub_left (rk_mono (by order)) _

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem DisjointFramings.mem_thickGraphKernel_of_pieces (T : DisjointFramings K (Fin 2)) {A z s} {E β : Gt → ℝ} (p : Pieces (T 0).label.window A) (l : support E ⊆ A)
    (m : s ∈ T.label.sections T.cocycle) (h : ∀ k δ c d Z, MeasurableSet Z → 0 < c →
      (∀ g ∈ Z, g 0 ∈ p.Z k ∧ c ≤ E (onLeaf (toGt (p.δ k)) (g 0)) ∧ d ≤ β (shift (g 0) (g 1) δ)) →
        T.label.only Z (T.label.hinge 0 1 (unitMat (p.δ k) • z) (unitMat δ) c d s) = 0) : s ∈ T.label.thickGraphKernel z E β := by
  refine Cuts.mem_thickGraphKernel.2 fun δ δ' c d Z o a b => ?_
  obtain c₀ | c₀ := le_or_gt c 0
  · simp [Cuts.hinge, Cuts.along_of_nonpos c₀]
  let Y (k) := Z ∩ T.label.window ∩ {g | onLeaf (toGt δ) (g 0) ∈ onLeaf (toGt (p.δ k)) '' p.Z k}
  have y (k) : MeasurableSet (Y k) := (o.inter T.label.isOpen_window.measurableSet).inter
    ((measurable_onLeaf _).comp (measurable_pi_apply 0) ((isOpenEmbedding_onLeaf _).measurableEmbedding.measurableSet_image.2 (p.measurable k)))
  refine T.label.only_eq_zero_of_subset o (Finset.univ.measurableSet_biUnion fun k _ => y k) (fun g m => ?_) ?_
  · obtain ⟨k, i⟩ := mem_iUnion.1 (p.cover.ge (l (c₀.trans_le (a g m.1)).ne'))
    exact mem_biUnion (Finset.mem_univ k) ⟨m, i⟩
  rw [Cuts.only_biUnion (fun k _ => y k) fun k _ k' _ n => disjoint_left.2 fun g u v => disjoint_left.1 (p.disjoint n) u.2 v.2, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain e | ⟨g, -, g', -, e⟩ := (Y k).eq_empty_or_nonempty
  · simp [e]
  obtain ⟨γ, x, -⟩ := exists_gamma (δ := δ * (p.δ k)⁻¹) (g := g 0 * g'⁻¹) (by
    rw [onLeaf, onLeaf, eq_inv_mul_iff_mul_eq] at e; simp [← e, mul_assoc])
  replace x : δ = γ * p.δ k := by simp [x]
  let κ : Fin 2 → Γ := ![γ, 1]
  have i (g : Fin 2 → G) : onLeaf (toGt δ) ((κ • g) 0) = onLeaf (toGt (p.δ k)) (g 0) := by simp [κ, x, onLeaf, Γ.smul_G, mul_assoc]
  have j {g : Fin 2 → G} (m : κ • g ∈ Y k) : g 0 ∈ p.Z k := (isOpenEmbedding_onLeaf (toGt (p.δ k))).injective.mem_set_image.1 (by rw [← i]; exact m.2)
  have v : MeasurableSet {g | κ • g ∈ Y k} := (y k).preimage (.of_eval fun a => (measurable_pi_apply (X := fun _ => G) a).const_mul (Γ.toG (κ a)))
  have := Label.hinge_smul (γ' := unitMat δ') m zero_ne_one κ (by simp [κ, Γ.smul_eq_unitMat, mul_smul]) v
    (fun g m => mem_univ_pi.2 (Fin.forall_fin_two.2 ⟨p.subset k (j m), by simpa [κ] using mem_univ_pi.1 m.1.2 1⟩))
    (h k (δ' * γ) c d _ v c₀ fun g m => ⟨j m, i g ▸ a _ m.1.1, by simpa [κ, shift, Γ.smul_G, mul_assoc] using b _ m.1.1⟩)
  rwa [show κ • {g | κ • g ∈ Y k} = Y k from image_preimage_eq _ (MulAction.surjective κ),
    show κ 0 • unitMat (p.δ k) • z = unitMat δ • z by simp [κ, x, Γ.smul_eq_unitMat, mul_smul]] at this

variable (K) in
theorem exists_multiplier (N : ℕ) : ∃ (B : NNReal) (C : ℝ), ∀ (T : DisjointFramings K (Fin 2)) {z R} {E E' E'' : Profile 𝔾} {τ a : ℝ}, z ∈ region Hs N → C * τ ≤ (T 0).w →
    Sparse B (support E) → E.peak ≤ τ → E' ≤ E → E'.peak < a → (∀ h, 0 < E'' h → E'' h + a ≤ E h) → R.Countable → Disjoint (T 0).source.sites R →
      (T 1).source.sites ⊆ R → ∃ c : Bop K, c.On Rᶜ ∧ (Bop.val c).range ≤ (T 0).frame.K (point z) E' ∧
        ∀ β, T.source.space ⊓ (Bop.val c).preimage (T.source.sub (T.label.thickGraphKernel z E β)) ≤ T.source.sub (T.label.thickGraphKernel z E'' β) := by
  obtain ⟨B, C, onto⟩ := exists_onto_sparse K N
  refine ⟨B, C, fun T z R E E' E'' τ a reg w sp top l lt gap r dis sub => ?_⟩
  have a₀ := E'.peak_nonneg.trans lt.le
  have ms := measurableSet_support E.continuous.measurable
  obtain ⟨p, -⟩ := IsSimple.zero.isStep.exists_pieces (A := support E) (T 0).label.isOpen_window (T 0).label.nonempty ms E.hasCompactSupport
  obtain ⟨μ, e⟩ : ∃ μ : σ → Var Hs →₀ ℕ, ∀ᶠ i in σ.𝒰, (μ i).degree = expo a i :=
    ⟨fun i => .single (0 : Fin 2) (expo a i), .of_forall fun _ => Finsupp.degree_single ..⟩
  have mul (k) := (isMult_monomialAt_of_degree_eq e (unitMat (p.δ k) • z)).isOper
  obtain ⟨c, o, pc, h⟩ := (T 0).source.exists_solution_off r dis (fun _ => (T 0).on_jetsOn (T 0).source.on_sec)
    (fun k => (T 0).on_jetsOn (Jets.on_app (mul k) (T 0).source.chart_subset (T 0).source.on_sec)) (onto (T 0) reg w sp p _)
  have others : ∀ b ≠ 0, (T b).source.sites ⊆ R := by simpa [Fin.forall_fin_two]
  refine ⟨c, o, ?_, fun β => ?_⟩
  · have m := Submodule.smul_mem _ (op c) (T 0).source.sec_mem
    rw [← pc, show (T 0).source.proj * c = (T 0).source.code (op c • (T 0).source.sec) from (map_smul _ (op c) _).symm]
    have has : p.Has ((support E).indicator fun _ => E'.peak) fun _ => E'.peak :=
      fun k g m => indicator_of_mem (p.cover.le (mem_iUnion.2 ⟨k, g, m, rfl⟩)) _
    refine ((T 0).source.mem_iff (Cuts.full_cellKer ..) m).1 (Cuts.cellKer_anti (le_indicator (fun u _ => E'.le_peak u) fun u n => (l u).trans (not_not.1 n).le)
      ((has.mem_cellKer support_indicator_subset m z).2 fun k => ?_))
    refine (Framing.Lifts.mono ⟨pc, h k⟩ (p.measurable k) (p.measurable k) le_rfl ((Divisor.peak_mono l).trans top)).2.trans ?_
    exact (congrArg ((T 0).label.only _) (LinearMap.congr_fun (Jets.taylor_mul_monomial _ _ e lt.le) _)).trans (map_zero _)
  rw [← T.source.sub_comap_recode (T.proj_mul_mul_proj o others pc), ← T.source.sub_sections_inf]
  refine T.source.sub_mono fun s ⟨m, i⟩ => T.mem_thickGraphKernel_of_pieces p (fun u n => ?_) m fun k δ t d Z v t₀ b => ?_
  · have := (E''.nonneg u).lt_of_ne' n; exact ne_of_gt (by linarith [gap u this])
  obtain rfl | ⟨g, x⟩ := Z.eq_empty_or_nonempty
  · simp
  have big (g) (x : g ∈ Z) : t + a ≤ E (onLeaf (toGt (p.δ k)) (g 0)) := by linarith [gap _ (t₀.trans_le (b g x).2.1), (b g x).2.1]
  have j := Cuts.hinge_only_pointJets (L := T.label.toCuts) (y := unitMat (p.δ k) • z) (γ := unitMat δ) (d := d) (zero_ne_one (α := Fin 2))
    ((big g x).trans ((E.le_peak _).trans top)) v (p.measurable k) fun g x => (b g x).1
  have := Cuts.mem_thickGraphKernel.1 i _ δ _ d Z v big fun g x => (b g x).2.2
  rw [← j, Framing.Lifts.pointJets o others ⟨pc, h k⟩ (p.measurable k) (mul k) m, j, Cuts.only_hinge,
    Cuts.only_app _ ((mul k).onFactor (P := fun _ : Fin 2 => Hs) (a := 0))] at this
  rw [Cuts.only_hinge]; exact Cuts.hinge_eq_zero_of_mul zero_ne_one e a₀ t₀.le this

variable (K) in
theorem exists_divides : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ C : ℝ in atTop, ∀ (F F' : Framing K) {τ : ℝ}, Disjoint F.frame.sites F'.frame.sites →
    C * τ ≤ F.frame.width → C * τ ≤ F'.frame.width → ∀ k (x : Point), Rotations.Divides k x V τ F.frame F'.frame := by
  obtain ⟨N, reg⟩ := exists_smul_point_region
  obtain ⟨B, C₀, h⟩ := exists_multiplier K N
  filter_upwards [eventually_sparse (B ⊔ graphSpread)] with V sp
  filter_upwards [eventually_ge_atTop (rate * C₀), eventually_ge_atTop (rate * (3 * graphCostWidth))] with C c₁ c₂ F F' τ dis w w' k x
  intro Y Z E E' E'' β β' a _ _ oY oZ lY small ⟨ε, p, ins⟩ l lt gap
  obtain ⟨u, z, m, rfl⟩ := reg x
  obtain ⟨f, val, peak, ker⟩ : ∃ f : Profile 𝔾 → Profile 𝔾, (∀ ψ (v : Gt), f ψ v = ψ (v * u⁻¹)) ∧ (∀ ψ, (f ψ).peak = ψ.peak) ∧
    ∀ ψ, F.frame.K (u • point z) ψ = F.frame.K (point z) (f ψ) := ⟨_, fun ψ => ψ.about_group_apply u, fun ψ => ψ.peak_about u, F.frame.K_smul u _⟩
  obtain ⟨sE, pE⟩ := small E (by simp); obtain ⟨sβ, pβ⟩ := small β (by simp)
  have τ₀ := E.peak_nonneg.trans pE
  have wide {c} (l : rate * c ≤ C) {F : Framing K} (w : C * τ ≤ F.frame.width) : c * τ ≤ F.w :=
    le_of_mul_le_mul_left (by grw [← mul_assoc, l]; exact w) rate_pos
  have sparse {ψ φ : Profile 𝔾} (s : tsupport φ ⊆ V) (l : ψ ≤ φ) : Sparse (B ⊔ graphSpread) (support (f ψ)) :=
    (sp.translate 1 u⁻¹).mono le_rfl fun v n => s <| subset_tsupport φ <| by
      rw [one_mul]; exact (((ψ.nonneg _).lt_of_ne' (val ψ v ▸ n)).trans_le (l _)).ne'
  let T : DisjointFramings K (Fin 2) := ⟨![F, F'], by simpa [Pairwise, Fin.forall_fin_two] using ⟨dis, dis.symm⟩⟩
  obtain ⟨RY, dY, cY, eY⟩ := oY; obtain ⟨RZ, dZ, cZ, eZ⟩ := oZ
  rw [subset_compl_comm, union_subset_iff] at dZ
  obtain ⟨c, o, ran, inj⟩ := h T (R := RY ∪ RZ ∪ F'.frame.sites) (E' := f E') (E'' := f E'') (a := a) m (wide c₁ w)
    ((sparse sE le_rfl).mono le_sup_left le_rfl) ((peak E).trans_le pE) (fun v => (val E' v).trans_le ((l _).trans (val E v).ge)) ((peak E').trans_lt lt)
    (fun h => by rw [val, val]; exact gap _) ((cY.union cZ).union F'.frame.countable)
    (((subset_compl_iff_disjoint_left.1 dY).union_right (subset_compl_iff_disjoint_right.1 dZ.1)).union_right dis) subset_union_right
  have space : T.source.space = F.frame.space ⊓ F'.frame.space := eq_of_forall_le_iff fun _ => by simp [T.space_eq, Fin.forall_fin_two, T]
  have y : On (RY ∪ RZ ∪ F'.frame.sites) Y := ⟨RY, by tauto_set, cY, eY⟩
  have E₀ : E'' ≤ E := fun h => (le_or_gt (E'' h) 0).elim (·.trans (E.nonneg h)) fun p => (le_add_of_nonneg_right (E'.peak_nonneg.trans lt.le)).trans (gap h p)
  have β₀ := ins.trans (β.lower_le_self ε)
  rw [ker, ker, ker, sup_assoc, sup_assoc, sup_comm Z, sup_comm Z]
  refine excess_le_of_injective_off (R := RZ) (S := T.source.space) (On.mono o (by tauto_set))
    (space ▸ Class.inf _ (On.mono F.frame.on_space dZ.1) (On.mono F'.frame.on_space dZ.2))
    (Class.sup _ (On.mono (Frame.on_D _ _ _) (union_subset dZ.1 dZ.2)) (On.mono (F.frame.on_K _ _) dZ.1)) ⟨RZ, le_rfl, cZ, eZ⟩ ?_ (by order)
    (le_inf ((Bop.val c).gc.l_le (inf_le_left.trans (Including.le_preimage (On.indep_compl y o).symm))) (((Bop.val c).image_mono le_top).trans ran))
  refine le_trans (le_inf inf_le_left ?_) ((inj β').trans (T.sub_thickGraphKernel_le z ((sparse sE E₀).mono le_sup_right le_rfl)
    (sp.mono le_sup_right fun v n => sβ (subset_tsupport β (((β'.nonneg v).lt_of_ne' n).trans_le (β₀ v)).ne')) fun v => ?_))
  · refine fun s m => T.le_sub_thickGraphKernel z p ins ⟨space.ge ⟨F.source.sub_le _ (ran (Lin.Map.mem_image.2 ⟨s, trivial, rfl⟩)), ?_⟩, Lin.Map.mem_preimage.1 m.2⟩
      |> Lin.Map.mem_preimage.2
    exact Lin.Map.mem_preimage.1 (Including.le_preimage (On.indep_compl (On.mono F'.frame.on_space subset_union_right) o).symm (space.le m.1).2)
  have : 3 * graphCostWidth * τ ≤ (T v).w := by fin_cases v; exacts [wide c₂ w, wide c₂ w']
  grw [peak, Divisor.peak_mono E₀, Divisor.peak_mono β₀, pE, pβ]; linarith [(T v).pos]

end SteinbergRankThree.Lam
