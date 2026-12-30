import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.TermDecay

noncomputable section

namespace SteinbergRankThree.Lam.Exchange
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Cuts Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

local instance : DistribMulAction Gt (Profile 𝔾) := Divisor.instDistribMulActionCarrier (G := 𝔾)

theorem exists_fine_parts {V C U : Set Gt} (m : MeasurableSet V) (c : IsCompact C) (l : V ⊆ C) (u : U ∈ 𝓝 1) :
    ∃ (I : Type) (_ : Fintype I) (A : I → Set Gt), (∀ k, MeasurableSet (A k)) ∧ Pairwise (Disjoint on A) ∧ ⋃ k, A k = V ∧
      ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, x * y⁻¹ ∈ U := by
  classical
  obtain ⟨O, o, h⟩ := exists_nhds_split_inv u
  have op (c : Gt) : IsOpen {x | x / c ∈ interior O} := isOpen_interior.preimage (by fun_prop)
  obtain ⟨s, cover⟩ := c.elim_finite_subcover _ op fun x _ => mem_iUnion.2 ⟨x, by simpa [mem_interior_iff_mem_nhds]⟩
  have step : IsStep fun (x : Gt) (c : s) => x / c ∈ interior O := fun _ _ => ⟨s.image fun c => {x | x / c ∈ interior O},
    Finset.forall_mem_image.2 fun c _ => (op c).measurableSet, fun _ _ _ _ h => funext fun c => propext (h _ (Finset.mem_image_of_mem _ c.2))⟩
  obtain ⟨n, A, _, a, b, e, -, k⟩ := step.exists_partition c l m
  refine ⟨_, inferInstance, A, a, b, e, fun i x p y q => ?_⟩
  obtain ⟨c, m, r⟩ := mem_iUnion₂.1 (cover (l (e ▸ mem_iUnion_of_mem i p)))
  simpa [div_eq_mul_inv, mul_assoc] using h _ (interior_subset r) _ (interior_subset ((congrFun ((k i x p).trans (k i y q).symm) ⟨c, m⟩).mp r))

variable (T : DisjointFramings K Bool) (h : Bool → 𝔾) (δ : Bool → Dˣ)

def address (a : Bool) (g : G) : Gt := (h a)⁻¹ * onLeaf (toGt (δ a)) g

theorem isOpenEmbedding_address (a) : IsOpenEmbedding (address h δ a) := (Homeomorph.mulLeft _).isOpenEmbedding.comp (isOpenEmbedding_onLeaf _)

variable {h δ} in
theorem volume_address {a} {V : Set Gt} (l : V ⊆ range (address h δ a)) : volume.real (address h δ a ⁻¹' V) = haarRatio * volume.real V := by
  rw [volume_onLeaf (toGt (δ a)), Measure.real, ← measure_smul volume (h a : Gt)⁻¹, ← image_smul, image_image]
  exact congr(haarRatio * volume.real $(image_preimage_eq_of_subset l))

theorem exists_turn {V U : Set Gt} (m : MeasurableSet V) (l : ∀ a, V ⊆ address h δ a '' (T a).label.window) (n : U ∈ 𝓝 1) :
    let Y := univ.pi fun a => address h δ a ⁻¹' V
    ∃ u v, T.label.Between Y Y u ∧ T.label.Between Y Y v ∧ (∀ s, T.label.left u (T.label.left v s) = T.label.only Y s) ∧ ∀ Z s, MeasurableSet Z →
      (∀ X, MeasurableSet X → (∀ g ∈ X, ∃ g' ∈ Z, address h δ false g * (address h δ true g')⁻¹ ∈ U) → T.label.only (eval false ⁻¹' X) s = 0) →
        T.label.only (eval true ⁻¹' Z) (T.label.left u s) = 0 := by
  have emb := isOpenEmbedding_address h δ
  obtain ⟨I, _, A, meas, d, e, fine⟩ := exists_fine_parts m ((T true).label.bounded.image (emb true).continuous)
    ((l true).trans (image_mono subset_closure)) n
  have sub (k) : A k ⊆ V := e ▸ subset_iUnion ..
  let box (X X' : Set Gt) := univ.pi fun a => address h δ a ⁻¹' cond a X X'
  have mem {X X' g} : g ∈ box X X' ↔ address h δ false (g false) ∈ X' ∧ address h δ true (g true) ∈ X := by simp [box]
  have ms {X X'} (a : MeasurableSet X) (b : MeasurableSet X') : MeasurableSet (box X X') :=
    .univ_pi fun c => (emb c).continuous.measurable (by cases c <;> assumption)
  have vol {X X'} (a : X ⊆ V) (b : X' ⊆ V) : volume.real (box X X' ∩ T.label.window) = haarRatio * volume.real X * (haarRatio * volume.real X') := by
    have k (c) : cond c X X' ⊆ address h δ c '' (T c).label.window := subset_trans (by cases c <;> assumption) (l c)
    rw [(inter_eq_left (s := box X X') (t := T.label.window)).2 (pi_mono fun c _ => (preimage_mono (k c)).trans ((emb c).injective.preimage_image _).le), Measure.real, volume_pi_pi,
      ENNReal.toReal_prod, Fintype.prod_bool]
    exact congr($(volume_address ((k true).trans (image_subset_range ..))) * $(volume_address ((k false).trans (image_subset_range ..))))
  obtain ⟨u, v, x, y, inv, zero⟩ := T.label.exists_between_parts (Y := univ.pi fun a => address h δ a ⁻¹' V) (fun k => ms m (meas k))
    (fun k => ms (meas k) m) (fun _ _ n => disjoint_left.2 fun _ a b => disjoint_left.1 (d n) (mem.1 a).1 (mem.1 b).1)
    (fun _ _ n => disjoint_left.2 fun _ a b => disjoint_left.1 (d n) (mem.1 a).2 (mem.1 b).2)
    (fun k g a => by simpa using ⟨sub k (mem.1 a).1, (mem.1 a).2⟩) (by ext; simp [mem, ← e])
    fun k => by rw [vol le_rfl (sub k), vol (sub k) le_rfl, mul_comm]
  refine ⟨u, v, x, y, inv, fun Z s z H => zero _ s (measurable_pi_apply _ z) fun k ⟨g, a, b⟩ => ?_⟩
  have n := (emb false).continuous.measurable (meas k)
  have := congrArg (T.label.only (box V (A k))) (H _ n fun _ c => ⟨_, a, fine k _ c _ (mem.1 b).2⟩)
  rwa [only_only (ms m (meas k)) (measurable_pi_apply _ n), inter_eq_left.2 ?_, map_zero] at this
  exact fun _ a => (mem.1 a).1

theorem exists_map (lt : (T false).w < (T true).w) (y : Hs) : ∃ (δ : Bool → Dˣ) (Z : Bool → Set G) (r : ℝ), ∃ t > 0,
    (∀ a, IsOpen (Z a) ∧ Z a ⊆ (T a).label.window ∧ h a ∈ onLeaf (toGt (δ a)) '' Z a ∧ volume.real (Z a) = r) ∧ ∀ U ∈ 𝓝 (1 : 𝔾),
    let E := T.label.only (univ.pi Z) * T.label.app (jets y t fun a => unitMat (δ a))
    ∃ Φ : T.label.End, (∀ s, Φ s ∈ T.label.sections T.cocycle) ∧ dim (LinearMap.range E) ≤ dim (((T.label.sections T.cocycle).map Φ).map E) ∧
      ∀ s ∈ T.label.sections T.cocycle, (T.label.pointJets true (Z true) (unitMat (δ true) • y) t s = 0 → Φ s = 0) ∧
        ∀ (x) (ψ φ : Profile 𝔾), (∀ g ∈ U, g • ψ ≤ φ) → (s ∈ T.label.boxKer [false] (fun _ => x) fun _ => (h false • φ : Profile 𝔾)) →
          Φ s ∈ T.label.boxKer [true] (fun _ => x) fun _ => (h true • ψ : Profile 𝔾) := by
  choose δ g mem base using fun a => exists_onLeaf (T a).label.isOpen_window (T a).label.nonempty (h a)
  obtain ⟨t, p, θ, ρ, τ, B, mult, metr, damps⟩ := exists_damps (w := fun a => (T a).w) (fun a => unitMat (δ a)) y T.label (T false).pos lt
  have emb := isOpenEmbedding_address h δ
  obtain ⟨Y, near, onto⟩ := eventually_smallSets.1 (damps.eventually_dim_le g)
  rw [nhds_pi] at near
  obtain ⟨-, -, O, near, sub⟩ : ∃ _ : Unit, True ∧ ∃ O : Bool → Set G, (∀ a, O a ∈ 𝓝 (g a)) ∧ univ.pi O ⊆ Y :=
    let ⟨_, _, O, a, b⟩ := Filter.mem_pi.1 near; ⟨(), trivial, O, a, fun _ m => b fun a _ => m a trivial⟩
  obtain ⟨V, l, o, one⟩ := mem_nhds_iff.1 (iInter_mem.2 fun a => show address h δ a '' (O a ∩ (T a).label.window) ∈ 𝓝 1 by
    simpa [address, base] using (emb a).image_mem_nhds.2 (inter_mem (near a) ((T a).label.isOpen_window.mem_nhds (mem a))))
  rw [subset_iInter_iff] at l
  have pre (a) := subset_inter_iff.1 ((preimage_mono (l a)).trans ((emb a).injective.preimage_image _).le)
  have op (a) := o.preimage (emb a).continuous
  have box := MeasurableSet.univ_pi fun a => (op a).measurableSet
  refine ⟨δ, fun a => address h δ a ⁻¹' V, _, t, p, fun a => ⟨op a, (pre a).2, ⟨g a, by simpa [address, base], base a⟩,
    volume_address ((l a).trans (image_subset_range ..))⟩, fun U n => ?_⟩
  obtain ⟨u, v, x, x', inv, zero⟩ := exists_turn T h δ o.measurableSet (fun a => (l a).trans (image_mono inter_subset_right)) n
  let Ψ := T.label.left u * T.label.app (term y t (fun a => unitMat (δ a)) θ)
  have dec : T.label.Decays T.cocycle (Ψ T.source.sec) :=
    let ⟨_, l⟩ := Label.exists_le_of_mem T.source.sec_mem metr damps.keeps; damps.decays_left x (damps.le_A.choose_spec _ _ l)
  let Φ : T.label.End :=
    { toFun s := MulOpposite.op (T.source.code s) • T.label.series T.cocycle (Ψ T.source.sec)
      map_add' _ _ := by simp [add_smul]
      map_smul' _ _ := by simp [mul_smul] }
  have eq (s) (m : s ∈ T.label.sections T.cocycle) : Φ s = T.label.series T.cocycle (Ψ s) :=
    (dec.series_smul _).symm.trans (by rw [← map_smul, T.source.code_smul_sec m])
  refine ⟨Φ, fun _ => Submodule.smul_mem _ _ (Label.series_mem _), onto _ ((Set.pi_mono fun a _ => (pre a).1).trans sub) box u v x x' inv Φ eq,
    fun s m => ⟨fun e => ?_, fun z ψ φ le k => ?_⟩⟩
  · have a := (op true).measurableSet
    have e := term_eq_zero (m := fun a => unitMat (δ a)) mult ((only_app _ (isOper_point ..) s).symm.trans e)
    have : Ψ s = 0 := ((x.mono box box (measurable_pi_apply true a) box (fun _ m => m true trivial) le_rfl).left_only _).symm.trans
      (by rw [only_app _ damps.opers.1]; exact (congrArg _ e).trans (map_zero _))
    rw [eq s m, this]; simp [Label.series]
  rw [eq s m]
  refine series_mem_boxKer (mem_boxKer_single.2 ?_) _
  rintro Z b c ⟨meas, w, e, thick⟩
  obtain ⟨b, rfl⟩ := MulAction.surjective (unitMat (δ true)) b
  refine (congrArg _ (x.app_left (isOper_point ..) _)).trans (zero Z _ meas fun X n close => ?_)
  rw [only_app _ (isOper_point ..), only_app _ damps.opers.1]
  refine along_term (m := fun a => unitMat (δ a)) mult ((only_app _ (isOper_point ..) s).symm.trans (mem_boxKer_single.1 k _ _ _
    ⟨n, toGt (δ false) * ((toGt (δ true))⁻¹ * w), by simp only [mul_smul, e, point_smul, inv_smul_smul], fun g m => ?_⟩))
  obtain ⟨g', m', q⟩ := close g m
  refine (thick g' m').trans (le_trans (le_of_eq (congrArg ψ ?_)) (le _ q _))
  change (h true : Gt)⁻¹ * _ = _⁻¹ * ((h false : Gt)⁻¹ * _)
  simp only [address, onLeaf]; group

end SteinbergRankThree.Lam.Exchange
