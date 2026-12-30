import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.SubspacesAndSections
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Division.OperatorLift
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Division.Monomials

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Topology Function MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : DisjointFramings K (Fin 4)} {g : G} {p : Hs} {ψ : Fin 4 → Profile 𝔾}
  {f : T.label.Fun} {a : Fin 4} {τ η : ℝ} {M X Z : K.Sub Unit} {Y : Set G} {μ : σ → Hs → Cl} {s t : ℝ}

theorem mul_root_eq (μ : σ → Hs → Cl) : T.label.mul (fun i z => μ i (z 0)) = T.label.app fun i => onFactor (P := fun _ => Hs) 0 (μ i * ·) :=
  congrArg T.label.app (by ext; simp [onFactor])

theorem slice_root {A : σ → (Hs → Cl) → Hs → Cl} (h : IsOper A) (z f) :
    T.label.app (fun i => onFactor (P := fun _ => Hs) 0 (A i)) f z = (T 0).label.app A (T.apart.slice 0 z f) (z 0) :=
  (congrArg _ (update_eq_self 0 z)).symm.trans (DFunLike.congr_fun (T.apart.slice_app 0 z h f) (z 0))

theorem along_mul_root (m : IsMult μ) (f) : T.label.along 0 (fun _ => p) τ (T.label.mul (fun i z => μ i (z 0)) (T.label.along 0 (fun _ => p) τ f)) =
    T.label.along 0 (fun _ => p) τ (T.label.mul (fun i z => μ i (z 0)) f) := by
  have a : IsMult fun i (z : Fin 4 → Hs) => μ i (z 0) := m.comp (isFn_apply (𝕜 := ⊥) (A := fun _ => Hs) 0)
  have b := isOper_point (σ := σ) (0 : Fin 4) p τ
  have := Jets.app_congr (J := T.label.toJets) (b.comp (a.isOper.comp b)) (b.comp a.isOper) <|
    a.isFn.choose_spec.mono fun i h f k => taylorAlong_mul (fun _ _ => rfl) h (k.mono bot_le) _
  rw [Jets.app_comp b (a.isOper.comp b), Jets.app_comp a.isOper b, Jets.app_comp b a.isOper] at this
  exact DFunLike.congr_fun this f

theorem excess_le_sum_monomials {n} {μ : Fin n → σ → Var Hs →₀ ℕ} {E : Profile 𝔾} (e : ∀ j, ∀ᶠ i in σ.𝒰, (μ j i).degree = expo s i)
    (h : ∀ᶠ i in σ.𝒰, ∀ d : Var Hs →₀ ℕ, expo t i ≤ d.degree → ∃ j, μ j i ≤ d) (z : IsPassiveFactor T Z) (o : (T 0).Onto (leaves g (ψ 0)) p τ)
    (l : (ψ 0).peak ≤ τ) (x : On (T 0).source.sitesᶜ X) (m : X ⊓ (T 0).source.space ≤ T.source.space) (d : ∀ h, E h < ψ 0 h → t ≤ E h) :
    exc (X ⊓ (T 0).frame.K (place g p) E) (T.source.sub (T.passive Z ⊔ near T g p ψ)) ≤
      ∑ j, exc (X ⊓ (T 0).source.space) (T.source.sub ((T.passive Z ⊔ near T g p ψ).comap (T.label.mul fun i z => monomialAt p (μ j i) (z 0)))) := by
  obtain ⟨A, a, q⟩ := (T 0).label.exists_divisions p e h τ
  obtain ⟨S, s₁, s₂, x⟩ := On.exists_countable x
  let R := S ∪ ⋃ b ≠ 0, (T b).source.sites
  have r (b) (n : b ≠ 0) : (T b).source.sites ⊆ R := fun _ m => .inr (Set.mem_iUnion₂_of_mem n m)
  choose c c₁ c₂ using fun j => o.exists_lift (R := R) (Φ := (T 0).label.app (A j))
    (s₂.union (Set.countable_iUnion fun b => Set.countable_iUnion fun _ => (T b).source.countable))
    ((Set.subset_compl_iff_disjoint_left.1 s₁).union_right (Set.disjoint_iUnion₂_right.2 fun _ n => T.disjoint n.symm))
    (Jets.on_app (a j) (T 0).source.chart_subset (T 0).source.on_sec)
  have c₃ (j) := T.proj_mul_mul_proj (c₁ j) r (c₂ j).proj_mul
  let Φ (j) := T.label.mul fun i z => monomialAt p (μ j i) (z 0)
  let Q (j) := ((T.passive Z ⊔ near T g p ψ).comap (Φ j)).comap (T.source.recode (c j))
  have w : X ⊓ (T 0).frame.K (place g p) E ≤ X ⊓ (T 0).source.space := inf_le_inf_left _ ((T 0).frame.K_le ..)
  refine le_trans ?_ ((excess_sub_finsetInf_le_sum (T := T) m .univ Q).trans (Finset.sum_le_sum fun j _ => ?_)); swap
  · rw [T.source.sub_comap_recode (c₃ j)]
    refine le_trans ?_ (Lin.Map.excess_preimage_le₄ (f := Bop.val (c j)) ..)
    grw [excess_inf_le₂, excess_eq_zero₂.2 m, zero_add]
    refine excess_mono₃ (Lin.Map.image_le_iff.1 (le_inf ((Lin.Map.image_mono _ inf_le_left).trans (image_le_of_on (c₁ j) (On.mono x (Set.subset_union_left.trans (compl_compl R).ge)))) ?_)) le_rfl
    exact (c₂ j).proj_mul ▸ (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top)
  refine le_trans (excess_mono₃ (le_inf w ((le_inf (w.trans m) inf_le_right).trans (T.sub_boxKer_single E 0 (place g p)).ge)) ?_) (excess_inf_right_le ..)
  rw [← T.source.sub_inf, ← T.source.sub_sections_inf]
  refine T.source.sub_mono fun f ⟨f₁, f₂, f₃⟩ => ?_
  let O := {h | E (onLeaf (G.toGt g) h) < ψ 0 (onLeaf (G.toGt g) h)}
  have v (E : Profile 𝔾) := (E.continuous.comp (continuous_onLeaf (G.toGt g))).measurable
  have y : MeasurableSet O := measurableSet_lt (v _) (v _)
  have y' : MeasurableSet (eval 0 ⁻¹' O : Set (Fin 4 → G)) := measurable_eval y
  have k : f - T.label.only (eval 0 ⁻¹' O) f ∈ near T g p ψ := mem_near (a := 0) (by decide) fun t _ => by
    have u : MeasurableSet {h | t ≤ ψ 0 (onLeaf (G.toGt g) h)} := measurableSet_le measurable_const (v _)
    rw [pointJets_eq, map_sub, sub_only_eq (measurable_eval u) y']
    exact along_eq_zero f₃ (u.diff y) fun _ m => m.1.trans (not_lt.1 m.2)
  suffices k' : T.label.only (eval 0 ⁻¹' O) (f - ∑ j, Φ j (T.source.recode (c j) f)) ∈ near T g p ψ by
    convert add_mem (Submodule.mem_sup_right (add_mem k k')) (z.only_mem_sup y (Submodule.sum_mem (f := fun j => Φ j (T.source.recode (c j) f)) _
      (Submodule.mem_finsetInf.1 f₂))) using 1
    rw [map_sub]; abel
  refine mem_near_of_along l ?_
  have b (j) := isMult_monomialAt_of_degree_eq (e j) p
  have u (j f) : T.label.pointJets 0 O p τ (Φ j (T.label.pointJets 0 O p τ f)) = T.label.pointJets 0 O p τ (Φ j f) := by
    simp only [pointJets, Module.End.mul_apply, Φ]
    rw [← along_mul_root (b j) f, mul_root_eq, ← only_app _ (IsOper.onFactor (P := fun _ => Hs) (b j).isOper), along, ← only_app _ (isOper_point ..), only_only y' y', Set.inter_self]
  replace q : T.label.along 0 (fun _ => p) τ f = T.label.along 0 (fun _ => p) τ (T.label.along 0 (fun _ => p) t f) +
      ∑ j, Φ j (T.label.app (fun i => onFactor (P := fun _ => Hs) 0 (A j i)) f) := Jets.Fun.ext fun z => by
    have s {A} (h : IsOper A) (f) : T.apart.slice 0 z (T.label.app (fun i => onFactor (P := fun _ => Hs) 0 (A i)) f) = _ := T.apart.slice_app 0 z h f
    have o (t) := isOper_taylorPoly (σ := σ) (.expo t) p
    have := congrArg (fun Φ : (T 0).label.End => (T 0).label.jetAt (z 0) (Φ (T.apart.slice 0 z f))) q
    rw [← Jets.jetAt_apply, ← Jets.jetAt_apply]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, map_add, map_sum, Jets.jetAt_apply, along, taylorAlong_const, Φ,
      mul_root_eq, slice_root (o _), s (o _), slice_root (b _).isOper, s (a _)] at this ⊢
    exact this
  rw [← pointJets_eq, map_sub, ← pointJets_absorb y .univ (Set.subset_univ _) le_rfl f, pointJets_pointJets y .univ, Set.preimage_univ, Set.inter_univ, q,
    ← Module.End.mul_apply, ← pointJets, map_add, map_sum, map_sum, sub_eq_zero]
  refine (congrArg₂ _ ?_ (Finset.sum_congr rfl fun j _ => ?_)).trans (zero_add _)
  · rw [pointJets_eq, along, only_app _ (isOper_point ..), ← Module.End.mul_apply (T.label.only _), ← pointJets, pointJets_eq, along_eq_zero f₃ y fun _ => d _]; simp
  · rw [← u, ← ((c₂ j).mono measurable_leaves y (fun _ => (E.nonneg _).trans_lt) le_rfl).pointJets (c₁ j) r y (a j) f₁, u]

variable (T g p ψ) in
structure Roomy (τ s t : ℝ) : Prop where
  le : (ψ 0).peak ≤ τ ∧ (ψ 1).peak ≤ s ∧ (ψ 2).peak ≤ t
  onto : ∀ a ≠ 3, (T a).Onto (leaves g (ψ a)) p (![τ, s, t, τ] a)

namespace Roomy
variable (h : Roomy T g p ψ τ s t)
include h

theorem sub_mem (f) : (T.label.pointJets 0 (leaves g (ψ 0)) p τ * T.label.pointJets 1 (leaves g (ψ 1)) p s * T.label.pointJets 2 (leaves g (ψ 2)) p t) f - f ∈
    near T g p ψ := by
  simp only [← SModEq.sub_mem]
  exact ((SModEq.sub_mem.2 (sub_mem_near (by decide) h.le.1 _)).trans (SModEq.sub_mem.2 (sub_mem_near (by decide) h.le.2.1 _))).trans
    (SModEq.sub_mem.2 (sub_mem_near (by decide) h.le.2.2 f))

theorem exists_section (z : IsPassiveFactor T Z) (m : f ∈ T.passive Z) : ∃ f' ∈ T.label.sections T.cocycle ⊓ T.passive Z,
    (T.label.pointJets 0 (leaves g (ψ 0)) p τ * T.label.pointJets 1 (leaves g (ψ 1)) p s * T.label.pointJets 2 (leaves g (ψ 2)) p t) (f - f') = 0 :=
  z.exists_section (h.onto 0 (by decide)).takesJets (h.onto 1 (by decide)).takesJets (h.onto 2 (by decide)).takesJets m

theorem sub_le (z : IsPassiveFactor T Z) : T.source.sub (T.passive Z ⊔ near T g p ψ) ≤ Z ⊔ T.source.sub (near T g p ψ) := by
  refine (T.source.sub_mono (sup_le (fun f m => ?_) le_sup_right)).trans ((T.source.sub_sup (inf_le_left (b := T.passive Z)) _).trans_le ?_)
  · obtain ⟨f', k, e⟩ := h.exists_section z m
    exact Submodule.mem_sup.2 ⟨_, k, _, neg_mem (h.sub_mem (f - f')), by rw [e]; abel⟩
  · rw [T.source.sub_sections_inf, z.sub_eq]; exact sup_le_sup_right inf_le_right _

end Roomy

variable (K) in
theorem exists_nodes_excess_le_sum : ∃ C : ℕ, ∀ {s t τ η ε : ℝ}, 0 < s → 0 < t → t + 3 * s ≤ τ → 0 < η → η ≤ τ → 0 < ε → ∀ {T : DisjointFramings K (Fin 4)} {g p ψ M N},
    Roomy T g p ψ τ s t → M ≤ T.source.space → near T g p ψ ≤ N → ∀ {μ : σ → Var Hs →₀ ℕ}, (∀ᶠ i in σ.𝒰, (μ i).degree = expo (t + 2 * s) i) →
      ∃ (n : ℕ) (δ : Fin n → Dˣ) (Φ : Fin n → T.label.End), n * η ^ 4 ≤ (τ / s) ^ C * τ ^ 4 ∧ (∀ b, T.IsNode p (δ b) η (Φ b)) ∧
        exc M (T.source.sub (N.comap (T.label.mul fun i z => monomialAt p (μ i) (z 0)))) ≤ ∑ b, exc M (T.source.sub (N.comap (Φ b))) + ε := by
  refine (exists_nodes_realDim K).imp fun C k s t τ η ε a₁ a₂ a₃ a₄ a₅ a₆ T g p ψ M N h m l μ e => ?_
  obtain ⟨M, rfl⟩ := exists_sub_eq m
  let Θ := T.label.pointJets 0 (leaves g (ψ 0)) p τ * T.label.pointJets 1 (leaves g (ψ 1)) p s * T.label.pointJets 2 (leaves g (ψ 2)) p t
  let B (a) := T.label.only (eval a ⁻¹' leaves g (ψ a))
  let M' := (T.label.sections T.cocycle ⊓ M).map (B 2 * B 1 * B 0)
  let N' := N ⊓ (T.label.sections T.cocycle).map Θ
  obtain ⟨n, δ, Φ, a, b, c⟩ := k a₁ a₂ a₃ a₄ a₅ a₆ p μ e T (M := M') (N := N') (dim_map_ne_top (dim_ne_top_of_le T.source.dim_ne_top inf_le_left) _)
    (dim_ne_top_of_le (dim_map_ne_top T.source.dim_ne_top _) inf_le_right)
  have z := isPassiveFactor_space T
  have q (Φ : T.label.End) (c : ∀ Y, Commute (T.label.only Y) Φ) (d : ∀ f ∈ T.passive (T 3).source.space, Φ f ∈ T.passive (T 3).source.space) :
      realModuleDim₂ ((M'.map (T.label.along 0 (fun _ => p) τ * T.label.along 1 (fun _ => p) s * T.label.along 2 (fun _ => p) t * Φ)).map N'.mkQ) =
        exc (T.source.sub M) (T.source.sub (N.comap Φ)) := by
    have e : (T.label.along 0 (fun _ => p) τ * T.label.along 1 (fun _ => p) s * T.label.along 2 (fun _ => p) t * Φ) ∘ₗ (B 2 * B 1 * B 0) = Θ * Φ := by
      have k (V f) : T.label.only V (Φ f) = Φ (T.label.only V f) := DFunLike.congr_fun (c V).eq f
      have v (a b f) : B a (B b f) = B b (B a f) := by
        simp only [B, only_only (measurable_eval measurable_leaves) (measurable_eval measurable_leaves), Set.inter_comm]
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, Module.End.mul_apply, v 1 0, v 2 0, v 2 1]
      simp only [Θ, B, Module.End.mul_apply, pointJets, along, only_app _ (isOper_point ..), k]
    rw [← Submodule.map_comp (B 2 * _ * _), e, ← Submodule.map_comp, ← T.source.excess_sub_ker_eq_rdim_map, LinearMap.ker_comp, Submodule.ker_mkQ,
      ← T.source.sub_sections_inf (N.comap _), ← T.source.sub_sections_inf (N'.comap _)]
    refine congrArg _ (congrArg _ (Submodule.ext fun f => and_congr_right fun m => ?_))
    obtain ⟨f', k, e⟩ := h.exists_section z (d f (sections_le_passive T m))
    rw [map_sub, sub_eq_zero] at e
    have := l (h.sub_mem (Φ f))
    exact ⟨fun m => (N.sub_mem_iff_right m.1).1 this, fun m => ⟨(N.sub_mem_iff_left m).1 this, f', k.1, e.symm⟩⟩
  refine ⟨n, δ, Φ, a, b, ((q _ ?_ ?_).ge.trans c).trans_eq (congrArg (· + ε) (Finset.sum_congr rfl fun j _ => q _ (b j).commute fun _ => (b j).passive z))⟩
  all_goals rw [mul_root_eq fun i => monomialAt p (μ i)]; have o := (isMult_monomialAt_of_degree_eq e p).isOper
  exacts [fun _ => commute_only_app _ (IsOper.onFactor (P := fun _ => Hs) o), fun _ => z.app_onFactor_mem (by decide) o]

end SteinbergRankThree.Rotations
