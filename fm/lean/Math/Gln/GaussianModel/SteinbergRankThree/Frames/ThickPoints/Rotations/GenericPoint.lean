import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.NodeRank
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Ranks
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Rotations Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T : Fin 5 → Frame Ω G P} {α β E E' φ φ' : Profile G} {U Y Z : Ω.Sub Unit} {V 𝒦 : Set G} {s t τ η ε c N : ℝ}

theorem eventually_family {X : G → Ω.Sub Unit} (x : Continuous X) (f : ∀ g, v.field (X g)) (k : IsCompact 𝒦) (p : 0 < τ) (e : 0 < ε) :
    ∀ᶠ ψ in plateau G τ, ∀ g ∈ 𝒦, ∀ {A}, v.field A → |v.acts ψ (X g) A - v.weight τ (X g) A| ≤ ε := by
  have h : ∀ᶠ h : G in 𝓝 1, ∀ g ∈ 𝒦, dist (v.act h⁻¹ (X g)) (X g) ≤ ε / 2 := k.eventually_forall_of_forall_eventually fun g _ => by
    have a := Metric.tendsto_nhds.1 (((v.act.continuous (f g)).comp continuous_inv).tendsto 1) (ε / 6) (by positivity)
    refine (a.prod_nhds (Metric.tendsto_nhds.1 (x.tendsto g) (ε / 6) (by positivity))).mono fun (h, g') ⟨a, b⟩ => ?_
    simp only [Function.comp, inv_one, v.act.one_apply (f g)] at a b ⊢
    grw [dist_triangle4 _ (v.act h⁻¹ (X g)) (X g), PartialRankEmbedding.dist_eq _ (f _) (f _), dist_comm (X g)]; linarith
  filter_upwards [plateau_support h, v.eventually_abs_weight p (half_pos e)] with ψ s w g m A a
  simpa using w (f g) a fun _ n => s n g m

theorem eventually_node (m : ∀ i, T i ∈ v.frames) (cU : v.const U) (y : v.const Y) (z : v.const Z) (k : IsCompact 𝒦) (p : 0 < τ) (e : 0 < ε)
    (h : ∀ u, v.sizeAt τ (v.equation (T 1) (T 2) α U u u * v.framed (T 3) (T 4) β Y Z) ≤ c) (u) : ∀ᶠ ψ : Profile G in plateau G τ, ∀ g ∈ 𝒦,
      v.sizeOn (ψ.about g) (v.equation (T 1) (T 2) α U u (u * g⁻¹) * v.framed (T 3) (T 4) β Y Z) ≤
        c + 2 * ε + dist ((T 4).K (g • v.pt) β) ((T 4).K v.pt β) ∨ ¬S.IsCell (ψ.about g) := by
  have f (i u ψ) : v.field ((T i).K ((u : G) • v.pt) ψ) := v.act_K u (m i) ψ ▸ v.act.mem u (v.field_K (m i) ψ)
  have n := v.const_space (m 3)
  have f₄ := v.field_K (m 4) β
  have f₃ := Class.inf _ (v.const_le n) f₄
  have f₂ := Class.sup _ (v.const_le z) f₃
  have s := Class.inf _ cU y
  let X (g : G) := (T 1).K ((u * g⁻¹) • v.pt) α ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K v.pt β)
  have x : Continuous X := (((T 1).continuous_K_smul v.pt α).comp (by fun_prop)).sup continuous_const
  have fX (g) : v.field (X g) := Class.sup _ (f _ _ _) f₂
  have fY (g) := Class.sup _ (v.const_le s) (fX g)
  filter_upwards [v.eventually_family x fX k p e, v.eventually_family (continuous_const.sup x) fY k p e, plateau_ne_zero,
    plateau_support S.nhd_mem] with ψ a b o l g w
  refine or_iff_not_imp_right.2 fun i => ?_
  rw [not_not] at i
  have fA := Class.sup _ (f 2 (u * g⁻¹) α) (v.field_K (m 3) β)
  have q : v.act g (X g) = (T 1).K (u • v.pt) α ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K (g • v.pt) β) := by
    rw [PHom.map_sup _ (f _ _ _) f₂, PHom.map_sup _ (v.const_le z) f₃, PHom.map_inf _ (v.const_le n) f₄, ← v.act_K _ (m 1),
      ← v.act.mul_apply _ _ (v.field_K (m 1) α), v.act_const _ z, v.act_const _ n, v.act_K _ (m 1), v.act_K _ (m 4), inv_mul_cancel_right]
  grw [v.sizeOn_le (q := ⟨U ⊓ Y, v.act g (X g), _⟩) i fA fA]
  have r : exc (v.act g (X g)) ((T 1).K (u • v.pt) α ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K v.pt β)) ≤ dist ((T 4).K (g • v.pt) β) ((T 4).K v.pt β) := by
    grw [q, excess_sup_sup, excess_sup_sup, excess_inf_inf]; simpa using excess_le_dist₂ ..
  have a₁ := v.acts_act ⟨l, o⟩ fA i.small (fX g)
  have a₂ := v.acts_act ⟨l, o⟩ fA i.small (fY g)
  rw [PHom.map_sup _ (v.const_le s) (fX g), v.act_const _ s] at a₂
  have := h (u * g⁻¹)
  simp only [sizeOn, sizeAt, JetPiece.mul_src, JetPiece.mul_rel, JetPiece.mul_ker, equation, framed, excess_self₃, excess_eq_zero₂.2 le_sup_left] at this ⊢
  linarith [abs_le.1 (a g w fA), abs_le.1 (b g w fA)]

theorem _root_.SteinbergRankThree.Rotations.areas {n} {ψ : Fin n → Profile G} {g : Fin n → G} (p : 0 < τ) (b : ∀ j h, ψ j h ≤ τ) (l : E.peak ≤ τ)
    (s : ∀ j, Function.support ((ψ j).about (g j)) ⊆ Function.support E) (d : Pairwise fun i j => Disjoint ((ψ i).about (g i)) ((ψ j).about (g j)))
    (r : volume.real {x | x ∈ Function.support E ∧ ∀ j, ψ j (x * (g j)⁻¹) < τ} ≤ ε) : let F := ∑ j, (ψ j).about (g j)
    tsupport F ⊆ tsupport E ∧ F.peak ≤ τ ∧ ∑ j, (ψ j).area ≤ τ ^ 2 * volume.real (tsupport E) ∧
      F.areaDist E ≤ τ ^ 2 * (2 * (volume.real (tsupport E) - volume.real {g | E g = τ}) + ε) := by
  intro F
  have e : Finset.univ.sup _ = F := finsetSup_eq_sum (d.set_pairwise _)
  have a : tsupport F ⊆ tsupport E := closure_mono fun x h => by
    obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Divisor.sum_apply _ _).symm.trans_ne h); exact s j h
  have k : F.peak ≤ τ := e ▸ Finset.sup_induction (p := (peak · ≤ τ)) (peak_le.2 fun _ => p.le) (by simp +contextual [peak_sup])
    fun j _ => by simpa [peak_about] using peak_le.2 (b j)
  have fin := E.hasCompactSupport.measure_lt_top (μ := volume).ne
  have u : (F ⊔ E).area ≤ τ ^ 2 * volume.real (tsupport E) := by
    have := (F ⊔ E).peak_nonneg
    grw [area_le, tsupport_sup_eq, Set.union_eq_right.2 a, show (F ⊔ E).peak ≤ τ by simp [peak_sup, k, l]]
  refine ⟨a, k, by simpa [F, area_sum (d.set_pairwise _)] using (area_mono le_sup_left).trans u, ?_⟩
  have x := le_area (ψ := E) (V := {g | E g = τ}) p.le fun _ h => h.ge
  have y := le_area (ψ := F) (V := {g | τ ≤ F g}) p.le fun _ h => h
  have z : volume.real {g | E g = τ} ≤ volume.real {g | τ ≤ F g} + ε := by
    grw [← r, ← measureReal_union_le]
    refine measureReal_mono (fun x (h : _ = τ) => (le_or_gt τ (F x)).imp_right fun q => ⟨by simp [h, p.ne'], fun j => q.trans_le' ?_⟩)
      (measure_ne_top_of_subset (Set.union_subset (fun x h => a (subset_closure (p.trans_le h).ne')) fun x h => subset_closure h.1) fin)
    simpa [e] using Finset.le_sup (f := fun j => (ψ j).about (g j)) (Finset.mem_univ j) x
  rw [areaDist_eq]; nlinarith [sq_nonneg τ]

variable (m : ∀ i, T i ∈ v.frames) (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) (b : ∀ i ∈ [0, 3, 4], S.Fits (T i) β) (y : v.const Y)
  (z : v.const Z) (oY : On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Y) (oZ : On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Z)
  (lY : Y ≤ (T 3).space) (lZ : Z ≤ (T 3).space)
include m d b y z oY oZ lY lZ

theorem generic_turns (h : ∃ᶠ x in S.generic, v.Rational x ∧ Rotations.Turns v.const x V τ (fun i => T i.castSucc) s t N)
    (a : ∀ i ∈ [0, 1, 2], S.Fits (T i) α) (w : S.bound * τ ≤ (T 0).width) (cU : v.const U) (oU : On ((T 0).sites ∪ (T 3).sites)ᶜ U)
    (lU : U ≤ (T 1).space ⊓ (T 2).space) (sm : ∀ ψ ∈ [E, φ, φ', β], tsupport ψ ⊆ V ∧ ψ.peak ≤ τ) (n : S.nhd ∈ 𝓝ˢ (tsupport E))
    (hs : φ.peak ≤ s) (ht : φ'.peak ≤ t) (hE : ∀ h, E' h < E h → t + 3 * s ≤ E' h) (p : 0 < η) (l : η ≤ τ)
    (hα : ∀ h, 0 < φ h ∨ 0 < φ' h → η ≤ α h) (c₀ : 0 ≤ c) (hc : ∀ u, ∀ᶠ ψ : Profile G in plateau G τ, ∀ g ∈ tsupport E,
      v.sizeOn (ψ.about g) (v.equation (T 1) (T 2) α U u (u * g⁻¹) * v.framed (T 3) (T 4) β Y Z) ≤ c ∨ ¬S.IsCell (ψ.about g)) :
    exc (U ⊓ (Y ⊓ (T 0).K v.pt E'))
        ((T 1).K v.pt φ ⊔ (T 2).K v.pt φ' ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K v.pt β ⊔ (T 0).D (T 3) β ⊔ (T 0).K v.pt E)) ≤
      N / η ^ 4 * ((T 0).unit * τ ^ 2 * ((c + 4) * volume.real (tsupport E) - 4 * volume.real {g | E g = τ})) := by
  have τ₀ := p.trans_le l
  have u₀ := (T 0).unit_pos
  have := v.const_space (m 3)
  simp only [List.forall_mem_cons] at a b
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (((Continuous.tendsto (by fun_prop : Continuous fun D => exc (U ⊓ (Y ⊓ (T 0).K v.pt E'))
    ((T 1).K v.pt φ ⊔ (T 2).K v.pt φ' ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K v.pt β ⊔ D ⊔ (T 0).K v.pt E))) _).comp
      ((T 0).tendsto_D_lower (T 3) β)).mono_left inf_le_left) (eventually_mem_nhdsWithin.mono fun δ q => ?_)
  let B (ε) := (T 0).unit * (τ ^ 2 * volume.real (tsupport E)) * (c + ε) +
    (ε + 2 * (T 0).unit * (τ ^ 2 * (2 * (volume.real (tsupport E) - volume.real {g | E g = τ}) + ε)))
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => N / η ^ 4 * B ε + 2 * ε)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp only [B]; ring)).mono_left inf_le_left) (eventually_mem_nhdsWithin.mono fun ε (e : 0 < ε) => ?_)
  have K (i) := v.values_K (m i)
  have rel {γ} (l : γ ≤ β) := (((v.values_const z).sup ((v.values_const this).inf (K 4 β))).sup
    (v.values_const (v.const_D (m 0) (m 3) (d (by decide)) (b.1.mono l) (b.2.1.mono l)))).sup (K 0 E)
  have t₁ := v.tendsto_excess₂ ((v.values_const cU).inf ((v.values_const y).inf (K 0 E'))) (((K 1 φ).sup (K 2 φ')).sup (rel (lower_le_self β δ)))
  have t₂ : Tendsto (rest T β Z · E) S.generic (𝓝 (rest T β Z v.pt E)) := v.tendsto_excess₂ (v.values_const (v.const_space (m 0))) (rel le_rfl)
  obtain ⟨x, ⟨r, h⟩, k₁, k₂⟩ := (h.and_eventually ((t₁.eventually_const_le (sub_lt_self _ e)).and (t₂.eventually_le_const (lt_add_of_pos_right _ e)))).exists
  have o₃ := (T 3).on_space
  have o₄ := (T 4).on_K x β
  have dd (i j) (h : i ≠ j := by decide) := d (i := i) (j := j) h
  obtain ⟨k, u, hN, V', hV, δ', q', h⟩ := h (Z := Z ⊔ (T 3).space ⊓ (T 4).K x β) cU y (Class.sup _ z (Class.inf _ this (r _ (m 4) β))) oU oY
    (Class.sup _ oZ (Class.inf _ (On.mono o₃ (Disjoint.subset_compl_right (by simpa using ⟨⟨dd 3 0, dd 3 1⟩, dd 3 2⟩)))
      (On.mono o₄ (Disjoint.subset_compl_right (by simpa using ⟨⟨dd 4 0, dd 4 1⟩, dd 4 2⟩)))))
    lU lY (sup_le lZ inf_le_left) sm hs ht (inside_lower β q) hE p l hα e
  obtain ⟨j, ψ, g, H, D, R⟩ := exists_level_tiling E.continuous.isOpen_support E.hasCompactSupport τ₀ ((plateau_support hV).and (plateau_bounds.and
    (eventually_all.2 fun i => (hc (u i)).and (v.node_le m d b.2.1 b.2.2.1 z oZ b.1 a.2.1 a.2.2.1 a.1 w cU oU y oY E.hasCompactSupport n (u i) e x))))
    (lt_min q' e)
  obtain ⟨s₁, s₂, s₃, s₄⟩ := areas τ₀ (fun j => (H j).1.2.1.2) (sm E (by simp)).2 (fun j => (H j).2.2) D (R.trans inf_le_right)
  replace h := h j ψ g (fun j => (H j).1.1) (by simpa [(E.nonneg _).lt_iff_ne'] using R.trans inf_le_left)
  have nn := subset_of_mem_nhdsSet n
  have B₀ : 0 ≤ B ε := by
    have := (abs_nonneg _).trans ((abs_area_sub_le ..).trans s₄)
    positivity
  grw [Finset.sum_le_sum (g := fun _ => B ε) fun i _ => ?_] at h
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    grw [(le_div_iff₀ (by positivity)).2 hN] at h
    have := k₁.trans h
    simp only [Function.comp]; linarith
  · refine (Finset.sum_le_sum fun j _ => (((H j).1.2.2 i).2 _ (subset_closure (H j).2.1)).trans (b := _)
      (c := (T 0).unit * (ψ j).area * (c + ε) + (rest T β Z x ((ψ j).about (g j)) - rest T β Z v.pt ((ψ j).about (g j)))) ?_).trans ?_
    · have := (ψ j).area_nonneg
      grw [(((H j).1.2.2 i).1 _ (subset_closure (H j).2.1)).neg_resolve_right
        ⟨(closure_mono (H j).2.2).trans nn, area_pos.1 (by simpa [area_pos] using (H j).1.2.1.1)⟩]
    · grw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, s₃,
        v.sum_rest_le m d b.2.1 oZ b.1 D ⟨b.1.mem, s₁.trans nn, by nlinarith [S.one_le_bound]⟩ x E, s₄, k₂]
      simp [B]

end SteinbergRankThree.Surface.Var
