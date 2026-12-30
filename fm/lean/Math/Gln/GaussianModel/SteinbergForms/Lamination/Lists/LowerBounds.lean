import Gln.GaussianModel.SteinbergForms.Lamination.Lists.NeumannInterpolation
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellKernels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergForms.Lam.Lists

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Function Filter Topology Finset MeasureTheory
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {S : Finset Hs₂} {w A : I → Width}

def boxMap (L : Label K (I → Hs₂) (I → Γ) (I → LeafGroup)) (w : I → Width) (Z : Set (I → LeafGroup)) (δ : I → D'ˣ) (a : I → Finset Width) (p : Hs₂) : L.End :=
  L.only Z * (L.app (boxJet a p) * L.app (pullBy w δ))

theorem Interpolates.le_dim (h : Interpolates σ S w A) (L : Label K (I → Hs₂) (I → Γ) (I → LeafGroup)) {δ : κ → I → D'ˣ} {Z : κ → Set (I → LeafGroup)}
    {a : κ → I → Finset Width} (m : ∀ k, MeasurableSet (Z k)) (s : ∀ k, Z k ⊆ L.window) (l : ∀ k b, ∀ t ∈ a k b, t ≤ A b)
    (d : ∀ k k' (γ : I → Γ), (∃ g ∈ Z k, γ • g ∈ Z k') → (∀ b, (δ k b)⁻¹ * (γ b).1⁻¹ * δ k' b ∈ vertexGroup) → k = k' ∧ γ = 1) :
    .ofReal (#S * ∑ k, L.unit * (volume.real (Z k) * ∏ b, mass 𝔾 (a k b) / SteinbergForms.m.factorial ^ 2)) ≤
      dim ((L.sections (.pi fun b => canonical (w b))).map (LinearMap.pi fun k : κ × S => boxMap L w (Z k.1) (δ k.1) (a k.1) k.2)) := by
  refine le_trans ?_ (dim_mono (A := .pi .univ fun k : κ × S => LinearMap.range (L.only (Z k.1) * L.app (boxJet (a k.1) k.2))) fun v i => ?_)
  · have e (k q) := L.dim_range (A := boxJet (a k) q) (m k) (isProjection_boxJet ..)
    simp only [dim_pi, e, Set.inter_eq_left.2 (s _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by have := L.unit_pos; unfold mass; positivity]
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_sum, mul_assoc, le_rfl]
  · choose u e using fun k => i k trivial
    obtain ⟨s, m, x⟩ := h.onto L m s l d u
    exact ⟨s, m, funext fun k => (x k).trans (e k)⟩

theorem app_eq_zero {P : Type} [Leaf P] {J : Jets K P} {A B : σ → (P → Cl) → P → Cl} (a : IsOper A) (b : IsOper B)
    (h : ∀ i 𝕜 f, IsFn 𝕜 f → A i (B i f) = A i f) {s} (e : J.app B s = 0) : J.app A s = 0 := by
  rw [← J.app_congr (a.comp b) a (.of_forall fun i => h i _), Jets.app_comp a b, Module.End.mul_apply, e, map_zero]

variable (F : I → Framing K) (d : Pairwise fun a b => Disjoint (F a).source.sites (F b).source.sites)

theorem le_ker_boxMap {ψ : I → Gd → Finset Width} (s : ∀ b, IsStepFunctionCorners (G := 𝔾) (ψ b)) {Z} (z : MeasurableSet Z) {δ : I → D'ˣ} {a : I → Finset Width}
    (l : ∀ g ∈ Z, ∀ b, ψ b (onChart δ g b)⁻¹ = a b) (p) :
    (Label.Source.pi _ d).space ⊓ ⨆ b, (F b).source.sub (cellKer (F b).label.toCuts (point p) {x | x.2 ∈ ψ b x.1}) ≤
      (Label.Source.pi _ d).sub (LinearMap.ker (boxMap _ (fun b => (F b).w) Z δ a p)) := by
  let Y (b) := {g | ψ b (onLeaf (toTranslationGroup (δ b)) g) = a b}
  have y (b) : MeasurableSet (Y b) := measurable_onLeaf _ ((s b).fibre (a b))
  have o (b) := Cells.isOper_stair (σ := σ) (a b) (unitMat (δ b) • p)
  refine le_trans ?_ ((Label.Source.sub_ker_pi _ d y o).ge.trans (Label.Source.sub_mono _ fun t e => ?_))
  · gcongr with b
    intro t h
    simp only [cellKer, Submodule.mem_iInf] at h
    exact (jetsOn_eq_zero (y b)).2 (fun c k => h _ _ (point_smul (δ b) p).symm c _ (y b) fun g (e : _ = _) => (e.symm ▸ k : c ∈ ψ b _))
  have i : Z ⊆ .pi .univ Y := fun g i b _ => by simpa [Y, onLeaf, onChart] using l g i b
  have c := (isOper_boxJet (σ := σ) a p).comp (isOper_pullBy (fun b => (F b).w) δ)
  rw [boxMap, ← Set.inter_eq_left.2 i, Cuts.only_inter z (.univ_pi y), mul_assoc, ← Jets.app_comp (isOper_boxJet ..) (isOper_pullBy ..)]
  refine LinearMap.ker_le_ker_comp _ _ ((Cuts.only_app _ c t).trans ?_)
  have q := ((IsShape.pi fun b => isShape_stair (σ := σ) 𝔾 (a b)).isProjection fun b => unitMat (δ b) • p).isOper
  replace e := (Cuts.only_app _ (.onFactors o) t).symm.trans e
  rw [Jets.app_congr (.onFactors o) q (((IsOper.onFactors o).ext_outer q ((IsOper.onFactors_outer o).mono fun i h f k =>
    (h _ f k).trans (funext fun z => (expand_outer k _ _ z).symm))).mono fun _ h => h ⊥)] at e
  exact app_eq_zero c q (fun i _ f h => IsLower.expand_pull (fun d k c l => mem_piJets.2 fun b => staircaseJets_lower (mem_piJets.1 k b) (l b)) h) e

def Packed (ψ : κ → I → Gd → Finset Width) : Prop := ∀ k k' (u : I → Gd) (δ : I → D'ˣ), (∀ b, δ b ∈ vertexGroup) → (∀ b, (ψ k b (u b)).Nonempty) →
  (∀ b, (ψ k' b (u b * toTranslationGroup (δ b))).Nonempty) → k = k' ∧ δ = 1

omit [DecidableEq I] in
theorem exists_charts_box {W : Set (I → LeafGroup)} (o : IsOpen W) (n : W.Nonempty) {ψ : I → Gd → Finset Width} (s : ∀ b, IsStepFunctionCorners (G := 𝔾) (ψ b)) :
    ∃ (ι : Type) (_ : Fintype ι) (δ : ι → I → D'ˣ) (Z : ι → Set (I → LeafGroup)) (a : ι → I → Finset Width), Charts W (.pi .univ fun b => {u | (ψ b u⁻¹).Nonempty}) δ Z ∧
      (∀ j, ∀ g ∈ Z j, ∀ b, ψ b (onChart (δ j) g b)⁻¹ = a j b) ∧
        ∑ j, volume.real (Z j) * ∏ b, mass 𝔾 (a j b) / m.factorial ^ 2 = ∏ b, (haarRatio / m.factorial ^ 2 * staircaseArea (G := 𝔾) (ψ b)) := by
  choose C compact sub using fun b => (s b).bounded
  obtain ⟨ι, i, δ, Z, a, c, e, v⟩ := exists_charts o n (S := .pi .univ fun b => {u | (ψ b u⁻¹).Nonempty})
    (.univ_pi fun b => measurableSet_setOfPred.2 (((s b).measurable Finset.Nonempty).comp measurable_inv))
    ((isCompact_univ_pi fun b => (compact b).inv).closure_of_subset (Set.pi_mono fun b _ _ => sub b _))
    (f := fun h b => ψ b (h b)⁻¹) ((Set.Finite.pi fun b => (s b).finite).subset (by rintro _ ⟨h, -, rfl⟩ b -; exact ⟨_, rfl⟩))
    fun x => measurableSet_setOfPred.2 (by
      simp only [Set.mem_singleton_iff, funext_iff]; exact .forall fun b => ((s b).measurable (· = x b)).comp (measurable_pi_apply b).inv)
  refine ⟨ι, i, δ, Z, a, c, fun j g m => congrFun (e j g m), ?_⟩
  rw [v fun a => ∏ b, mass 𝔾 (a b) / m.factorial ^ 2, setIntegral_eq_integral_of_forall_compl_eq_zero fun h n => by
      obtain ⟨b, e⟩ : ∃ b, ψ b (h b)⁻¹ = ∅ := by simpa using n
      exact prod_eq_zero (mem_univ b) (by simp [e]),
    integral_fintype_prod_volume_eq_prod fun b u => mass 𝔾 (ψ b u⁻¹) / m.factorial ^ 2, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  rw [integral_div, integral_inv_eq_self (fun u => mass 𝔾 (ψ b u)), staircaseArea]; ring

omit [Fintype I] [DecidableEq I] [Fintype κ] in
theorem Packed.charts {ψ : κ → I → Gd → Finset Width} (packed : Packed ψ) {ι : κ → Type} {W} {δ : ∀ k, ι k → I → D'ˣ} {Z : ∀ k, ι k → Set (I → LeafGroup)}
    (c : ∀ k, Charts W (.pi .univ fun b => {u | (ψ k b u⁻¹).Nonempty}) (δ k) (Z k)) (k k' : Σ k, ι k) (γ : I → Γ)
    (h : ∃ g ∈ Z k.1 k.2, γ • g ∈ Z k'.1 k'.2) (y : ∀ b, (δ k.1 k.2 b)⁻¹ * (γ b).1⁻¹ * δ k'.1 k'.2 b ∈ vertexGroup) : k = k' ∧ γ = 1 := by
  rcases k, k', h with ⟨⟨k, j⟩, ⟨k', j'⟩, g, m, m'⟩
  have q (b : I) : (onChart (δ k j) g b)⁻¹ * toTranslationGroup ((δ k j b)⁻¹ * (γ b).1⁻¹ * δ k' j' b) = (onChart (δ k' j') (γ • g) b)⁻¹ := by
    simp [onChart, groupInclusion_smul, mul_assoc]
  have u {k j g} (m : g ∈ Z k j) (b) : (ψ k b (onChart (δ k j) g b)⁻¹).Nonempty :=
    (c k).union.le (Set.mem_iUnion.2 ⟨j, Set.mem_image_of_mem _ m⟩) b trivial
  obtain ⟨rfl, z⟩ := packed k k' (fun b => (onChart (δ k j) g b)⁻¹) _ y (u m) fun b => by rw [q]; exact u m' b
  replace z (b : I) : (δ k j b)⁻¹ * (γ b).1⁻¹ * δ k j' b = 1 := congrFun z b
  simp only [z, map_one, mul_one, inv_inj] at q
  obtain rfl : j = j' := (c k).disjoint.eq <| Set.not_disjoint_iff.2 ⟨onChart (δ k j') (γ • g), ⟨g, m, funext q⟩, Set.mem_image_of_mem _ m'⟩
  exact ⟨rfl, funext fun b => by simpa [mul_assoc, inv_mul_eq_one] using z b⟩

theorem Interpolates.le_excess_space (h : Interpolates σ S w A) {L : Label K (I → Hs₂) (I → Γ) (I → LeafGroup)} (T : L.Source (.pi fun b => canonical (w b)))
    {ψ : κ → I → Gd → Finset Width} (s : ∀ k b, IsStepFunctionCorners (G := 𝔾) (ψ k b)) (l : ∀ k b u, ∀ t ∈ ψ k b u, t ≤ A b) (packed : Packed ψ) {X}
    (x : ∀ k, ∀ p ∈ S, ∀ Z δ (a : I → Finset Width), MeasurableSet Z → (∀ g ∈ Z, ∀ b, ψ k b (onChart δ g b)⁻¹ = a b) →
      T.space ⊓ X ≤ T.sub (LinearMap.ker (boxMap L w Z δ a p))) :
    #S * ∑ k, L.unit * ∏ b, (haarRatio / m.factorial ^ 2 * staircaseArea (G := 𝔾) (ψ k b)) ≤ exc T.space X := by
  choose ι _ δ Z a c e v using fun k => exists_charts_box L.isOpen_window L.nonempty (s k)
  have r (k j b) : ∀ t ∈ a k j b, t ≤ A b := by
    obtain ⟨g, m⟩ := (c k).nonempty j
    rw [← e k j g m]; exact l k b _
  have H := h.le_dim L (κ := Σ k, ι k) (δ := fun k => δ k.1 k.2) (Z := fun k => Z k.1 k.2) (a := fun k => a k.1 k.2)
    (fun k => (c k.1).measurable k.2) (fun k => (c k.1).subset k.2) (fun k => r _ k.2) (packed.charts c)
  have fin : dim (L.sections (.pi fun b => canonical (w b))) ≠ ⊤ := by rw [← inf_top_eq (L.sections _), ← T.ofReal_rk_sub]; simp
  rw [ENNReal.ofReal_le_iff_le_toReal (dim_map_ne_top fin _), ← inf_top_eq (L.sections _), ← realModuleDim₂, ← T.excess_sub_ker_eq_rdim_map, T.sub_top, LinearMap.ker_pi,
    T.sub_iInf fun _ => .ker _] at H
  simp only [Fintype.sum_sigma, ← mul_sum, v] at H ⊢
  have q : exc T.space (T.space ⊓ X) ≤ exc T.space X := by simp only [exc, sup_inf_self]; linarith [rk_sup_add_inf T.space X]
  refine H.trans ((excess_mono₃ le_rfl (le_inf inf_le_left (le_iInf fun k => ?_))).trans q)
  exact x k.1.1 k.2 k.2.2 _ _ _ ((c k.1.1).measurable k.1.2) (e k.1.1 k.1.2)

include d in
theorem Interpolates.le_excess_prod_frames (h : Interpolates σ S (fun b => (F b).w) A) {ψ : κ → I → Gd → Finset Width} (s : ∀ k b, IsStepFunctionCorners (G := 𝔾) (ψ k b))
    (l : ∀ k b u, ∀ t ∈ ψ k b u, t ≤ A b) (packed : Packed ψ) {X}
    (x : ∀ k, ∀ p ∈ S, X ≤ ⨆ b, (F b).source.sub (cellKer (F b).label.toCuts (point p) {x | x.2 ∈ ψ k b x.1})) :
    #S * ∑ k, ∏ b, (cellUnit (F b).label.toCuts * staircaseArea (G := 𝔾) (ψ k b)) ≤ exc (⨅ b, (F b).source.space) X := by
  have := h.le_excess_space (.pi (fun b => (F b).source) d) s l packed fun k p i Z δ a m l =>
    (inf_le_inf_left _ (x k p i)).trans (le_ker_boxMap F d (s k) m l p)
  simpa only [Label.Source.space_pi, Apart.unit_pi, ← prod_mul_distrib, cellUnit, mul_div_assoc, mul_assoc] using this

variable (σ) in
theorem exists_interpolates : ∃ M > (0 : ℝ), ∀ χ ∈ Set.Ioo 0 chi, ∀ ε > 0, ∃ η ∈ Set.Ioo 0 ε, ∃ Z : Finset Hs₂, #Z * η ^ (2 * m) = (m.factorial * χ) ^ 2 ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (o : I) {w a k : I → Width}, (∀ b, 0 ≤ a b) → (∀ b ≠ o, a b + a o ≤ k b) → (∀ e, ∑ b ∈ {o}ᶜ, k b e ≤ k o e) →
      (∀ b e, M * k b e < w b e) → (∀ e, a o e ≤ η * ∑ b, (w b e - M * k b e)) → Interpolates σ Z w a := by
  refine (exists_takesJets σ packs_chi).imp fun M => .imp_right fun h χ ⟨p, l⟩ ε e => ?_
  obtain ⟨η, ⟨Z, c, h⟩, q, r⟩ := ((h χ l).and (Ioo_mem_nhdsGT e)).exists
  have z : (0 : ℝ) < #Z := pos_of_mul_pos_left (c.trans' (by positivity)) (by positivity)
  obtain ⟨x, u, v⟩ : ∃ x : ℝ, 0 < x ∧ x ^ m = m.factorial * χ / #Z := ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne m)⟩
  have lt : x < η := lt_of_pow_lt_pow_left₀ m q.le (by rwa [v, div_lt_iff₀' z])
  exact ⟨x, ⟨u, lt.trans r⟩, Fintype.piFinset fun _ => Z, by rw [pow_mul', v, Fintype.card_piFinset_const, Nat.cast_pow]; field_simp,
    fun o _ _ _ a b c d f => .pi fun e => h o (a · e) (b · · e) (c e) (d · e)
      ((f e).trans_lt (mul_lt_mul_of_pos_right lt (sum_pos (fun b _ => sub_pos.2 (d b e)) ⟨o, mem_univ o⟩)))⟩

theorem le_rk (F : Framing K) : cellUnit F.label.toCuts * 𝔾.vol (rate • F.w) ≤ rk F.source.space := by
  obtain ⟨⟨M, -, h⟩, Y, y⟩ := And.intro (exists_interpolates σ) exists_isDomain
  rw [vol_rate]
  refine le_of_tendsto (x := 𝓝[<] chi) (f := fun χ => cellUnit F.label.toCuts * ((m.factorial * χ) ^ 2 * vertexVolume * 𝔾.vol F.w))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) _)) (mem_of_superset (Ioo_mem_nhdsLT chi_pos) fun χ k => ?_)
  obtain ⟨η, p, S, e, h⟩ := h χ k 1 one_pos
  have p := (F.pos.smul p.1).le
  have := (h () (w := fun _ => F.w) (k := 0) (fun _ => p) (by simp) (by simp) (fun _ e => by simpa using F.pos e) (by simp)).le_excess_prod_frames (fun _ => F)
    Subsingleton.pairwise (κ := Unit) (fun _ _ => IsStepFunctionCorners.plateau (G := 𝔾) y.measurable.inv y.bounded.inv (Set.inv_subset_inv.2 subset_closure) (η • F.w))
    (fun _ _ _ _ h => (mem_plateau.1 h).2.le) (fun _ _ u δ v a b => ⟨rfl, funext fun _ => inv_eq_one.1 (y.packs (plateau_nonempty.1 (a ())) (inv_mem (v ()))
      (by simpa using plateau_nonempty.1 (b ())))⟩) (X := ⊥) fun _ _ _ => bot_le
  have vol : volume.real Y⁻¹ = vertexVolume := by rw [← y.volume_eq]; exact congrArg ENNReal.toReal (Measure.measure_inv volume Y)
  refine le_trans (le_of_eq ?_) (this.trans (by simp [exc]))
  simp only [← e, staircaseArea_plateau (G := 𝔾) y.measurable.inv p, vol, 𝔾.vol_smul, Fintype.sum_unique, Fintype.prod_unique]; ring

end SteinbergForms.Lam.Lists
