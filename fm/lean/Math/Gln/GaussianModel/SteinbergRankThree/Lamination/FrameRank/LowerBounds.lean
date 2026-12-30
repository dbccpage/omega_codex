import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.NeumannSeries
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Lattice.HaarMeasure

noncomputable section

namespace SteinbergRankThree.Lam.Lists

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology Finset MeasureTheory

variable [Datum] {σ : Scale} {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {S : Finset Hs} {w A : I → ℝ}

scoped instance : (volume : Measure Gt).IsInvInvariant := Haar.isInvInvariant _

theorem taylorPoly_slash {𝕜 f} (h : IsFn 𝕜 f) (n k m p) :
    taylorPoly n p (slash k m (taylorPoly n (m • p) f)) = taylorPoly n p (slash k m f) := by
  obtain ⟨𝕜', a, l⟩ := ((Coef.eventually_has (m • p)).and (eventually_ge_atTop 𝕜)).exists
  have s : IsFn 𝕜' fun z : Hs => m • z := by is_fn
  have e {f} (h : IsFn 𝕜' f) : taylorPoly n p (slash k m f) = taylorPoly n p (slash k m 1 * taylorPoly n p (f ∘ (m • ·))) := by
    refine .trans (congrArg _ ?_) (taylorPoly_mul (isFn_one.slash k m) (h.comp s) n p).symm; ext; simp [slash]
  rw [e (h.mono l), e ((isLinear_taylorPoly a n).isFn (h.mono l)), taylorPoly_comp (h.mono l) s]

def boxMap (L : Label K (I → Hs) (I → Γ) (I → G)) (w : I → ℝ) (Z : Set (I → G)) (δ : I → Dˣ) (a : I → ℝ) (p : Hs) : L.End :=
  L.only Z * (L.app (boxJet a p) * L.app (pull w δ))

theorem Interpolates.le_dim (h : Interpolates σ S w A) (L : Label K (I → Hs) (I → Γ) (I → G)) {δ : κ → I → Dˣ} {Z : κ → Set (I → G)}
    {a : κ → I → ℝ} (m : ∀ k, MeasurableSet (Z k)) (s : ∀ k, Z k ⊆ L.window) (p : ∀ k, 0 ≤ a k) (l : ∀ k, a k ≤ A)
    (d : ∀ k k' (γ : I → Γ), (∃ g ∈ Z k, γ • g ∈ Z k') → (∀ b, (δ k b)⁻¹ * (γ b).1⁻¹ * δ k' b ∈ vertexGroup) → k = k' ∧ γ = 1) :
    .ofReal (#S * ∑ k, L.unit * (volume.real (Z k) * ∏ b, a k b ^ 2 / 2)) ≤
      dim ((L.sections (.pi fun b => canonical (w b))).map (LinearMap.pi fun k : κ × S => boxMap L w (Z k.1) (δ k.1) (a k.1) k.2)) := by
  refine le_trans ?_ (dim_mono (A := .pi .univ fun k : κ × S => LinearMap.range (L.only (Z k.1) * L.app (boxJet (a k.1) k.2))) fun v i => ?_)
  · have e (k q) := L.dim_range (A := boxJet (a k) q) (m k) (.onFactors fun b => isProjection_hs (p k b) q)
    simp only [dim_pi, e, Set.inter_eq_left.2 (s _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by have := L.unit_pos; positivity]
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_sum, mul_assoc, le_rfl]
  · choose u e using fun k => i k trivial
    obtain ⟨s, m, x⟩ := h.onto L m s l d u
    exact ⟨s, m, funext fun k => (x k).trans (e k)⟩

variable (F : I → Framing K) (d : Pairwise fun a b => Disjoint (F a).source.sites (F b).source.sites)

theorem le_ker_boxMap {ψ : I → Gt → ℝ} (s : ∀ b, Measurable (ψ b)) {Z} (m : MeasurableSet Z) {δ : I → Dˣ} {a : I → ℝ}
    (l : ∀ g ∈ Z, ∀ b, a b ≤ ψ b (onChart δ g b)⁻¹) (p) :
    (Label.Source.pi _ d).space ⊓ ⨆ b, (F b).source.sub ((F b).label.cellKer (point p) (ψ b)) ≤
      (Label.Source.pi _ d).sub (LinearMap.ker (boxMap _ (fun b => (F b).w) Z δ a p)) := by
  let Y (b) := {g | a b ≤ ψ b (onLeaf (toGt (δ b)) g)}
  have y (b) : MeasurableSet (Y b) := measurableSet_le measurable_const ((s b).comp (measurable_onLeaf _))
  have o (b) (p : Hs) := isOper_taylorPoly (σ := σ) (.expo (a b)) p
  have o' (b) := isOper_slash (σ := σ) (F b).w (unitMat (δ b))
  refine le_trans ?_ ((Label.Source.sub_ker_pi _ d y fun b => (o b p).comp (o' b)).ge.trans (Label.Source.sub_mono _ fun t e => ?_))
  · gcongr with b
    intro t h
    simp only [Cuts.cellKer, Submodule.mem_iInf] at h
    have e := (F b).label.app_congr (((o b p).comp (o' b)).comp (o b (unitMat (δ b) • p))) ((o b p).comp (o' b))
      (.of_forall fun i f h => taylorPoly_slash h ..)
    rw [← e, Jets.app_comp ((o b p).comp (o' b)) (o b _), (Cuts.commute_only_app _ ((o b p).comp (o' b))).left_comm]
    exact LinearMap.ker_le_ker_comp _ _ (h _ _ (point_smul (δ b) p).symm (a b) _ (y b) fun _ => id)
  · have i : Z ⊆ .pi .univ Y := fun g i b _ => by simpa [Y, onLeaf, onChart] using l g i b
    have c := IsOper.onFactors_comp (o · p) o'
    simp only [← pull_eq] at c
    rw [boxMap, ← Set.inter_eq_left.2 i, Cuts.only_inter m (.univ_pi y), mul_assoc, ← Jets.app_comp (isOper_boxJet ..) (isOper_pull ..),
      Jets.app_congr ((isOper_boxJet ..).comp (isOper_pull ..)) (.onFactors fun b => (o b p).comp (o' b)) (c.mono fun _ h => h ⊥)]
    exact LinearMap.ker_le_ker_comp _ _ e

def Packed (ψ : κ → I → Gt → ℝ) : Prop := ∀ k k' (u : I → Gt) (δ : I → Dˣ), (∀ b, δ b ∈ vertexGroup) → (∀ b, ψ k b (u b) ≠ 0) →
  (∀ b, ψ k' b (u b * toGt (δ b)) ≠ 0) → k = k' ∧ δ = 1

omit [DecidableEq I] in
theorem exists_charts_box {W : Set (I → G)} (o : IsOpen W) (n : W.Nonempty) {ψ : I → Gt → ℝ} (s : ∀ b, IsSimple (ψ b)) :
    ∃ (ι : Type) (_ : Fintype ι) (δ : ι → I → Dˣ) (Z : ι → Set (I → G)) (a : ι → I → ℝ), Charts W (.pi .univ fun b => support fun u => ψ b u⁻¹) δ Z ∧
      (∀ j, ∀ g ∈ Z j, ∀ b, ψ b (onChart (δ j) g b)⁻¹ = a j b) ∧
        ∑ j, volume.real (Z j) * ∏ b, a j b ^ 2 / 2 = ∏ b, (haarRatio / 2 * ∫ u, ψ b u ^ 2) := by
  have m : Measurable fun (h : I → Gt) b => ψ b (h b)⁻¹ := by have := fun b => (s b).measurable; fun_prop
  obtain ⟨ι, i, δ, Z, a, c, e, v⟩ := exists_charts o n (S := .pi .univ fun b => support fun u => ψ b u⁻¹)
    (.univ_pi fun b => measurableSet_support (s b).inv.measurable) (by rw [closure_pi_set]; exact isCompact_univ_pi fun b => (s b).inv.compact)
    (f := fun h b => ψ b (h b)⁻¹) ((Set.Finite.pi fun b => (s b).finite).subset (by rintro _ ⟨h, -, rfl⟩ b -; exact ⟨_, rfl⟩))
    fun x => m (.singleton x)
  refine ⟨ι, i, δ, Z, a, c, fun j g m => congrFun (e j g m), ?_⟩
  rw [v fun a => ∏ b, a b ^ 2 / 2, setIntegral_eq_integral_of_forall_compl_eq_zero fun h n => by simpa [prod_eq_zero_iff] using n,
    integral_fintype_prod_volume_eq_prod fun b u => ψ b u⁻¹ ^ 2 / 2, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  rw [integral_div, integral_inv_eq_self (fun u => ψ b u ^ 2)]; ring

omit [Fintype I] [DecidableEq I] [Fintype κ] in
theorem Packed.charts {ψ : κ → I → Gt → ℝ} (packed : Packed ψ) {ι : κ → Type} {W} {δ : ∀ k, ι k → I → Dˣ} {Z : ∀ k, ι k → Set (I → G)}
    (c : ∀ k, Charts W (.pi .univ fun b => support fun u => ψ k b u⁻¹) (δ k) (Z k)) (k k' : Σ k, ι k) (γ : I → Γ)
    (h : ∃ g ∈ Z k.1 k.2, γ • g ∈ Z k'.1 k'.2) (y : ∀ b, (δ k.1 k.2 b)⁻¹ * (γ b).1⁻¹ * δ k'.1 k'.2 b ∈ vertexGroup) : k = k' ∧ γ = 1 := by
  rcases k, k', h with ⟨⟨k, j⟩, ⟨k', j'⟩, g, m, m'⟩
  have q (b : I) : (onChart (δ k j) g b)⁻¹ * toGt ((δ k j b)⁻¹ * (γ b).1⁻¹ * δ k' j' b) = (onChart (δ k' j') (γ • g) b)⁻¹ := by
    simp [onChart, toGt_smul, mul_assoc]
  have u {k j g} (m : g ∈ Z k j) (b) : ψ k b (onChart (δ k j) g b)⁻¹ ≠ 0 :=
    (c k).union.le (Set.mem_iUnion.2 ⟨j, Set.mem_image_of_mem _ m⟩) b trivial
  obtain ⟨rfl, z⟩ := packed k k' (fun b => (onChart (δ k j) g b)⁻¹) _ y (u m) fun b => by rw [q]; exact u m' b
  replace z (b : I) : (δ k j b)⁻¹ * (γ b).1⁻¹ * δ k j' b = 1 := congrFun z b
  simp only [z, map_one, mul_one, inv_inj] at q
  obtain rfl : j = j' := (c k).disjoint.eq <| Set.not_disjoint_iff.2 ⟨onChart (δ k j') (γ • g), ⟨g, m, funext q⟩, Set.mem_image_of_mem _ m'⟩
  exact ⟨rfl, funext fun b => by simpa [mul_assoc, inv_mul_eq_one] using z b⟩

theorem Interpolates.le_excess_space (h : Interpolates σ S w A) {L : Label K (I → Hs) (I → Γ) (I → G)} (T : L.Source (.pi fun b => canonical (w b)))
    {ψ : κ → I → Gt → ℝ} (s : ∀ k b, IsSimple (ψ k b)) (l : ∀ k b u, ψ k b u ≤ A b) (packed : Packed ψ) {X}
    (x : ∀ k, ∀ p ∈ S, ∀ Z δ (a : I → ℝ), MeasurableSet Z → (∀ g ∈ Z, ∀ b, a b ≤ ψ k b (onChart δ g b)⁻¹) →
      T.space ⊓ X ≤ T.sub (LinearMap.ker (boxMap L w Z δ a p))) :
    #S * ∑ k, L.unit * ∏ b, (haarRatio / 2 * ∫ u, ψ k b u ^ 2) ≤ exc T.space X := by
  choose ι _ δ Z a c e v using fun k => exists_charts_box L.isOpen_window L.nonempty (s k)
  have r (k j b) : 0 ≤ a k j b ∧ a k j b ≤ A b := by
    obtain ⟨g, m⟩ := (c k).nonempty j
    rw [← e k j g m]; exact ⟨(s k b).nonneg _, l k b _⟩
  have H := h.le_dim L (κ := Σ k, ι k) (δ := fun k => δ k.1 k.2) (Z := fun k => Z k.1 k.2) (a := fun k => a k.1 k.2)
    (fun k => (c k.1).measurable k.2) (fun k => (c k.1).subset k.2) (fun k b => (r _ k.2 b).1) (fun k b => (r _ k.2 b).2) (packed.charts c)
  have fin : dim (L.sections (.pi fun b => canonical (w b))) ≠ ⊤ := by rw [← inf_top_eq (L.sections _), ← T.ofReal_rk_sub]; simp
  rw [ENNReal.ofReal_le_iff_le_toReal (dim_map_ne_top fin _), ← inf_top_eq (L.sections _), ← realModuleDim₂, ← T.excess_sub_ker_eq_rdim_map, T.sub_top, LinearMap.ker_pi,
    T.sub_iInf fun _ => .ker _] at H
  simp only [Fintype.sum_sigma, ← mul_sum, v] at H ⊢
  have q : exc T.space (T.space ⊓ X) ≤ exc T.space X := by simp only [exc, sup_inf_self]; linarith [rk_sup_add_inf T.space X]
  refine H.trans ((excess_mono₃ le_rfl (le_inf inf_le_left (le_iInf fun k => ?_))).trans q)
  exact x k.1.1 k.2 k.2.2 _ _ _ ((c k.1.1).measurable k.1.2) fun g m b => (e k.1.1 k.1.2 g m b).ge

include d in
theorem Interpolates.le_excess_frame_product (h : Interpolates σ S (fun b => (F b).w) A) {ψ : κ → I → Gt → ℝ} (s : ∀ k b, IsSimple (ψ k b))
    (l : ∀ k b u, ψ k b u ≤ A b) (packed : Packed ψ) {X} (x : ∀ k, ∀ p ∈ S, X ≤ ⨆ b, (F b).source.sub ((F b).label.cellKer (point p) (ψ k b))) :
    #S * ∑ k, ∏ b, ((F b).label.cellUnit * ∫ u, ψ k b u ^ 2) ≤ exc (⨅ b, (F b).source.space) X := by
  have := h.le_excess_space (.pi (fun b => (F b).source) d) s l packed fun k p i Z δ a m l =>
    (inf_le_inf_left _ (x k p i)).trans (le_ker_boxMap F d (fun b => (s k b).measurable) m l p)
  simpa only [Label.Source.space_pi, Apart.unit_pi, ← prod_mul_distrib, Cuts.cellUnit, mul_div_assoc, mul_assoc] using this

theorem integral_indicator_sq {Y : Set Gt} (m : MeasurableSet Y) (t : ℝ) : ∫ u, Y.indicator (fun _ => t) u ^ 2 = volume.real Y * t ^ 2 := by
  classical
  simpa [Set.indicator_apply] using integral_indicator_const (μ := volume) (t ^ 2) m

theorem le_rk (F : Framing K) : F.label.cellUnit * (rate * F.w) ^ 2 ≤ rk F.source.space := by
  obtain ⟨⟨M, -, h⟩, Y, y⟩ := And.intro (exists_interpolates σ) exists_isDomain
  rw [mul_pow, rate_sq]
  refine le_of_tendsto (x := 𝓝[<] chi) (f := fun χ => F.label.cellUnit * (2 * χ * vertexVolume * F.w ^ 2))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) _)) (mem_of_superset (Ioo_mem_nhdsLT chi_pos) fun χ m => ?_)
  obtain ⟨η, p, S, e, h⟩ := h χ m 1 one_pos
  have p := (mul_pos p.1 F.pos).le
  have := (h () (w := fun _ => F.w) (k := 0) (fun _ => p) (by simp) (by simp) (by simpa using F.pos) (by simp)).le_excess_frame_product (fun _ => F)
    Subsingleton.pairwise (κ := Unit) (fun _ _ => (IsSimple.const p y.measurable y.bounded).inv) (fun _ _ _ => Set.indicator_le_self' (by simp [p]) _)
    (fun _ _ u δ v a b => ⟨rfl, funext fun _ => inv_eq_one.1 (y.packs (Set.mem_of_indicator_ne_zero (a ())) (inv_mem (v ()))
      (by simpa using Set.mem_of_indicator_ne_zero (b ())))⟩) (X := ⊥) fun _ _ _ => bot_le
  have i : ∫ u : Gt, Y.indicator (fun _ => η * F.w) u⁻¹ ^ 2 = vertexVolume * (η * F.w) ^ 2 := by
    rw [integral_inv_eq_self (Y.indicator (fun _ => η * F.w) · ^ 2), integral_indicator_sq y.measurable, y.volume_eq]
  refine le_trans (le_of_eq ?_) (this.trans (by simp [exc]))
  simp only [← e, i, Fintype.sum_unique, Fintype.prod_unique]; ring

end SteinbergRankThree.Lam.Lists
