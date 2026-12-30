import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPieces
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.NonVanishing

noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function Set
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {κ : Type} [Fintype κ] {t w : Width}
open SteinbergForms.Lam.Lists

namespace Cells
theorem decays_height (p : t.Pos) (w c) :
    (canonical (σ := σ) w).Decays fun i (g : LeafGroup) y => (size c i * ∏ j, (height (y j))⁻¹ ^ expo (t j) i) * metric w i g y := by
  have o (i : σ) (y : Hs₂) (j) : (height (y j))⁻¹ ^ expo (t j) i ≤ 1 := pow_le_one' (inv_le_one_of_one_le₀ (one_le_height _)) _
  refine (keeps_metric w).decays_of_ratio (isMetric_metric w).1
    (((IsMetric.size c).1.mul (isWeight_of_le_one fun i y => Finset.prod_le_one fun j _ => o i y j)).mul (isMetric_metric w).1) fun s => ?_
  refine (eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const (p j)).eventually_gt_atTop (c - s)).exists.imp fun R l _ => ?_
  filter_upwards [eventually_all.2 fun j => (inv_pow_exponent_le_size (σ := σ) (s := R * t j) (t := s - c) (by linarith [l j])).and (eventually_exponent_nat_mul R (t j))]
    with i h g y k
  obtain ⟨j, k⟩ := not_forall.1 (mem_region_pi.not.1 k.2)
  grw [Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ {j}) fun j _ _ => o i y j, Finset.prod_singleton, ← add_sub_cancel c s, size_add,
    ← (h j).1, (h j).2, pow_mul, inv_pow _ R]
  have := ell_pos
  gcongr; exact le_of_not_ge (mem_region_iff_height.not.1 k)

theorem InBox.expand_eq {𝕜} {z : Hs₂} {i : σ} {f g} (h : InBox 𝕜 z (fun j => expo (t j) i) (f - g)) (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) :
    expand (staircaseJets m {t} i) z f = expand (staircaseJets m {t} i) z g := expand_eq_iff.2 fun d k => by
  rw [← sub_eq_zero, ← map_sub, ← a.taylor_sub b, h.2 d (by simpa only [mem_staircaseJets, Finset.mem_singleton, exists_eq_left] using k)]

theorem exists_finite_onto (L : Label K Hs₂ Γ LeafGroup) (z : κ → Hs₂) (p : t.Pos) (l : ∀ j, peakDeg m * ((2 * Fintype.card κ + 2 : ℕ) * t j) ≤ w j) :
    ∃ S : Set Γ, S.Finite ∧ ∀ Z : κ → Set LeafGroup, (∀ k, MeasurableSet (Z k)) → (∀ k, Z k ⊆ L.window) → (∀ γ ∈ S, ∀ k k', ∀ g ∈ Z k, γ • g ∈ Z k' → γ = 1) →
      (∀ k k', ∀ g ∈ Z k, g ∈ Z k' → z k' = z k → k' = k) → ∀ v : κ → L.Fun, ∃ s ∈ L.sections (canonical w),
        ∀ k, jetsOn L.toCuts (Z k) (z k) {t} s = jetsOn L.toCuts (Z k) (z k) {t} (v k) := by
  classical
  obtain ⟨R, r⟩ := exists_region z
  choose B take using fun k => exists_interpolation ((Finset.univ.image z).erase (z k)) (Finset.notMem_erase _ _) (mem_region_pi.1 r k)
  choose c big using fun k j => (IsCount.expo (σ := σ) (w j / peakDeg m)).pow_le_size (B k)
  have d (k) := decays_height (σ := σ) p w (∑ j, c k j)
  refine ⟨_, eventually_cofinite.1 (eventually_all.2 fun k => (d k).small R (-1) L.bounded), fun Z o sub free inj v => ?_⟩
  have P : (canonical w).Patches Z (fun _ => region Hs₂ R) (fun _ _ => 1)
      (fun k (i : σ) y => (size (∑ j, c k j) i * ∏ j, (height (y j))⁻¹ ^ expo (t j) i) * metric w i 1 y) 1 := by
    refine ⟨one_pos, o, fun _ => ⟨R, le_rfl⟩, fun _ => ⟨0, by simp⟩, d, fun {γ} k k' ne ⟨g, a, b⟩ => ?_⟩
    filter_upwards [not_not.1 (fun h => ne (free γ h k k' g a b)) k] with i h y u
    exact (h _ (subset_closure (sub _ b)) (by rw [inv_smul_smul]; exact subset_closure (sub _ a)) y u).trans (mul_one _).ge
  refine P.onto sub (fun k => isOper_stair {t} (z k)) (fun k => (take k).mono fun 𝕜 take R' => ?_) v
  have q : (0 : ℝ) < peakDeg m := by simp
  filter_upwards [eventually_all.2 (big k), eventually_all.2 fun j => scaledExponent_mono (σ := σ) ((le_div_iff₀' q).2 (l j)),
    eventually_all.2 fun j => eventually_exponent_nat_mul (2 * Fintype.card κ + 2) (t j), eventually_all.2 fun j => eventually_exponent_nat_mul (peakDeg m) (w j / peakDeg m)] with i big l a b h u
  simp only [mul_div_cancel₀ _ q.ne'] at b
  obtain ⟨f, fn, far, near, bd⟩ := take (fun j => expo (t j) i) (fun j => expo (w j / peakDeg m) i)
    (fun j => by grw [← l j, a, Finset.card_erase_le, Finset.card_image_le, Finset.card_univ]) h u
  refine ⟨f, ⟨fn, fun y _ => (bd y).trans ?_⟩, (near.expand_eq u.1 fn).symm, fun k' ne ⟨g, a, b⟩ => .trans (InBox.expand_eq ?_ fn isFn_zero) expand_zero⟩
  · simp only [size_sum, metric, b, ← Finset.prod_mul_distrib]; gcongr with j; exact big j
  · exact (sub_zero f).symm ▸ far _ (Finset.mem_erase.2 ⟨mt (inj k k' g a b) ne, by simp⟩)

theorem eventually_smul_eq (γ : Γ) (a b : LeafGroup) : ∀ᶠ U in (𝓝 (1 : LeafGroup)).smallSets, ∀ g : LeafGroup, g⁻¹ * a ∈ U → (γ • g)⁻¹ * b ∈ U → γ • a = b := by
  by_cases e : γ • a = b
  · simp [e]
  have : ∀ᶠ p : LeafGroup × LeafGroup in 𝓝 (1, 1), γ • (a * p.1⁻¹) ≠ b * p.2⁻¹ :=
    (isOpen_ne_fun (Continuous.const_smul (by fun_prop) γ) (by fun_prop)).mem_nhds (by simpa)
  rw [nhds_prod_eq] at this
  obtain ⟨V, o, h⟩ := eventually_prod_self_iff'.1 this
  exact eventually_smallSets.2 ⟨V, o, fun U l g u v => (h _ (l u) _ (l v) (by simp)).elim⟩

theorem exists_places {W : Set LeafGroup} (o : IsOpen W) (ne : W.Nonempty) : ∃ (g : Point → LeafGroup) (z : Point → Hs₂), (∀ x, g x ∈ W) ∧
    (∀ x, place (g x) (z x) = x) ∧ ∀ (γ : Γ) x y, γ • g x = g y → γ = 1 := by
  choose g w z e using exists_place_mem o ne
  let r (x) := Classical.epsilon (· ∈ W ∩ MulAction.orbit Γ (g x))
  have h (x) : r x ∈ W ∩ MulAction.orbit Γ (g x) := Classical.epsilon_spec (p := (· ∈ W ∩ MulAction.orbit Γ (g x))) ⟨_, w x, MulAction.mem_orbit_self _⟩
  choose δ d using fun x => MulAction.mem_orbit_iff.1 (h x).2
  refine ⟨r, fun x => δ x • z x, fun x => (h x).1, fun x => by rw [← d, place_smul, e], fun γ x y k => IsLamination.free (P := Hs₂) (k.trans ?_)⟩
  simp only [r, show MulAction.orbit Γ (g x) = MulAction.orbit Γ (g y) by simpa only [← d, MulAction.orbit_smul] using congrArg (MulAction.orbit Γ) k]
end Cells

theorem exists_dim_bound_jets_distinct_points (L : Label K Hs₂ Γ LeafGroup) {x : κ → Point} (inj : Injective x) (p : t.Pos)
    (l : ∀ j, peakDeg m * ((2 * Fintype.card κ + 2 : ℕ) * t j) ≤ w j) : ∃ V : Set Gd, 1 ∈ V ∧ IsOpen V ∧ IsCompact (closure V) ∧
      realModuleDim₂ (L.sections (canonical w)) = Fintype.card κ * (cellUnit L.toCuts * (volume.real V * mass 𝔾 {t})) +
        realModuleDim₂ (L.sections (canonical w) ⊓ ⨅ k, cellKer L.toCuts (x k) (V ×ˢ Iic t)) := by
  obtain ⟨g, z, win, e, free⟩ := Cells.exists_places L.isOpen_window L.nonempty
  obtain ⟨S, f, onto⟩ := Cells.exists_finite_onto L (z <| x ·) p l
  obtain ⟨C, c, o⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  have a (k) := eventually_smallSets_subset.2 ((L.isOpen_window.preimage (f := fun u : LeafGroup => g (x k) * u⁻¹) (by fun_prop)).mem_nhds (x := 1) (by simp [win]))
  have b (γ : Γ) := eventually_all.2 fun k : κ × κ => Cells.eventually_smul_eq γ (g (x k.1)) (g (x k.2))
  obtain ⟨U, ⟨one, o⟩, h⟩ := (nhds_basis_opens _).smallSets.eventually_iff.1
    ((eventually_smallSets_subset.2 o).and ((eventually_all.2 a).and ((b 1).and (f.eventually_all.2 fun γ _ => b γ))))
  obtain ⟨small, a, b, far⟩ := h (subset_refl U)
  let Z (k) := {h : LeafGroup | h⁻¹ * g (x k) ∈ U}
  have meas (k) : MeasurableSet (Z k) := (o.preimage (by fun_prop)).measurableSet
  have sub (k) : Z k ⊆ L.window := fun h u => by simpa using a k u
  have im (k) : onLeaf (LeafGroup.toTranslationGroup (g (x k))) '' Z k = LeafGroup.toTranslationGroup '' U := by
    rw [← ((mul_right_surjective (g (x k))).comp inv_surjective).image_preimage U, image_image]; exact image_congr (by simp [onLeaf])
  specialize onto Z meas sub (fun γ s k k' h u v => free γ _ _ (far γ s (k, k') h u v)) fun k k' h u v q => inj (by
    rw [← e (x k'), q, ← b (k, k') h u (by rwa [one_smul]), one_smul, e])
  refine ⟨LeafGroup.toTranslationGroup '' U, ⟨1, one, map_one _⟩, LeafGroup.isOpenEmbedding_groupInclusion.isOpenMap _ o, (c.image LeafGroup.continuous_groupInclusion).closure_of_subset (image_mono small), ?_⟩
  let J (k) := jetsOn L.toCuts (Z k) (z (x k)) {t}
  have : (L.sections (canonical w)).map (.pi J) = .pi univ fun k => (J k).range := by
    refine le_antisymm (by rintro _ ⟨v, -, rfl⟩ k -; exact ⟨v, rfl⟩) fun v u => ?_
    choose f e using fun k => u k trivial
    exact (onto f).imp fun s h => ⟨h.1, funext fun k => (h.2 k).trans (e k)⟩
  rw [← realModuleDim_map_add_ker (L.dim_sections_ne_top _) (.pi J), this]
  refine congrArg₂ _ ?_ (congrArg _ (Submodule.ext fun v => and_congr_right fun u => funext_iff.trans (.trans (forall_congr' fun k => ?_) (Submodule.mem_iInf _).symm)))
  · rw [realModuleDim₂, dim_pi, ENNReal.toReal_sum fun k _ => dim_range_jetsOn_ne_top _ (meas k) _ _, ← nsmul_eq_mul]
    exact Finset.sum_eq_card_nsmul fun k _ => im k ▸ dim_range_jetsOn _ (meas k) (sub k) _ _ _
  · rw [← im k, mem_cellKer_prod u (eq_inv_smul_iff.1 (e _).symm) (meas k) (sub k), only_mem_pointIdeal (meas k)]; rfl

end SteinbergForms.Lam
