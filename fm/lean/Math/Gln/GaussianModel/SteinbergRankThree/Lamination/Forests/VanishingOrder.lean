import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.NormalCrossings
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Kernels

namespace SteinbergRankThree.Lam.Cuts

open GaussianFoundations Maass RankTwoForms Half Filter Function MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} [Fintype V] [DecidableEq V] {L : Cuts K (V → Hs) (V → G)}
  {𝕜 : Coef} {v : V} {φ χ : (V → Hs) → Hs} {s : L.Fun} {t : ℝ} {τ ρ : σ → (V → G) → (V → Hs) → ℝ≥0}

omit [DecidableEq V] in
theorem isWeight_gaps (φ χ : (V → Hs) → Hs) : IsWeight fun (_ : σ) (_ : V → G) z => gap (φ z) (χ z) := .of_bounded fun _ => ⟨1, by simp⟩

theorem Le.sub_along (l : L.Le s fun i g z => τ i g z * ρ i g z) (a : IsWeight τ) (b : IsWeight ρ) (e : ∀ i g z y, ρ i g (update z v y) = ρ i g z)
    (h : IsFn 𝕜 φ) (t) : ∃ τ, IsWeight τ ∧ L.Le (s - L.along v φ t s) fun i g z => τ i g z * (ρ i g z * gap (φ z) (z v) ^ expo t i) := by
  have this (R : ℕ) : ∃ R' c, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region _ R') fun z => τ i g z * ρ i g z, ∀ z ∈ region _ R,
      ‖f z - taylorAlong (expo t i) v φ f z‖₊ ≤ size c i * (ρ i g z * gap (φ z) (z v) ^ expo t i) := by
    obtain ⟨R₁, h⟩ := h.exists_mapsTo R
    obtain ⟨C, k⟩ := exists_gap_le (R ⊔ R₁)
    obtain ⟨c, a⟩ := (a.eventually_le (R ⊔ R₁) L.bounded).exists
    obtain ⟨d, b⟩ := (IsCount.expo (σ := σ) t).pow_le_size (ℓ ^ (R ⊔ R₁ + 1) * C)
    refine ⟨R ⊔ R₁, c + d, ?_⟩
    filter_upwards [a, b] with i a b g w 𝕜 f m z r
    have p : φ z ∈ region _ (R ⊔ R₁) := region_mono le_sup_right (h r)
    have q : z ∈ region _ (R ⊔ R₁) := region_mono le_sup_left r
    obtain ⟨F, u⟩ := (m.1.eventually_slice z v).exists
    have := sub_taylorPoly_le (B := size c i * ρ i g z) ⟨u, fun y l => (m.2 _ (update_mem_region q l)).trans
      (mul_le_mul' (a g (subset_closure w) _ (update_mem_region q l)) (e ..).le)⟩ p (mem_region_pi.1 q v) (expo t i)
    simp only [update_eq_self, nnnorm_coord_sub_eq] at this
    grw [taylorAlong, this, (k _ (mem_region_pi.1 q v) _ p).2, gap_comm, size_add, ← b]; exact le_of_eq (by ring)
  choose R' c k using this
  have o := isOper_taylorAlong (σ := σ) (a := v) (.expo t) h
  have i : IsOper fun (_ : σ) (f : (V → Hs) → Cl) => f := by ordinary
  refine ⟨stair c, (isMetric_stair c).1, ?_⟩
  rw [show s - L.along v φ t s = L.app (fun i f => f - taylorAlong (expo t i) v φ f) s by simp [Jets.app_sub i o, along]]
  refine l.app (a.mul b) (i.sub o) (.of_forall fun 𝕜 R ε p => ⟨(Finset.Iic R).sup R', ?_⟩)
  filter_upwards [(Finset.Iic R).eventually_all.2 fun R _ => k R] with i k g w f m z r
  have r := Finset.mem_Iic.2 (level_le.2 r)
  exact le_mul_of_one_le_of_le (by simp [p.le]) (k _ r g w 𝕜 f (Sec_mono (region_mono (Finset.le_sup r)) (fun _ _ => le_rfl) m) z (level_le.1 le_rfl))

theorem vanishes_sub_along (e : L.only .univ s = s) (h : IsFn 𝕜 φ) (v t) : L.Vanishes (fun _ z => gap (φ z) (z v)) t (s - L.along v φ t s) := by
  obtain ⟨b, l⟩ := exists_le e
  simpa [Vanishes] using Le.sub_along (v := v) (s := s) (by simpa) (isMetric_stair b).1 (.const 1) (by simp) h t

theorem Vanishes.along_eq_zero (l : L.Vanishes (fun _ z => gap (φ z) (z v)) t s) (h : IsGraph 𝕜 v φ) : L.along v φ t s = 0 := by
  obtain ⟨τ, w, l⟩ := l
  refine Le.eq_zero (l.app (w.mul ((isWeight_gaps ..).power (.expo t))) (isOper_taylorAlong (.expo t) h.isFn) (.of_forall fun 𝕜 R ε _ => ?_))
  obtain ⟨R₁, a⟩ := h.isFn.exists_mapsTo R
  obtain ⟨C, k⟩ := exists_gap_le (R ⊔ R₁)
  obtain ⟨c, l⟩ := (w.eventually_le (R ⊔ R₁) L.bounded).exists
  refine ⟨R ⊔ R₁, l.mono fun i l g w f s z m => ?_⟩
  obtain ⟨_, e⟩ := (s.1.eventually_slice z v).exists
  obtain ⟨r, p, b⟩ := exists_radius (φ z)
  rw [taylorAlong, taylorPoly_eq_zero_of_le (B := size c i * C ^ expo t i) e p fun y q => ?_]; simp
  have u : φ z ∈ region Hs (R ⊔ R₁) := region_mono le_sup_right (a m)
  have x := disc_subset_region u b q
  have y := update_mem_region (a := v) (region_mono le_sup_left m) x
  grw [s.2 _ y]; dsimp only
  grw [l g (subset_closure w) _ y, h.indep, update_self, gap_comm, (k _ x _ u).1, nnnorm_coord_sub_eq, mul_pow, mul_assoc]

end SteinbergRankThree.Lam.Cuts
