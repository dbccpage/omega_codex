import Gln.GaussianModel.RankTwo.GenericSurface.Bases.ProductComparison
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.NegligibleLayers

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Real Filter Topology Member

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω (Fin 2)} {X : Sys Ω} {C : ℕ} {ε Λ : ℝ} {a : Fin 2 → ℝ}

@[simp] theorem hullAt_family : V.family.hullAt (fun _ => X) a Λ = V.hull X a Λ := by simp [hullAt]

theorem over_family (x : X.Over V.const V.field) : V.family.Over fun _ => X := .of_forall fun _ => x

variable [Complete Ω]

theorem hull_le_hull (V : Variety Ω (Fin 2)) (e : 0 < ε) : ∃ δ > 0, ∀ {X a b Λ}, Sys.Over X V.const V.field → (∀ i, 0 < b i ∧ b i ≤ δ * a i) → 0 ≤ Λ →
    V.hull X b Λ ≤ V.hull X a Λ + ε * Λ := by
  obtain ⟨δ, d0, h⟩ := Stable.hullAt_le_hullIn V.family e
  refine ⟨δ, d0, fun {X a b Λ} x l z => ?_⟩
  obtain ⟨T, κ, t, H⟩ := exists_isPad (fun _ : Unit => over_family x) fun i => (mul_pos_iff_of_pos_left d0).1 ((l i).1.trans_le (l i).2)
  simpa [(H ()).2 Λ z] using h (over_family x) t l z

namespace Spanning
variable (A : Spanning V.height C)

theorem frequently_le (e : 0 < ε) : ∃ δ > 0, ∀ b > 0, ∀ t : Finset (Sys Ω), ∃ᶠ p in A.late fun _ => b, ∀ X ∈ t, X.Over V.const V.field →
    ∀ a, (∀ i, b ≤ δ * a i) → ∀ Λ ≥ 0, padHull V.const p X Λ ≤ V.hull X a Λ + 3 * ε * Λ := by
  obtain ⟨δ, d0, h⟩ := hull_le_hull V e
  obtain ⟨γ, g0, later⟩ := Stable.exists_corankDominated V.family e
  refine ⟨γ * δ, by positivity, fun b b0 t H => ?_⟩
  obtain ⟨T, κ, pad, eq⟩ := exists_isPad (fun X : {X : t // X.1.Over V.const V.field} => over_family X.2) fun _ => div_pos b0 g0
  obtain ⟨S, u, s, ab, H⟩ := exists_isPad_absorbed_of_eventually (𝓕 := V.family) (fun _ => A) (fun _ => b0) pad.box.even.over
    fun _ => (by rwa [mul_one] : ∀ᶠ p in A.late fun _ => b * 1, _)
  have l : Stable.CorankDominated V.family T κ S u ε := by
    simpa using later .univ pad s .one (by simpa) (by simp [mul_div_cancel₀ _ g0.ne', b0.le]) (by simp)
  refine (Eventually.exists (f := (V.family.𝒰 : Filter ℕ)) (t.eventually_all.2 fun X m => eventually_imp_distrib_left.2 fun x => ?_)).elim H
  have o := s.box.even.over
  filter_upwards [eventually_hull_le (o.mul (over_family x)) s.unit_pos (by positivity)
    (s.full.ge.trans (hullIn_le_mul o (over_family x) s.unit_pos (by positivity))) e] with n le a ba Λ z
  have a₁ := l.hullIn_le (over_family x) z
  have a₂ := h (a := a) x (fun i => ⟨div_pos b0 g0, by rw [div_le_iff₀ g0]; linarith [ba i]⟩) z
  rw [(eq ⟨⟨X, m⟩, x⟩).2 Λ z, hullAt_family] at a₁
  simpa [padHull, Varieties.const] using (le Λ z).trans (show _ ≤ V.hull X a Λ + 3 * ε * Λ by linarith)

theorem exists_base (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ η > 0, ∃ q > 1, q ≤ 1 + ε ∧ ∃ c > 0, ∀ d > 0, ∀ t, ∃ (a p : _) (β : A.Between ε η 1 q d a p), a ≤ d / c ∧
    ∀ {O κ}, A.Pad O κ (fun _ => d) 0 η β.list → V.IsBaseAt t (c * d) (d / c) (4 * ε) (O * A.prod β.s') κ := by
  obtain ⟨η, η0, q, q1, qe, r, r0, r1, H⟩ := exists_between e0 e1 le_rfl
  obtain ⟨δ, d0, up⟩ := A.frequently_le e0
  obtain ⟨γ, g0, lo⟩ := Stable.hullAt_le_hullIn V.family e0
  obtain ⟨c, c0, c₁, c₂, c₃⟩ : ∃ c > 0, c ≤ r ∧ c ≤ δ * r ∧ c ≤ γ := ⟨min r (min (δ * r) γ), by positivity, by simp⟩
  refine ⟨η, η0, q, q1, qe, c, c0, fun d d0 t => ?_⟩
  obtain ⟨p, up, β⟩ := ((up _ (div_pos d0 r0) t).and_eventually (H A _ (div_pos d0 r0))).exists
  obtain ⟨β⟩ := mul_div_cancel₀ d r0.ne' ▸ β
  have le : d / r ≤ d / c := by gcongr
  refine ⟨_, p, β, le, fun {O κ} o => ?_⟩
  have b := o.alg.mul (A.alg β.s')
  have k0 := o.unit_pos
  refine ⟨b.1, k0, by grw [← le, ← le_div_self d0.le r0 r1, sq]; exact o.one_le, fun i Λ z => ?_, fun {X a Λ} x l z => ?_, fun {X a Λ} m x l z => ?_⟩
  · grw [b.rat.tilt_le i z, o.alg.rat.deg_mul (A.alg _).rat, o.deg_le, β.deg_le, le]
  · obtain ⟨T, u, t, -, H⟩ := exists_isPad_absorbed_of_eventually (𝓕 := V.family) (fun _ => A) (fun _ => d0) .one
      fun _ => (by rw [mul_one]; exact β.lower o : ∀ᶠ p in A.late fun _ => d * 1, Below V.const ε p (O * A.prod β.s', κ))
    have a₁ := lo (b := a) (over_family x) t (fun i => ⟨(l i).1, (l i).2.trans (by gcongr)⟩) z
    have a₂ := le_of_tendsto' (tendsto_hullIn (t.box.even.over.mul (over_family x)) t.unit_pos z) fun n => le_trans (by simp [padHull, Varieties.const]) (H n X x.top Λ z)
    rw [hullAt_family] at a₁; dsimp only [padHull] at a₂; linarith [mul_nonneg e0.le z]
  · have a₁ := β.upper o X x.top Λ z
    rw [padHull] at a₁
    linarith [up X m x a (fun i => by grw [← l i, c₂]; exact le_of_eq (by field)) Λ z]

omit [Complete Ω] in
theorem _root_.Maass.Variety.IsBaseAt.mono {t t' y y' z z' ε' O κ} (b : V.IsBaseAt t y z ε O κ) (s : t' ⊆ t) (lo : y' ≤ y) (hi : z ≤ z') (e : ε ≤ ε') :
    V.IsBaseAt t' y' z' ε' O κ :=
  have := b.pos; have : 0 ≤ z := by simpa using b.tilt 0 0 le_rfl
  ⟨b.1, b.2, b.3.trans (by gcongr), fun i Λ l => (b.tilt i Λ l).trans hi, fun x a l => (b.lower x (fun i => (a i).imp_right (·.trans lo)) l).trans (by gcongr),
    fun m x a l => (b.upper (s m) x (fun i => hi.trans (a i)) l).trans (by gcongr)⟩

theorem exists_isBaseAt (e : 0 < ε) : ∃ η > 0, ∃ c > 0, ∀ d > 0, ∀ t, ∃ t' s, Set.Finite t' ∧ weight s ≤ d / c ∧
    ∀ O κ, A.Pad O κ (fun _ => d) 0 η t' → V.IsBaseAt t (c * d) (d / c) ε (O * A.prod s) κ := by
  obtain ⟨η, η0, q, -, -, c, c0, H⟩ := A.exists_base (ε := min 1 (ε / 4)) (by positivity) (by simp)
  refine ⟨η, η0, c, c0, fun d d0 t => ?_⟩
  obtain ⟨a, p, β, l, H⟩ := H d d0 t
  exact ⟨_, _, β.finite, by linarith [weight_add ▸ β.weight, total_nonneg β.s, total_le_weight β.s],
    fun _ _ o => (H o).mono le_rfl le_rfl le_rfl (by linarith [min_le_right 1 (ε / 4)])⟩

theorem hasBases : V.HasBases A.prod := fun ε e => by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ (1 / 4 : ℝ) ∧ θ ≤ ε / 4 := ⟨_, by positivity, min_le_left _ (ε / 4), min_le_right ..⟩
  obtain ⟨η, -, q, q1, qe, c, c0, H⟩ := A.exists_base t0 (by linarith)
  refine ⟨min (c ^ 2) (1 / (8 * (⌈8 * (2 * C + 10) / log q⌉₊ + 1))), by positivity, fun z z0 t => ?_⟩
  obtain ⟨a, p, β, le, H⟩ := H _ (mul_pos c0 z0) t
  simp only [mul_div_cancel_left₀ _ c0.ne'] at le H
  obtain ⟨l, m, big, e⟩ := β.L.exists_weight_bound₂ β.sub (by linarith [β.most]) (by linarith [log_le_sub_one_of_pos β.L.pos]) (by positivity) β.deviation
  refine ⟨β.s, β.s', _, _, _, β.weight.trans le, by positivity, pow_lt_pow_right₀ q1 l.lt_succ_self, by rw [pow_succ']; gcongr; linarith, ?_,
    e ▸ (H (β.pad l m)).mono le_rfl (by grw [min_le_left]; linarith) le_rfl (by linarith)⟩
  rw [← e, β.L.rank_piece]; exact mul_le_mul_of_nonneg_right (min_le_of_right_le big) (Sys.rank_nonneg _)

end Spanning
end RankTwoForms.Bases
