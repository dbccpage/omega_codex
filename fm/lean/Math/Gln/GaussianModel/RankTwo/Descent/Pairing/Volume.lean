import Gln.GaussianModel.RankTwo.Descent.Pairing.LowerBoundTransport
import Gln.GaussianModel.RankTwo.Descent.Pairing.FarFibreMultiplicities
import Gln.GaussianModel.RankTwo.Descent.Pairing.TwistedSections

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Hulls Image Varieties

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {a ε Λ : ℝ}

theorem two_hulls_box (V : Variety Ω (Fin 2)) (a0 : 0 < a) (e : 0 < ε) : ∃ η > 0, ∀ z > 0, ∀ B, Height.IsBox V.height B (fun _ => z) η η → ∀ w ≥ 0,
    (1 + w - w ^ 2 - ε) * z ^ 2 ≤ w * V.hull (∏ i, B i) (fun _ => a) (z ^ 2) + V.hull (∏ i, B i) (fun _ => a) (3 * z ^ 2) := by
  obtain ⟨δ, ⟨δ0, δ1⟩, tiny⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo 0 1 from Ioo_mem_nhdsGT one_pos).and <| eventually_nhdsWithin_of_eventually_nhds <|
    ContinuousAt.eventually_lt (f := fun δ : ℝ => 2 * ((1 + δ) / (1 - δ)) + 10 * δ) (g := fun _ => 2 + ε) (by fun_prop (disch := simp)) (by fun_prop) (by simpa)).exists
  rw [← sub_pos] at δ1
  obtain ⟨L, hL⟩ := exists_nat_ge (4 / δ + δ)
  obtain ⟨η, η0, small⟩ := Degree.exists_small (b := δ) (fun η => max (η + 4 / δ * (η + η / δ)) (2 * (1 + L) * η)) (by simpa)
  rw [max_lt_iff] at small
  refine ⟨min (η * ((1 - δ) * a)) η, by positivity, fun z z0 B b w w0 => ?_⟩
  replace b := b.mono (min_le_left ..) (min_le_right ..)
  have o : (∏ i, B i).Over V.const V.field := .prod fun i _ => b.over i
  have := V.pads_neBot a0
  suffices (3 + w - w ^ 2) * (min (a ^ 2) (a ^ 2) / a ^ 2) ≤ (w * V.hull (∏ i, B i) (fun _ => a) (z ^ 2) + V.hull (∏ i, B i) (fun _ => a) (3 * z ^ 2)) / z ^ 2 +
      (2 * ((1 + δ) / (1 - δ)) + 10 * δ) by
    rw [min_self, div_self (by positivity)] at this
    rw [← le_div_iff₀ (by positivity)]; linarith
  refine le_of_tendsto_of_tendsto (((V.tendsto_pads_one a0 (sq_nonneg a)).div_const _).const_mul _)
    (((((V.tendsto_pads a o (sq_nonneg z)).const_mul w).add (V.tendsto_pads a o (by positivity))).div_const _).add_const _) ?_
  have tilt : ∀ᶠ p in V.pads a, ∀ i, (V.height i).tilt p.1 (L * ((1 - δ) * a)) ≤ (1 + δ) * a :=
    V.pads_of_family (X := fun _ : Unit => 1) (by simp) a0 fun T κ t _ => eventually_all.2 fun i => by
      have x := t.box.even
      simpa [Variety.family] using x.over.eventually_tilt_le (i := i) (Λ := L * ((1 - δ) * a)) (c := (1 + δ) * a) (by positivity)
        ((x.over.tilt_le_of_nat (x.tilt_le i) (by positivity)).trans_lt (by nlinarith))
  filter_upwards [V.pads_over a, tilt] with ⟨T, κ⟩ ⟨t, (κ0 : 0 < κ)⟩ tilt
  have := Yomdin.two_hulls (s := .univ) (h := V.height) (V := B) (D := fun _ => z) (u := fun _ => (1 - δ) * a) (μ := z ^ 2 * κ) (ν := a ^ 2 * κ) (ε := δ) (η := η)
    (L := L) V.rich (by norm_num; exact ⟨by positivity, δ0, δ1, η0, small.1.le, hL⟩) (fun i _ => ⟨b.over i, b.same i, by positivity, z0⟩)
    (fun i _ j _ n => b.other n) small.2.le t (by positivity) w0 (by simp; field_simp) (by positivity)
  rw [Fin.sum_univ_two, show ((Finset.univ : Finset (Fin 2)).card + 1 : ℝ) = 3 by norm_num, ← mul_assoc 3] at this
  grw [tilt 0, tilt 1] at this
  rw [← sub_nonneg] at this ⊢
  refine this.trans_eq ?_
  simp only [Finset.card_fin]; field_simp; ring

theorem hull_le_hullAt_mul {V : Variety Ω (Fin 2)} {X : ℕ → Sys Ω} {Y : Sys Ω} (x : V.family.Over X) (y : Y.Over V.const V.field) (p : 0 < a) (l : 0 ≤ Λ) :
    V.hull Y (fun _ => a) Λ ≤ V.family.hullAt (X * fun _ => Y) (fun _ => a) Λ :=
  ge_of_tendsto (tendsto_family_hull (x.mul (.of_forall fun _ => y)) p l) <| x.mono fun n (x : (X n).Over V.const V.field) => by
    simpa [mul_comm] using hull_le_of_covers (Sys.covers_mul V.rich y x) (y.mul x) y p l

theorem preHull_mul_le_size {k F : SubField Ω} {W Z : Sys Ω} {θ : ℝ} (w : W.Over k F) (z : k Z.source) (l : 0 ≤ Λ) {L : ℝ} (l' : 0 ≤ L) (s : Z.size ≤ θ)
    (r : Λ * Z.rank ≤ θ * L) : (W * Z).raw k Λ ≤ θ * W.raw k L := by
  obtain ⟨K, sub, e, -⟩ := Sys.exists_minimiser w.source l'
  have := (sub.mul_right z).cost_raw_le_size_sub_add_mul_rank l
  simp only [Sys.size_mul, Sys.rank_mul] at this
  linear_combination this + mul_le_mul_of_nonneg_left s (sub_nonneg.2 sub.size_le) + mul_le_mul_of_nonneg_left r K.rank_nonneg - θ * e

theorem le_hull_of_rat {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X} (x : 𝓕.Over X) (l : 0 ≤ Λ)
    (g : ℝ → ℝ) (c : Continuous g) (h : ∀ a : ℚ, 0 < a → a ≤ 1 → g a ≤ 𝓕.hullAt X (fun _ => a) Λ) : g 0 ≤ 𝓕.hull X Λ := by
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine le_of_tendsto_of_tendsto' ((c.tendsto 0).comp t) ((tendsto_hullAt x l).comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_pi_nhds.2 fun _ => t, .of_forall fun n _ => by positivity⟩)) fun n => ?_
  simpa using h (1 / (n + 1)) (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))

end

namespace Presented
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S}
  {M : Y.Meaning f} {X : ℕ → Sys (Fun k)} {d θ μ ν : ℝ}

theorem Meaning.HasHull.weak (h : M.HasHull μ ν) : M.HasWeakHull μ ν := fun ε e => ⟨1, fun η p => (h _ (lt_min e p)).mono
  fun z ⟨s, ⟨B, b, eq⟩, T, A, U, c, d, a, u, sys, r, h⟩ => ⟨s, ⟨B, b.mono (min_le_right ..) (min_le_right ..), eq⟩, T, A, U, c, d, a, u, sys, r,
    fun T' B G J δ d b g t => le_trans (by
      have := Y.pos; have : 0 ≤ 1 - rk A := sub_nonneg.2 (by simpa using rk_mono (le_top (a := A)))
      rw [one_mul]; gcongr; exacts [exc_nonneg .., min_le_left ..]) (h T' B G J δ d b g t)⟩⟩

theorem IsModel.le_hull (x : M.IsModel d X) (h : M.HasWeakHull μ ν) (μ0 : 0 < μ) : ν ≤ (family S f).hull X μ := by
  refine le_hull_of_rat x.rational.over μ0.le (fun _ => ν) continuous_const fun a a0 a1 => ?_
  refine Degree.le_of_small (fun w => (family S f).hullAt X (fun _ => a) μ + μ * (4 * w + 3 * w ^ 2)) fun w w0 => ?_
  have a0' : (0 : ℝ) < a := by positivity
  obtain ⟨Λ, h⟩ := h (w ^ 2) (by positivity)
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (pow_pos w0 2) (4 + |Λ|)
  obtain ⟨η, η0, tr⟩ := x.transport ε0
  obtain ⟨η', η0', two⟩ := two_hulls_box S.variety a0' (pow_pos w0 2)
  obtain ⟨z, ⟨s, ⟨B, b, eq⟩, T, A, U, c, dis, oA, oU, sys, r, sp⟩, z1, large⟩ := ((h _ (lt_min η0 η0')).and_eventually ((eventually_ge_atTop 1).and
    ((((tendsto_id.const_div_atTop (a + d)).const_add 1).pow 2).eventually_le_const (u := 1 + w ^ 2) (by simp; positivity)))).exists
  have z0 : 0 < z := by positivity
  replace large : (z + a + d) ^ 2 ≤ (1 + w ^ 2) * z ^ 2 := by grw [← large]; apply le_of_eq; simp only [id]; field_simp; ring
  rw [← sys] at eq
  have v : (Maass.sys ⊤ A).Over S.const ⊤ := eq ▸ Sys.Over.prod fun i _ => b.over i
  have top : exc ⊤ A = 1 - rk A := by simp [excess_of_ge₂]
  have pos : 0 < 1 - rk A := top ▸ (Sys.over_sys.1 v).2.2
  have box : IsBox S z η (Maass.sys ⊤ A) := ⟨B, b.mono (min_le_left ..) (min_le_left ..), eq⟩
  have upper := tr (Z := ⊥) (Λ' := 0) (m := 0) (P := 1) (θ := 0) (ε' := 0) (Λ := 3 * z ^ 2) (L := 0) z1 box c dis (by simp) oA (by simp) (by simp)
    (fun _ _ _ _ _ _ _ _ _ => by simp) .one (fun W _ κ p => (Sys.unnormalizedHull_le_size (by positivity)).trans (by simp)) le_rfl (by positivity) le_rfl a0 a1
  have lower := tr (Z := U) (Λ' := Λ * z ^ 2) (m := (ν / μ - w ^ 2) * z ^ 2) (P := 1) (θ := z ^ 2 / μ) (ε' := 0) (Λ := z ^ 2) (L := μ) z1 box c dis (by simp) oA oU
    (by simp) (by rw [top, mul_div_cancel_right₀ _ pos.ne']; exact sp) .one (fun W o κ p => by
      refine (preHull_mul_le_size (L := μ * κ) (θ := z ^ 2 / μ * (1 - rk A)) o (Sys.source_mem_sys.2 ((S.surf.map f).const_eq ▸ ⟨U, trivial, rfl⟩)) (by positivity)
        (by positivity) (by simpa using r) ?_).trans_eq (by rw [o.raw_eq_rank_mul_hull, top, mul_one]; ring)
      grw [Sys.rank_sys, show Fun.const k U ≤ up f ⊤ by simp, Emb.excess_hom_eq, top]; apply le_of_eq; field_simp) (by positivity) (by positivity) μ0.le a0 a1
  have flat := two z z0 B (b.mono (min_le_right ..) (min_le_right ..)) w w0.le
  have le {Λ} (l : 0 ≤ Λ) := ((S.toMap f).hull_eq v (fun _ => a0') l).ge.trans (hull_le_hullAt_mul x.rational.over ((S.toMap f).over_sys v) a0' l)
  grw [eq, le (sq_nonneg z), le (show 0 ≤ 3 * z ^ 2 by positivity)] at flat
  rw [show (X * fun _ => 1) = X from mul_one X] at lower
  refine le_of_mul_le_mul_left (a := w * z ^ 2 / μ) ?_ (by positivity)
  have e₁ : 4 * ε ≤ w ^ 2 := by nlinarith [abs_nonneg Λ]
  have e₂ : (2 + Λ) * ε ≤ w ^ 2 := by nlinarith [le_abs_self Λ]
  linear_combination flat + upper + w * lower + (1 + w) * large + z ^ 2 * e₁ + w * z ^ 2 * e₂ - w * z ^ 2 * (4 * w + 3 * w ^ 2) * div_self μ0.ne'

theorem IsModel.le_vol (x : M.IsModel d X) (h : M.HasHull μ ν) (μ0 : 0 < μ) (ν0 : 0 ≤ ν) : ν ^ 2 / μ ≤ (family S f).vol ((family S f).cls X) := by
  grw [x.le_hull h.weak μ0, div_le_iff₀ μ0]
  simpa [volume_eq_vol (.cls X)] using hull_pow_le x.rational μ0.le

theorem IsModel.extremal (x : M.IsModel 1 X) (h : M.HasSpread θ) : (family S f).Extremal X θ := by
  obtain ⟨⟨p, l⟩, a, b⟩ := h
  refine ⟨x.rational, by simpa [dot_rulings_cls x.rational] using x.deg, p, l, ?_, ?_⟩ <;> rw [hullOver_univ x.rational.over (sq_nonneg _)]
  exacts [x.le_hull a (pow_pos (by linarith) 2), x.le_hull b (by positivity)]

end Presented
end RankTwoForms.Descent
