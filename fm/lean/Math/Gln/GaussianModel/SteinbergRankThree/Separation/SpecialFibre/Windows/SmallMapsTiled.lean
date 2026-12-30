import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.SmallMaps
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.TranslateDistance
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Defs

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations Filter Topology
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop}

theorem Charts.Thick.pair {ch : 𝒞.Charts Unit} (th : ch.Thick) {δ : ℝ} (e : 0 < δ) : ∃ η > 0, ∃ C, ∃ V ∈ 𝓝 (0 : Addr), ∀ F : Finset Addr, ∃ η' > 0, ∀ᶠ s in atTop,
    ∀ P y c (a b : Gt) R ρ, let Γ : 𝒞.Gauge Unit (Fin 2) := ⟨fun j => ⟨(), 𝒞.ruler, ![a, b] j, ![0, s] j, 0⟩, R, ρ⟩
    Γ.Even (fun _ => y) η → 2⁻¹ ≤ modulus a.1 → Real.exp s ≤ modulus b.1 →
    (∀ v ∈ c, v * a.1.1 ∈ V + 𝒞.periods 𝒞.ruler ∧ v * b.1.1 ∈ V + (↑F + 𝒞.periods 𝒞.ruler)) →
    (∀ f ∈ F, ∀ u, mean R (fun v => dist (P.red (𝒞.val 𝒞.ruler (b⁻¹ • y) s (u + v))) (P.red (𝒞.val 𝒞.ruler (b⁻¹ • y) s (u + f + v)))) ≤ η') →
    ch.Sep P (fun _ => y) c C fun u S => ∃ Y, Continuous Y ∧ ∀ u' ∈ S, Γ.result P (fun _ => y) Y u' + δ ≤ Γ.result P (fun _ => y) Y u := by
  obtain ⟨η, η0, C, -, V, hV, h⟩ := th (fun _ : Fin 2 => 𝒞.ruler) 1 δ e
  refine ⟨η, η0, C * 2, V, hV, fun F => (h F).imp fun ε ⟨e, h⟩ => ⟨e, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 0, (Real.tendsto_exp_atTop.const_mul_atTop e).eventually_ge_atTop 1] with s s0 big P y c a b R ρ
  intro Γ ev ma mb cell near
  have deg : ∀ i, (Γ.letter i).degree ≤ 2 := Fin.forall_fin_two.2
    ⟨by simpa [Γ, Letter.degree] using inv_le_of_inv_le₀ two_pos ma, ((div_le_one (modulus_pos _)).2 mb).trans one_le_two⟩
  refine ch.mono (h P _ c 2 Γ ev zero_le_two (fun _ => rfl) (Fin.forall_fin_two.2 ⟨fun _ v m => (cell v m).1, (· rfl |>.elim)⟩)
    (fun v m => add_left_comm V _ _ ▸ (cell v m).2) (fun i j => (deg i).trans (by fin_cases j <;> simp [Γ, s0]))
    fun i => (deg i).trans (show 2 ≤ ε * 2 * Real.exp s by linarith)) le_rfl le_rfl
    fun u S _ t => ⟨S, le_rfl, t, fun w _ f m => mean_le fun t _ => ?_⟩
  simp only [Letter.val, ← add_assoc]
  exact near f m _

theorem IsFrobenius.window {P y s h} (fr : 𝒞.IsFrobenius P y s h) (a) {ε : ℝ} (e : 0 < ε) (R : ℝ) (f : Addr) : ∀ᶠ n in atTop, ∀ u v, ‖v‖ ≤ R →
    dist (P.red (𝒞.val a y (s n) (u + f + re v))) (P.red (𝒞.val a y 0 (u * h n + f + re v))) ≤ ε := by
  have := (isCompact_closedBall (0 : RealAddress) R).eventually_forall_of_forall_eventually (x₀ := (1 : Addrˣ))
    (P := fun g v => ∀ u, dist (P.red (𝒞.val a y 0 (u + (f + re v) * (g - 1)))) (P.red (𝒞.val a y 0 u)) ≤ ε / 2) fun v _ =>
      (((show Continuous fun x : Addrˣ × RealAddress => (f + re x.2) * (x.1 - 1) by fun_prop).tendsto' (1, v) 0 (by simp)).eventually
        (𝒞.eventually_dist_red a (half_pos e))).mono fun _ k => k P y 0
  filter_upwards [fr.tendsto.eventually this, fr.near a (half_pos e)] with n k near u v le
  have k := k v (by simpa) (u * h n + f + re v)
  rw [show u * h n + f + re v + (f + re v) * (h n - 1) = (u + f + re v) * h n by noncomm_ring] at k
  exact (dist_triangle_left ..).trans ((add_le_add (near _) k).trans_eq (add_halves ε))

theorem Windows.noTinyMaps (W : 𝒞.Windows good) (al : 𝒞.IsAlgebraic) {ch : 𝒞.Charts Unit} (th : ch.Thick) : 𝒞.NoTinyMaps good := by
  obtain ⟨δ, e, d, d0, tiny⟩ := W.tiny al ch
  obtain ⟨η, η0, C, V, hV, test⟩ := Charts.Thick.pair th (show 0 < d / 4 by positivity)
  obtain ⟨ρ, τ, t0, tiny⟩ := tiny C
  refine ⟨W.tiny_plain al ch, τ, t0, fun P y gd F hF s h fr large => ?_⟩
  obtain ⟨η', e', test⟩ := test F
  have e3 : 0 < η' / 3 := by positivity
  obtain ⟨R, ⟨tiny, dr⟩, ev, ev'⟩ := ((tiny.and (W.eventually_drift 𝒞.ruler e3)).and ((al.eventually_even Unit (fun _ : Fin 2 => 𝒞.ruler) η0).and
    (al.eventually_even Unit (fun _ : Fin 2 => 𝒞.ruler) (show 0 < d / 8 by positivity)))).exists
  filter_upwards [large.eventually test, F.eventually_all.2 fun f _ => fr.window 𝒞.ruler e3 |R| f, fr.window 𝒞.ruler (lt_min e e3) |R| 0]
    with n test near near₀ a b fa fb ca cb tiles
  simp only [add_zero, le_min_iff] at near₀
  replace fa := inv_smul_eq_iff.2 fa.symm
  replace fb := inv_smul_eq_iff.2 fb.symm
  obtain ⟨r, ⟨ra, rb⟩, r0⟩ := (((eventually_levelCell_mul hV a.1.1).and (eventually_levelCell_mul hV b.1.1)).and self_mem_nhdsWithin).exists
  have A := Gauge.Even.apart (ev' _ _ _ fun _ => rfl) <| test P y (levelCell 1 r) a b R ρ (ev _ _ _ fun _ => rfl) ca.degree cb
    (fun v m => ⟨ra 1 (𝒞.periods _) (fun v m => 𝒞.ruler_add _ (ca.level v m)) v m,
      rb 1 (↑F + 𝒞.periods _) (fun v m => let ⟨f, mf, k⟩ := tiles v m; ⟨f, mf, _, 𝒞.ruler_add _ k, add_sub_cancel ..⟩) v m⟩) fun f m u => by
    have k := (abs_le.1 (dr P y gd (u * h n) (u * h n + f))).2
    rw [add_sub_cancel_left, show 𝒞.drift P 𝒞.ruler y f = 0 from (hF f m).2.limUnder_eq] at k
    rw [fb]
    refine (mean_le_add_const (g := fun t => 𝒞.gap P 𝒞.ruler y y (u * h n + t) (u * h n + f + t)) (c := η' / 3 + η' / 3) fun v le => ?_).trans
      (by rw [meanGap] at k; linarith)
    exact sub_le_iff_le_add'.1 ((le_abs_self _).trans ((dist_dist_dist_le ..).trans (add_le_add (near₀ u v le).2 (near f m u v le))))
  refine tiny P y gd r r0 (fun u => mean R fun v => dist (P.red (𝒞.val 𝒞.ruler y 0 (u * a.1.1 + v))) (P.red (𝒞.val 𝒞.ruler y (s n) (u * b.1.1 + v))))
    (by fun_prop) (fun _ => abs_mean_le fun _ _ => abs_dist.trans_le (dist_unit_le ..)) (by simpa [Gauge.spread, Letter.val, fa, fb] using A) _ _
    fun u => abs_mean_sub_le fun v le => ?_
  rw [← mul_assoc]
  exact (dist_dist_dist_le_right ..).trans (near₀ _ v le).1

end SteinbergRankThree.Separation.Coords
