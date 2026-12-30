import Gln.GaussianModel.RankTwo.Points.RandomPoints.HaarLaw
import Gln.GaussianModel.RankTwo.Points.RandomPoints.EqualMeans
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory ValuedField
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Rules W}

theorem RandomBasis.translate {μ} (r : RandomBasis μ) (g : G) : RandomBasis fun p => (μ p).map (g * ·) := by
  have := r.isMean; have := r.isIntegral
  refine ⟨inferInstance, fun _ => .map _ (by fun_prop), fun J j ε e => ?_⟩
  have d : 0 < ε / 3 := by positivity
  filter_upwards [r.near J j _ d, eventually_prime_ge J, eventually_div_prime 2 d] with p near l small f h
  have k : IsClassFn (p.asIdeal ^ J) fun B => f (g * B) := ⟨h.measurable.comp (by fun_prop), fun _ => h.abs_le _, fun B _ m => mul_assoc g .. ▸ h.mul _ m⟩
  have : ∫ x : G ⧸ Γm (p.asIdeal ^ J), f (g * x.out) = ∫ x : G ⧸ Γm (p.asIdeal ^ J), f x.out := by
    rw [← integral_smul_eq_self (fun x : G ⧸ Γm (p.asIdeal ^ J) => f x.out) (g := g)]
    congr 1 with x
    rw [← MulAction.Quotient.coe_smul_out, out_eq fun g γ m => h.inv g γ (Subgroup.map_mono gamma_le_keeps m)]; rfl
  have := near _ k; have := k.haar j l; have := h.haar j l
  rw [Weight.map_apply]; grind

variable (Y) in
def Far.Invariant (F : Far W) : Prop := ∀ (g : G) {Φ : (Member → F.K.Sub Unit) → ℝ} {ψ : Lattices.Lat → ℝ}, Continuous Φ → Measurable (fun z => Φ (F.value Y z)) →
  Bdd Φ → Measurable ψ → Bdd ψ → (F.w fun z => Φ (F.value Y (F.translate g z)) * ψ (g • F.plane z)) = F.w fun z => Φ (F.value Y z) * ψ (F.plane z)

theorem Far.Invariant.fibre {F : Far W} (h : F.Invariant Y) (g : G) {α : Type} [Finite α] (p) (m : α → Member) (C) {ψ : Lattices.Lat → ℝ} (k : Measurable ψ) (b : Bdd ψ) :
    (F.w fun z => rk (blockOf (fun m => red (F.value Y (F.translate g z) m)) p m ⊓ C) * ψ (g • F.plane z)) =
      F.w fun z => rk (blockOf (fun m => red (F.value Y z m)) p m ⊓ C) * ψ (F.plane z) := by
  refine h g (Φ := fun V => rk (blockOf (fun m => red (V m)) p m ⊓ C))
    ((continuous_rk_blockOf (A := fun X : F.K.Sub Unit => red X) (Spec.continuous _) p C).comp (f := fun V : Member → _ => V ∘ m) (by fun_prop)) ?_ (.rk _) k b
  simpa [blockOf] using (ValuedLimit.Definable.block (F.definable_value Y) p m).measurable_rk_red_inf C

variable (σ : SmallNumbers W) (H : Scattered Y)
include σ H

theorem typical_translate (g : G) : ∀ᶠ F in typicalFar W, F.IsRandom Y (F.w.map (F.translate g)) :=
  (((randomBasis_cross.translate g).typical σ H).and (typical_cross σ H)).mono fun F ⟨h, w, l, e⟩ => by
    refine ⟨inferInstance, fun Φ m b => (e g Φ b).symm.trans (.trans (w.congr fun B => ?_) ((h _ (l.map fun _ => (g * ·))).apply Φ m b))⟩
    exact congrArg (fun z => Φ (F.data Y z)) (funext fun i => (fromLine_mul ..).symm)

theorem typical_invariant_of : ∀ᶠ F in typicalFar W, F.Invariant Y := by
  obtain ⟨D, c, d⟩ := TopologicalSpace.exists_countable_dense G
  filter_upwards [(eventually_countable_ball c).2 fun g _ => typical_translate σ H g] with F h g Φ ψ con m b k b'
  obtain ⟨C, pos, le⟩ := b.exists_pos
  have near g (φ : Lattices.Lat → ℝ) (x : Measurable φ) (y : Bdd φ) : |(F.w fun z => Φ (F.value Y (F.translate g z)) * ψ (g • F.plane z)) -
      F.w fun z => Φ (F.value Y (F.translate g z)) * φ (g • F.plane z)| ≤ C * ∫ Λ, |ψ Λ - φ Λ| := by
    rw [← integral_smul_eq_self (g := g), ← F.plane_law (by fun_prop) (by fun_prop), ← Weight.const_mul]
    exact F.w.abs_sub_le.trans (F.w.mono fun z => by grw [← mul_sub, abs_mul, le])
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨φ, l, -⟩ := (b'.integrable (μ := volume) k.aestronglyMeasurable).exists_boundedContinuous_integral_sub_le (div_pos (half_pos e) pos)
  have y : Bdd φ := ⟨_, φ.norm_coe_le_norm⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 (d g)
  have same : (F.w fun z => Φ (F.value Y (F.translate g z)) * φ (g • F.plane z)) = F.w fun z => Φ (F.value Y z) * φ (F.plane z) := by
    refine tendsto_nhds_unique (F.isLimit_w.tendsto_apply (l := 𝓝[D] g) (f := fun g z => Φ (F.value Y (F.translate g z)) * φ (g • F.plane z))
      (fun g => (m.comp (Loeb.measurable_map F.𝒰 fun _ (z : G × _) => (g * z.1, z.2))).mul (φ.continuous.measurable.comp (F.measurable_plane.const_smul g)))
      (fun _ _ => norm_mul_le_of_le (le _) (φ.norm_coe_le_norm _)) fun z => tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (.mul (con.comp ?_) (by fun_prop)) g))
      (EventuallyEq.tendsto (eventually_nhdsWithin_of_forall fun g mem => ?_))
    · simp only [continuous_pi_iff, Far.value_translate]
      exact fun u => (F.continuous_value Y z).comp (continuous_induced_rng.2 (show Continuous fun g => (u.g * g, fun i => u.leg i * 1) by fun_prop))
    refine .trans (F.w.congr_ae (F.ae_plane_translate.mono fun z e => ?_) (g := fun z => Φ (F.value Y (F.translate g z)) * φ (F.plane (F.translate g z))))
      ((h g mem).apply (fun x => Φ x.2 * φ x.1) (m.mul (φ.continuous.measurable.comp F.measurable_plane)))
    rw [e]
  replace near g := (near g φ φ.continuous.measurable y).trans ((le_div_iff₀' pos).1 l)
  have one := near 1; have := near g
  simp only [Far.translate_one, one_smul] at one
  rw [Real.dist_eq]; grind

end RankTwoForms.Points
