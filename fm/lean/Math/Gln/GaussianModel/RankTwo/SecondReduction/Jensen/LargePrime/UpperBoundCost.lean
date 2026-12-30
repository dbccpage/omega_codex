import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.JetOrders
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.MeshEvaluation
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.JetsAtLongPoints.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Mesh
import Gln.GaussianModel.RankTwo.Leaf.Tube.RandomTubePoint

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Finset Congruence Component
open Lattices (G slide coord)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Points.Far W} [F.Principal] [Countable F.I] {P : F.Chart} {Λ : Levels W} {S : Set Site}
  {A : F.Pt → F.K.Sub Unit} {η : ℝ}

variable (P S A) in
structure Smooth : Prop where
  lies (z) : On S (A z)
  on_jets (m g) : On (P.low.sites ∪ S) (P.jets A m g)
  continuous (m) : Continuous (P.jets A m)
  circles : ∃ σ b, P.points.Circles (fun g (θ : Adele) k => A (F.fixed (g * slide θ) k)) σ b

theorem val_affine (P : F.Polys) (m : ℕ) (l) : Val F (fun _ => P.frame.affine (Fin m) l 0) (P.low.res.affine (Fin m) l 0) := by
  have := Wide.val_oper (P := P) (ι := Fin m) (κ := Fin m) (IsOper.affine (R := F.Integral) (powers_const F l) .zero)
  unfold Acts.affine; exact this

theorem longJets_eq (m g) : Dense.longJets P A 1 m g = (P.low.res.affine (Fin m) (datum.emb ((coord g).stretch : Fld)) 0).preimage (P.jets A m g) := by simp [Dense.longJets, intEmb]

namespace Smooth
variable (h : Smooth P S A)
include h

theorem on_longJets (m g) : On (P.low.sites ∪ S) (Dense.longJets P A 1 m g) := by
  rw [longJets_eq]; exact Class.relPreimage _ (On.inl (P.low.on_res_oper (.affine (powers_const F _) .zero))) (h.on_jets m g)

theorem eventually_small (m : ℕ+) (pos : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ {C : Frame W ((Width.N τ).times m)} (w : Wide P.frame m C) {Z : Width τ} [Z.Linear]
    (Ψ : Frame W Z) {R e} (d), Order Z R e ε → Disjoint Ψ.sites S → ∃ β, (∀ᶠ ρ in atTop, Rows.Small ρ η β) ∧ ∀ g, coord g 1 1 ≠ 0 →
      dist ((ValuedField.red (F.limit.lim fun _ => (Frobenius.act W (C.chart.tens Ψ.chart d) (differ _ Z R e)).graph)).relImage
        ((w.far F).preimage (Dense.longJets P A 1 m g))) ((w.far F).preimage (Dense.longJets P A 1 m g)) ≤ β g := by
  obtain ⟨σ, b, circles⟩ := h.circles
  filter_upwards [eventually_error (Q := (Width.N τ).times m) (m := m) circles (η := η / 4) (by positivity)] with ε error C w Z _ Ψ R e d order off
  obtain ⟨f, mean, le⟩ := error w Ψ d order fun _ _ _ => On.compl (h.lies _) off
  have cont := h.continuous m
  have meas : Measurable fun g => 2 * exc (f.image (P.jets A m g)) (P.jets A m g) := Continuous.measurable (by fun_prop)
  refine ⟨_, (Leaf.Tube.eventually_integral_le (a := η / 2) (.of_forall fun g => ?_) (half_lt_self pos) meas).mono fun _ k => ⟨meas, by fun_prop, by simp, k⟩, fun g ne => ?_⟩
  · rw [MeasureTheory.integral_const_mul]; linarith [mean g]
  rw [longJets_eq]
  exact le _ _ (by simpa using ne) (On.compl (h.on_jets m g) (.union_right ((Finset.disjoint_coe.2 d.symm).mono_right
    (P.sites_frame.ge.trans (Set.subset_union_right.trans w.sites_eq.ge))) off))

theorem cost_eventually_upper_bound (d : Disjoint P.low.sites Λ.sites) (m M : ℕ+) (pos : 0 < η) : ∀ᶠ n : ℕ+ in atTop, ∀ r : Rig P.frame Λ S m M n,
    ∃ β, (∀ᶠ ρ in atTop, Rows.Small ρ (3 * η) β) ∧ ∀ (T : Finset G) (γ : Fld → G) (v : ℝ), 0 ≤ v → (∀ g ∈ T, coord g 1 1 ≠ 0 ∧ γ (Rows.slope g) = g) →
      letI J a := (r.wide.far F).preimage (Dense.longJets P A 1 m (γ a))
      r.shape.cost (fun X => ValuedField.red (F.limit.lim fun i => X (F.p i))) (T.image Rows.slope) J (v / M) +
        r.shape.ε * ∑ a ∈ T.image Rows.slope, dist ((ValuedField.red (F.limit.lim fun _ => (r.shape.stretch n).graph)).relImage (J a)) (J a) ≤
          Dense.rankAt P.toPolys d (fun i => Points.Grid.LocalRingAtPrime.gen (F.p i)) (Dense.longJets P A 1 m) M n v T / (m * M) + (n : ℝ)⁻¹ * ∑ g ∈ T, β g := by
  have lim {c : ℝ} (pos : 0 < c) : Tendsto (fun n : ℕ+ => c / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_div_atTop_nhds_zero_nat c).comp tendsto_PNat_val_atTop_atTop, by simp [pos]⟩
  filter_upwards [lim (c := 3 * M) (by simp) (h.eventually_small m pos), lim one_pos (h.eventually_small m pos)] with n a b r
  obtain ⟨⟨CZ, CΛ, CS⟩, ZS, YS⟩ : (Disjoint r.C.sites r.Z.sites ∧ Disjoint r.C.sites Λ.sites ∧ Disjoint r.C.sites S) ∧ Disjoint r.Z.sites S ∧
    Disjoint (P.frame.move r.copy).sites S := by have := r.apart; simp at this; simp [this]
  replace CZ := Finset.disjoint_coe.1 CZ
  obtain ⟨β, small, blur⟩ := a r.wide r.Z CZ (order_blur _) ZS
  obtain ⟨β', small', stretch⟩ := b r.wide _ r.shape.disjoint (order_stretch n.pos) YS
  refine ⟨_, (small.and small').mono fun _ k => ((k.1.const_mul zero_le_two).add k.2).mono (by linarith), fun T γ v v0 good => ?_⟩
  have inj : Set.InjOn Rows.slope T := Set.LeftInvOn.injOn (f₁' := γ) fun g m => (good g m).2
  rw [Series.Shape.cost, add_assoc, sum_image inj, sum_image inj]
  refine add_le_add (le_of_eq ?_) ?_
  · let G := Dense.meshOf P.toPolys d (fun i => Points.Grid.LocalRingAtPrime.gen (F.p i)) ⊥ M n 0 1 (fun g => .ofRat (Dense.rowOf g)) Empty.elim
    rw [r.wide.sites_eq, Set.disjoint_union_left] at CΛ CS
    have low := (Finset.disjoint_coe.2 r.wide.disjoint).mono_right P.sites_frame.ge
    have onQ : On (↑r.wide.digits.sites)ᶜ (ValuedField.red (F.limit.lim fun i => (Λ.frame (F.p i * M)).polys Unit (v / M))) :=
      ValuedField.red.on (F.limit.on_lim (.of_forall fun i => On.compl (Frame.on_polys ..) (CΛ.1.mono_right (Λ.sites_frame _).le)))
    have := (r.wide.splits_far F).excess_preimage_div_card (Class.pow _ onQ)
      (B := T.inf fun g => ((JetRanks.plane M P.toPolys d).res (G.ev (Fin m) g)).preimage (Dense.longJets P A 1 m g)) <|
      Class.finsetInf _ fun g _ => Class.relPreimage _ (by
        rw [← JetRanks.Plane.red_op]; exact ValuedField.red.on (On.compl (JetRanks.Plane.on_op ..) (low.union_right CΛ.1)))
        (On.compl (h.on_longJets m g) (low.union_right CS.1))
    rw [(r.wide.splits_far F).preimage_pow onQ, apply_inf_eq_inf_comp _ (Lin.Map.preimage_inf _) (Lin.Map.preimage_top _)] at this
    rw [inf_image]; refine (congrArg _ (inf_congr rfl fun g mem => ?_)).trans (this.trans ?_)
    · simp only [Function.comp, (good g mem).2]
      exact r.wide.preimage_ev d (r.wide.sites_eq ▸ CΛ.1.union_left CΛ.2) G (fun _ => rfl) ((Dense.Slope.toQbar_num (.ofRat _)).mono fun _ e _ => e) _
    rw [Dense.rankAt, JetRanks.Mesh.rank, JetRanks.plane_polys _ _ _ (by positivity), mul_comm (m : ℝ), mul_div_mul_left _ _ (by simp), Fintype.card_fin]; rfl
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun g mem => ?_
  simp only [(good g mem).2, stretch_eq, Series.Shape.blur, Frobenius.shift, CZ, dite_true, shiftMatrix_eq_differ]
  linear_combination (n : ℝ)⁻¹ * (2 * blur g (good g mem).1 + stretch g (good g mem).1)

end Smooth
end RankTwoForms.Integers.Jensen.Far
