import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.DimensionPreserving
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.ThickAmbientSpaces

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite Grand Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ}

structure Chart (X : Variety K E d) where
  L : Type
  [field : OpField L]
  j : UltraPower K late →ₒ L
  σ : X.Lim →+* L
  S : Set GaussianFoundations.Site
  ambient : IsAmbient j σ S
  diffuse (v : X.F) : Diffuse (σ (UltraPower.diag late v)) S (excess K · {v} ∅)
  f : Semi (Values K) L X.Amb
  comm (s ξ) : f.Φ (s • ξ) = σ s • f.Φ ξ
  generators (D) : ∃ s : Finset (ℕ → L), span Lᵐᵒᵖ s = f.up (X.Γ D) ∧ ∀ ξ ∈ s, Lies S ξ

attribute [instance] Chart.field

set_option maxHeartbeats 400000 in
theorem exists_chart (X : Variety K E d) : ∃ c : Chart X, Grand.Lift.HasPivots (fun _ : ℕ => c.σ) ∧ ∀ D, ∃ k, c.f.Sees k (X.Γ D) := by
  classical
  obtain ⟨Ω, _, j, p, h⟩ : ∃ (Ω : Type) (_ : OpField Ω) (j : K →ₒ Ω) (p : ℕ → X.F →ₒ Ω), IsGeneric j p := exists_generic X.F (.id K)
  let B (t : ℕ) := (((t + 1 : ℕ) : ℚ) : ℝ) • X.H
  choose v v0 stable using fun t : ℕ => X.axioms.stable (t + 1 : ℕ) (by positivity)
  have lim t := X.tendsto_rankAt (D := B t) h (stable t) (v0 t)
  choose m lt using fun t => exists_nat_gt (2 ^ (t + 1) * (v t + 1))
  have pos t : 0 < m t := Nat.cast_pos.1 (lt_trans (by have := v0 t; positivity) (lt t))
  let T (q : ℕ × ℕ) := {t ∈ Finset.range q.1 | rankAt p (.range (X.κ q.2 * (q.1 + 1))) (X.pad (B t) q.2) / X.κ q.2 ≤ v t + 1}
  have sum q {r : ℕ → ℝ} (l : ∀ t ∈ T q, r t ≤ v t + 1) : ∑ t ∈ T q, r t / m t ≤ 1 :=
    (Finset.sum_le_sum fun t i => by have := v0 t; grw [l t i, ← (lt t).le]; exact le_of_eq (by field_simp; ring)).trans
      (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two' 1))
  choose e a w total light tail big using fun q : ℕ × ℕ => h.exists_arrangement (X.κ_pos q.2) (Nat.le_mul_of_pos_right _ q.1.succ_pos)
    (fun t => X.finite_pad (B t) q.2) pos (sum q fun t i => (Finset.mem_filter.1 i).2) (by simpa using sum q (r := 1) fun t _ => by simp [(v0 t).le])
  let ψ := (MulSemiringAction.toRingHom 𝔖 Ω regroup).comp j.toRingHom
  have bdd t k : X.Bounded ψ fun q => eval p (X.κ q.2 * (q.1 + 1)) (e q * a q t k) := ⟨fun _ _ _ => h.eval_mul .., fun ε z => by
    obtain ⟨n, l⟩ := (eventually_pair_iff_eventually_eventually.1 ((lim t).eventually_const_le (sub_lt_self _ (div_pos z three_pos)))).exists
    refine ⟨ε / 3 / (n + 1), by positivity, ?_⟩
    filter_upwards [tendsto_snd_pairFilter.eventually l, (lim t).eventually_le_const (lt_add_of_pos_right _ (div_pos z three_pos)),
      tendsto_fst_pairFilter.eventually (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))] with q l u i x s
    have le : X.κ q.2 * (n + 1) ≤ X.κ q.2 * (q.1 + 1) := by gcongr
    refine (exists_dvd_eval p _ x le).imp fun y h => ⟨h.1.trans ?_, h.2⟩
    rw [le_div_iff₀ (by positivity)] at s
    grw [tail q t k _ le]; push_cast; linarith⟩
  choose φ hφ using fun c : ℕ => (bdd c.unpair.1 c.unpair.2).exists_hom
  let Φ : X.Amb →+ ℕ → Values Ω := .pi φ
  let Ψ := (MulSemiringAction.toRingHom 𝔖 (Values Ω) regroup).comp (UltraPower.map iteratedPairUltrafilter j).toRingHom
  have semi : ∀ (c : Values K) ξ, Φ (op c • ξ) = op (Ψ c) • Φ ξ := by
    simp [(UltraPower.mk_surjective iteratedPairUltrafilter).forall, (Variety.Ambient.mk_surjective K _ _).forall, funext_iff, Φ, Ψ, Variety.Ambient.op_smul, hφ, ← mul_assoc, h.eval_mul,
      ← map_mul (UltraPower.mk iteratedPairUltrafilter), Pi.mul_def]
  obtain ⟨ρ, hρ⟩ := exists_mixture p w
  let Γ (Z : Submodule (Values K)ᵐᵒᵖ X.Amb) := span (Values Ω)ᵐᵒᵖ (Φ '' Z)
  have gen A : Γ (span _ A) = span _ (Φ '' A) :=
    (span_le.2 (image_subset_iff.2 fun _ => map_mem_span Ψ Φ semi)).antisymm (Submodule.span_mono (image_mono subset_span))
  have fg D : (Γ (X.Γ D)).FG := let ⟨s, e⟩ := X.fg_Γ D; e ▸ gen s ▸ Submodule.fg_span (toFinite _)
  have low D : ∃ M, Rk (X.Γ D) ⊥ ≤ Rk (Γ (X.Γ D)) (beyond _ M) := by
    obtain ⟨t, sub⟩ : ∃ t, X.Γ D ≤ X.space (B t) := by
      obtain ⟨_ | t, z, s⟩ := X.exists_pad_subset fun G => D G + 1 * X.H G
      · cases z
      exact ⟨t, (X.Γ_le_space one_pos fun _ => le_rfl).trans
        (Rk.closure_mono (Variety.Ambient.lim_mono fun _ => Submodule.span_mono (image_mono (image_mono (by simpa [B] using s _)))))⟩
    have l := X.axioms.le_Rk_image (D := B t) (fun k : Fin (m t) => bdd t k) (φ := fun ξ k => Φ ξ (t.pair k)) (by simp [Φ, hφ]) (lim t) <| by
      filter_upwards [(lim t).eventually_le_const (lt_add_one _), tendsto_fst_pairFilter.eventually (Nat.hyperfilter_le_atTop (eventually_gt_atTop t))] with q a b
      exact big q t (Finset.mem_filter.2 ⟨Finset.mem_range.2 b, a⟩)
    refine ⟨t.pair (m t), (ENNReal.add_le_add_iff_left (Rk_ne_top (X.axioms.fg_space (B t)) (X.Γ D))).1 ?_⟩
    rw [Rk.add_of_le sub bot_le, Pads.Rk_space (stable t)]
    refine le_trans ?_ ((Rk.triangle (Γ (X.space (B t))) ..).trans (add_le_add ((Rk_image_le (Y := X.Γ D) (Y' := Γ (X.Γ D)) Ψ Φ semi _ fun ξ m => subset_span (mem_image_of_mem Φ m)).trans (by simp)) le_rfl))
    refine l.trans (le_trans (by rw [Submodule.map_span, image_image]; rfl)
      ((Rk.map_bot (LinearMap.funLeft _ _ fun k : Fin (m t) => t.pair k) _).trans_le (Rk.anti_right fun x i => ?_)))
    exact funext fun k => mem_beyond.1 i _ (Nat.pair_lt_pair_right t k.2)
  obtain ⟨S, c, l⟩ := exists_lies (e, (fun q t k => e q * a q t k), fun i => cut K X.F (X.κ i))
  obtain ⟨S', c', l'⟩ := exists_lies_all ((countable_iUnion fun i => (X.finite_base i).countable).image ev)
  obtain ⟨le, la, lc⟩ := by simpa only [lies_prod] using l.mono (subset_union_left (t := S'))
  obtain ⟨Y, cnt, sub, onOdd, gens⟩ := exists_sites_generators (c.union c') fg fun D g fix x m => by
    have F {R : Type} [OpField R] {s : R} (l : Lies (S ∪ S') s) : g • od s = od s := (lies_move odd l).fixed fix
    refine span_le.2 ?_ (map_mem_span (MulSemiringAction.toRingHom 𝔖 (Values Ω) g) (DistribSMul.toAddMonoidHom _ g) (fun _ _ => by ext; simp) m)
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Variety.Ambient.mk_surjective K _ _ ξ
    refine subset_span ⟨_, Pads.copy_mem_Γ (g := regroup⁻¹ * g * regroup) (fun i => ?_) (fun i s m => ?_) m, funext fun k => ?_⟩
    · simpa only [mul_smul, inv_smul_eq_iff, regroup_smul] using F (lc.apply i)
    · simpa only [mul_smul, inv_smul_eq_iff, regroup_smul] using F ((l' _ ⟨s, mem_iUnion.2 ⟨i, m⟩, rfl⟩).mono subset_union_right)
    · simp [-map_mul, -Pi.mul_apply, Φ, hφ, Variety.eval_apply, Finset.smul_sum, map_mul (p _), mul_smul, regroup_smul, F ((((la.apply _).apply _).apply _).apply _),
        fun l i => map_oddEmbedding (p l) _ ▸ F ((p l).lies_iff.2 (lc.apply i))]
  have lie q l : Lies Y (od (e q l)) := (lies_move odd ((le.apply q).apply l)).mono sub
  refine ⟨⟨Values Ω, _, ρ, Y, hρ.isAmbient h cnt onOdd lie, fun v n pos => ?_, ⟨Ψ, Φ, semi⟩, fun s ξ => funext fun k => ?_, gens⟩,
    fun z o => (hρ.exists_pivot o).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2⟩, fun D => (low D).imp fun _ => .intro (Rk_ne_top (X.fg_Γ D) _)⟩
  · obtain ⟨q, big, inj⟩ := hρ.interpolates h lie total light ((tendsto_const_div_atTop_nhds_zero_nat 2).comp (X.κ_top.comp tendsto_snd_pairFilter)) (fun _ : Unit => v) pos
    refine ⟨ρ (UltraPower.diag late (emb K X.F (q ()))), ?_, by simpa using big, fun g f d x z => inj g f d (fun _ => x) (by simpa [-smul_mul'] using z) ()⟩
    have := (hρ.isAmbient h cnt onOdd lie).const (UltraPower.diag late (q ())) ▸ lies_ev _
    convert this using 2; simp [emb, Consts.hom]
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  obtain ⟨z, rfl⟩ := Variety.Ambient.mk_surjective K _ _ ξ
  change φ k _ = ρ _ * φ k _
  rw [X.mk_smul, hφ, hφ, hρ, ← map_mul]; congr 1; ext q
  simp only [Pi.mul_apply, Variety.eval_apply, IsWeights.mix_apply, map_mul, mul_assoc, (w q).mix_mul]
  simp [regroup_smul, fun a b : Ω => (commute_evenEmbedding_oddEmbedding a b).left_comm]

end FormsAsCovers.Near.Lift
