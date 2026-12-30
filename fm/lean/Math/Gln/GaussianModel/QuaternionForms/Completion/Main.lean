import Gln.GaussianModel.QuaternionForms.Completion.Crossings
import Gln.GaussianModel.QuaternionForms.Completion.PeriodicPoints.Theorems
import Gln.GaussianModel.QuaternionForms.Completion.Twist.Theorems
import Gln.GaussianModel.QuaternionForms.Completion.Kernels.Theorems
import Gln.GaussianModel.QuaternionForms.Completion.Kernels.CrossingUniqueness

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MeasureTheory Translations Global Filter Topology
open GaussianFoundations (Flow)
open scoped ENNReal
variable {L I : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z}

namespace Global.Crossing

theorem exists_classes (o : I → α.Place) (s : Finset I) : ∃ C, IsClasses C ∧ ∀ i ∈ s, (o i).orbit ⊆ α.periodic C := by
  choose θ m p using fun i => Cocompact.exists_pos (D := (o i).D)
  obtain ⟨C, l, c⟩ := exists_isClasses (s.finite_toSet.image θ).isCompact fun ⟨i, _, e⟩ => by simpa [e] using p i
  exact ⟨C, c, fun i k => range_subset_iff.2 (c.type_action_mem_periodic ⟨θ i, l ⟨i, k, rfl⟩, fun a => by
    rw [Special.tp, RankType.rank_type_hom, map_sub, norm_sub_eq_zero_iff]; exact m i a⟩)⟩

theorem sigmaFinite {o : α.Place} (Δ : o.Completion) : SigmaFinite Δ.disc.crossing := by
  choose! K n s c using fun (σ : o.D) (h : σ ≠ 1) => local_compact_nhds (compl_singleton_mem_nhds h)
  obtain ⟨t, u, k, l⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := {1}ᶜ) fun σ h => nhdsWithin_le_nhds (n σ h)
  refine Measure.sigmaFinite_of_countable ((k.image K).insert {1}) ?_ (by simpa using compl_subset_iff_union.1 l)
  rintro _ (rfl | ⟨σ, m, rfl⟩)
  · simp [PreDisc.crossing]
  refine (Measure.restrict_apply_le ..).trans_lt (Δ.disc.green_lt_top (c σ (u m)) fun τ k e => s σ (u m) k ?_)
  exact Subtype.ext <| eq_one_of_ent (α := α) fun a => CSubring.Ty.ext <| Δ.ι.injective <| (Δ.equivariant τ a).symm.trans <|
    congrArg (fun x : Point (𝒪.ofConst Δ.F) => 𝒪.incl Δ.F (x (Δ.y a))) e.symm

end Global.Crossing

namespace GlobalCurve
open Global.Crossing
variable (G : GlobalCurve α κ)
include G

theorem exists_completion (o : α.Place) : ∃ Δ : o.Completion, Δ.Normal G.toIdeals ∧
    ∀ P : Profile Z, 1 ∉ tsupport P → Len ⊤ (G.of P Δ.y Δ.y) = ∫⁻ σ : o.D, .ofReal (P σ) ∂Δ.disc.crossing := by
  obtain ⟨C, c, h⟩ := exists_classes id {o}
  obtain ⟨T⟩ := G.chart c
  obtain ⟨A, n⟩ := T.exists_germ (h o (by simp))
  obtain ⟨S, j⟩ := T.exists_seriesSpace (h o (by simp)) n
  obtain ⟨Δ, g, e⟩ := j.exists_disc n
  exact ⟨⟨A, Δ, g⟩, n, e⟩

theorem nonempty_completion (o : α.Place) : Nonempty o.Completion := (G.exists_completion o).nonempty

variable [AlgClosed (Const L)] {o : I → α.Place}

theorem exists_finset (t : Place.Transversal o) {K : Set Z} (k : IsCompact K) (n : 1 ∉ K) : ∃ s : Finset I, α.periodic K ⊆ ⋃ i ∈ s, (o i).orbit := by
  classical
  obtain ⟨C, l, c⟩ := exists_isClasses k n
  obtain ⟨s, h⟩ := G.finite_orbits c
  choose i σ e using fun p => (t p).exists
  refine ⟨s.image i, fun z ⟨θ, m, r⟩ => ?_⟩
  obtain ⟨E, _, z, rfl⟩ := z.exists_special
  have per : θ ∈ α.periods z := fun a => by
    simpa using congrArg (· a) <| Special.ext_entire (z := z.comp (α θ) fun _ h => (α.const θ h).symm ▸ z.finite.const_mem h) (z' := z) fun a m => by
      have := r (.mk a m)
      rw [Special.tp, RankType.rank_type_hom, map_sub, norm_sub_eq_zero_iff] at this; simpa
  obtain ⟨p, q⟩ := G.exists_place (z := z) fun b => n (by rw [b, Subgroup.mem_bot] at per; rwa [← per])
  generalize z.const = j at q; subst q
  obtain ⟨τ, m⟩ := h p ⟨θ, l m, fun a => j.injective (by simpa using per a)⟩
  refine mem_biUnion (Finset.mem_image_of_mem i m) ⟨τ⁻¹ * σ (τ • p), RankType.ext (funext fun a => ?_)⟩
  simpa using congrArg (‖·.z a‖) ((mul_smul ..).trans (inv_smul_eq_iff.2 (e (τ • p))))

theorem countable_orbits : Countable (MulAction.orbitRel.Quotient Z α.Place) := by
  have (n : ℕ) : IsClasses {σ : Z | (n + 1 : ℝ)⁻¹ ≤ Z.pos σ ∧ Z.pos σ ≤ n} :=
    ⟨Z.isCompact_setOf_pos_mem_Icc .., by simp [Nat.cast_add_one_pos], by simp [Z.pos_mul]⟩
  choose s h using fun n => G.finite_orbits (this n)
  refine Surjective.countable (f := fun p : Σ n, s n => ⟦p.2.1⟧) (Quotient.ind fun o => ?_)
  obtain ⟨θ, m, p⟩ := Cocompact.exists_pos (D := o.D)
  obtain ⟨n, l⟩ := exists_nat_ge (max (Z.pos θ)⁻¹ (Z.pos θ))
  obtain ⟨σ, m⟩ := h n o ⟨θ, ⟨inv_le_of_inv_le₀ p (by grind), by grind⟩, m⟩
  exact ⟨⟨n, _, m⟩, Quotient.sound ⟨σ, rfl⟩⟩

theorem exists_transversal : ∃ (I : Type) (_ : Countable I) (o : I → α.Place), Place.Transversal o :=
  ⟨_, G.countable_orbits, Quotient.out, fun o => ⟨⟦o⟧, Quotient.eq_mk_iff_out.1 rfl |> (MulAction.orbitRel Z _).symm,
    fun _ h => (Quotient.mk_eq_iff_out.2 h).symm⟩⟩

theorem lintegral_eq (t : Place.Transversal o) (Δ : ∀ i, (o i).Completion) {w : I → Profile Z} (c : ∀ i, IsCut (o i).D (w i))
    {f : Z → ℝ≥0∞} (m : Measurable f) : ∫⁻ σ, f σ ∂κ = ∑' i, ∫⁻ σ, ∫⁻ τ, f (σ * τ * σ⁻¹) ∂(Δ i).disc.crossing ∂(w i).measure := by
  let ν : Measure Z := .sum fun i => ((w i).measure.prod (Δ i).disc.crossing).map fun p => p.1 * p.2 * p.1⁻¹
  have eq {f} (m : Measurable f) : ∫⁻ σ, f σ ∂ν = ∑' i, ∫⁻ σ, ∫⁻ τ, f (σ * τ * σ⁻¹) ∂(Δ i).disc.crossing ∂(w i).measure :=
    (lintegral_sum_measure ..).trans <| tsum_congr fun i => by
      have := Crossing.sigmaFinite (Δ i)
      rw [lintegral_map m (by fun_prop), lintegral_prod _ (by fun_prop)]
  have null : ν {1} = 0 := by
    have z i : ∀ᵐ τ ∂(Δ i).disc.crossing, τ ≠ 1 := ae_restrict_mem (s := {1}ᶜ) (by simp)
    rw [← lintegral_indicator_one (by simp), eq (measurable_one.indicator (by simp)), ENNReal.tsum_eq_zero]
    exact fun i => lintegral_eq_zero_of_ae_eq_zero (.of_forall fun σ => lintegral_eq_zero_of_ae_eq_zero ((z i).mono (by simp)))
  suffices κ.restrict {1}ᶜ = ν.restrict {1}ᶜ by
    rw [Measure.restrict_eq_self_of_ae_mem (s := {1}ᶜ) (compl_mem_ae_iff.2 G.null),
      Measure.restrict_eq_self_of_ae_mem (s := {1}ᶜ) (compl_mem_ae_iff.2 null)] at this
    rw [this, eq m]
  refine .symm <| Profile.restrict_eq_restrict isOpen_compl_singleton (fun K s k => G.radon k (by simpa using s)) fun P s => ?_
  rw [subset_compl_singleton_iff] at s
  choose A n e using fun i => G.exists_completion (o i)
  obtain ⟨u, all⟩ := G.exists_finset t P.isCompact_tsupport s
  refine (eq (by fun_prop)).trans (HasSum.tsum_eq (tendsto_atTop_of_eventually_const (i₀ := u) fun u' l => ?_))
  obtain ⟨C, k, sub⟩ := exists_classes o u'
  rw [(G.chart k).some.lintegral_eq_sum s u' (fun i j d => disjoint_orbit fun σ x => d ((t (o j)).unique ⟨σ, x⟩ ⟨1, one_smul ..⟩)) sub
    (all.trans (biUnion_subset_biUnion_left l)) n c]
  refine Finset.sum_congr rfl fun i _ => lintegral_congr fun σ => ?_
  rw [← Ideals.of_shift, ← Ideals.of_sharp, e i _ (by simpa), (Δ i).crossing_eq (A i), ← lintegral_const_mul' _ _ (by simp)]
  simp [← ENNReal.ofReal_mul, -ENNReal.ofReal_inv_of_pos]

theorem lintegral_class (t : Place.Transversal o) (Δ : ∀ i, (o i).Completion) {f : Z → ℝ≥0∞} (m : Measurable f)
    (c : ∀ σ τ, f (σ * τ * σ⁻¹) = f τ) : ∫⁻ σ, f σ ∂κ = ∑' i, .ofReal (covolume (o i).D) * ∫⁻ τ, f τ ∂(Δ i).disc.crossing := by
  choose w h using fun i => exists_isCut (o i).D
  simp [G.lintegral_eq t Δ h m, c, (h _).mass, mul_comm]

end GlobalCurve
end QuaternionForms
