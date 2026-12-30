import Gln.GaussianModel.FormsAsCovers.Period.Basic
import Gln.GaussianModel.FormsAsCovers.Correspondence.WeilSubgroupLabels
import Gln.GaussianModel.FormsAsCovers.Period.Places.Depth
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.AlmostScalarMatrix

noncomputable section
namespace FormsAsCovers.Period.Fast
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places FormsAsCovers.Close LanglandsGroupTheory Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place)

variable {F : Type} [Field F] [NumberField F] {L D : Lin} [World L] [World D] [Sheaves D] [Places D] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
  (Λ : Labels N F)

def incl : flow Λ →* Z := Λ.group.subtype

theorem isOpenEmbedding_incl : IsOpenEmbedding (incl Λ) := Λ.isOpen.isOpenEmbedding_subtypeVal

def extendedProfile (ψ : flow Λ → ℝ) (σ : Z) : ℝ := Module.finrank ℚ F * Function.extend (incl Λ) ψ 0 σ⁻¹

theorem volume_group : Module.finrank ℚ F * volume (Z.pos ⁻¹' Icc 0 1 ∩ Λ.group) = 1 := by
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  have := Fintype.ofFinite (Z ⧸ Λ.group)
  have := QuotientGroup.discreteTopology Λ.isOpen
  have m (g : Z ⧸ Λ.group) := ((isOpen_discrete {g}).preimage QuotientGroup.continuous_mk).measurableSet
  have e (g : Z ⧸ Λ.group) : volume.restrict (Z.pos ⁻¹' Icc 0 1) (QuotientGroup.mk ⁻¹' {g}) = volume (Z.pos ⁻¹' Icc 0 1 ∩ Λ.group) := by
    rw [Measure.restrict_apply (m g)]
    induction g using QuotientGroup.induction_on with | H g
    rw [← measure_preimage_mul volume (g * Z.real (-Z.pos g))]
    congr 1; ext z
    simp [eq_comm (b := (g : Z ⧸ Λ.group)), QuotientGroup.eq, mul_assoc, Λ.group.mul_mem_cancel_left (RayClassTheory.real_mem Λ.isOpen _), and_comm]
  simpa [e, ← Λ.index, Subgroup.index, Z.volume_preimage_pos] using sum_measure_preimage_singleton (μ := volume.restrict (Z.pos ⁻¹' Icc 0 1)) .univ fun g _ => m g

variable {Λ} {φ ψ : flow Λ → ℝ}

@[simp] theorem band_inv_incl_eq_finrank_mul (σ) : extendedProfile Λ ψ (incl Λ σ)⁻¹ = Module.finrank ℚ F * ψ σ := by
  simp [extendedProfile, (isOpenEmbedding_incl Λ).injective.extend_apply]

theorem band_eq_zero_of_notMem_range {σ : Z} (n : σ ∉ range (incl Λ)) : extendedProfile Λ ψ σ⁻¹ = 0 := by simp [extendedProfile, Function.extend_apply' _ _ _ n]

theorem integral_band_eq (ψ) : ∫ σ, extendedProfile Λ ψ σ = ∫ σ, ψ σ := by
  have o := isOpenEmbedding_incl Λ
  have m := o.measurableEmbedding
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) volume o
  have e : incl Λ '' ((flow Λ).pos ⁻¹' Icc 0 1) = Z.pos ⁻¹' Icc 0 1 ∩ Λ.group :=
    Set.ext fun z => ⟨by rintro ⟨z, m, rfl⟩; exact ⟨m, z.2⟩, fun h => ⟨⟨z, h.2⟩, h.1, rfl⟩⟩
  rw [← integral_inv_eq_self, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => band_eq_zero_of_notMem_range, ← m.map_comap, m.integral_map,
    (flow Λ).eq_smul_volume (volume.comap _), integral_smul_measure, m.comap_apply, e]
  simp only [band_inv_incl_eq_finrank_mul, integral_const_mul]
  rw [smul_eq_mul, mul_left_comm, ← mul_assoc, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul, volume_group]; simp

theorem within_band_of_profile (h : Profile ψ) : Zeros.Within univ (extendedProfile Λ ψ) := by
  refine ⟨continuous_const.mul ((HasCompactSupport.continuous_extend_zero Λ.isOpen h.continuous h.compact).comp continuous_inv),
    ((h.compact.extend_zero (isOpenEmbedding_incl Λ).continuous).comp_homeomorph (.inv Z)).mul_left, inv_surjective.forall.2 fun σ => ?_, subset_univ _⟩
  obtain ⟨σ, rfl⟩ | n := em (σ ∈ range (incl Λ))
  exacts [band_inv_incl_eq_finrank_mul σ ▸ mul_nonneg (Nat.cast_nonneg _) (h.nonneg σ), (band_eq_zero_of_notMem_range n).ge]

theorem band_le_band_iff : extendedProfile Λ φ ≤ extendedProfile Λ ψ ↔ φ ≤ ψ := by
  refine ⟨fun l σ => by simpa [Module.finrank_pos] using l (incl Λ σ)⁻¹, fun l => inv_surjective.forall.2 fun σ => ?_⟩
  obtain ⟨σ, rfl⟩ | n := em (σ ∈ range (incl Λ))
  exacts [by simpa [Module.finrank_pos] using l σ, by simp [band_eq_zero_of_notMem_range n]]

theorem band_lt_band_mul_on_tsupport {θ} (a : Profile φ) (h : Inside (move θ φ) ψ) : ∀ x ∈ tsupport (extendedProfile Λ φ), extendedProfile Λ φ x < extendedProfile Λ ψ (x * (incl Λ θ)⁻¹) := by
  have sub : tsupport (extendedProfile Λ φ) ⊆ (incl Λ '' tsupport φ)⁻¹ := closure_minimal (fun _ n => image_mono subset_closure
    (Function.support_extend_zero_subset (right_ne_zero_of_mul n))) (a.compact.image (isOpenEmbedding_incl Λ).continuous).inv.isClosed
  refine inv_surjective.forall.2 fun x k => ?_
  obtain ⟨σ, m, rfl⟩ := inv_mem_inv.1 (sub k)
  rw [← mul_inv_rev, ← map_mul, band_inv_incl_eq_finrank_mul, band_inv_incl_eq_finrank_mul]
  simpa [move, Module.finrank_pos] using h (θ * σ) (map_mem_closure (continuous_const_mul θ) m fun _ => by simp [move])

variable (R : Realisation N D) (Λ) (div : Place F → L.Div)

structure Divisor where
  prime : Place F
  ord : D.Place → ℝ
  regular : R.curve.Regular ord
  pos : 0 < ∫ v, ord v
  le : ord ≤ᵐ[volume] order (R.ext.div (div prime))

def boxes : Boxes F (flow Λ) (Divisor R div) where
  prime J := J.prime
  Divides J φ ψ := Divides R.curve J.ord (extendedProfile Λ φ) (extendedProfile Λ ψ)
  of_le _ _ _ a b l := .of_le (within_band_of_profile a).profile (within_band_of_profile b).profile (band_le_band_iff.2 l)

theorem integral_le {J} (h : (boxes Λ R div).Divides J φ ψ) (a : Profile φ) (b : Profile ψ) : ∫ σ, φ σ ≤ ∫ σ, ψ σ := by
  rw [← integral_band_eq φ, ← integral_band_eq ψ]; exact Divides.mass_le h J.regular J.pos (within_band_of_profile a).profile (within_band_of_profile b).profile

def tame : AddSubmonoid (flow Λ → ℝ) where
  carrier := {ψ | Profile ψ ∧ R.curve.square.energy.Tame (extendedProfile Λ ψ)}
  zero_mem' := ⟨.zero, by convert Zeros.Energy.Tame.zero; ext; simp [extendedProfile, Function.extend_zero]⟩
  add_mem' {φ ψ} a b := ⟨a.1.add b.1, by
    convert a.2.add b.2; ext σ; rw [extendedProfile, ← add_zero (0 : Z → ℝ), Function.extend_add]; exact mul_add ..⟩

theorem isDenseProfileMonoid_tame : IsDenseProfileMonoid (tame Λ R) := ⟨And.left, fun {φ ψ} a b h => by
  have p := within_band_of_profile a; have q := within_band_of_profile b
  obtain ⟨η, pos, gap⟩ := p.compact.exists_forall_le' (q.1.sub p.1).continuousOn (a := 0) fun x m => by simpa using band_lt_band_mul_on_tsupport (θ := 1) a (by simpa using h) x m
  obtain ⟨A, t, le, near⟩ := R.curve.square.energy.exists_tame_le q.1 q.2 q.3 pos
  obtain ⟨χ, c, rfl⟩ : ∃ χ, Continuous χ ∧ extendedProfile Λ χ = A := by
    refine ⟨fun σ => A (incl Λ σ)⁻¹ / Module.finrank ℚ F, (t.2.comp (isOpenEmbedding_incl Λ).continuous.inv).div_const _, funext (inv_surjective.forall.2 fun σ => ?_)⟩
    obtain ⟨σ, rfl⟩ | n := em (σ ∈ range (incl Λ))
    · rw [band_inv_incl_eq_finrank_mul, mul_div_cancel₀ _ (mod_cast Module.finrank_pos.ne')]
    · exact (band_eq_zero_of_notMem_range n).trans ((t.nonneg _).antisymm ((le _).trans_eq (band_eq_zero_of_notMem_range n)))
  replace le := band_le_band_iff.1 le
  have ge : φ ≤ χ := band_le_band_iff.1 fun x => (em _).elim (fun m => by linarith [show η ≤ extendedProfile Λ ψ x - extendedProfile Λ φ x from gap x m, near x])
    fun m => (image_eq_zero_of_notMem_tsupport m).trans_le (t.nonneg x)
  have n σ := (a.nonneg σ).trans (ge σ)
  exact ⟨χ, ⟨⟨n, c, b.compact.of_isClosed_subset isClosed_closure (Zeros.tsupport_subset_of_le n le)⟩, t⟩, ge, le⟩⟩

def IsRational (V : L.Div) : Prop := ∀ t > (0 : ℝ), ∀ ε > 0, ∃ x, Graph.Base.HasZeros ε (t • V) x ∧ N.field x.1.graph ∧
  ∀ g ∈ Λ.group, Z.pos g = 0 → N.act g x.1.graph = x.1.graph

variable [Sheaves L] [Places L]

variable (N) in
def periods (V : L.Div) : Set Z := {z | ∀ U ∈ 𝓝 z, ∃ᵐ v, 0 < order V v ∧ ∃ u ∈ N.act.periods v, u ∈ U}

end FormsAsCovers.Period.Fast
