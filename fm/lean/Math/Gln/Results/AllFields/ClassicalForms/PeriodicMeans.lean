import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.TopologicalInstances

set_option autoImplicit false

open NumberField MeasureTheory Module
open NumberField.mixedEmbedding (latticeBasis)
open ZSpan (fundamentalDomain)
open scoped Classical Pointwise

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open AutomorphicRepresentation (InfiniteAdeleSpace)
attribute [local instance] Basics.mul_inf Basics.add_pi

namespace Means
section
variable {E E' V κ κ' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype κ]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [Fintype κ'] [AddCommGroup V]
  (μ : Measure E) [μ.IsAddHaarMeasure] (μ' : Measure E') [μ'.IsAddHaarMeasure] (b : Basis κ ℝ E) (b' : Basis κ' ℝ E') {u : V → ℂ}

theorem shift {A : E →+ V} (onto : Function.Surjective A) (per : ∀ l ∈ Submodule.span ℤ (Set.range b), ∀ x, u (x + A l) = u x) (z : V) :
    ∫ x in fundamentalDomain b, u (A x + z) ∂μ = ∫ x in fundamentalDomain b, u (A x) ∂μ := by
  obtain ⟨a, rfl⟩ := onto z
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have h := ZSpan.isAddFundamentalDomain' b μ
  have e := h.setIntegral_eq (h.vadd_of_comm a) (f := fun x => u (A x)) fun l x => by
    show u (A (l.1 + x)) = _
    rw [map_add, add_comm, per l.1 l.2]
  rw [e]
  refine Eq.trans ?_ ((measurePreserving_add_left μ a).setIntegral_image_emb (measurableEmbedding_addLeft a) (fun x => u (A x)) _).symm
  simp only [map_add, add_comm]

theorem integrable {v : E → ℂ} (c : Continuous v) : IntegrableOn v (fundamentalDomain b) μ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  exact (c.continuousOn.integrableOn_compact (ZSpan.fundamentalDomain_isBounded b).isCompact_closure).mono_set subset_closure

theorem compare [TopologicalSpace V] [ContinuousAdd V] (c : Continuous u) {A : E →+ V} {B : E' →+ V} (cA : Continuous A) (cB : Continuous B)
    (onto : Function.Surjective A) (onto' : Function.Surjective B) (per : ∀ l ∈ Submodule.span ℤ (Set.range b), ∀ x, u (x + A l) = u x)
    (per' : ∀ l ∈ Submodule.span ℤ (Set.range b'), ∀ x, u (x + B l) = u x) (h : ∫ x in fundamentalDomain b, u (A x) ∂μ = 0) :
    ∫ y in fundamentalDomain b', u (B y) ∂μ' = 0 := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have : FiniteDimensional ℝ E' := Module.Finite.of_basis b'
  have i : Integrable (Function.uncurry fun x y => u (A x + B y)) ((μ.restrict (fundamentalDomain b)).prod (μ'.restrict (fundamentalDomain b'))) := by
    rw [Measure.prod_restrict]
    have k : Continuous fun p : E × E' => u (A p.1 + B p.2) := c.comp ((cA.comp continuous_fst).add (cB.comp continuous_snd))
    exact (k.continuousOn.integrableOn_compact ((ZSpan.fundamentalDomain_isBounded b).isCompact_closure.prod
      (ZSpan.fundamentalDomain_isBounded b').isCompact_closure)).mono_set (Set.prod_mono subset_closure subset_closure)
  have s := integral_integral_swap i
  simp only [shift μ b onto per, h, integral_zero] at s
  simp only [add_comm (A _), shift μ' b' onto' per', setIntegral_const, smul_eq_zero] at s
  refine s.resolve_left ?_
  rw [measureReal_eq_zero_iff (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne]
  exact ZSpan.measure_fundamentalDomain_ne_zero b
end

variable {F : Type} [Field F] [NumberField F] {ι ι' : Type} [Fintype ι] [Fintype ι'] {u : (ι → InfiniteAdeleSpace F) → ℂ}

variable (F ι) in
def basis : Basis (Σ _ : ι, Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (ι → InfiniteAdeleSpace F) := Pi.basis fun _ => latticeBasis F

theorem domain : (Set.univ.pi fun _ : ι => fundamentalDomain (latticeBasis F)) = fundamentalDomain (basis F ι) :=
  Set.ext fun _ => ⟨fun h p => h p.1 trivial p.2, fun h i _ j => h ⟨i, j⟩⟩

theorem lattice {l : ι → InfiniteAdeleSpace F} (h : l ∈ Submodule.span ℤ (Set.range (basis F ι))) : ∃ b : ι → 𝓞 F, l = fun i => mixedEmbedding F (b i) := by
  rw [Basis.mem_span_iff_repr_mem] at h
  have k (i) : ∃ x : 𝓞 F, mixedEmbedding F x = l i :=
    (mixedEmbedding.mem_span_latticeBasis F).1 (((latticeBasis F).mem_span_iff_repr_mem ℤ _).2 fun j => h ⟨i, j⟩)
  choose b hb using k
  exact ⟨b, funext fun i => (hb i).symm⟩

variable (F ι) in
theorem haar : (volume : Measure (ι → InfiniteAdeleSpace F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => volume

def Periods (M : ℕ) (u : (ι → InfiniteAdeleSpace F) → ℂ) : Prop := ∀ (b : ι → 𝓞 F) x, u (x + fun i => mixedEmbedding F (M * b i)) = u x

omit [NumberField F] [Fintype ι] in
theorem scale (M : ℕ) (b : ι → 𝓞 F) : (M • fun i => mixedEmbedding F (b i)) = fun i => mixedEmbedding F (M * b i) := funext fun i => by
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast]

omit [NumberField F] [Fintype ι] in
theorem onto {M : ℕ} (h : M ≠ 0) : Function.Surjective (nsmulAddMonoidHom M : (ι → InfiniteAdeleSpace F) →+ ι → InfiniteAdeleSpace F) := fun z =>
  ⟨(M : ℝ)⁻¹ • z, by rw [nsmulAddMonoidHom_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

omit [NumberField F] [Fintype ι] in
theorem Periods.mul {M : ℕ} (h : Periods M u) (N : ℕ) : Periods (M * N) u := fun b x => by
  have := h (fun i => N * b i) x
  simpa only [Nat.cast_mul, mul_assoc, map_mul, map_natCast] using this

theorem Periods.span {M : ℕ} (h : Periods M u) : ∀ l ∈ Submodule.span ℤ (Set.range (basis F ι)), ∀ x, u (x + nsmulAddMonoidHom M l) = u x := fun l m x => by
  obtain ⟨b, rfl⟩ := lattice m
  rw [nsmulAddMonoidHom_apply, scale]
  exact h b x

theorem change (c : Continuous u) (h : MeanZero u) (B : (ι' → InfiniteAdeleSpace F) →+ ι → InfiniteAdeleSpace F) (cB : Continuous B) (sB : Function.Surjective B) {N : ℕ} (hN : N ≠ 0)
    (p : Periods N fun x => u (B x)) : ∫ x in Set.univ.pi fun _ : ι' => fundamentalDomain (latticeBasis F), u (B (N • x)) = 0 := by
  obtain ⟨M, hM, q, z⟩ := h
  rw [domain] at z ⊢
  have := haar F ι
  have := haar F ι'
  refine compare volume volume (basis F ι) (basis F ι') c (A := nsmulAddMonoidHom M) (B := B.comp (nsmulAddMonoidHom N)) (continuous_nsmul M)
    (cB.comp (continuous_nsmul N)) (onto hM) (sB.comp (onto hN)) (Periods.span q) (fun l m x => ?_) z
  obtain ⟨y, rfl⟩ := sB x
  exact (congrArg u (map_add B _ _).symm).trans (p.span l m y)
end Means
open Means

theorem s_mean : St_mean := by
  intro F _ _ ι _
  refine ⟨⟨1, one_ne_zero, fun _ _ => rfl, by simp⟩, fun u c h => ?_⟩
  have any (u : (ι → InfiniteAdeleSpace F) → ℂ) (c : Continuous u) (h : MeanZero u) (M : ℕ) (hM : M ≠ 0) (p : Periods M u) :
      ∫ x in Set.univ.pi fun _ : ι => fundamentalDomain (latticeBasis F), u (M • x) = 0 :=
    change c h (AddMonoidHom.id _) continuous_id Function.surjective_id hM p
  obtain ⟨M, hM, q, z⟩ := id h
  have := haar F ι
  refine ⟨fun u' c' h' => ?_, fun a => ⟨M, hM, fun b x => congrArg (a * ·) (q b x), ?_⟩, fun a => ⟨M, hM, fun b x => ?_, ?_⟩, fun t => ?_, fun ι' _ e => ?_, any u c h⟩
  · obtain ⟨M', hM', q', -⟩ := id h'
    have p := Periods.mul q M'
    have p' := mul_comm M' M ▸ Periods.mul q' M
    refine ⟨M * M', mul_ne_zero hM hM', fun b x => congrArg₂ (· + ·) (p b x) (p' b x), ?_⟩
    have a := any u c h _ (mul_ne_zero hM hM') p
    have a' := any u' c' h' _ (mul_ne_zero hM hM') p'
    rw [domain] at a a' ⊢
    refine (integral_add (integrable _ _ (c.comp (continuous_nsmul _))) (integrable _ _ (c'.comp (continuous_nsmul _)))).trans ?_
    exact (congrArg₂ (· + ·) a a').trans (add_zero 0)
  · exact (integral_const_mul a _).trans (by rw [z, mul_zero])
  · show u (_ + _ + a) = u (x + a)
    rw [add_right_comm]
    exact q b _
  · rw [domain] at z ⊢
    exact (shift (u := u) volume (basis F ι) (onto hM) (Periods.span q) a).trans z
  · obtain ⟨d, hd, s, hs⟩ : ∃ d : ℕ, d ≠ 0 ∧ ∃ s : 𝓞 F, (s : F) = d * t := by
      obtain ⟨d, s, hs⟩ := IsLocalization.exists_integer_multiple (Algebra.algebraMapSubmonoid (𝓞 F) (nonZeroDivisors ℤ)) (t : F)
      obtain ⟨_, m, hm, rfl⟩ := d
      refine ⟨(m * m).natAbs, Int.natAbs_ne_zero.2 (mul_self_ne_zero.2 (nonZeroDivisors.ne_zero hm)), m * s, ?_⟩
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg m)]
      simp only [map_mul, map_intCast, hs, Algebra.smul_def, eq_intCast, Int.cast_mul, mul_assoc]
    have p : Periods (M * d) fun x => u (mixedEmbedding F t • x) := fun b x => by
      refine Eq.trans (congrArg u ?_) (q (fun i => s * b i) _)
      rw [smul_add]
      refine congrArg _ (funext fun i => ?_)
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul]
      refine congrArg _ ?_
      show (t : F) * (((M * d : ℕ) : F) * b i) = M * ((s : F) * b i)
      rw [hs, Nat.cast_mul]
      ring
    refine ⟨M * d, mul_ne_zero hM hd, p, change c h (DistribSMul.toAddMonoidHom _ (mixedEmbedding F t)) (continuous_pi fun i => continuous_const.mul (continuous_apply i)) (fun y => ?_) (mul_ne_zero hM hd) p⟩
    refine ⟨mixedEmbedding F t⁻¹ • y, ?_⟩
    show mixedEmbedding F t • _ = y
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ t.ne_zero, map_one, one_smul]
  · have p : Periods M fun x : ι' → InfiniteAdeleSpace F => u (x ∘ e) := fun b x => q (b ∘ e) _
    refine ⟨M, hM, p, change c h (LinearMap.funLeft ℤ _ e).toAddMonoidHom (continuous_pi fun i => continuous_apply (e i)) (fun y => ⟨y ∘ e.symm, ?_⟩) hM p⟩
    exact funext fun i => congrArg y (e.symm_apply_apply i)

end MainClauses.ArithmeticGeometry.Congruence
