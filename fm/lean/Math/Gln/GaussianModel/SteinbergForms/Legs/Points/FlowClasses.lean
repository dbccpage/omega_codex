import Gln.GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Matrices
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

noncomputable section
namespace SteinbergForms.CM
open NumberField GaussianFoundations GaussianFoundations.Motives SteinbergRankThree
open GaussianFoundations.Motives.Fields (layer)
open GaussianFoundations.Ideles (Adele Idele arch ev realIdele)
open Maass.Legs.ReciprocityClassField.ClassField (both dense_both adeleMap_both₂)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem adeleNorm_equiv (e : K ≃+* L) (a : L × L) : adeleNorm (e : K →+* L) (both L a) = both K (e.symm a.1, e.symm a.2) := by
  let := (e : K →+* L).toAlgebra
  have := adeleNorm_adeleMap (K := K) (F := L) (both K (e.symm a.1, e.symm a.2))
  rw [Module.finrank_of_bijective_algebraMap e.bijective, pow_one, adeleMap_both₂] at this
  simpa [RingHom.algebraMap_toAlgebra] using this

open Classical in
theorem exists_arch_eq [IsGalois ℚ K] {z : Adele K} (h : ∀ σ : K →+* K, adeleNorm σ z = z) : ∃ r : ℝ, arch z = algebraMap ℝ _ r := by
  have (z : Adele K) : ∑ σ : Gal(K/ℚ), arch (adeleNorm (σ.toRingEquiv.symm : K →+* K) z) ∈ ℝ ∙ (1 : mixedEmbedding.mixedSpace K) := by
    refine (dense_both (K := K)).induction_on z ((Submodule.closed_of_finiteDimensional _).preimage (by fun_prop)) fun a =>
      Submodule.mem_span_singleton.2 ⟨Algebra.trace ℚ K a.1, ?_⟩
    simp only [adeleNorm_equiv, Maass.Legs.ReciprocityClassField.ClassField.arch_both, ← map_sum (mixedEmbedding K)]
    refine .trans ?_ (congrArg _ (trace_eq_sum_automorphisms (K := ℚ) a.1))
    ext <;> simp
  obtain ⟨r, e⟩ := Submodule.mem_span_singleton.1 <| (Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := ℝ)).2 (Fintype.card_ne_zero (α := Gal(K/ℚ))))).1 <|
    show _ • arch z ∈ ℝ ∙ (1 : mixedEmbedding.mixedSpace K) by simpa only [h, Finset.sum_const, Nat.cast_smul_eq_nsmul, Finset.card_univ] using this z
  exact ⟨r, by rw [← e, Algebra.algebraMap_eq_smul_one]⟩

theorem eq_real_of_invariant [IsGalois ℚ K] (c : C(ℝ, Ideles.Class K)) (add : ∀ s t, c (s + t) = c s * c t) (h : ∀ (σ : K →+* K) t, classNorm σ (c t) = c t) (t) :
    ∃ s, c t = Ideles.real K s := by
  obtain ⟨x, add, e⟩ := exists_idele_path c add
  have zero : x 0 = 1 := by simpa using add 0 0
  have one {f : ℝ → Idele K} (c : Continuous f) (z : f 0 = 1) (v t) : ev v (f t).1 = 1 := by
    simpa [z] using TotallyDisconnectedSpace.eq_of_continuous (fun t => ev v (f t).1) (by fun_prop) t 0
  obtain ⟨v, -⟩ := (primeUnder_surjective (algebraMap ℚ K)) ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩)
  obtain ⟨r, q⟩ := exists_arch_eq (z := (x (t / 2)).1) fun σ => congrArg Units.val <| (ideleClass_eq_iff_of_ev (x := ideleNorm σ (x (t / 2)))
    ((one (f := fun t => ideleNorm σ (x t)) (by fun_prop) (by simp [zero]) v _).trans (one x.2 zero v _).symm)).1 (by
      rw [← classNorm_mk]; exact (e _).symm ▸ h σ _)
  have : r ≠ 0 := by rintro rfl; exact ((x (t / 2)).isUnit.map arch).ne_zero (q.trans (map_zero _))
  refine ⟨-(Real.log (r * r) * Module.finrank ℚ K), (e t).symm.trans (congrArg _ (Units.ext (Adele.ext ?_ fun v => by simp [one x.continuous zero])))⟩
  rw [Ideles.arch_realIdele, neg_neg, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), Real.exp_log (mul_self_pos.2 this), map_mul, ← q,
    ← map_mul, ← Units.val_mul, ← add, add_halves]

theorem real_mem_rel {Z : Flow} (W : SteinbergRankThree.Weil Z) {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) (t) : (Z.real t, Ideles.real K t) ∈ (W.artin i).rel := by
  obtain ⟨n, f, rfl⟩ := (Fields.NumberFieldEmbedding.eventually_factors i).exists
  refine classNorm_real f t ▸ W.norm f ?_
  obtain ⟨c, rel⟩ := (W.artin (algebraMap (layer n) Qbar)).exists_hom
  let z s : (W.artin (algebraMap (layer n) Qbar)).group := ⟨_, W.real_mem_group _ s⟩
  obtain ⟨s, e : c (z t) = _⟩ := eq_real_of_invariant ⟨fun s => c (z s), (map_continuous c).comp (Z.continuous_real.subtype_mk _)⟩
    (fun s t => (congrArg c (Subtype.ext (Z.real_add s t))).trans (map_mul c (z s) (z t))) (fun σ t => by
      let τ : Gal(layer n/ℚ) := .ofBijective σ.toRatAlgHom (AlgHom.bijective _)
      obtain ⟨g, e⟩ := W.surjective (τ.liftNormal Qbar)
      have := W.conj g (rel (z t))
      rw [e, show (τ.liftNormal Qbar : Qbar →+* Qbar).comp (algebraMap (layer n) Qbar) = (algebraMap (layer n) Qbar).comp σ from
        RingHom.ext (τ.liftNormal_commutes Qbar), ← Z.real_comm, mul_inv_cancel_right] at this
      exact Artin.unique _ (W.norm σ (rel (z t))) this) t
  have := e ▸ rel (z t)
  obtain rfl : t = s := by simpa [z] using Artin.pos_eq _ this
  exact this

end SteinbergForms.CM
