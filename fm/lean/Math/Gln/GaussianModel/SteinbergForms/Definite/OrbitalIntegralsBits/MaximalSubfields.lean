import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseSchilling
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalComparison

noncomputable section
namespace SteinbergForms.Definite.Orbits
open Polynomial Function NumberField Filter Topology
open GaussianFoundations.Ideles (Place)
set_option linter.unusedSectionVars false

variable [Base] {B K : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [Field K] [Algebra F K] {v : Place F}

theorem charpoly_dvd_pow {R : Type} [CommRing R] {a : Mat R} {g : R[X]} (h : aeval a g = 0) : a.charpoly ∣ g ^ n := by
  obtain ⟨q, e⟩ := X_sub_C_dvd_sub_C_eval (p := g.map C) (a := X)
  have z : aeval (C.mapMatrix a) (g.map C) = 0 := by
    rw [← map_aeval_eq_aeval_map (RingHom.ext fun r => ((Algebra.ofId R R[X]).mapMatrix.commutes r).symm), h, map_zero]
  have k := congr(aeval (C.mapMatrix a) $e)
  rw [map_mul, map_sub, map_sub, z, aeval_C, aeval_C, aeval_X, eval_map, eval₂_C_X, zero_sub, neg_eq_iff_eq_neg, ← neg_mul, neg_sub] at k
  exact ⟨_, .trans (by simp [Algebra.algebraMap_eq_smul_one]) (congr(($k).det).trans (Matrix.det_mul ..))⟩

theorem irreducible_reducedCharpoly_alg (h : ∀ x : Alg B K, reducedNorm₂ x = 0 → x = 0) {x : Alg B K} (r : ∀ f k, 2 ≤ k → reducedCharpoly x ≠ f ^ k) : Irreducible (reducedCharpoly x) := by
  have : NoZeroDivisors (Alg B K) := ⟨fun e => (mul_eq_zero.1 (by rw [← map_mul, e, reducedNorm_zero₄])).imp (h _) (h _)⟩
  have : IsDomain (Alg B K) := NoZeroDivisors.to_isDomain _
  have i := IsIntegral.of_finite K x
  have d : reducedCharpoly x ∣ minpoly K x ^ n := by
    obtain ⟨L, _, ρ, φ, h, j⟩ := Alg.exists_matrices B K
    rw [← map_dvd_map φ j (monic_reducedCharpoly x), ← charpoly_eq_map_reducedCharpoly ρ φ h, Polynomial.map_pow]
    exact charpoly_dvd_pow (by rw [← map_aeval_eq_aeval_map (RingHom.ext fun r => (h r).symm), minpoly.aeval, map_zero])
  obtain ⟨k, -, a⟩ := (dvd_prime_pow (minpoly.prime i) n).1 d
  have e := eq_of_monic_of_associated (monic_reducedCharpoly x) ((minpoly.monic i).pow k) a
  obtain _ | _ | k := k
  · simpa using congr(($e).natDegree)
  · simpa [e] using minpoly.irreducible i
  · cases r _ _ (by omega) e

theorem irreducible_reducedCharpoly {x : B} (r : ∀ f k, 2 ≤ k → baseReducedCharpoly x ≠ f ^ k) : Irreducible (baseReducedCharpoly x) :=
  irreducible_reducedCharpoly_alg (Alg.bijective_of.2.forall.2 fun x e => by rw [baseReducedNorm_eq_zero.1 e, map_zero]) r

theorem irreducible_local (h : Ramified B v) {x : B} (i : Irreducible (baseReducedCharpoly x)) : Irreducible ((baseReducedCharpoly x).map (algebraMap F (v.adicCompletion F))) := by
  have s := i.separable.map (f := algebraMap F (v.adicCompletion F))
  rw [← reducedCharpoly_of] at s ⊢
  refine irreducible_reducedCharpoly_alg (fun _ => h.eq_zero) fun f k l e => n_ne_zero ?_
  rw [← natDegree_reducedCharpoly (Alg.of (v.adicCompletion F) x), e]
  exact natDegree_eq_zero_of_isUnit ((s.squarefree f (e ▸ sq f ▸ pow_dvd_pow f l)).pow k)

theorem aeval_reducedCharpoly_self (x : B) : aeval x (baseReducedCharpoly x) = 0 := (Alg.of F).injective <| by
  rw [map_zero, ← aeval_self_reducedCharpoly (Alg.of F x)]
  exact (aeval_algHom_apply (⟨Alg.of F, Alg.of_algebraMap⟩ : B →ₐ[F] Alg B F) ..).symm

theorem baseReducedNorm_eq_of_baseReducedCharpoly_eq {B' : Type} [DivisionRing B'] [Algebra F B'] [Cyclic B'] {x : B} {y : B'} (e : baseReducedCharpoly x = baseReducedCharpoly y) : baseReducedNorm x = baseReducedNorm y :=
  congr((-1) ^ n * ($e).coeff 0)

open scoped IsMulCommutative in
theorem exists_aeval {x z : B} (i : Irreducible (baseReducedCharpoly x)) (c : Commute z x) : ∃ q : F[X], aeval x q = z := by
  let A := Algebra.adjoin F {z, x}
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin F (Set.pairwise_pair.2 fun _ => ⟨c, c.symm⟩)
  have l : Module.finrank F A ≤ n := by
    let := (IsField.of_isDomain_of_finite F A).toField
    have b := Field.powerBasisOfFiniteOfSeparable F A
    rw [b.finrank, ← natDegree_reducedCharpoly (Alg.of F b.gen.1)]
    exact b.dim_le_natDegree_of_root (monic_reducedCharpoly _).ne_zero (Subtype.ext ((aeval_algHom_apply A.val ..).symm.trans (aeval_reducedCharpoly_self _)))
  have k : n ≤ Module.finrank F (Algebra.adjoin F {x}) := by
    rw [← natDegree_reducedCharpoly (Alg.of F x), ← baseReducedCharpoly, minpoly.eq_of_irreducible_of_monic i (aeval_reducedCharpoly_self x) (monic_reducedCharpoly _)]
    exact (congrArg natDegree (minpoly.algHom_eq (Algebra.adjoin F {x}).val Subtype.val_injective ⟨x, Algebra.self_mem_adjoin_singleton F x⟩)).trans_le
      (minpoly.natDegree_le _)
  have e : Algebra.adjoin F {x} = A := Subalgebra.eq_of_le_of_finrank_le (Algebra.adjoin_mono (by simp)) (l.trans k)
  exact (Algebra.adjoin_singleton_eq_range_aeval F x).le (e.ge (Algebra.subset_adjoin (.inl rfl)))

theorem exists_completion [NumberField K] (w : Place K) [w.asIdeal.LiesOver v.asIdeal] :
    ∃ f : v.adicCompletion F →+* w.adicCompletion K, Continuous f ∧ ∀ a, f (algebraMap F _ a) = algebraMap K _ (algebraMap F K a) := by
  let i := algebraMap F (v.adicCompletion F)
  let j := (algebraMap K (w.adicCompletion K)).comp (algebraMap F K)
  have d : DenseRange i := v.denseRange_algebraMap F
  have e (a) : ‖j a‖ = ‖i a‖ ^ Hasse.localDegree F w := Hasse.norm_over v w a
  have z : Hasse.localDegree F w ≠ 0 := (mul_pos (w.asIdeal.ramificationIdx_pos (𝓞 F)) (w.asIdeal.inertiaDeg_pos (𝓞 F))).ne'
  let := NormedField.induced F _ i i.injective
  have u := (AddMonoidHomClass.isometry_of_norm i fun _ => rfl).isUniformInducing
  have c : UniformContinuous j := uniformContinuous_of_tendsto_zero <| tendsto_zero_iff_norm_tendsto_zero.2 <| by
    simpa only [e, zero_pow z] using! (tendsto_norm_zero (E := F)).pow (Hasse.localDegree F w)
  exact ⟨IsDenseInducing.extendRingHom u d c, (uniformContinuous_uniformly_extend u d c).continuous, uniformly_extend_of_ind u d c⟩

theorem subsingleton_primesOver [NumberField K] (b : PowerBasis F K) (i : Irreducible ((minpoly F b.gen).map (algebraMap F (v.adicCompletion F)))) :
    (v.asIdeal.primesOver (𝓞 K)).Subsingleton := by
  have k (w : Place K) (o : w.asIdeal.LiesOver v.asIdeal) (x : 𝓞 K) :
      x ∈ w.asIdeal ↔ Tendsto (fun (k : ℕ) j => algebraMap F (v.adicCompletion F) (b.basis.repr (x.1 ^ k) j)) atTop (𝓝 0) := by
    obtain ⟨f, c, e⟩ := exists_completion (v := v) w
    let := f.toAlgebra
    have : ContinuousSMul (v.adicCompletion F) (w.adicCompletion K) := continuousSMul_of_algebraMap _ _ c
    let g := algebraMap K (w.adicCompletion K)
    have m := minpoly.eq_of_irreducible_of_monic i (x := g b.gen) (by rw [← map_aeval_eq_aeval_map (RingHom.ext e), minpoly.aeval, map_zero])
      ((minpoly.monic b.isIntegral_gen).map _)
    have l := linearIndependent_pow (K := v.adicCompletion F) (g b.gen)
    rw [← m, natDegree_map, b.natDegree_minpoly] at l
    rw [(LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 l.fintypeLinearCombination_injective)).tendsto_nhds_iff, map_zero,
      ← FinitePlace.norm_lt_one_iff_mem K, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
    refine tendsto_congr fun k => (map_pow g x.1 k).symm.trans ?_
    conv_lhs => rw [← b.basis.sum_repr (x.1 ^ k), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, map_mul, b.coe_basis, map_pow g, ← e]; rfl
  intro P p Q q
  exact Ideal.ext fun x => (k ⟨P, p.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot p⟩ p.2 x).trans (k ⟨Q, q.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot q⟩ q.2 x).symm

variable (B) in
theorem exists_gamma_baseReducedCharpoly_eq {B' : Type} [DivisionRing B'] [Algebra F B'] [Cyclic B'] {γ : Gamma B'} (i : Irreducible (baseReducedCharpoly γ.1.1))
    (h : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → Irreducible ((baseReducedCharpoly γ.1.1).map (algebraMap F (v.adicCompletion F)))) :
    ∃ δ : Gamma B, baseReducedCharpoly δ.1.1 = baseReducedCharpoly γ.1.1 := by
  have mo : (baseReducedCharpoly γ.1.1).Monic := monic_reducedCharpoly _
  have d : (baseReducedCharpoly γ.1.1).natDegree = n := natDegree_reducedCharpoly _
  obtain ⟨x, e⟩ : ∃ x : B, baseReducedCharpoly x = baseReducedCharpoly γ.1.1 := by
    generalize baseReducedCharpoly γ.1.1 = f at *
    have := Fact.mk i
    let b := AdjoinRoot.powerBasis i.ne_zero
    have := b.finite
    have := NumberField.of_module_finite F (AdjoinRoot f)
    have m : minpoly F b.gen = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic mo
    obtain ⟨φ⟩ := Cyclic.nonempty_algHom_of_subsingleton B (b.finrank.trans d) fun v l _ => subsingleton_primesOver b (by rw [m]; exact h v l)
    refine ⟨φ b.gen, eq_of_monic_of_dvd_of_natDegree_le mo (monic_reducedCharpoly _) ?_ ((natDegree_reducedCharpoly _).trans d.symm).le⟩
    exact ((minpoly.algHom_eq φ φ.injective _).trans m).symm.dvd.trans (minpoly.dvd _ _ (aeval_reducedCharpoly_self _))
  have o := (baseReducedNorm_eq_of_baseReducedCharpoly_eq e).trans (Γ.baseReducedNorm_eq_one γ)
  exact ⟨⟨.mk0 x fun z => by simp [z] at o, mem_Γ.2 o⟩, e⟩

end SteinbergForms.Definite.Orbits
