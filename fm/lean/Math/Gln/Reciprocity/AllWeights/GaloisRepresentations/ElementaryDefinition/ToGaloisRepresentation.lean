import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.EllAdicIntegers
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.AlgebraicClosure

noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix Filter Topology
namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

variable {F : Type} [Field F] [NumberField F] {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)


variable {ρ : (AlgebraicClosure F → AlgebraicClosure F) → Mat n ℂ} (h : IsRep (algebraMap F (AlgebraicClosure F)) ρ ℓ fun c => ∃ a, c = adic σ a)

def rep : Gal((AlgebraicClosure F)/F) →* GL (Fin n) (PadicAlgCl ℓ) := MonoidHom.toHomUnits <| σ.symm.toRingHom.mapMatrix.toMonoidHom.comp
  { toFun := fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ), map_one' := h.one, map_mul' := fun a b => (h.mul a b (aut a) (aut b)).trans (mul_eq ..) }

theorem rep_val (g : Gal((AlgebraicClosure F)/F)) : (rep σ h g).val = Matrix.map (ρ g) σ.symm := rfl

theorem continuous_rep : Continuous (rep σ h) := by
  suffices c : Continuous ((Units.coeHom _).comp (rep σ h)) from
    Units.continuous_iff.2 ⟨c, (c.comp continuous_inv).congr fun g => congrArg Units.val (map_inv (rep σ h) g)⟩
  refine continuous_of_continuousAt_one _ ?_
  refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => Metric.tendsto_nhds.2 fun ε pos => ?_
  have lt : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one pos lt
  obtain ⟨l, hl⟩ := h.cont m
  have fix : ∀ᶠ g : Gal((AlgebraicClosure F)/F) in 𝓝 1, ∀ x ∈ {x | x ∈ l}, g x = x := (eventually_all_finite l.finite_toSet).2 fun x _ =>
    (stabilizer_isOpen_of_isIntegral (K := F) x).mem_nhds (one_mem _)
  filter_upwards [fix] with g hg
  obtain ⟨y, i, e⟩ := hl g (aut g) hg a b
  have i : IsIntegral ℤ_[ℓ] (σ.symm y) := by
    obtain ⟨p, mo, z⟩ := (integral_iff _ y).1 i
    refine ⟨p, mo, σ.injective ?_⟩
    refine (hom_eval₂ p _ σ.toRingHom (σ.symm y)).trans (.trans ?_ (map_zero σ).symm)
    rw [show σ.toRingHom (σ.symm y) = y from σ.apply_symm_apply y]
    exact z
  show dist (σ.symm (ρ g a b)) (σ.symm (ρ (fun x => x) a b)) < ε
  rw [e, h.one, map_add, dist_eq_norm, add_sub_cancel_left, map_mul, pow_eq, nat_eq, map_pow, map_natCast, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_le_one i)).trans_lt hm

include h in
theorem conclusion {Sat : HeightOneSpectrum (𝓞 F) → Multiset ℂ → Prop} {w d : ℕ} {β : Fin d → ℂ} (hβ : ∀ i, Integral Whole (β i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (place : ∀ v ∉ S, ∃ α : Fin n → ℂ, Sat v (Finset.univ.val.map α) ∧
      AtPlace (algebraMap F (AlgebraicClosure F)) ρ β (fun a => v.valuation F a < 1) (Ideal.absNorm v.asIdeal) ((√(Ideal.absNorm v.asIdeal) : ℝ) ^ w)
        fun i => (√(Ideal.absNorm v.asIdeal) : ℝ) ^ w * α i) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (w : ℕ)
      (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)) (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
      Continuous ρ ∧
      (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
        ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
          (ρ g⁻¹).val.charpoly = (P 𝔭).map j) ∧
      (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
      (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
      ∀ 𝔭 ∉ S, Sat 𝔭 (((P 𝔭).map (σ.toRingHom.comp j)).roots.map fun α : ℂ => α / ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) : ℝ)) := by
  let E := IntermediateField.adjoin ℚ (Set.range β)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (Set.forall_mem_range.2 fun i => ((integral_whole _).1 (hβ i)).tower_top)
  have size (v : HeightOneSpectrum (𝓞 F)) : (Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2) = √(Ideal.absNorm v.asIdeal) ^ w := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; ring
  choose! α sat at' using place
  have ex (v) (hv : v ∉ S) : ∃ P : E[X], P.Monic ∧ P.map (algebraMap E ℂ) = ∏ i, (X - C (((√(Ideal.absNorm v.asIdeal) : ℝ) : ℂ) ^ w * α v i)) := by
    obtain ⟨l, mem, e⟩ := (at' v hv).rational
    obtain ⟨l, rfl⟩ := exists_map (algebraMap E ℂ) fun c m => by
      obtain ⟨M, k, -, e⟩ := mem c m
      rw [nat_eq, comb_eq, ← eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 M.succ_ne_zero)] at e
      exact ⟨⟨c, e ▸ mul_mem (inv_mem (natCast_mem E _)) (sum_mem fun i _ => mul_mem (intCast_mem E _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))⟩, rfl⟩
    refine ⟨poly l, poly_monic l, Polynomial.funext fun x => ?_⟩
    rw [eval_map, eval₂_poly, e, GeneralLinearForms.AdelicTransferComparison.prod_eq, eval_prod]
    simp [sub_eq_add_neg]
  choose! P monicP hP using ex
  have comp : σ.toRingHom.comp (σ.symm.toRingHom.comp (algebraMap E ℂ)) = algebraMap E ℂ := RingHom.ext fun x => σ.apply_symm_apply _
  have weil (v) (hv : v ∉ S) : ∃ Q : ℤ[X], Q.Monic ∧ P v ∣ Q.map (algebraMap ℤ E) ∧
      ∀ δ : ℂ, Q.eval₂ (algebraMap ℤ ℂ) δ = 0 → ‖δ‖ = √(Ideal.absNorm v.asIdeal) ^ w := by
    have each (i) : ∃ Q : ℤ[X], Q.Monic ∧ Q.eval₂ (algebraMap ℤ ℂ) (((√(Ideal.absNorm v.asIdeal) : ℝ) : ℂ) ^ w * α v i) = 0 ∧
        ∀ δ : ℂ, Q.eval₂ (algebraMap ℤ ℂ) δ = 0 → ‖δ‖ = √(Ideal.absNorm v.asIdeal) ^ w := by
      obtain ⟨l, mem, root, all⟩ := (at' v hv).weil i
      obtain ⟨l, rfl⟩ := exists_map (algebraMap ℤ ℂ) (whole_eq (S := ℂ) ▸ mem)
      refine ⟨poly l, poly_monic l, (eval₂_poly ..).trans root, fun δ k => ?_⟩
      obtain ⟨u, rfl, hu⟩ := all δ ((eval₂_poly ..).symm.trans k)
      rw [norm_mul, (norm_eq_one_iff u).1 hu, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    choose Q mo root all using each
    refine ⟨∏ i, Q i, monic_prod_of_monic _ _ fun i _ => mo i, ?_, fun δ k => ?_⟩
    · rw [← map_dvd_map' (algebraMap E ℂ), hP v hv, Polynomial.map_map, Polynomial.map_prod]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => dvd_iff_isRoot.2 ?_
      rw [IsRoot, eval_map, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ ℂ), root i]
    · rw [← eval_map, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at k
      exact k.elim fun i k => all i δ ((eval_map ..).symm.trans k.2)
  refine ⟨E, _, {}, σ.symm.toRingHom.comp (algebraMap E ℂ), w, rep σ h, S, P, continuous_rep σ h, fun v hv 𝔓 max lies => ⟨fun g hg => ?_, fun g hg => ?_⟩,
    fun v hv k => ?_, fun v hv e a ha => ?_, fun v hv => ?_⟩
  · refine Units.ext ?_
    rw [rep_val, (at' v hv).unramified _ g (isOver max lies) (aut g) fun x i => ⟨_, hg ⟨x, (integral_whole _).1 i⟩, (sub_eq_add_neg _ _).symm⟩]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · rw [rep_val, ← Polynomial.map_map, hP v hv]
    refine (Matrix.charpoly_map _ σ.symm.toRingHom).trans (congrArg _ (Polynomial.funext fun x => ?_))
    refine (det_charpoly _ x).symm.trans (((at' v hv).frobenius _ g (g⁻¹ : Gal((AlgebraicClosure F)/F)) (isOver max lies) (aut g) (aut g⁻¹) g.apply_symm_apply
      (fun x i => ⟨_, hg ⟨x, (integral_whole _).1 i⟩, by rw [pow_eq]; exact (sub_eq_add_neg _ _).symm⟩) x).trans ?_)
    rw [GeneralLinearForms.AdelicTransferComparison.prod_eq, eval_prod]
    simp [sub_eq_add_neg]
  · obtain ⟨Q, mo, dvd, -⟩ := weil v hv
    exact isIntegral_coeff_of_dvd Q (P v) mo (monicP v hv) dvd k
  · obtain ⟨Q, mo, dvd, all⟩ := weil v hv
    have := (isRoot_of_mem_roots ha).dvd (Polynomial.map_dvd e dvd)
    rw [Polynomial.map_map, IsRoot, eval_map, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ ℂ)] at this
    rw [size, all a this]
  · have ne : ((√(Ideal.absNorm v.asIdeal) : ℝ) : ℂ) ^ w ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)))))
    have roots := roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => ((√(Ideal.absNorm v.asIdeal) : ℝ) : ℂ) ^ w * α v i)
    rw [Multiset.map_map] at roots
    replace roots : (∏ i, (X - C (((√(Ideal.absNorm v.asIdeal) : ℝ) : ℂ) ^ w * α v i))).roots =
      Finset.univ.val.map fun i => ((√(Ideal.absNorm v.asIdeal) : ℝ) : ℂ) ^ w * α v i := roots
    rw [comp, hP v hv, roots, size, Multiset.map_map]
    simpa only [Function.comp_def, Complex.ofReal_pow, mul_div_cancel_left₀ _ ne] using sat v hv

end ReciprocityAllWeights.RankinSelbergTransfers
