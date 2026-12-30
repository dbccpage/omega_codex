import Gln.GaussianModel.RankTwo.BaseField.Existence.IdeleClassCodeMembership
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.Adeles
import Gln.GaussianModel.MaassForms.HardSubspace.Main

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Motives Maass Maass.Legs.ReciprocityClassField.ClassField Filter Topology Module NumberField
open GaussianFoundations.Ideles hiding Class
open GaussianFoundations.Theta (IsTheta)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {τ : Scale} {L : Lin} [World L] {M N : ℕ}

section
variable (f : F ≃+* K)

theorem below_below (v : Place K) : below (f.symm : K →+* F) (below (f : F →+* K) v) = v :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => iff_of_eq (congrArg (· ∈ v.asIdeal) (Subtype.ext (f.apply_symm_apply x))))

theorem pnorm_below (v : Place K) : pnorm (below (f : F →+* K) v) = pnorm v := by
  simp only [pnorm, Ideal.absNorm_eq_index]
  exact v.asIdeal.toAddSubgroup.index_comap_of_surjective (f := (RingOfIntegers.mapRingEquiv f).toAddMonoidHom) (RingOfIntegers.mapRingEquiv f).surjective

theorem exists_classEquiv : ∃ g : Ideles.Class F →ₜ* Ideles.Class K, (∀ c, pos (g c) = pos c) ∧ (∀ M c, g c ∈ U K M ↔ c ∈ U F M) ∧
    ∀ M ≠ 0, ∀ᶠ v in cofinite, ∃ u ∈ U K M, g (primeClass (below (f : F →+* K) v)) = primeClass v * u := by
  obtain ⟨g, e, r, -⟩ := exists_class (f : F →+* K)
  obtain ⟨g', e', -⟩ := exists_class (f.symm : K →+* F)
  have p c : pos (g c) = pos c := by
    rw [pos_map, r, pos_real, (f.toAddEquiv.toLinearEquiv (R := ℚ) (map_rat_smul f)).finrank_eq]; simp [finrank_pos.ne']
  have inv : ∀ c, g' (g c) = c := QuotientGroup.forall_mk.2 fun x => by
    have twice : ∀ x, adeleMap₃ (f.symm : K →+* F) (adeleMap₃ (f : F →+* K) x) = x := ext_both (by simp)
    rw [e, e']; exact congrArg _ (Units.ext (twice x))
  refine ⟨g, p, fun M c => ⟨fun ⟨x, m, k⟩ => ⟨_, adeleMap_mem_level _ m, (e' x).symm.trans ((congrArg g' k).trans (inv c))⟩,
    fun ⟨x, m, k⟩ => ⟨_, adeleMap_mem_level _ m, (e x).symm.trans (congrArg g k)⟩⟩, fun M n => (eventually_unit (diag (.mk0 (M : K) (mod_cast n)))).mono fun v one => ?_⟩
  have k := p (primeClass (below (f : F →+* K) v))
  rw [pos_primeClass, pnorm_below] at k
  obtain ⟨u, (h : _ * u = _)⟩ := mul_left_surjective (primeIdele v) (Units.map (adeleMap₃ (f : F →+* K)).toMonoidHom (primeIdele (below (f : F →+* K) v)))
  have eq : g (primeClass (below (f : F →+* K) v)) = primeClass v * (u : Ideles.Class K) := by rw [primeClass, e, ← h]; rfl
  have a : arch u.1 = 1 := by simpa [arch_adeleMap_eq_one] using congr(arch ($h).1)
  have off w (n : w ≠ v) : ev w u.1 = 1 := by
    simpa [ev_primeIdele_ne n] using congr(ev w ($h).1).trans ((ev_adeleMap_eq_one_iff _).2 (ev_primeIdele_ne ((Function.LeftInverse.injective (below_below f)).ne n)))
  refine ⟨u, ⟨u, mem_level.2 ⟨a, fun w => ?_⟩, rfl⟩, eq⟩
  obtain rfl | n := eq_or_ne w v
  · have z : pos (u : Ideles.Class K) = 0 := by simpa [eq] using k
    have := inorm_eq_exp u
    rw [inorm_eq, finprod_eq_single _ w fun v n => by simp [off v n]] at this
    replace : ‖ev w u.1‖ = 1 := by simpa [a, z] using this
    rw [fin_diag, Units.val_mk0, map_natCast] at one
    exact ⟨this, (norm_sub_le_max ..).trans (by simp [this, one])⟩
  · simp [off w n]

open Fields.NumberFieldEmbedding in
theorem spotDiv_below (W : AllFields τ L) (i : K →+* Qbar) (v : Place K) :
    (spotDiv W (i.comp (f : F →+* K))).div (some (below (f : F →+* K) v)) = (spotDiv W i).div (some v) := by
  have one : Adic.placesAbove₂ (f : F →+* K) (some (below (f : F →+* K) v)) = {some v} := by
    ext w : 1; rw [Adic.mem_placesAbove₂]
    cases w
    · simp
    · simpa using! (Function.LeftInverse.injective (below_below f)).eq_iff
  have e := W.sum_part i (f : F →+* K) (some (below (f : F →+* K) v))
  rw [one, Finset.sum_singleton] at e
  have d := congrArg ddeg e
  have n := (f.toAddEquiv.toLinearEquiv (R := ℚ) (map_rat_smul f)).finrank_eq
  rw [W.divisorDegree_part_eq_weight_div_finrank, W.divisorDegree_part_eq_weight_div_finrank, n, div_left_inj' (mod_cast finrank_pos.ne')] at d
  rw [AllFields.part, d] at e
  rw [spotDiv_div, spotDiv_div, n, smul_right_injective _ (Adic.weight_cast_pos _).ne' e]

theorem nonempty_ideleCode (W : AllFields τ L) (i : K →+* Qbar) {A} (h : IsTheta (spotDiv W i) M A) (faithful : ∀ u, A u = A 1 → u ∈ U K N) :
    Nonempty (IdeleCode (primeDiv W (i.comp (f : F →+* K))) N) := by
  obtain ⟨g, p, lev, prime⟩ := exists_classEquiv f
  refine ⟨spotDiv W _, fun _ => rfl, M, (A <| g ·), ⟨h.ne_zero, fun u m z => by rw [map_mul, h.level _ ((lev ..).2 m)],
    fun ε e => (((map_continuous g).tendsto' 1 1 (map_one g)).eventually (h.uniform ε e)).mono fun u l z => map_mul g .. ▸ l _, fun _ => h.bdl _,
    h.ht_le.imp fun _ l z => p z ▸ l _, h.congruent.imp fun C l t t0 => ?_⟩, fun u k => (lev ..).1 (faithful _ (by simpa using k 1))⟩
  refine ((below_surjective (f : F →+* K)).le_map_cofinite (((l t t0).and (prime M h.ne_zero)).mono fun v ⟨l, u, m, e⟩ z j => ?_))
  simpa only [spotDiv_below, pnorm_below, map_mul, map_pow, e, mul_pow, ← mul_assoc (g z), h.level _ (pow_mem m j), p] using l (g z) j

end

instance instCountableSubtypeSubfieldQbarNumberFieldMem : Countable {K : Subfield Qbar // NumberField K} := by
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  refine ((Set.countable_range fun s : Σ n, Fin n → Qbar => Subfield.closure (Set.range s.2)).mono (s₁ := {K : Subfield Qbar | NumberField K}) fun (K : Subfield Qbar) (_ : NumberField K) => ?_).to_subtype
  refine ⟨⟨_, fun k => finBasis ℚ K k⟩, le_antisymm (Subfield.closure_le.2 (Set.range_subset_iff.2 fun _ => SetLike.coe_mem _)) fun x m => ?_⟩
  lift x to K using m
  rw [← (finBasis ℚ K).sum_repr x]; push_cast [Rat.smul_def]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem ..) (Subfield.subset_closure ⟨k, rfl⟩)

theorem exists_ground : ∃ (τ : Scale) (L : Lin) (_ : World L) (W : AllFields τ L) (_ : Ground W),
    (Neutral : Class L).HasSwaps ∧ HasReadings L ∧ HardSubspace₂.Separating (Neutral : Class L) := by
  obtain ⟨L, _, W, swaps, readings, sep, bits, C, kurt⟩ := HasSeparatingModel.out
  have charges := Fields.NumberFieldEmbedding.hasCharges bits kurt
  let B := W.base (Classical.arbitrary _) swaps ⟨C, charges⟩
  obtain ⟨a, fast⟩ := eventually_atTop.1 B.eventually_theta
  choose b code using fun k : {K : Subfield Qbar // NumberField K} × ℕ+ => have := k.1.2; exists_rate W charges k.1.1.subtype k.2.ne_zero
  obtain ⟨num, inj⟩ := exists_injective_nat ({K : Subfield Qbar // NumberField K} × ℕ+)
  have (n : ℕ) : ∃ e : ℕ+, (n + 1).factorial ∣ e ∧ a n ≤ e ∧ ∀ k ∈ num ⁻¹' .Iic n, b k n ≤ e := by
    have t : Tendsto (fun m : ℕ => (((n + 1).factorial * (m + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m => m.le_succ.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))) tendsto_id)
    obtain ⟨m, h⟩ := (t.eventually ((eventually_ge_atTop (a n)).and (((Set.finite_Iic n).preimage inj.injOn).eventually_all.2 fun k _ => eventually_ge_atTop (b k n)))).exists
    exact ⟨⟨_, by positivity⟩, ⟨m + 1, rfl⟩, h⟩
  choose e d l big using this
  obtain ⟨L₀, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun n => e n) Nat.hyperfilter_le_atTop (by simp)
  obtain ⟨S, Θ, primes, term⟩ := fast (fun n => e n) l Λ
  obtain rfl := AllFields.splitting_stretch Λ (fun _ => W) term
  refine ⟨_, L₀, _, .stretch Λ fun _ => W, ⟨Θ, primes.symm, fun n g ne => ?_, fun {F} _ _ i N n => ?_⟩, Λ.hasSwaps_neutral fun _ => swaps,
    ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => readings, sep.stretch Λ⟩
  · obtain ⟨_, _, _, _, charges, ⟨ψ⟩⟩ := B.scaling n
    exact Fields.exists_fieldCode ψ Λ (term · n) (Fields.Splitting.divisorDegree_part_pos _ n) charges (fun n => (d n).imp fun _ h => mod_cast h) ne
  have k : NumberField i.fieldRange := .of_ringEquiv _ _ i.rangeRestrictFieldEquiv
  obtain ⟨M, A, h, faithful⟩ := code (⟨_, k⟩, ⟨N, Nat.pos_of_ne_zero n⟩) Λ ((eventually_ge_atTop _).mono (big · _))
  exact nonempty_ideleCode i.rangeRestrictFieldEquiv _ _ h faithful

end RayClassTheory
