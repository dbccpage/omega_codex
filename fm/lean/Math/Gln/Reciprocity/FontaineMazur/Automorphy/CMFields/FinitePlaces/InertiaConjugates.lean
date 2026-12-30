import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Characters
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.RegularCharacters

open NumberField IsDedekindDomain Topology Polynomial
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open WeilDeligneTheory (Pt weilReciprocityMap WW)

private theorem exists_polynomial {x y : Pt} (le : x.IsLocalExtension y) (b : y.k) : ∃ Q : x.K[X], (∀ t : ℕ, Q.eval (t : x.K) = x.nm y (t - algebraMap y.k y.K b)) ∧
    ∀ a : x.k, Q.eval (algebraMap x.k x.K a) = 0 ↔ (a : CharactersWithLocalConditions.Qb) = b := by
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.liesOver_inclusion_of_le le).ex
  have finite := hf.fin
  have nm := WeilDeligneTheory.F.localNorm_eq₂ le.1 hf
  let _ : Algebra x.K y.K := f.toAlgebra
  have eval (t : x.K) (c : y.K) : (Algebra.lmul x.K y.K c).charpoly.eval t = Algebra.norm x.K (algebraMap x.K y.K t - c) := by
    rw [LinearMap.eval_charpoly, Algebra.norm_apply, map_sub (Algebra.lmul x.K y.K), AlgHom.commutes]
  refine ⟨(Algebra.lmul x.K y.K (algebraMap y.k y.K b)).charpoly, fun t => by rw [eval, map_natCast, nm], fun a => ?_⟩
  rw [eval, Algebra.norm_eq_zero_iff, sub_eq_zero, show algebraMap x.K y.K _ = _ from hf.2 a]
  exact (algebraMap y.k y.K).injective.eq_iff.trans Subtype.ext_iff

private theorem exists_units (y : Pt) (b : y.k) :
    ∃ n : ℤ, n ≠ 0 ∧ {t : ℕ | Valued.v ((t : y.K) - algebraMap y.k y.K (n * b)) = 1}.Infinite := by
  obtain ⟨n, ne, integral⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ y.k).2 (.of_finite ℚ b)).exists_integral_multiple
  obtain ⟨c, hc⟩ : ∃ c : 𝓞 y.k, algebraMap _ y.k c = n * b := ⟨⟨_, integral⟩, zsmul_eq_mul ..⟩
  obtain ⟨q, q0, mem⟩ : ∃ q : ℕ, q ≠ 0 ∧ (q : 𝓞 y.k) ∈ y.v.asIdeal := ⟨_, mt Ideal.absNorm_eq_zero_iff.1 y.v.ne_bot, Ideal.absNorm_mem _⟩
  refine ⟨q * n, by simp [q0, ne], Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 1 + q * m) (fun _ _ => by simp [q0]) fun m => ?_⟩
  have one := (y.v.valuation_eq_one_iff_notMem (K := y.k) (r := 1 + q * (m - c))).2
    (mt (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ mem)).1 y.v.isPrime.one_notMem)
  rw [Set.mem_setOf, ← map_natCast (algebraMap y.k y.K), ← map_sub, ← one]
  refine (y.v.valuedAdicCompletion_eq_valuation' _).trans (congrArg _ ?_)
  simp [hc]; ring

private theorem exists_character {F : CharactersWithLocalConditions.Fld} [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (v' : HeightOneSpectrum (𝓞 F))
    {a : (v.adicCompletion F)ˣ} (ne : a ≠ 1) : ∃ (χ : CharactersWithLocalConditions.G → ℂ) (ξ : (v.adicCompletion F)ˣ →* ℂˣ), IsFiniteCharacter (CharactersWithLocalConditions.Gal F) χ ∧ ξ a ≠ 1 ∧
      (∀ P hP ho (w : WW F P), χ w = ξ (weilReciprocityMap ⟨F, inferInstance, v, P, hP, ho⟩ w)) ∧
      (v' ≠ v → ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → P.under (𝓞 F) = v'.asIdeal → ∀ w : WW F P, χ w = 1) := by
  classical
  obtain ⟨ξ, cont, ⟨n, pos, pow⟩, sees⟩ := AutomorphicTensorProduct.InducedTypeExistence.ex_sep (x := WeilDeligneTheory.ptV F v) ne
  obtain ⟨η, finite, -, loc⟩ := SolubleTowers.xH F {v, v'} (Function.update (fun u => (1 : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV F u))) v ξ) fun u _ => by
    rcases eq_or_ne u v with rfl | other
    · rw [Function.update_self]; exact ⟨cont, isOfFinOrder_iff_pow_eq_one.2 ⟨n, pos, MonoidHom.ext pow⟩⟩
    · rw [Function.update_of_ne other]; exact ⟨continuous_const, .one⟩
  obtain ⟨χ, level, art⟩ := (SolubleTowers.art F).2.1 η finite.1
  have eq (u P hP ho) (w : WW F P) : WeilDeligneTheory.subgroupExtendByZero₃ (fun g => (χ g : ℂ)) w = BaseChangeAndInduction.lch η u (weilReciprocityMap ⟨F, inferInstance, u, P, hP, ho⟩ w) := by
    obtain rfl : (PolarisedDeformation.pt F P hP).v = u := HeightOneSpectrum.ext ho
    exact (dif_pos ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt F P hP)).2 w.2).2).trans (congrArg Units.val (((SolubleTowers.art F).2.2 χ η level art).2 P hP _ w rfl))
  obtain ⟨N, _, one⟩ := level
  refine ⟨WeilDeligneTheory.subgroupExtendByZero₃ fun g => (χ g : ℂ), ξ, ⟨fun g h => dif_neg h, ?_, fun g hg h hh => ?_⟩, sees, fun P hP ho w => ?_, fun other P hP ho w => ?_⟩
  · filter_upwards [F.fixingSubgroup_isOpen.mem_nhds (one_mem _), N.fixingSubgroup_isOpen.mem_nhds (one_mem _)] with g hF hN
    exact (dif_pos hF).trans (congrArg Units.val (one ⟨g, hF⟩ hN))
  · simp only [WeilDeligneTheory.subgroupExtendByZero₃, hg, hh, mul_mem hg hh, dite_true, ← Units.val_mul, ← map_mul]; rfl
  · rw [eq v P hP ho, loc v (by simp), Function.update_self]; rfl
  · rw [eq v' P hP ho, loc v' (by simp), Function.update_of_ne other]; rfl

private theorem exists_weil {x y : Pt} (le : x.IsLocalExtension y) (g : y.W) : ∃ w : x.W, w.val = g ∧ (weilReciprocityMap x w : x.K) = x.nm y (weilReciprocityMap y g) :=
  ⟨⟨g, ((WeilDeligneTheory.weil.sub x y le).1.le g.2).1⟩, rfl, LocalCoefficients.wlf.rc.norm x y le _ g rfl⟩

private theorem eq_of_infinite {x : Pt} {Q Q' : x.K[X]} {S : Set ℕ} (infinite : S.Infinite) (h : ∀ t ∈ S, Q.eval (t : x.K) = Q'.eval (t : x.K)) : Q = Q' :=
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.k x.K).injective
  eq_of_infinite_eval_eq _ _ (Set.infinite_of_injOn_mapsTo Nat.cast_injective.injOn h infinite)

theorem exists_character_ne (F : CharactersWithLocalConditions.Fld) [NumberField F] (𝔓 : Ideal CharactersWithLocalConditions.Zb) [max : 𝔓.IsMaximal] {x : CharactersWithLocalConditions.G} (hx : x ∉ CharactersWithLocalConditions.Gal F) {U : Set CharactersWithLocalConditions.G}
    (hU : U ∈ 𝓝 1) : ∃ χ : CharactersWithLocalConditions.G → ℂ, IsFiniteCharacter (CharactersWithLocalConditions.Gal F) χ ∧ ∃ ι ∈ U, ι ∈ 𝔓.inertia CharactersWithLocalConditions.G ∧ χ (x⁻¹ * ι * x) ≠ χ ι := by
  by_contra! same
  refine hx (inv_mem_iff.1 fun b => ?_)
  obtain ⟨N, _, sub⟩ := (krullTopology_mem_nhds_one_iff ℚ CharactersWithLocalConditions.Qb U).1 hU
  obtain ⟨L, finite, le, normal⟩ := CharactersWithLocalConditions.exists_normal (F ⊔ N)
  have max' : (x⁻¹ • 𝔓).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ CharactersWithLocalConditions.Zb x⁻¹)
  let y := WeilDeligneTheory.ptP L finite 𝔓 max
  let y' := WeilDeligneTheory.ptP L finite _ max'
  obtain ⟨σ, hσ⟩ := LocalLanglandsCorrespondence.fx.ex_sig (normal x⁻¹) (normal x⁻¹⁻¹)
  obtain ⟨c, move⟩ := WeilDeligneTheory.A.exists_localTransport (x := y) (x' := y') hσ rfl
  have hL : F ≤ L := le_sup_left.trans le
  obtain ⟨n, ne, infinite⟩ := exists_units y ⟨b, hL b.2⟩
  generalize hb : (n * ⟨b, hL b.2⟩ : y.k) = b' at infinite
  replace hb : (n * b : CharactersWithLocalConditions.Qb) = b' := congrArg Subtype.val hb
  suffices (n * b : CharactersWithLocalConditions.Qb) = σ b' by
    have eq := this.trans ((hσ b').trans (congrArg _ hb.symm))
    rw [map_mul, map_intCast] at eq
    exact (mul_left_cancel₀ (mod_cast ne) eq).symm
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum (𝓞 F), 𝔓.under (𝓞 F) = v.asIdeal := ⟨(PolarisedDeformation.pt F _ max).v, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v : HeightOneSpectrum (𝓞 F), (x⁻¹ • 𝔓).under (𝓞 F) = v.asIdeal := ⟨(PolarisedDeformation.pt F _ max').v, rfl⟩
  let z : Pt := ⟨F, inferInstance, v, _, max, hv⟩
  let z' : Pt := ⟨F, inferInstance, v', _, max', hv'⟩
  have below : z.IsLocalExtension y := ⟨hL, rfl⟩
  have below' : z'.IsLocalExtension y' := ⟨hL, rfl⟩
  obtain ⟨Q, eval, roots⟩ := exists_polynomial below b'
  obtain ⟨Q', eval', roots'⟩ := exists_polynomial below' (σ b')
  have root := (roots (n * b : F)).2 hb
  have key (t : ℕ) (unit : Valued.v ((t : y.K) - algebraMap y.k y.K b') = 1) : ∃ (w : z.W) (w' : z'.W), Q.eval (t : z.K) = weilReciprocityMap z w ∧
      Q'.eval (t : z'.K) = weilReciprocityMap z' w' ∧ ∀ χ : CharactersWithLocalConditions.G → ℂ, IsFiniteCharacter (CharactersWithLocalConditions.Gal F) χ → χ w' = χ w := by
    obtain ⟨ι, hι⟩ := LocalCoefficients.wlf.rc.surj y (.mk0 _ (Valued.v.ne_zero_iff.1 (ne_zero_of_eq_one unit)))
    have inertia := (WeilDeligneTheory.weil.ker y ι ι.2).1.1 (WithZero.exp_eq_one.1 (by rwa [← LocalCoefficients.wlf.rc.val, hι]))
    obtain ⟨ι', conj, hι'⟩ := move.rc ClassFieldsTheory.classFieldTheory_of_reciprocity ι
    obtain ⟨w, eq, nm⟩ := exists_weil below ι
    obtain ⟨w', eq', nm'⟩ := exists_weil below' ι'
    refine ⟨w, w', by rw [eval, nm, hι, Units.val_mk0], ?_, fun χ hχ => ?_⟩
    · rw [eval', nm', hι', hι]
      exact congrArg _ ((map_sub c ..).trans (congrArg₂ _ (map_natCast c t) (move.ex.2 b'))).symm
    · rw [eq, eq', conj, inv_inv]
      exact same χ hχ ι (sub (CharactersWithLocalConditions.Gal_anti (le_sup_right.trans le) inertia.2)) inertia.1
  rcases eq_or_ne v' v with rfl | other
  · suffices Q = Q' from (roots' (n * b : F)).1 (this ▸ root)
    refine eq_of_infinite infinite fun t unit => ?_
    obtain ⟨w, w', eq, eq', agree⟩ := key t unit
    refine eq.trans (.trans (congrArg Units.val (by_contra fun ne => ?_)) eq'.symm)
    obtain ⟨χ, ξ, hχ, sees, loc, -⟩ := exists_character (v := v') v' (div_ne_one_of_ne ne)
    exact sees ((map_div ξ ..).trans (div_eq_one.2 (Units.ext ((loc _ max hv w).symm.trans ((agree χ hχ).symm.trans (loc _ max' hv' w'))))))
  · suffices Q = 1 by simp [this] at root
    refine eq_of_infinite infinite fun t unit => ?_
    obtain ⟨w, w', eq, -, agree⟩ := key t unit
    rw [eq, eval_one, Units.val_eq_one]
    by_contra ne
    obtain ⟨χ, ξ, hχ, sees, loc, one⟩ := exists_character (v := v) v' ne
    exact sees (Units.ext ((loc _ max hv w).symm.trans ((agree χ hχ).symm.trans (one other _ max' hv' w'))))

end FontaineMazurTheory.Automorphy.CMFields
