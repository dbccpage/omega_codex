import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Defs
import Gln.Reciprocity.FontaineMazur.Local.Parameters.FunctionalEquations
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility

open NumberField IsDedekindDomain FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Automorphy.Parameters

variable {p : Nat.Primes} {j : ℕ} {g : (chosen p).group}

theorem gal_rationals : CharactersWithLocalConditions.Gal rationals = ⊤ := IntermediateField.fixingSubgroup_bot

theorem finrank_rationals : Module.finrank ℚ rationals = 1 :=
  (AlgEquiv.ofRingEquiv (R := ℚ) (f := ratEquiv) (by simp)).toLinearEquiv.finrank_eq.trans (by simp)

theorem eq_realPlace (w : AutomorphicRepresentationsGL.RP rationals) : w = realPlace :=
  Subtype.ext <| w.1.mk_embedding.symm.trans <| congrArg InfinitePlace.mk <|
    (RingHom.cancel_right (f := ratEquiv.symm.toRingHom) ratEquiv.symm.surjective).1 (Subsingleton.elim _ _)

theorem absNorm_placeAt (p : Nat.Primes) : Ideal.absNorm (placeAt p).asIdeal = p := by
  rw [placeAt, Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_rationals, pow_one]

theorem placeAt_bijective : Function.Bijective placeAt := by
  refine ⟨fun p q e => Subtype.ext ((absNorm_placeAt p).symm.trans (e ▸ absNorm_placeAt q)), fun v => ?_⟩
  obtain ⟨p, _, -, mem, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  exact ⟨⟨p, hp⟩, HeightOneSpectrum.ext ((placeAt ⟨p, hp⟩).isMaximal.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 mem))⟩

theorem q_pointAt (p : Nat.Primes) : (pointAt p).q = p := (WeilDeligneTheory.weil.phi _).2.2.2.trans (absNorm_placeAt p)

theorem mem_gal (g : CharactersWithLocalConditions.G) : g ∈ CharactersWithLocalConditions.Gal rationals := gal_rationals.ge trivial

theorem group_eq (p : Nat.Primes) : (pointAt p).D = (chosen p).group := inf_eq_left.2 fun g _ => mem_gal g

theorem hasDegree_zero_iff : HasDegree 0 g ↔ g.val ∈ WeilDeligneTheory.LocalInertiaGroup (pointAt p).k (pointAt p).P :=
  (chosen p).mem_inertia.symm.trans (and_iff_left (mem_gal g.val)).symm

theorem hasDegree_iff_deg : HasDegree j g ↔ g.val ∈ (pointAt p).W ∧ WeilDeligneTheory.deg (pointAt p).k (pointAt p).P g.val = -j := by
  have := (pointAt p).max; have := (pointAt p).fd
  have inv {g : (chosen p).group} (deg : HasDegree j g) : WeilDeligneTheory.IsDeg (pointAt p).k (pointAt p).P g.val⁻¹ j :=
    ⟨mem_gal _, j, 0, by simp, fun x => by rw [pow_zero, pow_one, show GaloisComparison.qq _ _ = _ from q_pointAt p]; exact deg x⟩
  refine ⟨fun deg => ?_, fun ⟨mem, e⟩ => ?_⟩
  · have := (inv deg).inv
    rw [inv_inv] at this
    exact ⟨WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, this⟩, this.deg_eq⟩
  obtain ⟨φ, deg⟩ := (chosen p).exists_degree j
  have := (inv deg).mul (WeilDeligneTheory.isDeg_deg mem)
  rw [e, add_neg_cancel, WeilDeligneTheory.isDeg_zero] at this
  simpa using deg.mul (hasDegree_zero_iff (g := φ⁻¹ * g) |>.2 this)

theorem nrm_eq (deg : HasDegree j g) (s : ℂ) : WeilDeligneTheory.nrm (pointAt p).k (pointAt p).P s g.val = (((p : ℕ) : ℂ) ^ (-s)) ^ j := by
  rw [WeilDeligneTheory.nrm, (hasDegree_iff_deg.1 deg).2, show GaloisComparison.qq _ _ = _ from q_pointAt p, ← Complex.cpow_nat_mul]
  congr 1; push_cast; ring

end FontaineMazurTheory.Automorphy.Parameters
