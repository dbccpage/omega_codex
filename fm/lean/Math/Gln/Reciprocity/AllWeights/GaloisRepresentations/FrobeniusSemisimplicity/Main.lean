import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.FrobeniusReciprocity
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.OverRationals

set_option synthInstance.maxHeartbeats 200000

open Filter Topology Matrix IsDedekindDomain
open NumberField hiding Place
open scoped Pointwise

section

open PeriodRingTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {ℓ r n m : ℕ} [Fact ℓ.Prime] {R : CharactersWithLocalConditions.G →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)}

theorem continuous_of_isAdmissible (a : AtEll.IsAdmissible R) : Continuous R := continuous_matrix fun i j => by
  obtain ⟨d, b, u, h, e⟩ := mem_functions_iff.1 (a i j)
  exact (continuous_finset_sum Finset.univ fun c _ => (h c).1.smul (continuous_const (y := b c))).congr fun g => (e g).symm

theorem exists_injective_coords {v : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ v.k v.P (PadicAlgCl ℓ) r}
    {p : Nat.Primes} {𝔓 : PrimeAbove CharactersWithLocalConditions.Qb p} {x : CharactersWithLocalConditions.G} {J : Matrix (Fin n) (Fin r) (PadicAlgCl ℓ)} {J' : Matrix (Fin r) (Fin n) (PadicAlgCl ℓ)}
    (one : J' * J = 1) (hJ : ∀ g, x⁻¹ * g * x ∈ CharactersWithLocalConditions.Gal v.k → R g * J = inverseCyclotomic CharactersWithLocalConditions.Qb ℓ g ^ m • (J * M (x⁻¹ * g * x)))
    (a : AtEll.IsAdmissible R) (h : IsFontaine v M V) (carries : 𝔓.ideal = x • v.P) (eq : (p : ℕ) = ℓ)
    (g : v.W) {j : ℕ} {φ : 𝔓.group} (deg : HasDegree j φ) (same : x⁻¹ * φ * x = g) :
    ∃ (E : AtEll.Embedding ℓ 𝔓) (B : PeriodBasis (R.comp (Periods.restrict E.e))) (K : Matrix (Fin n) (Fin r) (PadicAlgCl ℓ)),
      Function.Injective K.mulVec ∧ B.mat j (E.lift φ) * K = K * (((ℓ : PadicAlgCl ℓ) ^ j) ^ m • V.ρ g) := by
  obtain ⟨e, A, h⟩ := exists_isPeriodsOf h
  have mem (z : CharactersWithLocalConditions.Zb) : z ∈ 𝔓.ideal ↔ x⁻¹ • z ∈ v.P := by rw [carries, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  obtain ⟨E, hE⟩ : ∃ E : AtEll.Embedding ℓ 𝔓, ∀ z, E.e z = e (x⁻¹ z) :=
    ⟨⟨e.comp x⁻¹.toRingHom, eq, fun z => (mem z).trans (h.mem_iff _)⟩, fun _ => rfl⟩
  have conj (g) : x⁻¹ * Periods.restrict E.e g * x = Periods.restrict e g := AlgEquiv.ext fun z => e.injective <| by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hE, Periods.restrict_apply, Periods.restrict_apply, hE, AlgEquiv.aut_inv, x.symm_apply_apply]
  have comm {s} (k : Periods.restrict e s ∈ CharactersWithLocalConditions.Gal v.k) : R.comp (Periods.restrict E.e) s * J =
      inverseCyclotomic CharactersWithLocalConditions.Qb ℓ (Periods.restrict E.e s) ^ m • (J * M (Periods.restrict e s)) := by
    rw [← conj] at k ⊢
    exact hJ _ k
  have moves (i : ℕ) {s} (k : Periods.restrict e s ∈ CharactersWithLocalConditions.Gal v.k) :
      up (R.comp (Periods.restrict E.e) s) * (tt ℓ ^ m • (up J * A)).map (weil i s) =
        ((ℓ : PadicAlgCl ℓ) ^ i) ^ m • tt ℓ ^ m • (up J * (up (M (Periods.restrict e s)) * A.map (weil i s))) := by
    have inv : cyc s * inverseCyclotomic CharactersWithLocalConditions.Qb ℓ (Periods.restrict E.e s) = 1 := by
      rw [← Periods.algebraMap_tate, Periods.tate_restrict, map_inv₀]; exact mul_inv_cancel₀ (cyc_ne_zero s)
    rw [map_smul_alg, map_pow, weil_tt, smul_pow, map_mul_alg, map_up, smul_assoc, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← up_mul, comm k, map_smul, up_mul, Matrix.smul_mul, Matrix.mul_assoc, smul_comm (tt ℓ ^ m), smul_smul, ← mul_pow, mul_assoc, inv, mul_one]
  obtain ⟨F⟩ := a.nonempty_frame E.e
  obtain ⟨B⟩ := F.nonempty_basis
  have smooth : IsSmooth (R.comp (Periods.restrict E.e)) (tt ℓ ^ m • (up J * A)) := h.smooth.mono fun s k => by
    have fix : up (M (Periods.restrict e s)) * A.map (act s) = A := k.2
    have := moves 0 k.1
    rwa [weil_zero, fix, pow_zero, one_pow, one_smul] at this
  have zero (y) (k : B.coords (tt ℓ ^ m • (up J * A)) *ᵥ y = 0) : y = 0 := by
    obtain ⟨η, const, val, kills⟩ := (smooth.mul_up (replicateCol Unit y)).exists_smul_eq_zero B
      (by rw [coords_mul_up, ← replicateCol_mulVec, k]; rfl)
    refine h.free η const val y (((isUnit_tt (ℓ := ℓ)).pow m).smul_left_cancel.1 ?_)
    rw [smul_zero, smul_comm]
    simpa only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← up_mul, one, up_one, Matrix.one_mul, Matrix.mul_zero] using
      congrArg (up J' * ·) kills
  have lifts : Periods.restrict e (E.lift φ) = g := by rw [← conj, E.restrict_lift, same]
  have degree (z : CharactersWithLocalConditions.Zb) : g.val⁻¹ • z - z ^ ℓ ^ j ∈ v.P := by
    simpa only [← same, eq, _root_.mul_inv_rev, inv_inv, mul_smul, smul_sub, smul_pow', inv_smul_smul] using (mem _).1 (deg (x • z))
  have inside : g.val ∈ CharactersWithLocalConditions.Gal v.k := (Subgroup.closure_le _).2 (fun _ k => k.1) g.2
  refine ⟨E, B, B.coords (tt ℓ ^ m • (up J * A)), (injective_iff_map_eq_zero (mulVecLin _)).2 zero, ?_⟩
  rw [← smooth.coords_weil B (E.isWeil deg), moves j (lifts ▸ inside), h.weil_eq g _ j lifts degree, ← coords_mul_up, map_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end ReciprocityAllWeights.FrobeniusSemisimplicity₂

end

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

open FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Automorphy.Parameters
  FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Automorphy.CMFields.Above

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {v : HeightOneSpectrum (𝓞 F)}
  {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)}

theorem frobeniusSemisimple_of_deg_neg (h : ∀ g : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g < 0 → IsSemisimple (V.ρ g)) : V.IsFrobeniusSemisimple := by
  intro g out
  have := (WeilDeligneTheory.ptV F v).max
  have ne : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g ≠ 0 := fun e => out ((WeilDeligneTheory.weil.ker (WeilDeligneTheory.ptV F v) _ g.2).1.1 e)
  rcases lt_or_gt_of_ne ne with neg | pos
  · exact h g neg
  · have inv : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P (g⁻¹).val = -WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g := WeilDeligneTheory.deg_inv g.2
    exact (h g⁻¹ (inv.trans_lt (neg_neg_of_pos pos))).of_mul_eq_one (by rw [← map_mul, inv_mul_cancel, map_one])

variable [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity]

theorem Embeds.frobeniusSemisimple_of_not_mem_asIdeal (h : Embeds F M) (away : (ℓ : 𝓞 F) ∉ v.asIdeal) (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P M V) : V.IsFrobeniusSemisimple := by
  obtain ⟨m, w, n, R, simple, a, each⟩ := h
  refine frobeniusSemisimple_of_deg_neg fun g neg => ?_
  obtain ⟨y, carries⟩ := exists_carries_place v
  obtain ⟨j, χ, pos, deg, same, -⟩ := carries.exists_degree g.2 neg
  have ne : v.residueChar ≠ ℓ := fun e => away ((Completion.natCast_mem_iff v ℓ).2 e.dvd)
  obtain ⟨W, hW⟩ := FontaineMazurTheory.Local.Parameters.WeilDeligne.exists_of_continuous (chosen ⟨v.residueChar, v.residueChar_prime⟩) ne R
    (continuous_of_isAdmissible a)
  have belongs : BelongsTo R W := Or.inl ⟨ne, hW⟩
  have semi : IsSemisimple (R χ.val) := by
    have := belongs.isSemisimple (isComplete (nonempty_complexEmbedding ℓ).some) simple pos deg
    rwa [hW.1] at this
  obtain ⟨J, J', one, comm⟩ := each y
  replace comm := comm χ.val (by rw [same]; exact mem_galois_of_mem_weil g.2)
  rw [same, ← Matrix.mul_smul] at comm
  have inj : Function.Injective J.mulVec := fun a b e => by
    simpa only [mulVec_mulVec, one, one_mulVec] using congrArg (J' *ᵥ ·) e
  have own : IsSemisimple (M g) :=
    (semi.of_injective comm inj).of_smul (((Group.isUnit χ.val).map (inverseCyclotomic CharactersWithLocalConditions.Qb ℓ)).pow m).ne_zero
  obtain ⟨c, eq⟩ : ∃ c : PadicAlgCl ℓ, M g = V.ρ g * IsNilpotent.exp (c • V.N) := (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) hV).w g
  rw [eq] at own
  have lt : 1 < (WeilDeligneTheory.ptV F v).q := (WeilDeligneTheory.weil.phi _).2.2.1
  have nz : ((WeilDeligneTheory.ptV F v).q : PadicAlgCl ℓ) ^ WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have one' : ((WeilDeligneTheory.ptV F v).q : PadicAlgCl ℓ) ^ WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g ≠ 1 := fun e =>
    (zpow_lt_one_of_neg₀ (a := ((WeilDeligneTheory.ptV F v).q : ℚ)) (mod_cast lt) neg).ne (Rat.cast_injective (α := PadicAlgCl ℓ) (by simpa using e))
  exact (isSemisimple_mul_exp_iff V.nil ((eq_inv_smul_iff₀ nz).2 (V.rel g).symm) (inv_ne_one.2 one') c).1 own

theorem Embeds.frobeniusSemisimple_of_isFontaine (h : Embeds F M) (above : (ℓ : 𝓞 F) ∈ v.asIdeal) (hV : IsFontaine (WeilDeligneTheory.ptV F v) M V) : V.IsFrobeniusSemisimple := by
  obtain ⟨m, w, n, R, simple, a, each⟩ := h
  refine frobeniusSemisimple_of_deg_neg fun g neg => ?_
  obtain ⟨y, carries⟩ := exists_carries_place v
  obtain ⟨j, χ, pos, deg, same, -⟩ := carries.exists_degree g.2 neg
  have eq : v.residueChar = ℓ :=
    (Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out).1 ((Completion.natCast_mem_iff v ℓ).1 above)
  obtain ⟨J, J', one, comm⟩ := each y
  obtain ⟨E, B, K, inj, action⟩ := exists_injective_coords (v := WeilDeligneTheory.ptV F v) one (fun s k => comm s ((galois_eq F).ge k)) a hV carries eq g deg same
  have belongs : BelongsTo R (B.weilDeligne E) := Or.inr ⟨a, E, B, rfl⟩
  have semi : IsSemisimple (B.mat j (E.lift χ)) := belongs.isSemisimple (isComplete (nonempty_complexEmbedding ℓ).some) simple pos deg
  exact (semi.of_injective action inj).of_smul (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out))))

theorem frobeniusSemisimplicity_of : FrobeniusSemisimplicity := fun _ _ i _ _ _ _ pos h _ _ hV =>
  hV.elim (fun k => (embeds i pos h).frobeniusSemisimple_of_not_mem_asIdeal k.1 k.2) fun k => (embeds i pos h).frobeniusSemisimple_of_isFontaine k.1 k.2

theorem forTateTwists_of : ForTateTwists := fun _ _ i _ _ _ _ pos h m _ tw _ _ hV => by
  have e := (embeds i pos h).twist m
  rw [← matrixOf_eq_of_twist i tw] at e
  exact hV.elim (fun k => e.frobeniusSemisimple_of_not_mem_asIdeal k.1 k.2) fun k => e.frobeniusSemisimple_of_isFontaine k.1 k.2

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
