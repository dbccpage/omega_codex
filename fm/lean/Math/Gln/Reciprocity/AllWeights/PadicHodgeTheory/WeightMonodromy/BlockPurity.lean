import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.ArithmeticOfWeight
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PeriodMatrixBasisChange
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.ExtendedMatrices
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.InductionSummand
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.ArithmeticTateTwist

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Block

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters
open scoped Pointwise

variable {ℓ r w : ℕ} [Fact ℓ.Prime] {v : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ v.k v.P (PadicAlgCl ℓ) r}
  {H : Subgroup CharactersWithLocalConditions.G} [Fintype (CharactersWithLocalConditions.G ⧸ H)] [DecidableEq (CharactersWithLocalConditions.G ⧸ H)] {p : Nat.Primes} {𝔓 : PrimeAbove CharactersWithLocalConditions.Qb p} {x : CharactersWithLocalConditions.G} {bad : Finset ℕ}
  {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}

theorem isPure_block (hM : IsExtended H M) (isOpen : IsOpen (H : Set CharactersWithLocalConditions.G)) (le : CharactersWithLocalConditions.Gal v.k ≤ H) (a : AtEll.IsAdmissible hM.induced)
    (ar : IsArithmetic bad ⊤ w fun g => (hM.induced g).trace) (h : IsPeriodsOf M V e A) (carries : 𝔓.ideal = x • v.P) (eq : (p : ℕ) = ℓ)
    (g : v.W) (j : ℕ) (φ : 𝔓.group) (pos : 0 < j) (deg : FontaineMazurTheory.Local.Parameters.HasDegree j φ) (same : x⁻¹ * φ * x = g) : ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ g) V.N (ℓ ^ j) w := by
  have mem (z : CharactersWithLocalConditions.Zb) : z ∈ 𝔓.ideal ↔ x⁻¹ • z ∈ v.P := by rw [carries, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  obtain ⟨E, hE⟩ : ∃ E : AtEll.Embedding ℓ 𝔓, ∀ z, E.e z = e (x⁻¹ z) :=
    ⟨⟨e.comp x⁻¹.toRingHom, eq, fun z => (mem z).trans (h.mem_iff _)⟩, fun _ => rfl⟩
  have conj (g) : x⁻¹ * Periods.restrict E.e g * x = Periods.restrict e g := AlgEquiv.ext fun z => e.injective <| by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hE, Periods.restrict_apply, Periods.restrict_apply, hE, AlgEquiv.aut_inv, x.symm_apply_apply]
  have comm {g} (m : Periods.restrict e g ∈ CharactersWithLocalConditions.Gal v.k) :
      hM.induced.comp (Periods.restrict E.e) g * into H M x = into H M x * M (Periods.restrict e g) := by
    rw [← conj] at m ⊢
    exact hM.induced_mul_into (le m)
  obtain ⟨F⟩ := a.nonempty_frame E.e
  obtain ⟨B⟩ := F.nonempty_basis
  have smooth : IsSmooth (hM.induced.comp (Periods.restrict E.e)) (up (into H M x) * A) := h.smooth.mono fun g k => k.2.mul_left (comm k.1).symm
  have zero (y) (k : B.coords (up (into H M x) * A) *ᵥ y = 0) : y = 0 := by
    obtain ⟨η, const, val, kills⟩ := (smooth.mul_up (replicateCol Unit y)).exists_smul_eq_zero B
      (by rw [coords_mul_up, ← replicateCol_mulVec, k]; rfl)
    refine h.free η const val y ?_
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, ← up_mul, hM.onto_mul_into, up_one, Matrix.one_mul, Matrix.mul_zero] using
      congrArg (up (onto H M x) * ·) kills
  have power : B.N * B.coords (up (into H M x) * A) = B.coords (up (into H M x) * A) * V.N := by
    rw [← smooth.coords_der, map_up_mul, h.der_eq, ← Matrix.mul_assoc, coords_mul_up]
  have lifts : Periods.restrict e (E.lift φ) = g := by rw [← conj, E.restrict_lift, same]
  have degree (z : CharactersWithLocalConditions.Zb) : g.val⁻¹ • z - z ^ ℓ ^ j ∈ v.P := by
    simpa only [← same, eq, _root_.mul_inv_rev, inv_inv, mul_smul, smul_sub, smul_pow', inv_smul_smul] using (mem _).1 (deg (x • z))
  have inside : g.val ∈ CharactersWithLocalConditions.Gal v.k := (Subgroup.closure_le _).2 (fun _ k => k.1) g.2
  have action : B.mat j (E.lift φ) * B.coords (up (into H M x) * A) = B.coords (up (into H M x) * A) * V.ρ g := by
    rw [← smooth.coords_weil B (E.isWeil deg), map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul,
      comm (lifts ▸ inside), up_mul, Matrix.mul_assoc, h.weil_eq g _ j lifts degree, ← Matrix.mul_assoc, coords_mul_up]
  have near := hM.eventually_comm isOpen E.e (x : CharactersWithLocalConditions.G ⧸ H)
  have fixes : projector (PadicAlgCl ℓ) (Fin r) (x : CharactersWithLocalConditions.G ⧸ H) * hM.induced.comp (Periods.restrict E.e) (E.lift φ) =
      hM.induced.comp (Periods.restrict E.e) (E.lift φ) * projector (PadicAlgCl ℓ) (Fin r) (x : CharactersWithLocalConditions.G ⧸ H) := by
    refine hM.projector_comm_of_fixed ?_
    rw [E.restrict_lift]
    exact (QuotientGroup.eq.2 (show x⁻¹ * (φ.val * x) ∈ H by rw [← mul_assoc, same]; exact le inside)).symm
  have idem := projector_mul_self (k := PadicAlgCl ℓ) (n := Fin r) (x : CharactersWithLocalConditions.G ⧸ H)
  have rank := trace_projector (k := PadicAlgCl ℓ) (n := Fin r) (x : CharactersWithLocalConditions.G ⧸ H)
  have keeps : up (projector (PadicAlgCl ℓ) (Fin r) (x : CharactersWithLocalConditions.G ⧸ H)) * (up (into H M x) * A) = up (into H M x) * A := by
    rw [← Matrix.mul_assoc, ← up_mul, hM.projector_mul_into]
  generalize projector (PadicAlgCl ℓ) (Fin r) (x : CharactersWithLocalConditions.G ⧸ H) = P at near fixes idem rank keeps
  have basis : IsSmooth (hM.induced.comp (Periods.restrict E.e)) B.A := B.eventually_left
  have trace : (up P).trace = algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ) P.trace := (AddMonoidHom.map_trace (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)) P).symm
  obtain ⟨U, W, factor, -⟩ := exists_factor (n := Fin r) (e := B.coords (up P * B.A))
    (by rw [← (basis.up_mul near).coords_up_mul B near, ← Matrix.mul_assoc, ← up_mul, idem])
    (by rw [trace_coords B (trace ▸ Subalgebra.algebraMap_mem ..), trace, value_algebraMap, rank])
  obtain ⟨m, bounds⟩ := B.exists_hasBounds a ar pos (E.isWeil deg)
  have pure : ReciprocityAllWeights.WeightMonodromy₂.IsPure (B.mat j (E.lift φ)) B.N (ℓ ^ j) w :=
    .of_smul (M := m) bounds.ne_zero (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ReciprocityAllWeights.WeightMonodromy₂.isPure_of_hasBounds bounds)
  refine pure.of_projector (U := U) (V := W) ?_ ((injective_iff_map_eq_zero (mulVecLin _)).2 zero) action power ?_ ?_ <;> rw [factor]
  · rw [← smooth.coords_up_mul B near, keeps]
  · rw [← (basis.up_mul near).coords_weil B (E.isWeil deg), PeriodBasis.mat, ← (basis.weil j (E.lift φ)).coords_up_mul B near, map_mul_alg, map_up,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← up_mul, ← up_mul, fixes]
  · rw [← (basis.up_mul near).coords_der, map_up_mul, ← B.N_eq, ← Matrix.mul_assoc, coords_mul_up]

theorem isPureWeilDeligne_of_induced_periods (hM : IsExtended H M) (isOpen : IsOpen (H : Set CharactersWithLocalConditions.G)) (le : CharactersWithLocalConditions.Gal v.k ≤ H) (a : AtEll.IsAdmissible hM.induced)
    (ar : IsArithmetic bad ⊤ w fun g => (hM.induced g).trace) (h : IsPeriodsOf M V e A) (mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ v.P) : ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V w := by
  intro g neg
  have := v.max
  obtain ⟨J, iff, pow⟩ := WeilGroup.exists_degree v mem
  obtain ⟨f, pos, size⟩ := WeilGroup.exists_q_eq_pow v mem
  have power : ℓ ^ J g = v.q := by rw [pow, neg]; exact pow_one _
  have norm : v.q = Ideal.absNorm v.v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← v.ov]
    rfl
  have degree : J g = f := Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le (power.trans size)
  rw [← norm, ← power]
  exact isPure_block (𝔓 := (⟨v.P, v.max, mem⟩ : PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩)) (x := 1) hM isOpen le a ar h (one_smul _ _).symm rfl g (J g)
    ⟨g.val, (WeilDeligneTheory.weilGroup_le_loc g.2).1⟩ (degree ▸ pos) ((iff _ g).2 ⟨neg.trans_le (by decide), rfl⟩) (by rw [inv_one, one_mul, mul_one])

end Block

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r w : ℕ} [Fact ℓ.Prime] {ρ ρ' : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)}

set_option synthInstance.maxHeartbeats 200000 in
theorem HasWeight.isPureWeilDeligne_of_isPeriodsOf (h : HasWeight ρ w) (cont : Continuous ρ) (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k)
    (deRham : FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)) {v : HeightOneSpectrum (𝓞 k)} (above : (ℓ : 𝓞 k) ∈ v.asIdeal)
    {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}
    (periods : IsPeriodsOf (matrixOf ρ) V e A) : ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V w := by
  open FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Local.Parameters in
  have coefficients : FontaineMazurTheory.DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := deRham.coefficientsIn (e.comp ι.symm.toRingEquiv.toRingHom) φ v
    refine ⟨f, mem, fun g s k => ?_⟩
    have := eq g (ι.autCongr s) fun x => by simpa using k (ι.symm x)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  have hM := isExtended_matrixOf ρ
  have zero (g) (no : g ∉ (inclusion CharactersWithLocalConditions.Qb k).range) : matrixOf ρ g = 0 := hM.zero g (range_inclusion k ▸ no)
  have trace : extendedTrace ρ = fun g => (matrixOf ρ g).trace := funext fun g => by
    rcases em (g ∈ (inclusion CharactersWithLocalConditions.Qb k).range) with ⟨g, rfl⟩ | no
    · rw [matrixOf_apply, extendedTrace_inclusion]
    · rw [extendedTrace_of_notMem ρ g no, zero g no, Matrix.trace_zero]
  obtain ⟨bad, ar⟩ := h.isArithmetic cont
  rw [trace, range_inclusion] at ar
  have := ar.finiteIndex
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal k)
  have := Classical.decEq (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal k)
  have a : AtEll.IsAdmissible hM.induced := fun y z => entry_mem (f := (matrixOf ρ · y.2 z.2)) cont coefficients
    (fun g => congrFun₂ (matrixOf_apply ρ g) _ _) (fun g no => congrFun₂ (zero g no) _ _) y.1.out⁻¹ z.1.out
  exact Block.isPureWeilDeligne_of_induced_periods (v := WeilDeligneTheory.ptV k v) hM ar.isOpen le_rfl a (hM.trace_induced ▸ ar.induce) periods
    (map_natCast (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb) ℓ ▸ (WeilDeligneTheory.ptV k v).ov.ge above)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
