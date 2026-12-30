import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Defs
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric
import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Induced

set_option synthInstance.maxHeartbeats 200000

open Filter Topology Matrix IsDedekindDomain
open NumberField hiding Place
open scoped Pointwise

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

open FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Automorphy.Parameters
  FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Automorphy.CMFields.Above

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {v : HeightOneSpectrum (𝓞 F)}
  {V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)}

variable (F M) in
def Embeds : Prop :=
  ∃ (m w n : ℕ) (R : CharactersWithLocalConditions.G →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)), IsSimple w R ∧ AtEll.IsAdmissible R ∧
    ∀ y : CharactersWithLocalConditions.G, ∃ (J : Matrix (Fin n) (Fin r) (PadicAlgCl ℓ)) (J' : Matrix (Fin r) (Fin n) (PadicAlgCl ℓ)), J' * J = 1 ∧
      ∀ g, y⁻¹ * g * y ∈ galois F → R g * J = inverseCyclotomic CharactersWithLocalConditions.Qb ℓ g ^ m • (J * M (y⁻¹ * g * y))

section Linear

variable {k G N : Type} [Field k] [IsAlgClosed k] [Group G] [Fintype N] [DecidableEq N]

theorem exists_simple_quotient [Nonempty N] (Y : G →* Matrix N N k) :
    ∃ (n : ℕ) (R : G →* Matrix (Fin n) (Fin n) k) (κ : Matrix (Fin n) N k) (s : Matrix N (Fin n) k), κ ≠ 0 ∧ κ * s = 1 ∧
      (∀ g, κ * Y g = R g * κ) ∧ Submodule.span k (Set.range R) = ⊤ ∧ IsSummand ⊤ (fun g => (R g).trace) fun g => (Y g).trace := by
  let ρ : Representation k G (N → k) := (Matrix.toLinAlgEquiv' (R := k) (n := N)).toMonoidHom.comp Y
  obtain ⟨U, -, ⟨st, ne⟩, max⟩ := exists_maximal_ge_of_wellFoundedGT (fun U : Submodule k (N → k) => (∀ g, U ≤ U.comap (ρ g)) ∧ U ≠ ⊤) ⊥
    ⟨fun _ => bot_le, bot_ne_top⟩
  have : Nontrivial ((N → k) ⧸ U) := Submodule.Quotient.nontrivial_iff.2 ne
  have inj := Submodule.comap_injective_of_surjective U.mkQ_surjective
  have simple : Character.Linear.IsSimple (ρ.quotient U st) := fun X stable => or_iff_not_imp_right.2 fun no => inj <| by
    rw [Submodule.comap_bot, Submodule.ker_mkQ]
    exact le_antisymm (max (y := X.comap U.mkQ) ⟨fun g v mem => stable g (U.mkQ v) mem, inj.ne no⟩ (U.le_comap_mkQ X)) (U.le_comap_mkQ X)
  let b := Module.finBasis k ((N → k) ⧸ U)
  obtain ⟨s, hs⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  have own (g) : Y g = LinearMap.toMatrix (Pi.basisFun k N) (Pi.basisFun k N) (ρ g) := (LinearMap.toMatrix'_toLin' (Y g)).symm
  have whole : (fun g => (Y g).trace) = ρ.character := funext fun g => (Matrix.trace_toLin'_eq (Y g)).symm
  have part : (fun g => (LinearMap.toMatrix b b (ρ.quotient U st g)).trace) = (ρ.quotient U st).character :=
    funext fun g => (LinearMap.trace_eq_matrix_trace k b _).symm
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (ρ.quotient U st), LinearMap.toMatrix (Pi.basisFun k N) b U.mkQ,
    LinearMap.toMatrix b (Pi.basisFun k N) s, fun zero => ne ?_, ?_, fun g => ?_,
    Character.Linear.span_range_comp simple.span_eq_top (LinearMap.toMatrixAlgEquiv b), ?_⟩
  · exact U.ker_mkQ.symm.trans (LinearMap.ker_eq_top.2 ((LinearEquiv.map_eq_zero_iff _).1 zero))
  · rw [← LinearMap.toMatrix_comp, hs, LinearMap.toMatrix_id]
  · change _ = LinearMap.toMatrix b b (ρ.quotient U st g) * LinearMap.toMatrix (Pi.basisFun k N) b U.mkQ
    rw [own, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext fun _ => rfl)
  · change IsSummand ⊤ (fun g => (LinearMap.toMatrix b b (ρ.quotient U st g)).trace) _
    rw [whole, part]
    refine ⟨Periods.Range.isTrace_character _, ?_⟩
    convert Periods.Range.isTrace_character (ρ.subrepresentation U st)
    ext g
    simp [Character.Linear.character_eq_add ρ U st]

omit [IsAlgClosed k] in
theorem exists_leftInverse {H : Subgroup G} [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] {A : G → Matrix N N k} (h : IsExtended H A)
    (irr : ∀ W : Submodule k (N → k), (∀ g ∈ H, ∀ v ∈ W, A g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) {n : ℕ} {R : G →* Matrix (Fin n) (Fin n) k}
    {κ : Matrix (Fin n) ((G ⧸ H) × N) k} (ne : κ ≠ 0) (comm : ∀ g, κ * h.induced g = R g * κ) (y : G) :
    ∃ J' : Matrix N (Fin n) k, J' * (κ * into H A y) = 1 := by
  have move (y : G) : κ * into H A y = R y * (κ * into H A 1) := by
    rw [← Matrix.mul_assoc, ← comm, Matrix.mul_assoc]
    congr 1
    exact Matrix.ext fun z j => ((h.sum_mul (z.1.out⁻¹ * y) 1 z.2 j).trans (congrArg (A · z.2 j) (mul_one (z.1.out⁻¹ * y)))).symm
  have injective : LinearMap.ker (toLin' (κ * into H A 1)) = ⊥ := by
    refine (irr _ fun g mem v zero => ?_).resolve_right fun top => ne ?_
    · have step := h.induced_mul_into (x := 1) (g := g)
      rw [_root_.inv_one, one_mul, mul_one] at step
      rw [LinearMap.mem_ker, toLin'_apply] at zero ⊢
      rw [mulVec_mulVec, Matrix.mul_assoc, ← step mem, ← Matrix.mul_assoc, comm, Matrix.mul_assoc, ← mulVec_mulVec, zero, mulVec_zero]
    · have zero : κ * into H A 1 = 0 := (LinearEquiv.map_eq_zero_iff _).1 (LinearMap.ker_eq_top.1 top)
      ext a z
      have entry : (κ * h.induced 1) a z = (κ * into H A z.1.out) a z.2 := by
        simp only [Matrix.mul_apply, into, Matrix.of_apply, IsExtended.induced_apply, mul_one]
      rw [_root_.map_one, Matrix.mul_one, move, zero, Matrix.mul_zero] at entry
      exact entry
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _ injective
  have inv : R y⁻¹ * R y = 1 := (_root_.map_mul R _ _).symm.trans (by rw [inv_mul_cancel, _root_.map_one])
  refine ⟨LinearMap.toMatrix' l * R y⁻¹, ?_⟩
  rw [move, Matrix.mul_assoc, ← Matrix.mul_assoc (R y⁻¹), inv, Matrix.one_mul,
    ← LinearMap.toMatrix'_toLin' (κ * into H A 1), ← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]

end Linear

theorem cyclotomic_congr {Ω Ω' : Type} [Field Ω] [Field Ω'] [CharZero Ω] [CharZero Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω'] (ℓ : ℕ) [Fact ℓ.Prime]
    (e : Ω →+* Ω') {g : Ω ≃+* Ω} {g' : Ω' ≃+* Ω'} (h : ∀ x, e (g x) = g' (e x)) : cyclotomicCharacter Ω ℓ g = cyclotomicCharacter Ω' ℓ g' := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ n)
  have a := cyclotomicCharacter.spec ℓ g ζ hζ.pow_eq_one
  have b := cyclotomicCharacter.spec ℓ (n := n) g' (e ζ) (by rw [← _root_.map_pow, hζ.pow_eq_one, _root_.map_one])
  rw [← h, ← _root_.map_pow] at b
  have := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 (a.symm.trans (e.injective b))
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
  simpa using this

theorem inverseCyclotomic_conj (y g : CharactersWithLocalConditions.G) : inverseCyclotomic CharactersWithLocalConditions.Qb ℓ (y⁻¹ * g * y) = inverseCyclotomic CharactersWithLocalConditions.Qb ℓ g := by
  rw [_root_.map_mul, _root_.map_mul, mul_right_comm, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, one_mul]

theorem matrixOf_eq_of_twist (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {m : ℕ}
    {ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    (h : ∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val) :
    matrixOf ρ' = fun g => inverseCyclotomic CharactersWithLocalConditions.Qb ℓ g ^ m • matrixOf (ρ.comp i.autCongr.toMonoidHom) g := by
  funext g
  beta_reduce
  rcases em (g ∈ galois F) with ⟨g, rfl⟩ | no
  · have key := h (i.autCongr g)
    rw [MulEquiv.symm_apply_apply, ← cyclotomic_congr ℓ i.toRingEquiv.toRingHom (g := (g.restrictScalars ℚ).toRingEquiv)
      (g' := (i.autCongr g).toRingEquiv) fun x => congrArg (fun y => i (g y)) (i.symm_apply_apply x).symm, ← map_units_inv] at key
    rw [matrixOf_inclusion, matrixOf_inclusion, key]
    rfl
  · rw [(isExtended_matrixOf _).zero g no, (isExtended_matrixOf _).zero g no, smul_zero]

theorem embeds (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} (pos : 0 < r)
    (h : GaloisAwayFromEll.IsIrreducibleGeometric ρ) : Embeds F (matrixOf (ρ.comp i.autCongr.toMonoidHom)) := by
  obtain ⟨m, w, bad, ρ', eq, cont, coefficients, ar, -⟩ := CMFields.exists_isArithmetic_twist i h.1 pos h.2 h.3 h.4
  rw [extendedTrace_eq_trace] at ar
  have := ar.finiteIndex
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ galois F)
  have := Classical.decEq (CharactersWithLocalConditions.G ⧸ galois F)
  have : Nonempty ((CharactersWithLocalConditions.G ⧸ galois F) × Fin r) := ⟨(((1 : CharactersWithLocalConditions.G) : CharactersWithLocalConditions.G ⧸ galois F), ⟨0, pos⟩)⟩
  have hM := isExtended_matrixOf ρ'
  have a : AtEll.IsAdmissible hM.induced := fun y z =>
    entry_mem (f := (matrixOf ρ' · y.2 z.2)) cont coefficients (fun g => congrFun₂ (matrixOf_inclusion ρ' g) _ _)
      (fun g no => congrFun₂ (hM.zero g no) _ _) y.1.out⁻¹ z.1.out
  obtain ⟨n, R, κ, s, ne, right, comm, span, summand⟩ := exists_simple_quotient hM.induced
  rw [hM.trace_induced] at summand
  refine ⟨m, w, n, R, ⟨span, bad, ar.induce.of_isSummand summand⟩, fun p q => ?_, fun y => ?_⟩
  · have form := a.form ⟨⟨fun X => (κ * X * s) p q, fun X X' =>
        congrFun₂ (show κ * (X + X') * s = κ * X * s + κ * X' * s by rw [Matrix.mul_add, Matrix.add_mul]) p q⟩,
      fun c X => congrFun₂ (show κ * (c • X) * s = c • (κ * X * s) by rw [Matrix.mul_smul, Matrix.smul_mul]) p q⟩
    have same : (fun g => R g p q) = fun g => (κ * hM.induced g * s) p q := funext fun g => by
      rw [comm, Matrix.mul_assoc, right, Matrix.mul_one]
    exact (congrArg (· ∈ AtEll.functions ℓ CharactersWithLocalConditions.Qb) same).mpr form
  · obtain ⟨J', left⟩ := exists_leftInverse hM (fun W stable => h.2 W fun g v mem => by
      have := stable (inclusion CharactersWithLocalConditions.Qb F (i.autCongr.symm g)) ⟨_, rfl⟩ v mem
      rwa [matrixOf_inclusion, eq, smul_mulVec,
        W.smul_mem_iff (pow_ne_zero _ (inv_ne_zero ((Units.isUnit _).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).ne_zero))] at this) ne comm y
    refine ⟨_, J', left, fun g mem => ?_⟩
    have twisted (x) : matrixOf ρ' x = inverseCyclotomic CharactersWithLocalConditions.Qb ℓ x ^ m • matrixOf (ρ.comp i.autCongr.toMonoidHom) x :=
      congrFun (matrixOf_eq_of_twist i eq) x
    rw [← Matrix.mul_assoc, ← comm, Matrix.mul_assoc κ (hM.induced g), hM.induced_mul_into mem, twisted (y⁻¹ * g * y),
      inverseCyclotomic_conj, ← Matrix.mul_assoc κ, Matrix.mul_smul]

theorem Embeds.twist (h : Embeds F M) (t : ℕ) : Embeds F fun g => inverseCyclotomic CharactersWithLocalConditions.Qb ℓ g ^ t • M g := by
  obtain ⟨m, w, n, R, ⟨span, bad, ar⟩, adm, h⟩ := h
  have tr g : (AtEll.twist R t g).trace = inverseCyclotomic CharactersWithLocalConditions.Qb ℓ g ^ t * (R g).trace := trace_smul ..
  refine ⟨m, w + 2 * t, n, AtEll.twist R t, ⟨?_, bad, by simpa only [tr] using Periods.isArithmetic_twist ar t⟩, adm.twist t,
    fun y => (h y).imp fun J => .imp fun J' k => ⟨k.1, fun g mem => ?_⟩⟩
  · refine top_unique (span.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)))
    exact (Submodule.smul_mem_iff _ (((Group.isUnit g).map (inverseCyclotomic CharactersWithLocalConditions.Qb ℓ)).pow t).ne_zero).1 (Submodule.subset_span ⟨g, rfl⟩)
  · beta_reduce
    rw [AtEll.twist_apply, Matrix.smul_mul, k.2 g mem, inverseCyclotomic_conj, Matrix.mul_smul, smul_comm]

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
