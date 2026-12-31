import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.ConjugateDual
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.SenOperatorBound
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ProductLevels
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.ChangeOfRing
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.DistinctWeightsLimit
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.Statements
section
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace NonPolarizableAndCovers.InverseCyclotomicCharacterUnit
variable {l : ℕ} [Fact l.Prime]

def invCyclotomicUnit (l : ℕ) [Fact l.Prime] (g : G) : (Ol l)ˣ := (WeightedShifting.ConjugateDual.epsUnit l g)⁻¹

theorem invCyclotomicUnit_val (g : G) : ((invCyclotomicUnit l g : Ol l) : Ql l) = (eps l g)⁻¹ := by
  show eps l g⁻¹ = _
  exact NonPolarizableAndCovers.J.CyclotomicTwistTrace.eps_inv g

theorem invCyclotomicUnit_mul (a b : G) : invCyclotomicUnit l (a * b) = invCyclotomicUnit l a * invCyclotomicUnit l b := by
  rw [invCyclotomicUnit, invCyclotomicUnit, invCyclotomicUnit, WeightedShifting.ConjugateDual.epsUnit_mul, mul_inv]

theorem invCyclotomicUnit_isHom (H : Subgroup G) : IsHom H (invCyclotomicUnit l) := fun a _ b _ => invCyclotomicUnit_mul a b

theorem continuous_invCyclotomicUnit : Continuous fun g => ((invCyclotomicUnit l g : Ol l) : Ql l) := by
  simp only [invCyclotomicUnit_val]
  exact (NonPolarizableAndCovers.J.CyclotomicTwistTrace.eps_cont).inv₀ fun g => NonPolarizableAndCovers.J.CyclotomicTwistTrace.eps_ne g

theorem invCyclotomicUnit_frobenius_inv {L : Fld} [NumberField L] (w : Pl L) (φ : G) (hw : w ∉ UnitaryTraceFormula.ovP L l) (h : Classicality.FrAt w φ) :
    ((invCyclotomicUnit l φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal := by
  obtain ⟨P, hP, hφ⟩ := h
  apply Subtype.ext
  rw [invCyclotomicUnit_val, NonPolarizableAndCovers.J.CyclotomicTwistTrace.eps_inv, inv_inv, LocalLiftingRing.B.eps_frob hP.1 (NormFunctor.BadPlacesFrobenius.natCast_notMem_of_not_over hP hw) hφ, NormFunctor.BadPlacesFrobenius.residueCard_eq_absNorm₈ hP]
  simp

theorem invCyclotomicUnit_eq_algebraMap (g : G) : ((invCyclotomicUnit l g : Ol l) : Ql l) =
    algebraMap ℤ_[l] (Ql l) (((cyclotomicCharacter Qb l g.toRingEquiv)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) := by
  have h1 : eps l g = algebraMap ℤ_[l] (Ql l) ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) := by
    rw [eps, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l)]; rfl
  rw [invCyclotomicUnit_val, h1]; symm; apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

theorem norm_invCyclotomicUnit_pow_sub_one_lt (g : G) (N : ℕ) (hN : (l - 1) ∣ N) : ‖(((invCyclotomicUnit l g ^ N : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ < 1 := by
  set u : ℤ_[l]ˣ := (cyclotomicCharacter Qb l g.toRingEquiv)⁻¹ with hu
  have e : (((invCyclotomicUnit l g ^ N : (Ol l)ˣ) : Ol l) : Ql l) - 1 = algebraMap ℤ_[l] (Ql l) ((u : ℤ_[l]) ^ N - 1) := by
    rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, invCyclotomicUnit_eq_algebraMap, map_sub, map_pow, map_one]
  have hz : PadicInt.toZMod ((u : ℤ_[l]) ^ N - 1) = 0 := by
    obtain ⟨k, rfl⟩ := hN
    have h0 : PadicInt.toZMod (u : ℤ_[l]) ≠ 0 := ((u.isUnit).map PadicInt.toZMod).ne_zero
    rw [map_sub, map_pow, map_one, pow_mul, ZMod.pow_card_sub_one_eq_one h0, one_pow, sub_self]
  have hm : ((u : ℤ_[l]) ^ N - 1) ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [← PadicInt.ker_toZMod]; exact hz
  rw [e, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l), PadicAlgCl.norm_extends]
  exact PadicInt.mem_nonunits.1 hm

end NonPolarizableAndCovers.InverseCyclotomicCharacterUnit
end
end
section
open CharactersWithLocalConditions Filter Topology
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers.CyclotomicCharacterLimits
open NonPolarizableAndCovers.InverseCyclotomicCharacterUnit
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {L : Fld} {E : Cf l}

theorem gen_mem (r : Rep m (Ol l)) (g : G) (i j : Fin m) : (gen r g).val i j ∈ Ol l := ((r g).val i j).2

theorem galoisSeq_mul {a b : ℕ → G} (ha : Classicality.IsGaloisSequence L a) (hb : Classicality.IsGaloisSequence L b) : Classicality.IsGaloisSequence L (a * b) :=
  fun n => (Gal L).mul_mem (ha n) (hb n)

theorem galoisSeq_inv {a : ℕ → G} (ha : Classicality.IsGaloisSequence L a) : Classicality.IsGaloisSequence L a⁻¹ := fun n => (Gal L).inv_mem (ha n)

def sqM (r : Rep m (Ol l)) (hE : ∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E) (γ : ℕ → G) (hγ : Classicality.IsGaloisSequence L γ) :
    Matrix (Fin m) (Fin m) (ℕ → OE E) :=
  fun i j n => ⟨(gen r (γ n)).val i j, Subring.mem_inf.2 ⟨hE _ (hγ n) i j, gen_mem r (γ n) i j⟩⟩

section
variable {r : Rep m (Ol l)} {hE : ∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E}

theorem sq_apply (γ : ℕ → G) (hγ : Classicality.IsGaloisSequence L γ) (i j : Fin m) (n : ℕ) :
    ((sqM r hE γ hγ i j n : OE E) : Ql l) = (gen r (γ n)).val i j := rfl

theorem sq_congr {γ γ' : ℕ → G} (e : γ = γ') (hγ : Classicality.IsGaloisSequence L γ) (hγ' : Classicality.IsGaloisSequence L γ') : sqM r hE γ hγ = sqM r hE γ' hγ' := by
  subst e; rfl

theorem sq_eval (γ : ℕ → G) (hγ : Classicality.IsGaloisSequence L γ) (n : ℕ) :
    ((sqM r hE γ hγ).map (Pi.evalRingHom (fun _ : ℕ => OE E) n)).map (OE E).subtype = (gen r (γ n)).val := by
  ext i j; rfl

theorem sq_mul (hr : IsRep (Gal L) r) {a b : ℕ → G} (ha : Classicality.IsGaloisSequence L a) (hb : Classicality.IsGaloisSequence L b) :
    sqM r hE (a * b) (galoisSeq_mul ha hb) = sqM r hE a ha * sqM r hE b hb := by
  ext i j n
  show (gen r (a n * b n)).val i j = _
  rw [NonPolarizableAndCovers.GenericFibreOfIntegralRep.gen_mul hr _ (ha n) _ (hb n), Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_apply]
  push_cast
  rfl

theorem sq_one (hr : IsRep (Gal L) r) (h1 : Classicality.IsGaloisSequence L 1) : sqM r hE 1 h1 = 1 := by
  ext i j n
  show (gen r 1).val i j = _
  rw [NonPolarizableAndCovers.CharacterTwistCoefficients.gen_one hr]
  by_cases h : i = j
  · subst h; simp
  · simp [h]
end

def ultralimitMatrix (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (A : Matrix (Fin m) (Fin m) (ℕ → OE E)) :
    Matrix (Fin m) (Fin m) (Ql l) :=
  (A.map (NormFunctor.OccurrenceLimitExistence.ultrafilterLimitRingHom fd U)).map (OE E).subtype

theorem ultralimitMatrix_mul (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (A B : Matrix (Fin m) (Fin m) (ℕ → OE E)) :
    ultralimitMatrix fd U (A * B) = ultralimitMatrix fd U A * ultralimitMatrix fd U B := by
  simp only [ultralimitMatrix, Matrix.map_mul]

theorem ultralimitMatrix_one (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) : ultralimitMatrix fd U (1 : Matrix (Fin m) (Fin m) (ℕ → OE E)) = 1 := by
  simp only [ultralimitMatrix]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]

section rho
variable {r : Rep m (Ol l)} {hE : ∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E}

theorem sq_mul_inv (hr : IsRep (Gal L) r) {γ : ℕ → G} (hγ : Classicality.IsGaloisSequence L γ) :
    sqM r hE γ hγ * sqM r hE γ⁻¹ (galoisSeq_inv hγ) = 1 := by
  rw [← sq_mul hr, sq_congr (mul_inv_cancel γ) _ (show Classicality.IsGaloisSequence L 1 from fun _ => (Gal L).one_mem), sq_one hr]

theorem sq_inv_mul (hr : IsRep (Gal L) r) {γ : ℕ → G} (hγ : Classicality.IsGaloisSequence L γ) :
    sqM r hE γ⁻¹ (galoisSeq_inv hγ) * sqM r hE γ hγ = 1 := by
  rw [← sq_mul hr, sq_congr (inv_mul_cancel γ) _ (show Classicality.IsGaloisSequence L 1 from fun _ => (Gal L).one_mem), sq_one hr]

def ultralimitRep (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (r : Rep m (Ol l)) (hr : IsRep (Gal L) r)
    (hE : ∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E) (γ : ℕ → G) : GL (Fin m) (Ql l) :=
  if h : Classicality.IsGaloisSequence L γ then
    ⟨ultralimitMatrix fd U (sqM r hE γ h), ultralimitMatrix fd U (sqM r hE γ⁻¹ (galoisSeq_inv h)),
      by rw [← ultralimitMatrix_mul, sq_mul_inv hr, ultralimitMatrix_one], by rw [← ultralimitMatrix_mul, sq_inv_mul hr, ultralimitMatrix_one]⟩
  else 1

variable (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (hr : IsRep (Gal L) r)

theorem ultralimitRep_val {γ : ℕ → G} (h : Classicality.IsGaloisSequence L γ) : (ultralimitRep fd U r hr hE γ).val = ultralimitMatrix fd U (sqM r hE γ h) := by
  simp only [ultralimitRep, dif_pos h]

theorem ultralimitRep_mul {a b : ℕ → G} (ha : Classicality.IsGaloisSequence L a) (hb : Classicality.IsGaloisSequence L b) :
    ultralimitRep fd U r hr hE (a * b) = ultralimitRep fd U r hr hE a * ultralimitRep fd U r hr hE b := by
  apply Units.ext
  rw [Units.val_mul, ultralimitRep_val fd U hr ha, ultralimitRep_val fd U hr hb, ultralimitRep_val fd U hr (galoisSeq_mul ha hb), sq_mul hr, ultralimitMatrix_mul]

theorem tendsto_ultralimitRep {γ : ℕ → G} (h : Classicality.IsGaloisSequence L γ) (i j : Fin m) :
    Tendsto (fun n => (gen r (γ n)).val i j) (U : Filter ℕ) (𝓝 ((ultralimitRep fd U r hr hE γ).val i j)) := by
  rw [ultralimitRep_val fd U hr h]
  exact NormFunctor.OccurrenceLimitExistence.tendsto_ultrafilterLimitRingHom fd U (sqM r hE γ h i j)

theorem ultralimitRep_mem_integers {γ : ℕ → G} (h : Classicality.IsGaloisSequence L γ) (i j : Fin m) : (ultralimitRep fd U r hr hE γ).val i j ∈ OE E := by
  rw [ultralimitRep_val fd U hr h]; exact (NormFunctor.OccurrenceLimitExistence.ultrafilterLimitRingHom fd U (sqM r hE γ h i j)).2

theorem ultralimitRep_const {g : G} (hg : g ∈ Gal L) : ultralimitRep fd U r hr hE (fun _ => g) = gen r g := by
  apply Units.ext; ext i j
  exact tendsto_nhds_unique (tendsto_ultralimitRep fd U hr (fun _ => hg) i j) tendsto_const_nhds

theorem tendsto_charpoly_coeff_ultralimitRep {γ : ℕ → G} (h : Classicality.IsGaloisSequence L γ) (k : ℕ) :
    Tendsto (fun n => (gen r (γ n)).val.charpoly.coeff k) (U : Filter ℕ)
      (𝓝 ((ultralimitRep fd U r hr hE γ).val.charpoly.coeff k)) := by
  have e1 : ∀ n, (gen r (γ n)).val.charpoly.coeff k = (((sqM r hE γ h).charpoly.coeff k) n : Ql l) := fun n => by
    rw [← sq_eval (r := r) (hE := hE) γ h n, Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.coeff_map, Polynomial.coeff_map]; rfl
  have e2 : (ultralimitRep fd U r hr hE γ).val.charpoly.coeff k =
      (NormFunctor.OccurrenceLimitExistence.ultrafilterLimitRingHom fd U ((sqM r hE γ h).charpoly.coeff k) : Ql l) := by
    rw [ultralimitRep_val fd U hr h, ultralimitMatrix, Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.coeff_map, Polynomial.coeff_map]; rfl
  simp only [e1, e2]
  exact NormFunctor.OccurrenceLimitExistence.tendsto_ultrafilterLimitRingHom fd U _
end rho

section chi
theorem invCyclotomicUnit_mem_integers (g : G) : ((invCyclotomicUnit l g : Ol l) : Ql l) ∈ OE E := by
  refine Subring.mem_inf.2 ⟨?_, (invCyclotomicUnit l g : Ol l).2⟩
  rw [invCyclotomicUnit_eq_algebraMap, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l)]
  exact E.algebraMap_mem _

theorem eps_mem_integers (g : G) : eps l g ∈ OE E :=
  Subring.mem_inf.2 ⟨E.algebraMap_mem _, WeightedShifting.ConjugateDual.cyclotomicCharacter_mem_padicIntegers g⟩

def chiSeq (E : Cf l) (γ : ℕ → G) : ℕ → OE E := fun n => ⟨((invCyclotomicUnit l (γ n) : Ol l) : Ql l), invCyclotomicUnit_mem_integers (γ n)⟩
def epsSeq (E : Cf l) (γ : ℕ → G) : ℕ → OE E := fun n => ⟨eps l (γ n), eps_mem_integers (γ n)⟩

theorem chiSeq_mul_epsSeq (γ : ℕ → G) : chiSeq E γ * epsSeq E γ = 1 := by
  funext n; apply Subtype.ext
  show ((invCyclotomicUnit l (γ n) : Ol l) : Ql l) * eps l (γ n) = 1
  rw [invCyclotomicUnit_val, inv_mul_cancel₀ (NonPolarizableAndCovers.J.CyclotomicTwistTrace.eps_ne _)]

def ultralimitInvCyclotomic (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (γ : ℕ → G) : (Ql l)ˣ :=
  ⟨(NormFunctor.OccurrenceLimitExistence.ultrafilterLimitRingHom fd U (chiSeq E γ) : Ql l), (NormFunctor.OccurrenceLimitExistence.ultrafilterLimitRingHom fd U (epsSeq E γ) : Ql l),
    by rw [← Subring.coe_mul, ← map_mul, chiSeq_mul_epsSeq, map_one]; rfl,
    by rw [← Subring.coe_mul, ← map_mul, mul_comm, chiSeq_mul_epsSeq, map_one]; rfl⟩

theorem tendsto_ultralimitInvCyclotomic (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (γ : ℕ → G) :
    Tendsto (fun n => ((invCyclotomicUnit l (γ n) : Ol l) : Ql l)) (U : Filter ℕ) (𝓝 (ultralimitInvCyclotomic fd U γ : Ql l)) :=
  NormFunctor.OccurrenceLimitExistence.tendsto_ultrafilterLimitRingHom fd U (chiSeq E γ)
end chi

end NonPolarizableAndCovers.CyclotomicCharacterLimits
end
end
section
open CharactersWithLocalConditions Filter Topology
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl)
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers.IrreducibleSpanSequence
open NonPolarizableAndCovers.InverseCyclotomicCharacterUnit NonPolarizableAndCovers.CyclotomicCharacterLimits
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {L : Fld} {E : Cf l}

theorem l_pos (K : ℕ) : (0 : ℝ) < ‖(l : Ql l)‖ ^ K :=
  pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) K

theorem map_gen (r : Rep m (Ol l)) (g h : G) :
    (((r h).val - (r g).val).map (fun x : Ol l => (x : Ql l)) : Matrix (Fin m) (Fin m) (Ql l)) =
      (gen r h).val - (gen r g).val := by
  ext i j; rfl

theorem cont_M {r : Rep m (Ol l)} (hr : IsRep (Gal L) r) (K : ℕ) : ∃ M : Fld, FiniteDimensional ℚ M ∧
    ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M, FramedDeformation.CrystallineBox.Small K ((gen r (g * h)).val - (gen r g).val) := by
  have hε := l_pos (l := l) K
  have ht : Tendsto (fun g => (gen r g).val) (𝓝[(Gal L : Set G)] 1) (𝓝 (gen r 1).val) := hr.2 1 (Gal L).one_mem
  rw [NonPolarizableAndCovers.CharacterTwistCoefficients.gen_one hr, Units.val_one] at ht
  have hij : ∀ i j, ∀ᶠ g in 𝓝[(Gal L : Set G)] 1, dist ((gen r g).val i j) ((1 : Matrix (Fin m) (Fin m) (Ql l)) i j) <
      ‖(l : Ql l)‖ ^ K := fun i j =>
    Metric.tendsto_nhds.1 (((continuous_apply_apply i j).tendsto _).comp ht) _ hε
  have hall : ∀ᶠ g in 𝓝[(Gal L : Set G)] 1, ∀ i j, dist ((gen r g).val i j) ((1 : Matrix (Fin m) (Fin m) (Ql l)) i j) <
      ‖(l : Ql l)‖ ^ K := by
    simp only [Filter.eventually_all]; exact hij
  obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hall
  obtain ⟨M, fM, hM⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 hu
  refine ⟨M, fM, fun g hg h hh => ?_⟩
  have hd := hsub ⟨hM hh.2, hh.1⟩
  intro i j
  rw [NonPolarizableAndCovers.GenericFibreOfIntegralRep.gen_mul hr g hg h hh.1, Units.val_mul, ← mul_one (gen r g).val, mul_assoc, one_mul, ← mul_sub,
    Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun k _ => ?_
  rw [norm_mul]
  have h1 := NonPolarizableAndCovers.GenericFibreOfIntegralRep.gen_le r g i k
  have h2 : ‖((gen r h).val - 1) k j‖ ≤ ‖(l : Ql l)‖ ^ K := by
    rw [Matrix.sub_apply, ← dist_eq_norm]; exact (hd k j).le
  calc ‖(gen r g).val i k‖ * ‖((gen r h).val - 1) k j‖ ≤ 1 * ‖(l : Ql l)‖ ^ K :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

section seq
variable [NumberField L] {r : Rep m (Ol l)} {hE : ∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E}
  (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (hr : IsRep (Gal L) r)

omit [NumberField L] in
theorem near {γ : ℕ → G} (h : Classicality.IsGaloisSequence L γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (U : Filter ℕ), ∀ a b, ‖(ultralimitRep fd U r hr hE γ).val a b - (gen r (γ n)).val a b‖ < ε := by
  have : ∀ a b, ∀ᶠ n in (U : Filter ℕ), ‖(ultralimitRep fd U r hr hE γ).val a b - (gen r (γ n)).val a b‖ < ε := fun a b =>
    (Metric.tendsto_nhds.1 (tendsto_ultralimitRep fd U hr h a b) ε hε).mono fun n hn => by rwa [dist_comm, dist_eq_norm] at hn
  simpa only [Filter.eventually_all] using this

theorem ultralimitRep_seqG (S : ℕ → Set (Pl L)) (hun : ∀ n (w : Pl L) P, w ∉ S n → TameTaylorWilesSystems.Ov w P → Unram L P r) :
    Classicality.IsInternalSequenceRep L U S (ultralimitRep fd U r hr hE) where
  mul a b ha hb := ultralimitRep_mul fd U hr ha hb
  fin := ⟨E, fd, fun a ha i j => ultralimitRep_mem_integers fd U hr ha i j⟩
  int K := by
    refine ⟨fun _ g => (r g).val, Eventually.of_forall fun n => ⟨?_, ?_⟩, fun a ha => ?_⟩
    · obtain ⟨M, fM, hM⟩ := cont_M hr K
      exact ⟨M, fM, fun g hg h hh => by rw [map_gen]; exact hM g hg h hh⟩
    · intro w P hw hP g hg h hh
      have e : r (g * h) = r g := by rw [hr.1 g hg h hh.2, hun n w P hw hP h hh, mul_one]
      dsimp only
      rw [e, sub_self]
      intro i j
      simp only [Matrix.map_apply, Matrix.zero_apply, ZeroMemClass.coe_zero, norm_zero]
      exact (l_pos (l := l) K).le
    · refine (near (hE := hE) fd U hr ha (l_pos (l := l) K)).mono fun n hn i j => ?_
      show ‖(gen r (a n)).val i j - (ultralimitRep fd U r hr hE a).val i j‖ ≤ _
      rw [norm_sub_rev]; exact (hn i j).le

omit [NumberField L] in
theorem irrSpan (hm : 0 < m) (hirr : Irr (Gal L) (gen r)) :
    Submodule.span (Ql l) ((fun γ => (ultralimitRep fd U r hr hE γ).val) '' {γ | Classicality.IsGaloisSequence L γ}) = ⊤ := by
  let gH : Gal L →* GL (Fin m) (Ql l) :=
    MonoidHom.mk' (fun g => gen r g.1) fun a b => NonPolarizableAndCovers.GenericFibreOfIntegralRep.gen_mul hr a.1 a.2 b.1 b.2
  have hb := AutomorphyLifting.Q.BurnsideAndUltralimits.burnside_span_eq_top_of_irreducible hm (H := gH.range)
    (fun V hV => hirr V fun h hh v hv => hV _ ⟨⟨h, hh⟩, rfl⟩ v hv)
  rw [eq_top_iff, ← hb, Submodule.span_le]
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨fun _ => g.1, fun _ => g.2, ?_⟩
  simp only [ultralimitRep_const fd U hr g.2]
  rfl
end seq

end NonPolarizableAndCovers.IrreducibleSpanSequence
end
end
section
open CharactersWithLocalConditions Filter Topology Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl)
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers.HeckePolynomialLimit
open NonPolarizableAndCovers.InverseCyclotomicCharacterUnit NonPolarizableAndCovers.CyclotomicCharacterLimits

theorem esymm_eig {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) {k : ℕ} (hk : k ≤ m) :
    (Classicality.eig A).esymm k = (-1) ^ k * A.charpoly.coeff (m - k) := by
  have hc : A.charpoly.roots.card = A.charpoly.natDegree := Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hd : A.charpoly.natDegree = m := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have e := Polynomial.coeff_eq_esymm_roots_of_card hc (k := m - k) (by rw [hd]; omega)
  rw [hd, (Matrix.charpoly_monic A).leadingCoeff, one_mul, show m - (m - k) = k by omega] at e
  rw [Classicality.eig, e, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {L : Fld} [NumberField L] [IsCMField L]

theorem neg_one_sq' (k : ℕ) : ((-1 : ℂ) ^ k) * ((-1) ^ k) = 1 := by
  rw [← mul_pow]; simp

theorem hecke_eq_esymm_frobenius (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) {w : Pl L} {s : Multiset ℂ} {P : Ideal Zb} {φ : G}
    (hP : TameTaylorWilesSystems.Ov w P) (hw : w ∉ UnitaryTraceFormula.ovP L l) (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P r (UnitaryTraceFormula.NormalizedHeckePolynomial m w s)) (hφ : IsFrob L P φ) {k : ℕ}
    (hk : k ≤ m) :
    ((invCyclotomicUnit l φ⁻¹ : Ol l) : Ql l) ^ (k * (k - 1) / 2) * ι.symm (UnitaryTraceFormula.ev w m k s) = (Classicality.eig (gen r φ⁻¹).val).esymm k := by
  have hs : s.card = m := NonPolarizableAndCovers.J.CyclotomicTwistTrace.card_of ι (hF.2 φ hφ)
  have hc := NormFunctor.TrivialLevelPlacesOver.coeff_HP ι r w hs hF hφ hk
  have hχ : ((invCyclotomicUnit l φ⁻¹ : Ol l) : Ql l) = (Ideal.absNorm w.asIdeal : Ql l) := by
    rw [invCyclotomicUnit_frobenius_inv w φ hw ⟨P, hP, hφ⟩]; simp
  rw [esymm_eig _ hk, hχ]
  apply ι.injective
  rw [map_mul, map_mul, map_pow, map_natCast, ι.apply_symm_apply, hc, map_pow, map_neg, map_one, ← mul_assoc,
    ← mul_assoc, neg_one_sq', one_mul]

theorem hecke_eq_esymm_ultralimit {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (ι : Ql l ≃+* ℂ) {r : Rep m (Ol l)}
    (hr : IsRep (Gal L) r) (hE : ∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E) (S : Finset (Pl L))
    (sat : Pl L → Multiset ℂ) (hF : ∀ w ∉ S, ∀ v : UnitarySimilitudeShimura.Over L w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial m w (sat w)))
    (hov : ∀ w ∉ S, w ∉ UnitaryTraceFormula.ovP L l) (w : ℕ → Pl L) (φ : ℕ → G) {k : ℕ} (hk : k ≤ m)
    (hw : ∀ n, w n ∉ S ∧ Classicality.FrAt (w n) (φ n)) {z₀ : Ql l}
    (ht : Tendsto (fun n => ι.symm (UnitaryTraceFormula.ev (w n) m k (sat (w n)))) (U : Filter ℕ) (𝓝 z₀)) :
    (ultralimitInvCyclotomic fd U (fun n => (φ n)⁻¹) : Ql l) ^ (k * (k - 1) / 2) * z₀ =
      (Classicality.eig (ultralimitRep fd U r hr hE fun n => (φ n)⁻¹).val).esymm k := by
  have hG : Classicality.IsGaloisSequence L (fun n => (φ n)⁻¹) := fun n => by
    obtain ⟨P, -, hφ⟩ := (hw n).2
    exact (Gal L).inv_mem hφ.1
  have hfin : ∀ n, ((invCyclotomicUnit l (φ n)⁻¹ : Ol l) : Ql l) ^ (k * (k - 1) / 2) * ι.symm (UnitaryTraceFormula.ev (w n) m k (sat (w n))) =
      (-1) ^ k * (gen r (φ n)⁻¹).val.charpoly.coeff (m - k) := fun n => by
    obtain ⟨P, hP, hφ⟩ := (hw n).2
    rw [hecke_eq_esymm_frobenius ι r hP (hov _ (hw n).1) (hF _ (hw n).1 ⟨P, hP.1, hP.2.symm⟩) hφ hk, esymm_eig _ hk]
  have t1 := ((tendsto_ultralimitInvCyclotomic fd U (fun n => (φ n)⁻¹)).pow (k * (k - 1) / 2)).mul ht
  have t2 := (tendsto_charpoly_coeff_ultralimitRep fd U hr (hE := hE) hG (m - k)).const_mul ((-1 : Ql l) ^ k)
  rw [esymm_eig _ hk]
  refine tendsto_nhds_unique t1 ?_
  simp only [hfin]
  exact t2

end NonPolarizableAndCovers.HeckePolynomialLimit
end
end
