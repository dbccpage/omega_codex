import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TaylorWilesPrimes
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Main
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.TaylorWilesData
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace AuxiliaryPlacesGeneralLinearData

variable {L : Fld} [NumberField L] [IsCMField L]

theorem tw_cast {M : ℕ} {v v' : Pl L} (h : v = v') {a b : (TameTaylorWilesSystems.Fv v)ˣ} (t : NormFunctor.TaylorWilesLocalData₂ M a b) : NormFunctor.TaylorWilesLocalData₂ M (h ▸ a) (h ▸ b) := by
  subst h; exact t

theorem tw_cL {M : ℕ} {v v' : Pl L} (h : cP v = v') {a b : (TameTaylorWilesSystems.Fv v)ˣ} (t : NormFunctor.TaylorWilesLocalData₂ M a b) :
    NormFunctor.TaylorWilesLocalData₂ M (Units.map (UnitaryLift.cL h).toMonoidHom a) (Units.map (UnitaryLift.cL h).toMonoidHom b) := by
  have h' : cP v' = v := by rw [← h]; exact UnitaryLift.conjPlace_conjPlace₆ v
  have vc : ∀ x : TameTaylorWilesSystems.Fv v, Valued.v (UnitaryLift.cL h x) = Valued.v x := MiddleDegreeVanishing.VH.LocalNormTransport.v_cL h
  have vc' : ∀ x : TameTaylorWilesSystems.Fv v', Valued.v (UnitaryLift.cL h' x) = Valued.v x := MiddleDegreeVanishing.VH.LocalNormTransport.v_cL h'
  refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
  · show Valued.v (UnitaryLift.cL h a.val) = _
    rw [vc]; exact t.unif
  · subst h; rw [NormFunctor.TaylorWilesPrimePlace.absNorm_cP₂]; exact t.dvd
  · show Valued.v (UnitaryLift.cL h b.val) = _
    rw [vc]; exact t.unit
  · obtain ⟨k, y0, hy0, hlt⟩ := t.gen (UnitaryLift.cL h' y) (by rw [vc']; exact hy)
    refine ⟨k, UnitaryLift.cL h y0, by rw [vc]; exact hy0, ?_⟩
    have e : y - (UnitaryLift.cL h b.val) ^ k * (UnitaryLift.cL h y0) ^ M = UnitaryLift.cL h (UnitaryLift.cL h' y - b.val ^ k * y0 ^ M) := by
      rw [map_sub, map_mul, map_pow, map_pow, UnitaryLift.cL_cL' h' h]
    show Valued.v (y - (UnitaryLift.cL h b.val) ^ k * (UnitaryLift.cL h y0) ^ M) < 1
    rw [e, vc]; exact hlt

variable {l q : ℕ} {U : Ultrafilter ℕ} (Λ : Classicality.AuxiliaryLocalData L l q U)

def w2 (n : ℕ) : Fin (q + q) → Pl L := Fin.addCases (Λ.w n) fun i => cP (Λ.w n i)

theorem w2_l (n : ℕ) (i : Fin q) : Λ.w n i = w2 Λ n (Fin.castAdd q i) := by
  rw [w2, Fin.addCases_left]

theorem w2_r (n : ℕ) (i : Fin q) : cP (Λ.w n i) = w2 Λ n (Fin.natAdd q i) := by
  rw [w2, Fin.addCases_right]

def u2 (f : ∀ n i, (TameTaylorWilesSystems.Fv (Λ.w n i))ˣ) (n : ℕ) : ∀ j, (TameTaylorWilesSystems.Fv (w2 Λ n j))ˣ :=
  Fin.addCases (motive := fun j => (TameTaylorWilesSystems.Fv (w2 Λ n j))ˣ) (fun i => (w2_l Λ n i) ▸ f n i)
    fun i => Units.map (UnitaryLift.cL (w2_r Λ n i)).toMonoidHom (f n i)

theorem u2_l (f : ∀ n i, (TameTaylorWilesSystems.Fv (Λ.w n i))ˣ) (n : ℕ) (i : Fin q) : u2 Λ f n (Fin.castAdd q i) = (w2_l Λ n i) ▸ f n i := by
  rw [u2, Fin.addCases_left]

theorem u2_r (f : ∀ n i, (TameTaylorWilesSystems.Fv (Λ.w n i))ˣ) (n : ℕ) (i : Fin q) :
    u2 Λ f n (Fin.natAdd q i) = Units.map (UnitaryLift.cL (w2_r Λ n i)).toMonoidHom (f n i) := by
  rw [u2, Fin.addCases_right]

def qDbl : Classicality.AuxiliaryLocalData L l (q + q) U where
  κ := Λ.κ
  lim := Λ.lim
  w := w2 Λ
  π := u2 Λ Λ.π
  u := u2 Λ Λ.u
  tw n j := by
    refine Fin.addCases (motive := fun j => NormFunctor.TaylorWilesLocalData₂ (l ^ n) (u2 Λ Λ.π n j) (u2 Λ Λ.u n j)) (fun i => ?_) (fun i => ?_) j
    · rw [u2_l, u2_l]; exact tw_cast _ (Λ.tw n i)
    · rw [u2_r, u2_r]; exact tw_cL _ (Λ.tw n i)

theorem isDbl (hs : ∀ n i j, cP (Λ.w n i) ≠ Λ.w n j) : ∃ Λ₂, Classicality.IsDbl Λ Λ₂ :=
  ⟨qDbl Λ, { κ := rfl
             fst := fun n i => ⟨w2_l Λ n i, u2_l Λ Λ.π n i, u2_l Λ Λ.u n i⟩
             snd := fun n i => ⟨w2_r Λ n i, by show (u2 Λ Λ.π n _).val = _; rw [u2_r]; rfl,
               by show (u2 Λ Λ.u n _).val = _; rw [u2_r]; rfl⟩
             sep := hs }⟩

end AuxiliaryPlacesGeneralLinearData
end UnitaryCusps
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (HyperspecialFactorData GQ MaximalCompactAtQ)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace AuxiliaryPlacesGeneralLinearData

section free
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] (H : Subgroup (UUa L))

theorem free_U : ∀ (a b : H) (z : Classicality.AdelicUnitaryBiSet H), a • z = b • z → a = b :=
  fun a b z e => Subtype.ext (inv_injective (mul_left_cancel (a := (show UUa L from z)) e))

theorem free_o : ∀ (a b : H) (z : Classicality.OpenSiegelOrbit H), a • z = b • z → a = b :=
  fun a b z e => Subtype.ext (inv_injective (mul_left_cancel (congrArg Subtype.val e)))

theorem comm_U : SMulCommClass (UUq L) H (Classicality.AdelicUnitaryBiSet H) :=
  ⟨fun γ h z => (mul_assoc (rationalToAdelicUnitary₂ L γ) (show UUa L from z) (H.subtype h)⁻¹).symm⟩

theorem comm_o : SMulCommClass (siegel L) H (Classicality.OpenSiegelOrbit H) :=
  ⟨fun γ h z => Subtype.ext (mul_assoc _ _ _).symm⟩
end free

section loc
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

def jl (w : Pl L) : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L :=
  if h : cP w ≠ w then (IwahoriModel.VC.localUnitaryEmbedding_exists L w h).exists.choose else 1

theorem isLocUU_jl {w : Pl L} (h : cP w ≠ w) : IsLocalUnitaryEmbedding w (jl w) := by
  rw [jl, dif_pos h]; exact (IwahoriModel.VC.localUnitaryEmbedding_exists L w h).exists.choose_spec

theorem cc (w : Pl L) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w

variable (l : ℕ) (S : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L)

theorem localEmbedding_mem_unitaryGroupAway {w : Pl L} (hs : cP w ≠ w) (hw : w ∉ S) (hc : cP w ∉ S) (g) : jl w g ∈ Classicality.hU l S Jt := by
  refine WeightedShifting.UnitaryDistantCommutation.mem_prodUnitary_iff.2 fun u => ?_
  by_cases hu : u ∈ S
  · have h1 : u ≠ w := fun e => hw (e ▸ hu)
    have h2 : u ≠ cP w := fun e => hc (e ▸ hu)
    rw [(isLocUU_jl hs).other g u h1 h2]; exact one_mem _
  · rw [if_neg (fun h => hu h.1)]; exact Subgroup.mem_top _

def jH {w : Pl L} (hs : cP w ≠ w) (hw : w ∉ S) (hc : cP w ∉ S) : GL (Fin (2 * Rank.r)) (Fv L w) →* Classicality.hU l S Jt :=
  (jl w).codRestrict _ (localEmbedding_mem_unitaryGroupAway l S Jt hs hw hc)

theorem jH_val_eq_jl {w : Pl L} (hs : cP w ≠ w) (hw : w ∉ S) (hc : cP w ∉ S) (g) : (jH l S Jt hs hw hc g).1 = jl w g := rfl
end loc

section lev
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] (l : ℕ) {q : ℕ} {S : Finset (Pl L)} (Jt : AutomorphicCohomology.LocalLevelFamily L)
  {w : Fin q → Pl L} (hinj : Function.Injective w) (hs : ∀ i, cP (w i) ≠ w i) (hw : ∀ i, w i ∉ S)
  (hc : ∀ i, cP (w i) ∉ S) (hcp : ∀ i j, cP (w i) ≠ w j)

include hinj hcp in
theorem commute_localEmbedding : Pairwise fun i j => ∀ (x : GL (Fin (2 * Rank.r)) (Fv L (w i))) (y : GL (Fin (2 * Rank.r)) (Fv L (w j))),
    Commute (jH l S Jt (hs i) (hw i) (hc i) x) (jH l S Jt (hs j) (hw j) (hc j) y) := fun i j hij x y =>
  Subtype.ext (WeightedShifting.UnitaryDistantCommutation.comm_far _ _ _ _ (isLocUU_jl (hs i)) (isLocUU_jl (hs j)) (hinj.ne hij).symm (hcp i j).symm x y).eq

def jU : GQ w (2 * Rank.r) →* Classicality.hU l S Jt := MonoidHom.noncommPiCoprod (fun i => jH l S Jt (hs i) (hw i) (hc i))
  (commute_localEmbedding l Jt hinj hs hw hc hcp)

theorem component_unitaryEmbedding_eq_one {u : Pl L} (hu : ∀ i, u ≠ w i ∧ u ≠ cP (w i)) (h : GQ w (2 * Rank.r)) :
    unitaryLocalComponent u (jU l Jt hinj hs hw hc hcp h).1 = 1 := by
  show ((unitaryLocalComponent u).comp (Classicality.hU l S Jt).subtype) (jU l Jt hinj hs hw hc hcp h) = 1
  rw [jU, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  exact NormFunctor.LocalProductEmbedding.noncommProd_eq_one_of_forall_eq_one _ _ _ fun k _ => (isLocUU_jl (hs k)).other _ u (hu k).1 (hu k).2

theorem component_unitaryEmbedding (i : Fin q) (h : GQ w (2 * Rank.r)) : unitaryLocalComponent (w i) (jU l Jt hinj hs hw hc hcp h).1 = h i := by
  show ((unitaryLocalComponent (w i)).comp (Classicality.hU l S Jt).subtype) (jU l Jt hinj hs hw hc hcp h) = _
  rw [jU, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  refine (NormFunctor.LocalProductEmbedding.noncommProd_eq_single _ _ _ (Finset.mem_univ i) fun k _ hk => ?_).trans ((isLocUU_jl (hs i)).self _)
  exact (isLocUU_jl (hs k)).other _ _ (hinj.ne hk).symm (hcp k i).symm

theorem component_conjPlace_unitaryEmbedding (i : Fin q) (h : GQ w (2 * Rank.r)) :
    unitaryLocalComponent (cP (w i)) (jU l Jt hinj hs hw hc hcp h).1 = unitaryLocalComponent (cP (w i)) (jl (w i) (h i)) :=
  WeightedShifting.UnitaryDistantCommutation.same_c (w i) (by rw [component_unitaryEmbedding, (isLocUU_jl (hs i)).self])

end lev

end AuxiliaryPlacesGeneralLinearData
end UnitaryCusps
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (HyperspecialFactorData GQ MaximalCompactAtQ opS)
open ArithmeticGroupCohomology (Level dbl)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace AuxiliaryPlacesGeneralLinearData

def opY {𝒢 : Type} [Group 𝒢] {L : Fld} [NumberField L] {N : ℕ} {v : Pl L} (j : GL (Fin N) (Fv L v) →* 𝒢)
    (δ : GL (Fin N) (Fv L v)) : Multiset 𝒢 :=
  if h : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (δ : GL (Fin N) (Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))).Finite then
    h.toFinset.val.map fun c => j c.out else 0

theorem sum_imageCosetReps_eq_doubleCoset {𝒢 : Type} [Group 𝒢] {L : Fld} [NumberField L] [IsCMField L] {N : ℕ} (A : Type) [CommRing A] {v : Pl L}
    (j : GL (Fin N) (Fv L v) →* 𝒢) (δ : GL (Fin N) (Fv L v)) (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    opS A (opY j δ) = dbl A j (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ := by
  have hf := WeightedShifting.LocalHeckeOperators.orb_fin (N := N) v δ hd
  rw [opY, dif_pos hf, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, opS, Multiset.map_map]
  rfl

theorem imageCosetReps_map_val {𝒢 : Type} [Group 𝒢] (H : Subgroup 𝒢) {L : Fld} [NumberField L] {N : ℕ} {v : Pl L}
    (j : GL (Fin N) (Fv L v) →* H) (δ : GL (Fin N) (Fv L v)) : (opY j δ).map Subtype.val = opY (H.subtype.comp j) δ := by
  unfold opY
  split_ifs
  · rw [Multiset.map_map]; rfl
  · rfl

section pr
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem doubleCoset_conjPlace_commutator_mem_ideal {R 𝒢 : Type} [CommRing R] [Group 𝒢] (Lv : Level R 𝒢) (w : Pl E)
    (jj : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E) (jj' : GL (Fin (2 * Rank.r)) (Fv E (cP w)) →* UUa E)
    (hj : IsLocalUnitaryEmbedding w jj) (hj' : IsLocalUnitaryEmbedding (cP w) jj') (j : GL (Fin (2 * Rank.r)) (Fv E w) →* 𝒢)
    (j' : GL (Fin (2 * Rank.r)) (Fv E (cP w)) →* 𝒢) (hjc : ∀ g, j' g = j (unitaryLocalComponent w (jj' g)))
    (fc : ∀ x ∈ Lv.K, ∃ k, j k ∈ Lv.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h))
    (rs : Lv.res j = Level.triv R (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) (t : GL (Fin (2 * Rank.r)) (Fv E w))
    (t' : GL (Fin (2 * Rank.r)) (Fv E (cP w))) (ht : ∀ a b, a ≠ b → t.val a b = 0)
    (ht' : ∀ a b, a ≠ b → (t'⁻¹).val a b = 0) (ht'' : ∀ a b, a ≠ b → t'.val a b = 0) :
    dbl R j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) t * dbl R j' (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) t' -
      dbl R j' (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) t' * dbl R j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) t ∈ Lv.ideal := by
  let φ := (unitaryLocalComponent w).comp jj'
  have hφ : ∀ g, φ g = unitaryLocalComponent w (jj' g) := fun g => rfl
  have hd : ∀ a b, a ≠ b → (φ t').val a b = 0 := WeightedShifting.LocalUnitaryEmbedding.diag_ent w jj' hj' t' ht'
  have p1 := WeightedShifting.PlaceHeckeIdeal.place Lv w j fc rs t (φ t') ht hd
  have p2 := WeightedShifting.PlaceHeckeIdeal.place Lv w j fc rs (φ t') t hd ht
  have hjc' : j' = j.comp φ := MonoidHom.ext fun g => hjc g
  have hK : ∀ h, φ h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) ↔ h ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) := fun h => ⟨fun hh => by
    have := WeightedShifting.LocalUnitaryEmbedding.int_gen w (cP w) (AutomorphyLiftingStatement.cPl_cPl w) jj hj (φ h) hh
    rwa [hφ, WeightedShifting.UnitaryDistantCommutation.phi_eq w jj jj' hj hj', hj'.self] at this, fun hh => WeightedShifting.LocalUnitaryEmbedding.int_aux w jj' hj' h hh⟩
  have hs : ∀ k' ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)), φ k = k' := fun k' hk' =>
    ⟨unitaryLocalComponent (cP w) (jj k'), WeightedShifting.LocalUnitaryEmbedding.int_gen w (cP w) (AutomorphyLiftingStatement.cPl_cPl w) jj hj k' hk', by
      rw [hφ, WeightedShifting.UnitaryDistantCommutation.same_c' w (x := jj' _) (y := jj k') (by rw [hj'.self]), hj.self]⟩
  have o' := WeightedShifting.LocalHeckeOperators.orb_fin (cP w) t' ht''
  have hT := WeightedShifting.DoubleCosetTransport.tr (R := R) φ (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) hK hs t' o'
  have e' : dbl R j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (φ t') - dbl R j' (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) t' ∈ Lv.ideal := by
    rw [WeightedShifting.LocalHeckeOperators.dbl_map _ _ _ (WeightedShifting.LocalHeckeOperators.orb_fin w _ hd), WeightedShifting.LocalHeckeOperators.dbl_map _ _ _ o', hjc', WeightedShifting.UnitaryConjugatePair.map_comp]
    have := WeightedShifting.PlaceHeckeIdeal.place_ideal Lv w j fc rs _ (neg_mem hT)
    rw [neg_sub] at this
    have h2 := map_sub (MonoidAlgebra.mapDomainRingHom R j) (dbl R (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (φ t'))
      (MonoidAlgebra.mapDomain φ (dbl R (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))) t'))
    simp only [MonoidAlgebra.mapDomainRingHom_apply] at h2
    rwa [h2] at this
  have e : dbl R j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) t - dbl R j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) t ∈ Lv.ideal := by
    rw [sub_self]; exact zero_mem _
  exact WeightedShifting.LocalHeckeOperators.comm_congr _ p1.1 p2.1 p1.2 e e'
end pr

end AuxiliaryPlacesGeneralLinearData
end UnitaryCusps
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (HyperspecialFactorData GQ MaximalCompactAtQ opS IsSys)
open ArithmeticGroupCohomology (Level dbl)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace AuxiliaryPlacesGeneralLinearData

section levd
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {S S₀ : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  (hS : AutomorphicCohomology.LevelShape l S₀ S Jt)

theorem mem_levelFullAtPrime {g : UUa L} : g ∈ Classicality.levelFullAtPrime l Jt ↔ ∀ u, unitaryLocalComponent u g ∈ (if u ∈ UnitaryTraceFormula.ovP L l then ⊤ else Jt u) :=
  WeightedShifting.UnitaryDistantCommutation.mem_prodUnitary_iff

include hS in
theorem not_mem_placesOver_of_not_mem₂ {u : Pl L} (hu : u ∉ S) : u ∉ UnitaryTraceFormula.ovP L l := fun h => hu (hS.sub (hS.ov h))

include hS in
theorem conjPlace_not_mem {u : Pl L} (hu : u ∉ S) : cP u ∉ S := fun h => hu (by have := (hS.split _ h).2; rwa [cc] at this)

include hS in
theorem level_eq_integralGL_of_not_mem {u : Pl L} (hu : u ∉ S) : (if u ∈ UnitaryTraceFormula.ovP L l then ⊤ else Jt u) = SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by
  rw [if_neg (not_mem_placesOver_of_not_mem₂ hS hu), hS.off u hu]

variable {w : Fin q → Pl L} (hinj : Function.Injective w) (hw : ∀ i, w i ∉ S) (hcp : ∀ i j, cP (w i) ≠ w j)

def unitaryLevelFactors : HyperspecialFactorData w (2 * Rank.r) (Classicality.hU l S Jt) ((Classicality.levelFullAtPrime l Jt).subgroupOf (Classicality.hU l S Jt)) where
  j := jU l Jt hinj (fun i => hcp i i) hw (fun i => conjPlace_not_mem hS (hw i)) hcp
  p := MonoidHom.pi fun i => (unitaryLocalComponent (w i)).comp (Classicality.hU l S Jt).subtype
  pj h := funext fun i => component_unitaryEmbedding l Jt hinj _ hw _ hcp i h
  cm g h hg := by
    have hgi : ∀ i, unitaryLocalComponent (w i) g.1 = 1 := fun i => congrFun hg i
    refine Subtype.ext (WeightedShifting.LocalUnitaryEmbedding.unitaryAdelic_ext fun u => ?_)
    show unitaryLocalComponent u (g.1 * (jU l Jt hinj _ hw _ hcp h).1) = unitaryLocalComponent u ((jU l Jt hinj _ hw _ hcp h).1 * g.1)
    rw [map_mul, map_mul]
    by_cases e1 : ∃ i, u = w i
    · obtain ⟨i, rfl⟩ := e1; rw [hgi i, one_mul, mul_one]
    by_cases e2 : ∃ i, u = cP (w i)
    · obtain ⟨i, rfl⟩ := e2; rw [WeightedShifting.LocalUnitaryEmbedding.one_c _ _ (hgi i), one_mul, mul_one]
    push Not at e1 e2
    rw [component_unitaryEmbedding_eq_one l Jt hinj _ hw _ hcp (fun i => ⟨e1 i, e2 i⟩), one_mul, mul_one]
  pK u hu := (Subgroup.mem_pi _).2 fun i _ => by
    have := (mem_levelFullAtPrime.1 (Subgroup.mem_subgroupOf.1 hu)) (w i)
    rw [level_eq_integralGL_of_not_mem hS (hw i), NormFunctor.LocalComponentCommutation.integralGL_eq_Kx] at this
    exact this
  jK h hh := Subgroup.mem_subgroupOf.2 (mem_levelFullAtPrime.2 fun u => by
    have hi : ∀ i, h i ∈ SymplecticTransfer.IntegralGLSubgroup (w i) (Fin (2 * Rank.r)) := fun i => by
      rw [NormFunctor.LocalComponentCommutation.integralGL_eq_Kx]; exact (Subgroup.mem_pi _).1 hh i trivial
    by_cases e1 : ∃ i, u = w i
    · obtain ⟨i, rfl⟩ := e1
      rw [level_eq_integralGL_of_not_mem hS (hw i)]
      show unitaryLocalComponent (w i) (jU l Jt hinj _ hw _ hcp h).1 ∈ _
      rw [component_unitaryEmbedding]; exact hi i
    by_cases e2 : ∃ i, u = cP (w i)
    · obtain ⟨i, rfl⟩ := e2
      rw [level_eq_integralGL_of_not_mem hS (conjPlace_not_mem hS (hw i))]
      show unitaryLocalComponent (cP (w i)) (jU l Jt hinj _ hw _ hcp h).1 ∈ _
      rw [component_conjPlace_unitaryEmbedding]
      exact WeightedShifting.LocalUnitaryEmbedding.int_gen (w i) (cP (w i)) (cc _) _ (isLocUU_jl (hcp i i)) _ (hi i)
    push Not at e1 e2
    show unitaryLocalComponent u (jU l Jt hinj _ hw _ hcp h).1 ∈ _
    rw [component_unitaryEmbedding_eq_one l Jt hinj _ hw _ hcp (fun i => ⟨e1 i, e2 i⟩)]; exact one_mem _)

end levd

end AuxiliaryPlacesGeneralLinearData
end UnitaryCusps
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (HyperspecialFactorData GQ MaximalCompactAtQ opS IsSys)
open ArithmeticGroupCohomology (Level dbl)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace AuxiliaryPlacesGeneralLinearData

section sys
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {S S₀ : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  (hS : AutomorphicCohomology.LevelShape l S₀ S Jt) {w : Fin q → Pl L} (hinj : Function.Injective w) (hw : ∀ i, w i ∉ S)
  (hcp : ∀ i j, cP (w i) ≠ w j) {T : Finset (Pl L)} (hST : S ⊆ T) (hcl : ∀ u ∈ T, cP u ∈ T) (hwT : ∀ i, w i ∈ T)

abbrev SpT (T : Finset (Pl L)) : Type := {u : Pl L // u ∉ T ∧ cP u ≠ u}

include hST in
theorem splitPlace_not_mem (v : SpT T) : v.1 ∉ S := fun h => v.2.1 (hST h)

def jx (v : SpT T) : GL (Fin (2 * Rank.r)) (Fv L v.1) →* Classicality.hU l S Jt :=
  jH l S Jt v.2.2 (splitPlace_not_mem hST v) (conjPlace_not_mem hS (splitPlace_not_mem hST v))

include hwT in
theorem ne1 (v : SpT T) (i : Fin q) : w i ≠ v.1 := fun e => v.2.1 (e ▸ hwT i)

include hwT hcl in
theorem ne2 (v : SpT T) (i : Fin q) : w i ≠ cP v.1 := fun e => v.2.1 (by
  have := hcl _ (hwT i); rw [e, cc] at this; exact this)

include hwT hcl in
theorem fcU (v : SpT T) : ∀ x ∈ (unitaryLevelFactors hS hinj hw hcp).lev ⊥, ∃ k, jx hS hST v k ∈ (unitaryLevelFactors hS hinj hw hcp).lev ⊥ ∧
    ∀ h, Commute (x * (jx hS hST v k)⁻¹) (jx hS hST v h) := by
  intro x hx
  have hj := isLocUU_jl v.2.2
  have hxK := mem_levelFullAtPrime.1 (Subgroup.mem_subgroupOf.1 hx.1)
  refine ⟨unitaryLocalComponent v.1 x.1, ⟨Subgroup.mem_subgroupOf.2 (mem_levelFullAtPrime.2 fun u => ?_), ?_⟩, fun h => ?_⟩
  · show unitaryLocalComponent u (jl v.1 (unitaryLocalComponent v.1 x.1)) ∈ _
    by_cases h1 : u = v.1
    · subst h1; rw [hj.self]; exact hxK _
    by_cases h2 : u = cP v.1
    · subst h2
      rw [WeightedShifting.UnitaryDistantCommutation.same_c v.1 (x := jl v.1 (unitaryLocalComponent v.1 x.1)) (y := x.1) (by rw [hj.self])]
      exact hxK _
    · rw [hj.other _ u h1 h2]; exact one_mem _
  · exact Subgroup.mem_bot.2 (funext fun i => hj.other _ _ (ne1 hwT v i) (ne2 hcl hwT v i))
  · have hy : unitaryLocalComponent v.1 (x * (jx hS hST v (unitaryLocalComponent v.1 x.1))⁻¹).1 = 1 := by
      show unitaryLocalComponent v.1 (x.1 * (jl v.1 (unitaryLocalComponent v.1 x.1))⁻¹) = 1
      rw [map_mul, map_inv, hj.self, mul_inv_cancel]
    have hy' := WeightedShifting.LocalUnitaryEmbedding.one_c _ _ hy
    generalize x * (jx hS hST v (unitaryLocalComponent v.1 x.1))⁻¹ = y at hy hy' ⊢
    refine Subtype.ext (WeightedShifting.LocalUnitaryEmbedding.unitaryAdelic_ext fun u => ?_)
    show unitaryLocalComponent u (y.1 * jl v.1 h) = unitaryLocalComponent u (jl v.1 h * y.1)
    rw [map_mul, map_mul]
    by_cases h1 : u = v.1
    · subst h1; rw [hy, one_mul, mul_one]
    by_cases h2 : u = cP v.1
    · subst h2; rw [hy', one_mul, mul_one]
    · rw [hj.other h u h1 h2, one_mul, mul_one]

include hwT hcl in
theorem rsU (A : Type) [CommRing A] (v : SpT T) : (Level.triv A ((unitaryLevelFactors hS hinj hw hcp).lev ⊥)).res (jx hS hST v) =
    Level.triv A (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (2 * Rank.r))) := by
  have hj := isLocUU_jl v.2.2
  refine WeightedShifting.LocalHeckeOperators.level_eq _ _ (Subgroup.ext fun k => ?_) fun _ => rfl
  show jx hS hST v k ∈ (unitaryLevelFactors hS hinj hw hcp).lev ⊥ ↔ _
  constructor
  · intro h
    have := mem_levelFullAtPrime.1 (Subgroup.mem_subgroupOf.1 h.1) v.1
    rwa [show unitaryLocalComponent v.1 (jx hS hST v k).1 = k from hj.self k, level_eq_integralGL_of_not_mem hS (splitPlace_not_mem hST v)] at this
  · intro hk
    refine ⟨Subgroup.mem_subgroupOf.2 (mem_levelFullAtPrime.2 fun u => ?_),
      Subgroup.mem_bot.2 (funext fun i => hj.other _ _ (ne1 hwT v i) (ne2 hcl hwT v i))⟩
    show unitaryLocalComponent u (jl v.1 k) ∈ _
    by_cases h1 : u = v.1
    · subst h1; rw [hj.self, level_eq_integralGL_of_not_mem hS (splitPlace_not_mem hST v)]; exact hk
    by_cases h2 : u = cP v.1
    · subst h2; rw [level_eq_integralGL_of_not_mem hS (conjPlace_not_mem hS (splitPlace_not_mem hST v))]
      exact WeightedShifting.LocalUnitaryEmbedding.int_gen v.1 (cP v.1) (cc _) _ hj k hk
    · rw [hj.other _ u h1 h2]; exact one_mem _

end sys

end AuxiliaryPlacesGeneralLinearData
end UnitaryCusps
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (HyperspecialFactorData GQ MaximalCompactAtQ opS IsSys)
open ArithmeticGroupCohomology (Level dbl)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace AuxiliaryPlacesGeneralLinearData

section sys
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {S S₀ : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  (hS : AutomorphicCohomology.LevelShape l S₀ S Jt) {w : Fin q → Pl L} (hinj : Function.Injective w) (hw : ∀ i, w i ∉ S)
  (hcp : ∀ i j, cP (w i) ≠ w j) {T : Finset (Pl L)} (hST : S ⊆ T) (hcl : ∀ u ∈ T, cP u ∈ T) (hwT : ∀ i, w i ∈ T)

def xU (x : UnitaryTraceFormula.Ix (2 * Rank.r) T) : Multiset (Classicality.hU l S Jt) := opY (jx hS hST x.1) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)

include hcl hwT in
theorem exists_heckeSystem_unitary (A : Type) [CommRing A] :
    ∃ a : (Level.triv A ((unitaryLevelFactors hS hinj hw hcp).lev ⊥)).Act (MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) T) A), IsSys a (xU hS hST) := by
  have fc := fcU hS hinj hw hcp hST hcl hwT
  have rs := rsU hS hinj hw hcp hST hcl hwT A
  have td := fun (u : Pl L) (k : ℕ) => WeightedShifting.PlaceHeckeIdeal.minusculeDiagonal_apply_of_ne (N := 2 * Rank.r) u k
  have pl := fun (v : SpT T) δ δ' hd hd' =>
    WeightedShifting.PlaceHeckeIdeal.place (Level.triv A ((unitaryLevelFactors hS hinj hw hcp).lev ⊥)) v.1 (jx hS hST v) (fc v) (rs v) δ δ' hd hd'
  have key : ∀ x y : UnitaryTraceFormula.Ix (2 * Rank.r) T, y.1.1 = cP x.1.1 →
      dbl A (jx hS hST x.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 _) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2) *
        dbl A (jx hS hST y.1) (SymplecticTransfer.IntegralGLSubgroup y.1.1 _) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2) -
      dbl A (jx hS hST y.1) (SymplecticTransfer.IntegralGLSubgroup y.1.1 _) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2) *
        dbl A (jx hS hST x.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 _) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2) ∈
        (Level.triv A ((unitaryLevelFactors hS hinj hw hcp).lev ⊥)).ideal := by
    rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨u', hu'⟩, k⟩ h
    simp only at h
    subst h
    exact doubleCoset_conjPlace_commutator_mem_ideal _ u (jl u) (jl (cP u)) (isLocUU_jl hu.2) (isLocUU_jl hu'.2) (jx hS hST ⟨u, hu⟩) (jx hS hST ⟨cP u, hu'⟩)
      (fun g => Subtype.ext (WeightedShifting.UnitaryDistantCommutation.phi_eq u (jl u) (jl (cP u)) (isLocUU_jl hu.2) (isLocUU_jl hu'.2) g).symm)
      (fc ⟨u, hu⟩) (rs ⟨u, hu⟩) _ _ (td _ _) (WeightedShifting.PlaceHeckeIdeal.tk_inv_apply_eq_zero_of_ne _ _) (td _ _)
  refine NormFunctor.LevelIdealCriterion.sysOf_mem _ (fun x => ?_) fun x y => ?_
  · rw [xU, sum_imageCosetReps_eq_doubleCoset A _ _ (td _ _)]
    exact (pl x.1 _ _ (td _ _) (td _ 0)).1
  · rw [xU, xU, sum_imageCosetReps_eq_doubleCoset A _ _ (td _ _), sum_imageCosetReps_eq_doubleCoset A _ _ (td _ _)]
    by_cases e : x.1 = y.1
    · obtain ⟨v, i⟩ := x
      obtain ⟨v', k⟩ := y
      simp only at e
      subst e
      exact (pl v _ _ (td _ _) (td _ _)).2
    by_cases e2 : y.1.1 = cP x.1.1
    · exact key x y e2
    by_cases e3 : x.1.1 = cP y.1.1
    · have := neg_mem (key y x e3)
      rwa [neg_sub] at this
    · have e1 : y.1.1 ≠ x.1.1 := fun h => e (Subtype.ext h.symm)
      rw [WeightedShifting.LocalHeckeOperators.dbl_map _ _ _ (WeightedShifting.LocalHeckeOperators.orb_fin x.1.1 _ (td _ _)), WeightedShifting.LocalHeckeOperators.dbl_map _ _ _ (WeightedShifting.LocalHeckeOperators.orb_fin y.1.1 _ (td _ _)),
        WeightedShifting.PlaceHeckeIdeal.mapDomain_mul_mapDomain_comm₂ _ _ (fun a b => Subtype.ext (WeightedShifting.UnitaryDistantCommutation.comm_far x.1.1 y.1.1 (jl x.1.1) (jl y.1.1)
          (isLocUU_jl x.1.2.2) (isLocUU_jl y.1.2.2) e1 e2 a b).eq), sub_self]
      exact zero_mem _

theorem exists_eq_of_mem_imageCosetReps {𝒢 : Type} [Group 𝒢] {N : ℕ} {v : Pl L} {j : GL (Fin N) (Fv L v) →* 𝒢} {δ : GL (Fin N) (Fv L v)} {y : 𝒢}
    (hy : y ∈ opY j δ) : ∃ c, y = j c := by
  unfold opY at hy
  split_ifs at hy with h
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨_, rfl⟩
  · simp at hy
end sys

end AuxiliaryPlacesGeneralLinearData
end UnitaryCusps
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (HyperspecialFactorData GQ MaximalCompactAtQ opS IsSys)
open ArithmeticGroupCohomology (Level dbl)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace AuxiliaryPlacesGeneralLinearData

section q
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U}
  {S S₀ : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} (hS : AutomorphicCohomology.LevelShape l S₀ S Jt)
  (hw : ∀ n, Function.Injective (Λ.w n) ∧ ∀ i, Λ.w n i ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j)
  {Sn : ℕ → Finset (Pl L)} (hSn : ∀ n, S ⊆ Sn n ∧ (∀ w ∈ Sn n, cP w ∈ Sn n) ∧ ∀ i, Λ.w n i ∈ Sn n)

def qU : Classicality.GlobalLevelData Λ (2 * Rank.r) (Classicality.hU l S Jt) where
  K := (Classicality.levelFullAtPrime l Jt).subgroupOf _
  D n := unitaryLevelFactors hS (hw n).1 (fun i => ((hw n).2 i).1) (fun i j => ((hw n).2 i).2 j)
  I n := UnitaryTraceFormula.Ix (2 * Rank.r) (Sn n)
  X n := xU hS (hSn n).1
  away n x y hy := by
    obtain ⟨c, rfl⟩ := exists_eq_of_mem_imageCosetReps hy
    exact funext fun i => (isLocUU_jl x.1.2.2).other c _ (ne1 (hSn n).2.2 x.1 i) (ne2 (hSn n).2.1 (hSn n).2.2 x.1 i)
  sys n A _ := exists_heckeSystem_unitary hS (hw n).1 _ _ (hSn n).1 (hSn n).2.1 (hSn n).2.2 A

theorem uuD : Classicality.UnitaryGlobalData (qU hS hw hSn) fun n x => (x.1.1, (x.2 : ℕ)) where
  K := rfl
  proj n g i := rfl
  emb n g w' h := component_unitaryEmbedding_eq_one l Jt (hw n).1 (fun i => ((hw n).2 i).2 i) (fun i => ((hw n).2 i).1)
    (fun i => conjPlace_not_mem hS ((hw n).2 i).1) (fun i j => ((hw n).2 i).2 j) h g
  inj n := (hw n).1
  off n i := (hw n).2 i
  ops n x := ⟨splitPlace_not_mem (hSn n).1 x.1, fun a => ⟨(ne1 (hSn n).2.2 x.1 a).symm, fun e => x.1.2.1 (by
      rw [show x.1.1 = cP (Λ.w n a) from e]; exact (hSn n).2.1 _ ((hSn n).2.2 a))⟩,
    Nat.lt_succ_iff.1 x.2.2, (Classicality.hU l S Jt).subtype.comp (jx hS (hSn n).1 x.1),
    ⟨fun g => (isLocUU_jl x.1.2.2).self g, fun g u h1 h2 => (isLocUU_jl x.1.2.2).other g u h1 h2⟩, by
      show opS ℤ ((opY (jx hS (hSn n).1 x.1) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)).map Subtype.val) - _ ∈ _
      rw [imageCosetReps_map_val, sum_imageCosetReps_eq_doubleCoset ℤ _ _ (WeightedShifting.PlaceHeckeIdeal.minusculeDiagonal_apply_of_ne _ _), sub_self]
      exact zero_mem _⟩

include hS hw hSn in
theorem exU : ∃ (𝒬 : Classicality.GlobalLevelData Λ (2 * Rank.r) (Classicality.hU l S Jt)) (e : ∀ n, 𝒬.I n ≃ UnitaryTraceFormula.Ix (2 * Rank.r) (Sn n)),
    Classicality.UnitaryGlobalData 𝒬 fun n i => ((e n i).1.1, (e n i).2) :=
  ⟨qU hS hw hSn, fun n => Equiv.refl _, uuD hS hw hSn⟩
end q

end AuxiliaryPlacesGeneralLinearData
end UnitaryCusps
end
end
section

set_option linter.unusedVariables false
namespace UnitaryCusps

theorem qglEx : Classicality.T.AuxiliaryLevelDataExists := by
  refine ⟨fun L _ _ m l q _ U Λ J S hG hw => ⟨fun Sn hSn => AuxiliaryPlacesGeneralLinearData.exG hG hw hSn,
    fun 𝒬 ix _ => AuxiliaryPlacesGeneralLinearData.tame_free 𝒬 (AuxiliaryPlacesGeneralLinearData.free_G L m), AuxiliaryPlacesGeneralLinearData.comm_G L m, fun hs => AuxiliaryPlacesGeneralLinearData.isDbl Λ hs⟩, ?_⟩
  intro _ L _ _ l q _ U Λ Jt S S₀ hS hw
  exact ⟨fun Sn hSn => AuxiliaryPlacesGeneralLinearData.exU hS hw hSn,
    fun 𝒬 ix _ => ⟨AuxiliaryPlacesGeneralLinearData.tame_free 𝒬 (AuxiliaryPlacesGeneralLinearData.free_U _), AuxiliaryPlacesGeneralLinearData.tame_free 𝒬 (AuxiliaryPlacesGeneralLinearData.free_o _)⟩, AuxiliaryPlacesGeneralLinearData.comm_U _, AuxiliaryPlacesGeneralLinearData.comm_o _⟩

end UnitaryCusps
end
