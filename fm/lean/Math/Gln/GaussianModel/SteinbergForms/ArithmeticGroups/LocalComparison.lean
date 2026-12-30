import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.UnramifiedCharacters

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

variable [Datum] {v : Place F}

@[fun_prop] theorem continuous_agree : Continuous agree := IsModuleTopology.continuous_of_linearMap agree.toLinearMap
@[fun_prop] theorem continuous_agree_symm : Continuous agree.symm := IsModuleTopology.continuous_of_linearMap agree.symm.toLinearMap

@[simp] theorem reducedCharpoly_localComparison (x) : reducedCharpoly (agree x) = reducedCharpoly x := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices D' Scal
  apply Polynomial.map_injective φ i
  rw [← charpoly_eq_map_reducedCharpoly ρ φ h, ← charpoly_eq_map_reducedCharpoly (ρ.comp (agree : _ →+* Addr)) φ (by simpa) x, RingHom.comp_apply, RingHom.coe_coe]

@[simp] theorem reducedTrace_localComparison (x) : trd (agree x) = trd x := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices D' Scal
  exact i ((trace_eq_reducedTrace₂ ρ φ h _).symm.trans (trace_eq_reducedTrace₂ (ρ.comp (agree : _ →+* Addr)) φ (by simpa) x))

@[simp] theorem reducedNorm_localComparison (x) : reducedNorm₂ (agree x) = reducedNorm₂ x := by rw [reducedNorm_apply₂, reducedCharpoly_localComparison, reducedNorm_apply₂]
@[simp] theorem reducedNorm_eq_algebraMap_reducedNorm (x) : reducedNorm₂ (otherAlgebraAddr x) = algebraMap F _ (baseReducedNorm x) := by rw [otherAlgebraAddr_apply, reducedNorm_localComparison, reducedNorm_of₂]
@[simp] theorem reducedTrace_eq_algebraMap_reducedTrace (x) : trd (otherAlgebraAddr x) = algebraMap F _ (baseReducedTrace x) := by rw [otherAlgebraAddr_apply, reducedTrace_localComparison, reducedTrace_of₂]

theorem ramified_D (h : (ℓ : 𝓞 F) ∈ v.asIdeal) : Ramified D v := .of (Datum.norm_param v h)

theorem ramified_D' (k : v ∉ lams) (h : (ℓ : 𝓞 F) ∈ v.asIdeal) : Ramified D' v := (split_or_ramified D' v).resolve_left fun ⟨ρ⟩ => by
  let s := Split.ofAlgEquiv k ρ
  obtain ⟨x, e⟩ := agree.surjective (s.single (.diagonal (Pi.single 0 1)))
  have := (ramified_D h).eq_zero (x := Addr.fin v k x) <| by
    rw [Addr.reducedNorm_finiteComponent, ← reducedNorm_localComparison, e, ← Split.ofAlgEquiv_val k ρ, ← s.det_mat, s.mat_single, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (Pi.single_eq_of_ne one_ne_zero _)
  have := congrArg (fun y => s.mat (agree (Addr.single v k y))) this
  simp only [Addr.single_fin, map_smul, e, s.mat_smul, s.mat_single, map_zero] at this
  simpa [s] using congrFun₂ this 0 0

theorem isCompact_reducedNorm_eq_one (k : v ∉ lams) (h : (ℓ : 𝓞 F) ∈ v.asIdeal) : IsCompact {x : Alg D' (v.adicCompletion F) | reducedNorm₂ x = 1} :=
  (ramified_D' k h).isCompact_reducedNorm_eq_one

def Full.addr : Full D →+* Addr := (agree : _ →+* Addr).comp (Alg.map (FullAdeleRing.away lams))

theorem Full.addr_apply (x) : addr x = agree (Alg.map (FullAdeleRing.away lams) x) := rfl
@[simp] theorem Full.addr_of (x) : addr (Alg.of _ x) = otherAlgebraAddr x := congrArg agree (Alg.map_of ..)
@[simp] theorem Full.reducedNorm_eq_away_reducedNorm (x) : reducedNorm₂ (addr x) = FullAdeleRing.away lams (reducedNorm₂ x) := by rw [addr_apply, reducedNorm_localComparison, reducedNorm_map₃]
@[simp] theorem Full.addr_smul (r : FullAdeleRing) (x) : addr (r • x) = FullAdeleRing.away lams r • addr x := by simp [addr_apply]
@[fun_prop] theorem Full.continuous_addr : Continuous addr := continuous_agree.comp (Alg.continuous_map (Away.continuous_restrict _))
theorem Full.addr_surjective : Surjective addr := agree.surjective.comp (Alg.map_surjective (Away.restrict_surjective _))

def Full.toG : NormOneGroup D FullAdeleRing →* G := ((Units.map addr.toMonoidHom).comp (NormOneGroup D FullAdeleRing).subtype).codRestrict _ fun _ => mem_G.2 (by simp)

@[simp] theorem Full.val_toG (g) : (toG g).1.1 = addr g.1.1 := rfl

@[fun_prop] theorem Full.continuous_toG : Continuous toG :=
  continuous_induced_rng.2 ((Units.continuous_map (f := addr.toMonoidHom) continuous_addr).comp continuous_subtype_val)

theorem Full.toG_surjective : Surjective toG := fun g => by
  obtain ⟨x, e⟩ := addr_surjective g.1.1
  let r : FullAdeleRing := Away.proj ∅ (Away.adele (1 : Scal))
  have a : addr (r • (x - 1) + 1) = g.1.1 := by simp [r, e]
  have b := congrArg reducedNorm₂ a
  rw [reducedNorm_eq_away_reducedNorm, G.reducedNorm₂] at b
  have : reducedNorm₂ (r • (x - 1) + 1) = 1 := Scal.ext (by simpa using congrArg Away.inf b) fun v _ => by
    by_cases h : v ∈ lams
    · simp [← Addr.reducedNorm_finiteComponent, r, Away.ev_adele h]
    · simpa using congrArg (Away.fin v h) b
  exact ⟨⟨(isUnit_reducedNorm₂.1 (this ▸ isUnit_one)).unit, mem_G.2 this⟩, NormOneGroup.ext a⟩

namespace SplitPrime

variable {p : ℕ} [Fact p.Prime] (P : SplitPrime D p)

theorem ell_notMem : (ℓ : 𝓞 F) ∉ P.place.asIdeal := fun h => by
  have a := P.isAt_split (Finset.notMem_empty _)
  have := (ramified_D h).eq_zero (x := Addr.fin _ a.notMem (P.full.single (.diagonal (Pi.single 0 1)))) <| by
    rw [Addr.reducedNorm_finiteComponent, ← a.val_eq_zero, ← Split.det_mat, Split.mat_single, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (Pi.single_eq_of_ne one_ne_zero _)
  simpa using congrFun₂ (a.mat_eq_iff.2 (this.trans (map_zero _).symm)) 0 0

theorem notMem_excludedPlaces : P.place ∉ lams := fun h => P.ell_notMem <| by
  obtain ⟨i, e⟩ := mem_places_iff_exists_index.1 h
  rw [← e, ← norm_int_lt_iff, ← norm_embL]; simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast] using Padic.norm_p_lt_one

def onX : Split D' Scal ℚ_[p] where
  val := (P.split P.notMem_excludedPlaces).val
  mat := (P.split P.notMem_excludedPlaces).mat.comp (agree.symm : Addr →+* _)
  single := (agree : _ →+* Addr).toNonUnitalRingHom.comp (P.split P.notMem_excludedPlaces).single
  idem := (P.split P.notMem_excludedPlaces).idem
  mat_algebraMap := by simp
  mat_single a := (congrArg (P.split P.notMem_excludedPlaces).mat (agree.symm_apply_apply _)).trans (Split.mat_single _ a)
  single_mat x := show agree ((P.split P.notMem_excludedPlaces).single ((P.split P.notMem_excludedPlaces).mat (agree.symm x))) = _ by simp [Split.single_mat]
  continuous_mat := (Split.continuous_mat _).comp continuous_agree_symm
  continuous_single := continuous_agree.comp (Split.continuous_single _)

theorem isAt_onX : P.onX.IsAt P.place := P.isAt_split _
@[simp] theorem onX_otherAlgebraAddr (d) : P.onX.mat (otherAlgebraAddr d) = P.mat d := by simp [onX, otherAlgebraAddr_apply]

@[simp] theorem onX_addr (x) : P.onX.mat (Full.addr x) = P.full.mat x := by
  induction x using Alg.induction with
  | add => simp [*]
  | smul => simp only [Full.addr_smul, Split.mat_smul, Full.addr_of, onX_otherAlgebraAddr, split_of]; simp only [onX, split_val, Away.fin_restrict]

end SplitPrime

end SteinbergForms
