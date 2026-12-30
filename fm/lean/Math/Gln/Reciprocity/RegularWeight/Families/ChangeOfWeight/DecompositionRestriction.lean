import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.FirstLifting
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.NilpotentEvaluation
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PowerSeriesQuotients
import Mathlib.LinearAlgebra.TensorProduct.Pi
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
namespace BlockRestrictionGalois
variable {l : ℕ} [Fact l.Prime]

theorem resEq (j : Qb →+* Ql l) (g : G) (γ : PadicHodge.Γ l) (h : ∀ x, j (g x) = γ (j x)) : PadicHodge.res j γ = g :=
  AlgEquiv.ext fun x => j.injective ((PadicHodge.res_spec j γ x).trans (h x).symm)

theorem res_comp_involution_eq_conj (j j' : Qb →+* Ql l) (cx : G) (hc : cx * cx = 1) (hj : ∀ x, j' x = j (cx x)) (γ : PadicHodge.Γ l) :
    PadicHodge.res j' γ = cx * PadicHodge.res j γ * cx := by
  refine resEq j' _ γ fun x => ?_
  have hcc : ∀ y, cx (cx y) = y := fun y => by
    have := DFunLike.congr_fun hc y
    simpa using this
  rw [hj, hj, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hcc, PadicHodge.res_spec]

theorem galLe {F L : Fld} (hFL : F ≤ L) {g : G} (hg : g ∈ Gal L) : g ∈ Gal F := by
  simp only [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun y hy => hg y (hFL hy)

end BlockRestrictionGalois
end ChangeOfWeight
end
end
section

open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace PartialWeightSums

theorem partialSum_add {m : ℕ} (u v : Fin m → ℤ) (i : ℕ) :
    PeriodModule.partialWeightSum (fun a => u a + v a) i = PeriodModule.partialWeightSum u i + PeriodModule.partialWeightSum v i := by
  unfold PeriodModule.partialWeightSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem partialSum_rev {m : ℕ} (u : Fin m → ℤ) (i : ℕ) :
    PeriodModule.partialWeightSum (fun a : Fin m => u a.rev) i = ∑ k, u k - ∑ k : Fin m, if k.val < m - i then u k else 0 := by
  unfold PeriodModule.partialWeightSum
  have h1 : (∑ l : Fin m, if l.val < i then u l.rev else 0) =
      ∑ l : Fin m, if (l.rev).val < i then u l.rev.rev else 0 :=
    (Fintype.sum_equiv Fin.revPerm _ _ (fun l => by simp)).symm
  rw [h1]
  have h2 : ∑ k, u k = ∑ k : Fin m, ((if (k.rev).val < i then u k.rev.rev else 0) +
      if k.val < m - i then u k else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.isLt
    simp only [Fin.rev_rev, Fin.val_rev]
    by_cases h : k.val < m - i
    · rw [if_neg (by omega), if_pos h]; simp
    · rw [if_pos (by omega), if_neg h]; simp
  rw [h2, Finset.sum_add_distrib]
  ring

theorem firstLe {m : ℕ} (w lam : Fin m → ℤ) (h : PhiModuleTheory.O.DomLe w lam) (n : ℕ) (hn : n ≤ m) :
    (∑ k : Fin m, if k.val < n then w k else 0) ≤ ∑ k : Fin m, if k.val < n then lam k else 0 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · have h3 := h.2 ⟨n - 1, by omega⟩
    rw [Finset.sum_filter, Finset.sum_filter] at h3
    have e : ∀ (f : Fin m → ℤ), (∑ k : Fin m, if k ≤ (⟨n - 1, by omega⟩ : Fin m) then f k else 0) =
        ∑ k : Fin m, if k.val < n then f k else 0 := by
      intro f
      refine Finset.sum_congr rfl fun k _ => ?_
      have : k ≤ (⟨n - 1, by omega⟩ : Fin m) ↔ k.val < n := by
        rw [Fin.le_def]; simp only; omega
      simp only [this]
    rw [e, e] at h3
    exact h3

theorem part1 {m : ℕ} (lam w : Fin m → ℤ) (h : PhiModuleTheory.O.DomLe w lam) (i : ℕ) :
    PeriodModule.partialWeightSum (fun a : Fin m => lam a.rev + a.val) i ≤ PeriodModule.partialWeightSum (fun a : Fin m => w a.rev + a.val) i := by
  rw [partialSum_add (fun a : Fin m => lam a.rev), partialSum_add (fun a : Fin m => w a.rev), partialSum_rev, partialSum_rev, h.1]
  have := firstLe w lam h (m - i) (Nat.sub_le m i)
  linarith

end PartialWeightSums
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing IsLocalRing
open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight

theorem galLocHolds : ChangeOfWeight.T.GalLoc := by
  intro l _ E L _ O' LB LA pa κa Dc D cx Pd C Gl q k U Z ψ hD hZ hcx v
  have hcF : cx ∈ Gal D.F := PolarisedDeformation.hf.tr_conj hD.cm.tr hcx
  have hcL : cx ∉ Gal D.L := hD.cm.cx cx hcx
  have hcc : cx * cx = 1 := PolarisedDeformation.hf.conj_sq hcx
  obtain ⟨⟨a12, a21, -⟩, hm⟩ := hZ.gz (Sum.inl (Gl.PT v))
  have hdec : ∀ γ ∈ Pd.H v, PadicHodge.res (Pd.j v) γ ∈ Gal D.L ∧
      PadicHodge.res (Pd.j v) γ ∈ dgp D.F D.T D.c (Sum.inl (Gl.PT v)) := by
    intro γ hγ
    have hh : PadicHodge.res (Pd.j v) γ ∈ AutomorphyLiftingStatement.loc Pd.k (Pd.P v) := hγ
    rw [Gl.hk, Gl.hP] at hh
    have hhL : PadicHodge.res (Pd.j v) γ ∈ Gal D.L := by rw [Gl.hL]; exact (Subgroup.mem_inf.1 hh).2
    refine ⟨hhL, ?_⟩
    show PadicHodge.res (Pd.j v) γ ∈ AutomorphyLiftingStatement.loc D.F (Gl.PT v).1
    exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hh).1, BlockRestrictionGalois.galLe hD.cm.le hhL⟩
  cases hb : Gl.b v with
  | true =>
    have hu := BlockRestrictionGalois.detUnit (Z.α (Sum.inl (Gl.PT v))).toBlocks₁₁ fun i j => by
      have := hm (Sum.inl i) (Sum.inl j)
      convert this using 1
      simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    have h1 := Matrix.mul_nonsing_inv _ hu
    have h2 := Matrix.nonsing_inv_mul _ hu
    obtain ⟨β, hβ⟩ := BlockRestrictionGalois.unitsMap ψ _ _ h2 h1
    refine ⟨β, fun γ hγ => ?_⟩
    have hjj : Gl.jj v = Pd.j v := RingHom.ext fun x => by rw [Gl.hj]; simp [hb]
    rw [hjj, Gl.hρ, if_pos hb, hβ]
    have key := congrArg (fun M => Matrix.map M ψ)
      (BlockRestrictionGalois.core11 _ _ _ _ h1 h2 a12 a21 (hZ.cls (Sum.inl (Gl.PT v)) _ (hdec γ hγ).2))
    simp only [BlockRestrictionGalois.mapMul] at key
    exact key
  | false =>
    have hu := BlockRestrictionGalois.detUnit (Z.α (Sum.inl (Gl.PT v))).toBlocks₂₂ fun i j => by
      have := hm (Sum.inr i) (Sum.inr j)
      convert this using 1
      simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    have h1 := Matrix.mul_nonsing_inv _ hu
    have h2 := Matrix.nonsing_inv_mul _ hu
    obtain ⟨c11, c22⟩ := hZ.od (fun _ => cx) (fun _ => hcF) (fun _ => hcL)
    have hCC : Z.r (fun _ => cx) * Z.r (fun _ => cx) = 1 := by
      rw [← hZ.mul _ _ (fun _ => hcF) (fun _ => hcF)]
      show Z.r (fun _ => cx * cx) = 1
      rw [hcc]; exact hZ.one
    obtain ⟨i1, i2⟩ := BlockRestrictionGalois.sndInv _ _ _ h1 h2 c11 c22 hCC
    obtain ⟨β, hβ⟩ := BlockRestrictionGalois.unitsMap ψ _ _ i1 i2
    refine ⟨β, fun γ hγ => ?_⟩
    have hres : PadicHodge.res (Gl.jj v) γ = cx * PadicHodge.res (Pd.j v) γ * cx :=
      BlockRestrictionGalois.res_comp_involution_eq_conj (Pd.j v) (Gl.jj v) cx hcc (fun x => by rw [Gl.hj]; simp [hb]) γ
    have hhL := (hdec γ hγ).1
    have hhF := BlockRestrictionGalois.galLe hD.cm.le hhL
    have hm1 : Z.r (fun _ => cx * PadicHodge.res (Pd.j v) γ * cx) =
        Z.r (fun _ => cx) * Z.r (fun _ => PadicHodge.res (Pd.j v) γ) * Z.r (fun _ => cx) := by
      have e1 := hZ.mul (fun _ => cx * PadicHodge.res (Pd.j v) γ) (fun _ => cx) (fun _ => mul_mem hcF hhF) (fun _ => hcF)
      have e2 := hZ.mul (fun _ => cx) (fun _ => PadicHodge.res (Pd.j v) γ) (fun _ => hcF) (fun _ => hhF)
      exact e1.trans (by rw [← e2]; rfl)
    obtain ⟨y12, -⟩ := hZ.ev (fun _ => PadicHodge.res (Pd.j v) γ) (fun _ => hhL)
    rw [hres, hm1, Gl.hρ, if_neg (by simp [hb]), hβ]
    have key := congrArg (fun M => Matrix.map M ψ)
      (BlockRestrictionGalois.coreSnd _ _ _ _ _ h1 h2 a12 a21 (hZ.cls (Sum.inl (Gl.PT v)) _ (hdec γ hγ).2) c11 c22 hCC y12)
    simp only [BlockRestrictionGalois.mapMul] at key ⊢
    exact key

end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

namespace ChangeOfWeight.OrbitIndexDimension
noncomputable section
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem sum_pair {V T : Type} [Fintype V] [Fintype T] (e : V ≃ T × Bool) (f : T → ℕ) :
    ∑ v, f (e v).1 = ∑ t, 2 * f t := by
  rw [Fintype.sum_equiv e (fun v => f (e v).1) (fun x => f x.1) (fun v => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool]; ring

theorem stepDim_of (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r)
    (hind : ∀ v, PadicHodge.Ind ((@PatchingLocalRings.WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).j v)
      ((@PatchingLocalRings.WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).P v))
    (heV : ∀ v, PlaceGaloisData.PT (@PatchingLocalRings.WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v =
      (@PatchingLocalRings.WeightChangeBaseData.eV I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b v).1.1) :
    PeriodModule.stepDim l I.D (@PatchingLocalRings.WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) = I.D.dim I.dp := by
  let _ := I.rk
  unfold PeriodModule.stepDim
  congr 1
  rw [I.top.tangentBound_eq, NormFunctor.NumericalInequalityLimitClosure.card_Omg_false_eq_two_mul_sq]
  have hV : Fintype.card b.Pd.V = 2 * Nat.card I.D.PlacesAboveResidueChar₂ := by
    rw [Fintype.card_congr b.eV, Fintype.card_prod, Fintype.card_bool, Nat.card_eq_fintype_card]; ring
  have hS : ∀ v, (b.Pd.H v).index = PerfectRingCohomology.deg l L ((b.eV v).1.1.1) := by
    intro v
    have e1 : b.Pd.P v = (b.eV v).1.1.1 := (b.Gl.hP v).trans (congrArg Subtype.val (heV v))
    show (PadicHodge.localGaloisComap (b.Pd.j v) b.Pd.k (b.Pd.P v)).index = _
    rw [OrbitIndexDimension.index_localSubgroup_eq_deg _ (hind v), b.Gl.hk, e1]
  simp only [hS]
  rw [sum_pair b.eV (fun P => PerfectRingCohomology.deg l L P.1.1 * (n₀ * mC * (n₀ * mC - 1) / 2)), hV]
  show 2 * Nat.card I.D.PlacesAboveResidueChar₂ * (n₀ * mC) ^ 2 + _ = 2 * (n₀ * mC) ^ 2 * Nat.card I.D.PlacesAboveResidueChar₂ + _
  ring

end
end ChangeOfWeight.OrbitIndexDimension
end
section

open MvPowerSeries MvPowerSeries.WithPiTopology ChangeOfWeight.ShiftedPointRestriction ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace ChangeOfWeight
namespace BallPointValues

def bv {O : Type} [Zero O] (q r : ℕ) (c : Fin r → O) : Fin (q + r + 1) → O :=
  Fin.lastCases 0 (Fin.addCases (fun _ => 0) c)

theorem bv_eta_index_eq_zero {O : Type} [Zero O] (q r : ℕ) (c : Fin r → O) (i : Fin q) : bv q r c (iη q r i) = 0 := by
  simp [bv, iη]

theorem bv_sigma_index {O : Type} [Zero O] (q r : ℕ) (c : Fin r → O) (i : Fin r) : bv q r c (iσ q r i) = c i := by
  rw [bv, iσ, Fin.lastCases_castSucc, Fin.addCases_right]

theorem bv_y_index_eq_zero {O : Type} [Zero O] (q r : ℕ) (c : Fin r → O) : bv q r c (iy q r) = 0 := by
  simp [bv, iy]

def vS (q r : ℕ) : Finset (Fin (q + r + 1)) := Finset.univ.image (iσ q r) ∪ {iy q r}

theorem span_eq_span_X_sub_C_sup_span_X {O : Type} [CommRing O] (q r : ℕ) (c : Fin r → O) :
    Ideal.span ((fun s => (X s : MvPowerSeries (Fin (q + r + 1)) O) - C (bv q r c s)) '' (vS q r : Set _)) =
      Ideal.span (Set.range fun i => (X (iσ q r i) : MvPowerSeries (Fin (q + r + 1)) O) - C (c i)) ⊔
        Ideal.span {(X (iy q r) : MvPowerSeries (Fin (q + r + 1)) O)} := by
  rw [← Ideal.span_union]
  congr 1
  simp only [vS, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_singleton,
    Set.image_union, Set.image_singleton, bv_y_index_eq_zero, map_zero, sub_zero, ← Set.range_comp]
  congr 2
  funext i
  simp [bv_sigma_index]

section top
variable {O : Type} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O]

theorem hbv (q r : ℕ) (c : Fin r → O) (hc : ∀ i, IsTopologicallyNilpotent (c i)) (s : Fin (q + r + 1)) :
    IsTopologicallyNilpotent (bv q r c s) := by
  induction s using Fin.lastCases with
  | last => simpa [bv] using IsTopologicallyNilpotent.zero
  | cast t =>
    induction t using Fin.addCases with
    | left i => simpa [bv] using IsTopologicallyNilpotent.zero
    | right i => rw [bv, Fin.lastCases_castSucc, Fin.addCases_right]; exact hc i

theorem isTopologicallyNilpotent_neg_values (q r : ℕ) (c : Fin r → O) (hc : ∀ i, IsTopologicallyNilpotent (c i)) (s : Fin (q + r + 1)) :
    IsTopologicallyNilpotent ((-bv q r c) s) := by
  rw [Pi.neg_apply, neg_eq_neg_one_mul]
  exact (hbv q r c hc s).mul_left (-1)

end top
end BallPointValues
end ChangeOfWeight
end
end
section

open MvPowerSeries MvPowerSeries.WithPiTopology ChangeOfWeight.ShiftedPointRestriction ChangeOfWeight.PatchingLocalRings

set_option linter.unusedSectionVars false
noncomputable section
namespace ChangeOfWeight
namespace BallPointValues

section top
variable {O : Type} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O]

theorem setVarsZero_univ {σ : Type} [Fintype σ] [DecidableEq σ] (g : MvPowerSeries σ O) :
    setVariablesZero Finset.univ g = C (constantCoeff g) := by
  classical
  ext m
  rw [coeff_setVariablesZero, coeff_C]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos (exponentVanishesOn_zero _), if_pos rfl, coeff_zero_eq_constantCoeff_apply]
  · rw [if_neg hm, if_neg]
    intro h
    exact hm (Finsupp.ext fun s => h s (Finset.mem_univ s))

def fE (q r : ℕ) (c : Fin r → O) (hc : ∀ i, IsTopologicallyNilpotent (c i)) :
    MvPowerSeries (Fin (q + r + 1)) O →+* O :=
  constantCoeff.comp (evalVariablesAt Finset.univ (bv q r c) (hbv q r c hc))

variable (q r : ℕ) (c : Fin r → O) (hc : ∀ i, IsTopologicallyNilpotent (c i))

theorem fE_X_eq_bv (s : Fin (q + r + 1)) : fE q r c hc (X s) = bv q r c s := by
  simp [fE, evalVariablesAt_X _ _ _ (fun s h => absurd (Finset.mem_univ s) h)]

theorem fE_C_eq_self (o : O) : fE q r c hc (C o) = o := by
  simp [fE, evalVariablesAt_C]

theorem evalV_univ_eq_C (g : MvPowerSeries (Fin (q + r + 1)) O) :
    evalVariablesAt Finset.univ (bv q r c) (hbv q r c hc) g = C (fE q r c hc g) := by
  change setVariablesZero _ (shift _ _ g) = C (constantCoeff (setVariablesZero _ (shift _ _ g)))
  rw [setVarsZero_univ, constantCoeff_C]

theorem ker_fullEval_eq_sup_span : RingHom.ker (fE q r c hc) =
    Ideal.span (Set.range fun i => (X (iσ q r i) : MvPowerSeries (Fin (q + r + 1)) O) - C (c i)) ⊔
      Ideal.span {(X (iy q r) : MvPowerSeries (Fin (q + r + 1)) O)} ⊔
      Ideal.span (Set.range fun i => (X (iη q r i) : MvPowerSeries (Fin (q + r + 1)) O)) := by
  have h1 : RingHom.ker (fE q r c hc) = RingHom.ker (evalVariablesAt Finset.univ (bv q r c) (hbv q r c hc)) := by
    ext g
    simp only [RingHom.mem_ker]
    rw [evalV_univ_eq_C]
    constructor
    · intro h; rw [h, map_zero]
    · intro h
      have := congrArg constantCoeff h
      simpa using this
  rw [h1, ker_evalVariablesAt _ _ _ (isTopologicallyNilpotent_neg_values q r c hc) (fun s h => absurd (Finset.mem_univ s) h), Finset.coe_univ, Set.image_univ]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    induction s using Fin.lastCases with
    | last =>
      show X (iy q r) - C (bv q r c (iy q r)) ∈ _
      rw [bv_y_index_eq_zero, map_zero, sub_zero]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl))
    | cast t =>
      induction t using Fin.addCases with
      | left i =>
        show X (iη q r i) - C (bv q r c (iη q r i)) ∈ _
        rw [bv_eta_index_eq_zero, map_zero, sub_zero]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
      | right i =>
        show X (iσ q r i) - C (bv q r c (iσ q r i)) ∈ _
        rw [bv_sigma_index]
        exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
  · refine sup_le (sup_le ?_ ?_) ?_ <;> rw [Ideal.span_le]
    · rintro _ ⟨i, rfl⟩
      have := Ideal.subset_span (α := MvPowerSeries (Fin (q + r + 1)) O)
        (s := Set.range fun s => X s - C (bv q r c s)) ⟨iσ q r i, rfl⟩
      simpa only [bv_sigma_index] using this
    · rintro _ rfl
      have := Ideal.subset_span (α := MvPowerSeries (Fin (q + r + 1)) O)
        (s := Set.range fun s => X s - C (bv q r c s)) ⟨iy q r, rfl⟩
      simpa only [bv_y_index_eq_zero, map_zero, sub_zero] using this
    · rintro _ ⟨i, rfl⟩
      have := Ideal.subset_span (α := MvPowerSeries (Fin (q + r + 1)) O)
        (s := Set.range fun s => X s - C (bv q r c s)) ⟨iη q r i, rfl⟩
      simpa only [bv_eta_index_eq_zero, map_zero, sub_zero] using this

end top
end BallPointValues
end ChangeOfWeight
end
end
section

open MvPowerSeries MvPowerSeries.WithPiTopology ChangeOfWeight.ShiftedPointRestriction ChangeOfWeight.PatchingLocalRings

set_option linter.unusedSectionVars false
noncomputable section
namespace ChangeOfWeight
namespace BallPointValues

theorem eta_ne (q r : ℕ) (i : Fin q) : iη q r i ∉ vS q r := by
  simp only [vS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, not_or,
    not_exists]
  refine ⟨fun j hj => ?_, fun h => ?_⟩
  · have := congrArg Fin.val hj
    simp [iη, iσ] at this
    omega
  · have := congrArg Fin.val h
    simp [iη, iy] at this
    omega

theorem eta_bij (q r : ℕ) :
    Function.Bijective (fun i : Fin q => (⟨iη q r i, eta_ne q r i⟩ : {s // s ∉ vS q r})) := by
  constructor
  · intro i j h
    have := congrArg (fun x : {s // s ∉ vS q r} => (x.1 : Fin (q + r + 1)).val) h
    simp only [iη, Fin.val_castSucc, Fin.val_castAdd] at this
    exact Fin.ext this
  · rintro ⟨s, hs⟩
    have hlt := s.isLt
    by_cases h : s.val < q
    · exact ⟨⟨s.val, h⟩, Subtype.ext (Fin.ext (by simp [iη]))⟩
    · exfalso
      apply hs
      simp only [vS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases h2 : s.val < q + r
      · left
        exact ⟨⟨s.val - q, by omega⟩, Fin.ext (by simp [iσ]; omega)⟩
      · right
        exact Fin.ext (by simp [iy]; omega)

def eη (q r : ℕ) : Fin q ≃ {s // s ∉ vS q r} := Equiv.ofBijective _ (eta_bij q r)

theorem bv_eq_zero_of_not_mem {O : Type} [Zero O] (q r : ℕ) (c : Fin r → O) (s : Fin (q + r + 1)) (hs : s ∉ vS q r) :
    bv q r c s = 0 := by
  obtain ⟨i, hi⟩ := (eta_bij q r).2 ⟨s, hs⟩
  have : s = iη q r i := (congrArg Subtype.val hi).symm
  rw [this, bv_eta_index_eq_zero]

section top
variable {O : Type} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]
  [IsLinearTopology O O] [CompleteSpace O] [T2Space O]
variable (q r : ℕ) (c : Fin r → O) (hc : ∀ i, IsTopologicallyNilpotent (c i))

def gE : MvPowerSeries (Fin (q + r + 1)) O →+* MvPowerSeries (Fin q) O :=
  evalToComplementRingHom (vS q r) (bv q r c) (eη q r) (hbv q r c hc)

theorem gE_eta (i : Fin q) : gE q r c hc (X (iη q r i)) = X i := by
  rw [gE, rho_X, rhoPt, dif_neg (eta_ne q r i)]
  congr 1
  exact (eη q r).symm_apply_apply i

theorem gE_C (o : O) : gE q r c hc (C o) = C o := rho_C _ _ _ _ o

theorem gE_surj : Function.Surjective (gE q r c hc) := rho_surj _ _ _ _

theorem ker_gE : RingHom.ker (gE q r c hc) =
    Ideal.span (Set.range fun i => (X (iσ q r i) : MvPowerSeries (Fin (q + r + 1)) O) - C (c i)) ⊔
      Ideal.span {(X (iy q r) : MvPowerSeries (Fin (q + r + 1)) O)} := by
  rw [gE, ker_rho _ _ _ _ (bv_eq_zero_of_not_mem q r c), ker_evalVariablesAt _ _ _ (isTopologicallyNilpotent_neg_values q r c hc) (bv_eq_zero_of_not_mem q r c), span_eq_span_X_sub_C_sup_span_X]

end top
end BallPointValues
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries ChangeOfWeight.PatchingLocalRings

set_option linter.unusedSectionVars false
noncomputable section
namespace ChangeOfWeight
namespace BallPointValues

def jEta {l : ℕ} [Fact l.Prime] (E : Cf l) (q r : ℕ) : Ideal (PS E (q + r + 1)) :=
  Ideal.span (Set.range fun i : Fin q => (X (iη q r i) : PS E (q + r + 1)))

theorem ideal_eq_span_X_sub_C_sup_span_X {l : ℕ} [Fact l.Prime] {E : Cf l} (q r : ℕ) (sc : OE E) (a : Fin r → ℕ) :
    patchingVariableIdeal q r sc a true = Ideal.span (Set.range fun i => (X (iσ q r i) : PS E (q + r + 1)) - C (sc * (a i : OE E))) ⊔
      Ideal.span {(X (iy q r) : PS E (q + r + 1))} := by
  rw [patchingVariableIdeal, if_pos rfl]

theorem evals {l : ℕ} [Fact l.Prime] {E : Cf l} (q r : ℕ) (sc : OE E) (a : Fin r → ℕ)
    (fd : FiniteDimensional ℚ_[l] E) (hsc : ‖(sc : Ql l)‖ < 1) :
    ∃ (f : PS E (q + r + 1) →ₐ[OE E] OE E) (g : PS E (q + r + 1) →+* PS E q),
      (∀ i, f (X (iη q r i)) = 0) ∧ (∀ i, f (X (iσ q r i)) = sc * (a i : OE E)) ∧ f (X (iy q r)) = 0 ∧
      RingHom.ker f = patchingVariableIdeal q r sc a true ⊔ jEta E q r ∧
      Function.Surjective g ∧ RingHom.ker g = patchingVariableIdeal q r sc a true ∧ (∀ i, g (X (iη q r i)) = X i) := by
  have := integers_completeSpace E fd
  have := integers_isLinearTopology E
  let c : Fin r → OE E := fun i => sc * (a i : OE E)
  have hc : ∀ i, IsTopologicallyNilpotent (c i) := fun i => isTopologicallyNilpotent_of_norm_lt_one E (by
    simp only [c, Subring.coe_mul, norm_mul]
    calc ‖(sc : Ql l)‖ * ‖((a i : OE E) : Ql l)‖ ≤ ‖(sc : Ql l)‖ * 1 :=
          mul_le_mul_of_nonneg_left (nle _) (norm_nonneg _)
      _ < 1 := by rwa [mul_one])
  let f : PS E (q + r + 1) →ₐ[OE E] OE E :=
    { fE q r c hc with commutes' := fun o => fE_C_eq_self q r c hc o }
  refine ⟨f, gE q r c hc, fun i => ?_, fun i => ?_, ?_, ?_, gE_surj q r c hc, ?_, gE_eta q r c hc⟩
  · change fE q r c hc _ = _
    rw [fE_X_eq_bv, bv_eta_index_eq_zero]
  · change fE q r c hc _ = _
    rw [fE_X_eq_bv, bv_sigma_index]
  · change fE q r c hc _ = _
    rw [fE_X_eq_bv, bv_y_index_eq_zero]
  · change RingHom.ker (fE q r c hc) = _
    rw [ker_fullEval_eq_sup_span, ideal_eq_span_X_sub_C_sup_span_X, jEta]
  · rw [ker_gE, ideal_eq_span_X_sub_C_sup_span_X]

end BallPointValues
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries ChangeOfWeight.PatchingLocalRings RingTheory.Sequence

noncomputable section
namespace ChangeOfWeight
namespace BallPointValues

theorem isWeaklyRegular_pi_quotient_X {l : ℕ} [Fact l.Prime] {E : Cf l} (q r : ℕ) (I : Ideal (PS E (q + r + 1)))
    (g : PS E (q + r + 1) →+* PS E q) (hg : Function.Surjective g) (hk : RingHom.ker g = I)
    (hX : ∀ i, g (X (iη q r i)) = X i) (d : ℕ) :
    IsWeaklyRegular (Fin d → PS E (q + r + 1) ⧸ I)
      (List.ofFn fun i : Fin q => (X (iη q r i) : PS E (q + r + 1))) := by
  letI : Algebra (PS E (q + r + 1)) (PS E q) := g.toAlgebra
  have h0 : IsWeaklyRegular (PS E q) (List.ofFn (X : Fin q → PS E q)) := by
    have := ((isWeaklyRegular_append_iff _ _ _).1 (ReciprocityAssembly.T.weaklyRegular_variables_append_const (E := E) q 1 one_ne_zero)).1
    rwa [← List.ofFn_eq_map] at this
  have h1 : IsWeaklyRegular (PS E q) (List.ofFn fun i : Fin q => (X (iη q r i) : PS E (q + r + 1))) := by
    rw [← isWeaklyRegular_map_algebraMap_iff (PS E q) (PS E q)]
    convert h0 using 1
    rw [List.map_ofFn]
    congr 1
    funext i
    exact hX i
  let φ : PS E (q + r + 1) →ₐ[PS E (q + r + 1)] PS E q := Algebra.ofId _ _
  have hφ : Function.Surjective φ := hg
  have hkφ : RingHom.ker φ = I := hk
  let e : (PS E (q + r + 1) ⧸ I) ≃ₗ[PS E (q + r + 1)] PS E q :=
    ((Ideal.quotientEquivAlgOfEq _ hkφ.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)).toLinearEquiv
  have h2 : IsWeaklyRegular (PS E (q + r + 1) ⧸ I)
      (List.ofFn fun i : Fin q => (X (iη q r i) : PS E (q + r + 1))) := (e.isWeaklyRegular_congr _).2 h1
  have h3 := h2.isWeaklyRegular_rTensor (M₂ := Fin d → PS E (q + r + 1))
  exact ((TensorProduct.piScalarRight _ (PS E (q + r + 1)) _ (Fin d)).isWeaklyRegular_congr _).1 h3

theorem fin_pi {l : ℕ} [Fact l.Prime] {E : Cf l} (h : ℕ) (I : Ideal (PS E h)) (d : ℕ) :
    Module.Finite (PS E h) (Fin d → PS E h ⧸ I) := inferInstance

end BallPointValues
end ChangeOfWeight
end
end
