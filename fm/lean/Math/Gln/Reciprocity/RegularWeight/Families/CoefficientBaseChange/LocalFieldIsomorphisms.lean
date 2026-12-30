import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedFunctorExistence
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.TransportLemmas
import Gln.Reciprocity.RegularWeight.Families.CoefficientBaseChange.FinitenessNakayama
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open NonPolarizableAndCovers.PlaceEqualityTransport

noncomputable section
namespace NonPolarizableAndCovers.LocalFieldRingIsos
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] [IsLocalRing (PS E' 0)]
  {O₁ : Subring E} {O₂ : Subring E'} {LB : LocalDataAtP O₁} {LB' : LocalDataAtP O₂} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U} {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇'}

omit [Rank] [IsCMField L] in
theorem valued_transport {w w' : AdelicSymplecticBasics.Pl L} (h : w = w') (y : Fv L w) :
    Valued.v (trF (fun w => Fv L w) h y) = Valued.v y := by
  subst h; rfl

omit [Rank] [IsCMField L] in
theorem transport_algebraMap₂ {w w' : AdelicSymplecticBasics.Pl L} (h : w = w') (x : L) :
    trF (fun w => Fv L w) h (algebraMap L (Fv L w) x) = algebraMap L (Fv L w') x := by
  subst h; rfl

def ψg {v : W.LA.V} {v' : W'.LA.V} (h : W'.pa v' = W.pa v) : W.LA.K v ≃+* W'.LA.K v' :=
  (W.κa v).trans ((trF (fun w => Fv L w) h.symm).trans (W'.κa v').symm)

theorem κ_ψg {v : W.LA.V} {v' : W'.LA.V} (h : W'.pa v' = W.pa v) (y : W.LA.K v) :
    W'.κa v' (ψg h y) = trF (fun w => Fv L w) h.symm (W.κa v y) := by
  simp [ψg]

theorem mem_ψg {v : W.LA.V} {v' : W'.LA.V} (h : W'.pa v' = W.pa v) (y : W.LA.K v) :
    ψg h y ∈ W'.LA.Ov v' ↔ y ∈ W.LA.Ov v := by
  rw [W'.loc.int, W.loc.int, κ_ψg, valued_transport]

theorem ψg_heq {v : W.LA.V} {v₁ v₂ : W'.LA.V} (h₁ : W'.pa v₁ = W.pa v) (h₂ : W'.pa v₂ = W.pa v) (hv : v₁ = v₂)
    (y : W.LA.K v) : HEq (ψg h₁ y) (ψg h₂ y) := by
  subst hv; rfl

variable (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') {f : PS E hA →+* PS E' 0} (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f)

def ψ (v : W.LA.V) : W.LA.K v ≃+* W'.LA.K (c.eV v) := ψg (hc.pa v)

theorem ψ_ϖ (v : W.LA.V) : ψ c hc v (W.LA.ϖ v : W.LA.K v) = (W'.LA.ϖ (c.eV v) : W'.LA.K (c.eV v)) := by
  apply (W'.κa (c.eV v)).injective
  rw [ψ, κ_ψg]
  exact eq_of_heq ((transport_heq _ _ _).trans (hc.ϖ v).symm)

def gE : W.LA.G LB.m ≃ W'.LA.G LB'.m :=
  (Equiv.piCongrRight fun v => (gEq (ψ c hc v) c.hm).toEquiv).trans
    (Equiv.piCongrLeft (fun v' => GL (Fin LB'.m) (W'.LA.K v')) c.eV)

theorem gE_ev (x : W.LA.G LB.m) (v : W.LA.V) : gE c hc x (c.eV v) = gEq (ψ c hc v) c.hm (x v) := by
  rw [gE, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]
  rfl

def localGroupIso : W.LA.G LB.m ≃* W'.LA.G LB'.m where
  toEquiv := gE c hc
  map_mul' x y := by
    funext v'
    obtain ⟨v, rfl⟩ := c.eV.surjective v'
    simp only [Equiv.toFun_as_coe, Pi.mul_apply, gE_ev, map_mul]

theorem gG_val_apply (x : W.LA.G LB.m) (v : W.LA.V) (i j : Fin LB'.m) :
    ((localGroupIso c hc x) (c.eV v)).val i j = ψ c hc v ((x v).val (Fin.cast c.hm i) (Fin.cast c.hm j)) := by
  show (gE c hc x (c.eV v)).val i j = _
  rw [gE_ev, gEq_apply]

def piO : (∀ v, W.LA.Ov v) ≃+* (∀ v', W'.LA.Ov v') :=
  (RingEquiv.piCongrRight fun v => valuationSubringEquiv (ψ c hc v) (W.LA.Ov v) (W'.LA.Ov (c.eV v)) (mem_ψg _)).trans
    (RingEquiv.piCongrLeft (fun v' => W'.LA.Ov v') c.eV)

theorem piO_apply₂ (x : ∀ v, W.LA.Ov v) (v : W.LA.V) : (piO c hc x (c.eV v) : W'.LA.K (c.eV v)) = ψ c hc v (x v) := by
  change ((Equiv.piCongrLeft (fun v' => W'.LA.Ov v') c.eV (fun v => valuationSubringEquiv (ψ c hc v) (W.LA.Ov v) (W'.LA.Ov (c.eV v))
    (mem_ψg _) (x v))) (c.eV v) : W'.LA.K (c.eV v)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

def oR : LB.Op ≃+* LB'.Op := W.D.op.trans ((piO c hc).trans W'.D.op.symm)

theorem oR_apply (x : LB.Op) (v : W.LA.V) :
    (W'.D.op (oR c hc x) (c.eV v) : W'.LA.K (c.eV v)) = ψ c hc v (W.D.op x v) := by
  show (W'.D.op (W'.D.op.symm (piO c hc (W.D.op x))) (c.eV v) : W'.LA.K (c.eV v)) = _
  rw [RingEquiv.apply_symm_apply, piO_apply₂]

theorem oR_apply_of_eq (x : LB.Op) (v : W.LA.V) (v' : W'.LA.V) (hv : v' = c.eV v) (h : W'.pa v' = W.pa v) :
    (W'.D.op (oR c hc x) v' : W'.LA.K v') = ψg h (W.D.op x v) := by
  subst hv
  exact oR_apply c hc x v

theorem oR_uniformizer : oR c hc LB.ϖp = LB'.ϖp := by
  apply W'.D.op.injective
  funext v'
  obtain ⟨v, rfl⟩ := c.eV.surjective v'
  apply Subtype.ext
  rw [oR_apply, W.D.op_ϖ, W'.D.op_ϖ, ψ_ϖ]

end NonPolarizableAndCovers.LocalFieldRingIsos
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open NonPolarizableAndCovers.PlaceEqualityTransport NonPolarizableAndCovers.LocalFieldRingIsos

noncomputable section
namespace NonPolarizableAndCovers.IwahoriMatrixTransport

def sI {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (LC : Classicality.LocalDataAtPrime p O E)
    (N : ℕ) : Set (LC.G N) :=
  {g | ∀ v i j, (g v).val i j ∈ LC.Ov v ∧ (g v)⁻¹.val i j ∈ LC.Ov v ∧
    (j < i → (g v).val i j * ((LC.ϖ v)⁻¹ : (LC.K v)ˣ) ∈ LC.Ov v)}

theorem iwahori_eq_closure {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
    (LC : Classicality.LocalDataAtPrime p O E) (N : ℕ) : LC.SemilocalIwahoriSubgroup N = Subgroup.closure (sI LC N) := rfl

theorem tor_val {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
    (LC : Classicality.LocalDataAtPrime p O E) {N : ℕ} (a : LC.V → Fin N → ℤ) (v : LC.V) (i j : Fin N) :
    (LC.tor a v).val i j = if i = j then ((LC.ϖ v ^ a v i : (LC.K v)ˣ) : LC.K v) else 0 := by
  simp [LocalDataAtPrime.tor, Matrix.diagonal_apply]

theorem tr_cmp {L : Fld} [NumberField L] {w w' : AdelicSymplecticBasics.Pl L} (h : w = w') {r : ℕ} (g₀ : GLa L r) (a b : Fin r) :
    trF (fun w => Fv L w) h ((localComponentGL w g₀).val a b) = (localComponentGL w' g₀).val a b := by
  subst h; rfl

variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] [IsLocalRing (PS E' 0)]
  {O₁ : Subring E} {O₂ : Subring E'} {LB : LocalDataAtP O₁} {LB' : LocalDataAtP O₂} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U} {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇'}
  (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') {f : PS E hA →+* PS E' 0} (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f)

def μ : LB.IntegralMatrix₂ ≃+* LB'.IntegralMatrix₂ := mEq (oR c hc) c.hm

theorem map_mem_monoid (γ : LB.IntegralMatrix₂) (hγ : γ ∈ LB.IwahoriTorusMonoid) : μ c hc γ ∈ LB'.IwahoriTorusMonoid := by
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    apply Submonoid.subset_closure
    rcases hx with hI | ⟨d, k, hd, hk, rfl⟩
    · refine Or.inl ⟨?_, fun i j hij => ?_⟩
      · rw [μ, mEq_det]; exact hI.1.map _
      · rw [μ, mEq_apply]
        have := hI.2 (Fin.cast c.hm i) (Fin.cast c.hm j) (by rw [Fin.lt_def] at hij ⊢; exact hij)
        rw [Ideal.mem_span_singleton] at this ⊢
        rw [← oR_uniformizer c hc]; exact map_dvd _ this
    · refine Or.inr ⟨fun i => oR c hc (d (Fin.cast c.hm i)), k,
        fun i j hij => map_dvd (oR c hc) (hd (Fin.cast c.hm i) (Fin.cast c.hm j) (by rw [Fin.le_def] at hij ⊢; exact hij)), fun i => ?_, by rw [μ, mEq_diag]⟩
      rw [← oR_uniformizer c hc, ← map_pow]; exact map_dvd _ (hk _)
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

def θM : LB.IwahoriTorusMonoid →* LB'.IwahoriTorusMonoid where
  toFun γ := ⟨μ c hc γ, map_mem_monoid c hc γ γ.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem θM_apply (γ : LB.IwahoriTorusMonoid) (i j : Fin LB'.m) :
    (θM c hc γ : LB'.IntegralMatrix₂) i j = oR c hc ((γ : LB.IntegralMatrix₂) (Fin.cast c.hm i) (Fin.cast c.hm j)) :=
  mEq_apply _ _ _ _ _

theorem φ_θ (γ : LB.IwahoriTorusMonoid) : (W'.D.φ (θM c hc γ) : W'.LA.G LB'.m) = localGroupIso c hc (W.D.φ γ : W.LA.G LB.m) := by
  funext v'
  obtain ⟨v, rfl⟩ := c.eV.surjective v'
  apply Units.ext
  ext i j
  rw [W'.D.φ_eq, gG_val_apply, W.D.φ_eq, θM_apply, oR_apply]

end NonPolarizableAndCovers.IwahoriMatrixTransport
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open NonPolarizableAndCovers.PlaceEqualityTransport NonPolarizableAndCovers.LocalFieldRingIsos NonPolarizableAndCovers.IwahoriMatrixTransport

noncomputable section
namespace NonPolarizableAndCovers.IwahoriTorusTransport
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] [IsLocalRing (PS E' 0)]
  {O₁ : Subring E} {O₂ : Subring E'} {LB : LocalDataAtP O₁} {LB' : LocalDataAtP O₂} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U} {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇'}
  (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') {f : PS E hA →+* PS E' 0} (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f)

theorem ψ_ϖinv (v : W.LA.V) : ψ c hc v (((W.LA.ϖ v)⁻¹ : (W.LA.K v)ˣ) : W.LA.K v) =
    (((W'.LA.ϖ (c.eV v))⁻¹ : (W'.LA.K (c.eV v))ˣ) : W'.LA.K (c.eV v)) := by
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, ψ_ϖ]

theorem iwS (x : W.LA.G LB.m) (v : W.LA.V) (i j : Fin LB'.m) :
    (((localGroupIso c hc x) (c.eV v)).val i j ∈ W'.LA.Ov (c.eV v) ∧ ((localGroupIso c hc x) (c.eV v))⁻¹.val i j ∈ W'.LA.Ov (c.eV v) ∧
      (j < i → ((localGroupIso c hc x) (c.eV v)).val i j * ((W'.LA.ϖ (c.eV v))⁻¹ : (W'.LA.K (c.eV v))ˣ) ∈ W'.LA.Ov (c.eV v))) ↔
    ((x v).val (Fin.cast c.hm i) (Fin.cast c.hm j) ∈ W.LA.Ov v ∧
      (x v)⁻¹.val (Fin.cast c.hm i) (Fin.cast c.hm j) ∈ W.LA.Ov v ∧
      (Fin.cast c.hm j < Fin.cast c.hm i →
        (x v).val (Fin.cast c.hm i) (Fin.cast c.hm j) * ((W.LA.ϖ v)⁻¹ : (W.LA.K v)ˣ) ∈ W.LA.Ov v)) := by
  have hinv : ((localGroupIso c hc x) (c.eV v))⁻¹ = (localGroupIso c hc x⁻¹) (c.eV v) := by rw [map_inv]; rfl
  rw [hinv, gG_val_apply, gG_val_apply, ← ψ_ϖinv c hc v, ← map_mul]
  have hlt : Fin.cast c.hm j < Fin.cast c.hm i ↔ j < i := by rw [Fin.lt_def, Fin.lt_def]; rfl
  rw [hlt]
  simp only [ψ, mem_ψg, Pi.inv_apply]

theorem key_map_mem_iwahori_iff (y : W.LA.G LB.m) : localGroupIso c hc y ∈ sI W'.LA LB'.m ↔ y ∈ sI W.LA LB.m := by
  constructor
  · intro h v i j
    have := (iwS c hc y v (Fin.cast c.hm.symm i) (Fin.cast c.hm.symm j)).1 (h (c.eV v) _ _)
    have e1 : Fin.cast c.hm (Fin.cast c.hm.symm i) = i := Fin.ext rfl
    have e2 : Fin.cast c.hm (Fin.cast c.hm.symm j) = j := Fin.ext rfl
    rw [e1, e2] at this
    exact this
  · intro h v' i j
    obtain ⟨v, rfl⟩ := c.eV.surjective v'
    exact (iwS c hc y v i j).2 (h v _ _)

theorem gG_mem_iwahori_iff (x : W.LA.G LB.m) : localGroupIso c hc x ∈ W'.LA.SemilocalIwahoriSubgroup LB'.m ↔ x ∈ W.LA.SemilocalIwahoriSubgroup LB.m := by
  have himg : (localGroupIso c hc).toMonoidHom '' sI W.LA LB.m = sI W'.LA LB'.m := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (key_map_mem_iwahori_iff c hc x).2 hx
    · intro hy
      obtain ⟨x, rfl⟩ := (localGroupIso c hc).surjective y
      exact ⟨x, (key_map_mem_iwahori_iff c hc x).1 hy, rfl⟩
  rw [iwahori_eq_closure, iwahori_eq_closure, ← himg, ← MonoidHom.map_closure]
  exact Subgroup.mem_map_iff_mem (localGroupIso c hc).injective

theorem j_g (g₀ : GLa L Rank.r) : W'.j g₀ = localGroupIso c hc (W.j g₀) := by
  funext v'
  obtain ⟨v, rfl⟩ := c.eV.surjective v'
  apply Units.ext
  ext i j
  rw [gG_val_apply]
  apply (W'.κa (c.eV v)).injective
  rw [W'.hj, ψ, κ_ψg, W.hj, tr_cmp]
  have e1 : Fin.cast W.rk (Fin.cast c.hm i) = Fin.cast W'.rk i := Fin.ext rfl
  have e2 : Fin.cast W.rk (Fin.cast c.hm j) = Fin.cast W'.rk j := Fin.ext rfl
  rw [e1, e2]

theorem gG_tor_eq_tor (a : W.LA.V → Fin LB.m → ℤ) (a' : W'.LA.V → Fin LB'.m → ℤ)
    (ha : ∀ v (i : Fin LB.m) (i' : Fin LB'.m), (i : ℕ) = i' → a' (c.eV v) i' = a v i) :
    localGroupIso c hc (W.LA.tor a) = W'.LA.tor a' := by
  funext v'
  obtain ⟨v, rfl⟩ := c.eV.surjective v'
  apply Units.ext
  ext i j
  rw [gG_val_apply, tor_val, tor_val]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, ψ_ϖ,
      ha v (Fin.cast c.hm i) i rfl]
  · have : Fin.cast c.hm i ≠ Fin.cast c.hm j := fun e => hij (Fin.cast_injective c.hm e)
    rw [if_neg this, if_neg hij, map_zero]

end NonPolarizableAndCovers.IwahoriTorusTransport
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open NonPolarizableAndCovers.PlaceEqualityTransport NonPolarizableAndCovers.LocalFieldRingIsos

noncomputable section
namespace NonPolarizableAndCovers.EmbeddingApproximation
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] [IsLocalRing (PS E' 0)]
  {O₁ : Subring E} {O₂ : Subring E'} {LB : LocalDataAtP O₁} {LB' : LocalDataAtP O₂} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U} {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇'}

theorem approx (e : W.LA.Emb) (y : W.LA.K (W.LA.pl e)) (k : ℕ) :
    ∃ (x : L) (z : W.LA.K (W.LA.pl e)), z ∈ W.LA.Ov (W.LA.pl e) ∧
      y = (W.κa _).symm (algebraMap L _ x) + (l : W.LA.K (W.LA.pl e)) ^ k * z := by
  set κ := W.κa (W.LA.pl e)
  have hl : ((l : Fv L (W.pa (W.LA.pl e))) ^ k) ≠ 0 := by
    apply pow_ne_zero
    rw [← map_natCast (algebraMap L (Fv L (W.pa (W.LA.pl e))))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hop : IsOpen {u : Fv L (W.pa (W.LA.pl e)) |
      (κ y - u) * ((l : Fv L (W.pa (W.LA.pl e))) ^ k)⁻¹ ∈ Valued.v.integer} :=
    (Valued.isOpen_integer _).preimage ((continuous_const.sub continuous_id).mul continuous_const)
  obtain ⟨x, hx⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := L)
    (v := W.pa (W.LA.pl e))).exists_mem_open hop ⟨κ y, by simp [Valuation.mem_integer_iff]⟩
  refine ⟨x, κ.symm ((κ y - algebraMap L _ x) * ((l : Fv L (W.pa (W.LA.pl e))) ^ k)⁻¹), ?_, ?_⟩
  · rw [W.loc.int, RingEquiv.apply_symm_apply]
    exact (Valuation.mem_integer_iff _ _).1 hx
  · apply κ.injective
    rw [map_add, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    field_simp
    ring

theorem τ_core (e : W.LA.Emb) (ε' : W'.LA.Emb) (h : W'.pa (W'.LA.pl ε') = W.pa (W.LA.pl e))
    (hx : ∀ x : L, ((W'.LA.τ ε' ((W'.κa (W'.LA.pl ε')).symm (algebraMap L (Fv L (W'.pa (W'.LA.pl ε'))) x)) : E') : Ql l) =
      ((W.LA.τ e ((W.κa (W.LA.pl e)).symm (algebraMap L (Fv L (W.pa (W.LA.pl e))) x)) : E) : Ql l))
    (y : W.LA.K (W.LA.pl e)) : ((W'.LA.τ ε' (ψg h y) : E') : Ql l) = ((W.LA.τ e y : E) : Ql l) := by
  have hint : ∀ z ∈ W.LA.Ov (W.LA.pl e), ‖((W.LA.τ e z : E) : Ql l)‖ ≤ 1 := by
    intro z hz
    obtain ⟨o, ho⟩ := W.LA.τint e z hz
    rw [← ho]
    exact LocalLiftingRing.nle o
  have hint' : ∀ z ∈ W.LA.Ov (W.LA.pl e), ‖((W'.LA.τ ε' (ψg h z) : E') : Ql l)‖ ≤ 1 := by
    intro z hz
    obtain ⟨o, ho⟩ := W'.LA.τint ε' (ψg h z) ((mem_ψg h z).2 hz)
    rw [← ho]
    exact LocalLiftingRing.nle o
  have hL : ∀ x : L, ψg h ((W.κa _).symm (algebraMap L _ x)) = (W'.κa _).symm (algebraMap L _ x) := by
    intro x
    apply (W'.κa _).injective
    rw [κ_ψg, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, transport_algebraMap₂]
  have hbd : ∀ k : ℕ, ‖((W'.LA.τ ε' (ψg h y) : E') : Ql l) - ((W.LA.τ e y : E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k * 2 := by
    intro k
    obtain ⟨x, z, hz, rfl⟩ := approx e y k
    have hd : ((W'.LA.τ ε' (ψg h ((W.κa _).symm (algebraMap L _ x) + (l : W.LA.K _) ^ k * z)) : E') : Ql l) -
        ((W.LA.τ e ((W.κa _).symm (algebraMap L _ x) + (l : W.LA.K _) ^ k * z) : E) : Ql l) =
        (l : Ql l) ^ k * (((W'.LA.τ ε' (ψg h z) : E') : Ql l) - ((W.LA.τ e z : E) : Ql l)) := by
      simp only [map_add, map_mul, map_pow, map_natCast, hL]
      push_cast
      rw [hx x]
      ring
    rw [hd, norm_mul, norm_pow]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [hint z hz, hint' z hz])
  by_contra hne
  have hpos : 0 < ‖((W'.LA.τ ε' (ψg h y) : E') : Ql l) - ((W.LA.τ e y : E) : Ql l)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hpos) (LocalLiftingRing.norm_l (l := l))
  have := hbd k
  linarith

end NonPolarizableAndCovers.EmbeddingApproximation
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def ComparedGroupsIsomorphic : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E E' : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ) [IsLocalRing (PS E hA)] [IsLocalRing (PS E' 0)]
  (O₁ : Subring E) (O₂ : Subring E') (LB : LocalDataAtP O₁) (LB' : LocalDataAtP O₂) (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇')
  (f : PS E hA →+* PS E' 0) (c : ReciprocityAssembly.A.PatchedFunctorComparisonData W W') (hc : ReciprocityAssembly.A.IsCoefficientChangeComparison c f),
  ∃ (g : W.LA.G LB.m ≃* W'.LA.G LB'.m) (o : LB.Op ≃+* LB'.Op) (θ : LB.IwahoriTorusMonoid →* LB'.IwahoriTorusMonoid), o LB.ϖp = LB'.ϖp ∧
    (∀ e x, (((LB'.τ (c.eE e) (o x) : O₂) : E') : Ql l) = (((LB.τ e x : O₁) : E) : Ql l)) ∧
    (∀ γ i j, (θ γ : LB'.IntegralMatrix₂) i j = o ((γ : LB.IntegralMatrix₂) (Fin.cast c.hm i) (Fin.cast c.hm j))) ∧
    (∀ x, g x ∈ W'.P.K ↔ x ∈ W.P.K) ∧ (∀ γ, W'.P.ι γ = g (W.P.ι γ)) ∧
    (∀ δ : W.P.Δ, (W'.e.symm (θ (W.e δ)) : W'.LA.G LB'.m) = g δ) ∧ ∀ t, (W'.P.t (c.cD t) : W'.LA.G LB'.m) = g (W.P.t t)
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Classicality IsLocalRing LocalLiftingRing
open NonPolarizableAndCovers.LocalFieldRingIsos NonPolarizableAndCovers.IwahoriMatrixTransport NonPolarizableAndCovers.IwahoriTorusTransport NonPolarizableAndCovers.EmbeddingApproximation

theorem NonPolarizableAndCovers.comparedGroupsIsomorphic_holds : NonPolarizableAndCovers.ComparedGroupsIsomorphic := by
  intro _ l _ E E' L _ _ q U Λ 𝒬 J hA _ _ O₁ O₂ LB LB' 𝔇 𝔇' W W' f c hc
  refine ⟨localGroupIso c hc, oR c hc, θM c hc, oR_uniformizer c hc, ?_, fun γ i j => θM_apply c hc γ i j, ?_, ?_, ?_, ?_⟩
  · intro e x
    rw [W'.D.τ_eq, W.D.τ_eq]
    have h : W'.pa (W'.LA.pl (W'.D.em (c.eE e))) = W.pa (W.LA.pl (W.D.em e)) := by
      rw [hc.pl e]
      exact hc.pa _
    rw [oR_apply_of_eq c hc x _ _ (hc.pl e) h]
    exact τ_core _ _ h (hc.τ e) _
  · intro x
    rw [W'.kk, W.kk]
    exact gG_mem_iwahori_iff c hc x
  · intro γ
    rw [W'.generalLinearAtP₂.iot, W.generalLinearAtP₂.iot]
    exact j_g c hc _
  · intro δ
    rw [← W'.he (W'.e.symm (θM c hc (W.e δ))), MulEquiv.apply_symm_apply, φ_θ, W.he]
  · intro t
    obtain ⟨a, -, ha⟩ := W.tor t
    have hφ : (W.D.φ (W.e (W.P.t t)) : W.LA.G LB.m) = W.LA.tor a := by
      rw [W.he]
      exact ha
    have hcl : LB.cls (W.e (W.P.t t)) = t := by
      have := (W.pat.cls (W.P.t t) t).2 ⟨1, one_mem _, 1, one_mem _, by simp⟩
      rw [W.cls] at this
      exact this
    obtain ⟨δ', a', h1, h2, h3⟩ := hc.tor _ a hφ
    rw [hcl] at h1
    rw [← h1, W'.tcl δ' a' h2, ha, gG_tor_eq_tor c hc a a' h3]
end
section

open ChangeOfWeight Classicality IsLocalRing Matrix
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace StandardModuleMatrixAction
open MatrixPresentationFibre
theorem filIff {A B X : Type} [CommRing A] [CommRing B] [AddCommGroup X] [Module A X] {r : ℕ} (π : A →+* B) (hπ : Function.Surjective π)
    (ε : X ≃+ (Fin r → B)) (hs : ∀ x v k, ε (x • v) k = π x * ε v k) (I : Ideal A) (i : ℕ) (v : X) :
    v ∈ (I ^ i • ⊤ : Submodule A X) ↔ ∀ k, ε v k ∈ I.map π ^ i := by
  rw [← Ideal.map_pow]
  constructor
  · intro hv
    refine Submodule.smul_induction_on hv (fun x hx w _ k => ?_) fun w w' h h' k => ?_
    · rw [hs]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem π hx)
    · rw [map_add]; exact add_mem (h k) (h' k)
  · intro hv
    choose x hx hx' using fun k => (Ideal.mem_map_iff_of_surjective π hπ).1 (hv k)
    have : v = ∑ k, x k • ε.symm (Pi.single k 1) := ε.injective (funext fun j => by
      simp [hs, hx', Pi.single_apply])
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (hx k) Submodule.mem_top
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O} (hL : LocalHypotheses₂ L s ϖ)
  (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {r : ℕ} (b : Module.Basis (Fin r) O (LoCm.classicalSpace lam s Finset.univ))
  (A : Type) [CommRing A] [Algebra O A]
def dualClassicalMatrix : L.IwahoriTorusMonoid →* Matrix (Fin r) (Fin r) A where
  toFun γ := (LinearMap.toMatrix b b (hL.act lam hlam Finset.univ γ))ᵀ.map (algebraMap O A)
  map_one' := by
    rw [show hL.act lam hlam Finset.univ 1 = LinearMap.id from LinearMap.ext fun f => LoCm.clAct_one _ _ _ _ lam hlam s _ _ f,
      LinearMap.toMatrix_id, transpose_one, Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' γ γ' := by
    rw [show hL.act lam hlam Finset.univ (γ * γ') = hL.act lam hlam Finset.univ γ' ∘ₗ hL.act lam hlam Finset.univ γ from
      LinearMap.ext fun f => LoCm.clAct_mul _ _ _ _ lam hlam s _ _ γ γ' f, LinearMap.toMatrix_comp b b b, transpose_mul, Matrix.map_mul]
variable {A}
theorem ev_act (I : Ideal A) (x : LoCm.classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) (γ : L.IwahoriTorusMonoid) (k : Fin r) :
    x (hL.act lam hlam Finset.univ γ (b k)) = ∑ i, Ideal.Quotient.mk I (dualClassicalMatrix hL lam hlam b A γ k i) * x (b i) := by
  conv_lhs => rw [← b.sum_repr (hL.act lam hlam Finset.univ γ (b k))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Algebra.smul_def]
  congr 1
  show _ = Ideal.Quotient.mk I (algebraMap O A (LinearMap.toMatrix b b (hL.act lam hlam Finset.univ γ) i k))
  rw [LinearMap.toMatrix_apply]
  rfl
theorem std_iff [IsLocalRing A] {B : Type} [CommRing B] (I : Ideal A) (e : A ⧸ I ≃+* B) (π : A →+* B) (hπ : ∀ x, e (Ideal.Quotient.mk I x) = π x)
    (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) : hL.IsStd lam hlam I V ↔ ∃ ε, IsAdicMatrixModule ((maximalIdeal A).map π) (dualClassicalMatrix hL lam hlam b A) π V ε := by
  have hs : Function.Surjective π := fun y => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e.symm y)
    exact ⟨x, by rw [← hπ, hx, e.apply_symm_apply]⟩
  let κ : (LoCm.classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) ≃+ (Fin r → B) :=
    (b.constr ℕ).symm.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => e.toAddEquiv)
  have hκ : ∀ x k, κ x k = e (x (b k)) := fun _ _ => rfl
  constructor
  · rintro ⟨ε, h1, h2, h3⟩
    have h4 : ∀ x v k, (ε.trans κ) (x • v) k = π x * (ε.trans κ) v k := fun x v k => by
      simp only [AddEquiv.trans_apply, hκ, h1, map_mul, hπ]
    refine ⟨ε.trans κ, h4, fun γ v k => ?_, fun i v => ?_⟩
    · simp only [AddEquiv.trans_apply, hκ, h2, ev_act, map_sum, map_mul, hπ]
    · rw [h3]; exact filIff π hs _ h4 _ i v
  · rintro ⟨ε, h⟩
    have h0 : ∀ v k, e ((ε.trans κ.symm) v (b k)) = ε v k := fun v k => congrFun (κ.apply_symm_apply (ε v)) k
    refine ⟨ε.trans κ.symm, fun a x f => ?_, fun γ x f => ?_, fun i => Submodule.ext fun v => ?_⟩
    · have : (ε.trans κ.symm) (a • x) = LinearMap.mulLeft O (Ideal.Quotient.mk I a) ∘ₗ (ε.trans κ.symm) x :=
        b.ext fun k => e.injective (by rw [h0, h.smul, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_mul, hπ, h0])
      rw [this]; rfl
    · have : (ε.trans κ.symm) (V.act γ x) = (ε.trans κ.symm) x ∘ₗ hL.act lam hlam Finset.univ γ :=
        b.ext fun k => e.injective (by simp only [h0, h.act, LinearMap.comp_apply, ev_act, map_sum, map_mul, hπ])
      rw [this]; rfl
    · rw [h.fil]; exact (filIff π hs _ h.smul _ i v).symm
end StandardModuleMatrixAction
end NonPolarizableAndCovers
end
end
