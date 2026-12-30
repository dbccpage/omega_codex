import Mathlib
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
section
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace RootOfUnityVandermonde

abbrev gs (R : Type) [CommRing R] (n : ℕ) : R[X] := ∑ i ∈ Finset.range n, X ^ i

theorem geomSum_monic (R : Type) [CommRing R] {n : ℕ} (hn : n ≠ 0) : (gs R n).Monic := monic_geom_sum_X hn

theorem natDegree_geomSum_poly (R : Type) [CommRing R] [Nontrivial R] {n : ℕ} (hn : n ≠ 0) : (gs R n).natDegree = n - 1 := by
  have h1 : gs R n * (X - C 1) = X ^ n - C 1 := by simpa using geom_sum_mul (X : R[X]) n
  have h2 := (geomSum_monic R hn).natDegree_mul (monic_X_sub_C (1 : R))
  rw [h1, natDegree_X_sub_C, natDegree_X_pow_sub_C] at h2
  omega

theorem geom_sum_eq_zero_of_root_of_unity {ζ : ℂ} {n : ℕ} (h1 : ζ ^ n = 1) (h2 : ζ ≠ 1) : ∑ i ∈ Finset.range n, ζ ^ i = 0 := by
  have h := geom_sum_mul ζ n
  rw [h1, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 h2)

theorem eval_geomSum_rootOfUnity {R : Type} [CommRing R] (f : R →+* ℂ) {ζ : ℂ} {n : ℕ} (h1 : ζ ^ n = 1) (h2 : ζ ≠ 1) :
    (gs R n).eval₂ f ζ = 0 := by
  simp [gs, eval₂_finsetSum, geom_sum_eq_zero_of_root_of_unity h1 h2]

section ev
variable {R : Type} [CommRing R] (f : R →+* ℂ) {n : ℕ} {I : Type} [Fintype I] (ζ : I → ℂ)
  (hr : ∀ i, (gs R n).eval₂ f (ζ i) = 0)

def ev (i : I) : AdjoinRoot (gs R n) →+* ℂ := AdjoinRoot.lift f (ζ i) (hr i)

theorem ev_smul (i : I) (c : R) (a : AdjoinRoot (gs R n)) : ev f ζ hr i (c • a) = f c * ev f ζ hr i a := by
  rw [Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, ev, AdjoinRoot.lift_of]

theorem ev_root_pow (i : I) (j : ℕ) : ev f ζ hr i (AdjoinRoot.root _ ^ j) = ζ i ^ j := by
  rw [map_pow, ev, AdjoinRoot.lift_root]

theorem ev_repr {m : ℕ} (b : Module.Basis (Fin m) R (AdjoinRoot (gs R n))) (a : AdjoinRoot (gs R n)) :
    (fun i => ev f ζ hr i a) = ∑ j, f (b.repr a j) • (fun i => ev f ζ hr i (b j)) := by
  ext i
  have h : ev f ζ hr i a = ev f ζ hr i (∑ j, b.repr a j • b j) := by rw [b.sum_repr]
  rw [h, map_sum]
  simp [ev_smul, Finset.sum_apply]

theorem van [Nontrivial R] (hn : n ≠ 0) (hI : Fintype.card I = n - 1) (hinj : Function.Injective ζ) {m : ℕ}
    (b : Module.Basis (Fin m) R (AdjoinRoot (gs R n))) :
    LinearIndependent ℂ (fun j i => ev f ζ hr i (b j)) ∧
      Submodule.span ℂ (Set.range fun j i => ev f ζ hr i (b j)) = ⊤ := by
  classical
  let e := Fintype.equivFinOfCardEq hI
  let W : Matrix I I ℂ := (Matrix.vandermonde (ζ ∘ e.symm)).submatrix e e
  have hW : W.det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact Matrix.det_vandermonde_ne_zero_iff.2 (hinj.comp e.symm.injective)
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hW
  have hsp : Submodule.span ℂ (Set.range W.col) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hm : m = n - 1 := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 := (AdjoinRoot.powerBasis' (geomSum_monic R hn)).finrank
    have h3 : (gs R n).natDegree = Fintype.card (Fin m) := h2.symm.trans h1
    rw [natDegree_geomSum_poly R hn, Fintype.card_fin] at h3
    exact h3.symm
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range fun j i => ev f ζ hr i (b j)) := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨i', rfl⟩
    have hc : W.col i' = fun i => ev f ζ hr i (AdjoinRoot.root _ ^ ((e i' : Fin (n - 1)) : ℕ)) := by
      ext i; simp [W, Matrix.col, ev_root_pow, Matrix.vandermonde_apply]
    rw [hc, ev_repr f ζ hr b]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank htop ?_, le_antisymm le_top htop⟩
  simp [hm, hI]

end ev
section roots
variable (n : ℕ)
def mu : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
theorem mu_prim (hn : n ≠ 0) : IsPrimitiveRoot (mu n) n := Complex.isPrimitiveRoot_exp n hn
def zu (hn : n ≠ 0) (i : Fin (n - 1)) : ℂˣ := ((mu_prim n hn).isUnit hn).unit ^ (i.val + 1)
theorem rootOfUnityUnit_val₂ (hn : n ≠ 0) (i : Fin (n - 1)) : ((zu n hn i : ℂˣ) : ℂ) = mu n ^ (i.val + 1) := by simp [zu]
theorem zu_pow_eq_one (hn : n ≠ 0) (i : Fin (n - 1)) : (zu n hn i) ^ n = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, rootOfUnityUnit_val₂, Units.val_one, ← pow_mul, mul_comm, pow_mul, (mu_prim n hn).pow_eq_one, one_pow]
theorem zu_ne_one (hn : n ≠ 0) (i : Fin (n - 1)) : ((zu n hn i : ℂˣ) : ℂ) ≠ 1 := by
  rw [rootOfUnityUnit_val₂]; exact (mu_prim n hn).pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero _) (by have := i.isLt; omega)
theorem zu_injective (hn : n ≠ 0) : Function.Injective fun i => ((zu n hn i : ℂˣ) : ℂ) := by
  intro i j h
  simp only [rootOfUnityUnit_val₂] at h
  have := (mu_prim n hn).pow_inj (by have := i.isLt; omega) (by have := j.isLt; omega) h
  exact Fin.ext (by omega)
theorem coe_zu_pow_eq_one (hn : n ≠ 0) (i : Fin (n - 1)) : ((zu n hn i : ℂˣ) : ℂ) ^ n = 1 := by
  rw [← Units.val_pow_eq_pow_val, zu_pow_eq_one, Units.val_one]

theorem pow_mod_eq {z : ℂˣ} (hz : z ^ n = 1) (a : ℕ) : z⁻¹ ^ (a % n) = z⁻¹ ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  rw [pow_add, pow_mul, inv_pow z n, hz, inv_one, one_pow, mul_one]

def chi (hn : n ≠ 0) (z : ℂˣ) (hz : z ^ n = 1) : Multiplicative (ZMod n) →* ℂˣ where
  toFun x := z⁻¹ ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    have : NeZero n := ⟨hn⟩
    rw [toAdd_mul, ZMod.val_add, pow_mod_eq n hz, pow_add]

theorem chi_inv (hn : n ≠ 0) (z : ℂˣ) (hz : z ^ n = 1) (x : Multiplicative (ZMod n)) :
    (chi n hn z hz x)⁻¹ = z ^ (Multiplicative.toAdd x).val := by
  simp [chi, inv_pow]

theorem chi_ne (hn : n ≠ 0) (z : ℂˣ) (hz : z ^ n = 1) (h1 : z ≠ 1) : chi n hn z hz ≠ 1 := by
  intro h
  have hn1 : n ≠ 1 := by rintro rfl; exact h1 (by simpa using hz)
  have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  simp [chi, ZMod.val_one'' hn1] at this
  exact h1 this
end roots
end RootOfUnityVandermonde
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace WeightZeroAndLevelComponent
variable [Rank]

def wt0 (E : Fld) [NumberField E] [IsCMField E] : UnitaryWeight E where
  a := 0
  anti _ _ _ _ := le_rfl
  cj _ _ := by simp
  d _ := 1
  ξ _ := 1
  hw _ := DefiniteUnitaryGroup.isHighestWeightRep_one

variable {E : Fld} [NumberField E] [IsCMField E]

theorem trivialWeight_mulVec (γ : UUq E) (v : (∀ c, Fin ((wt0 E).d c)) → ℂ) : (wt0 E).ρ γ *ᵥ v = v := by
  have : (wt0 E).ρ γ = 1 := by
    ext a b
    have hab : a = b := Subsingleton.elim (α := ∀ c : AutomorphicRepresentationsGL.CP E, Fin 1) a b
    subst hab
    rw [Matrix.one_apply_eq]
    refine Finset.prod_eq_one fun j _ => ?_
    show ((1 : GL (Fin (2 * Rank.r)) ℂ →* WeilDeligneTheory.Mat 1 ℂ) ((Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE j)) (IwahoriModel.VH.reindexGL₃ γ.1))) (a j) (a j) = 1
    rw [MonoidHom.one_apply]
    exact Matrix.one_apply_eq (n := Fin 1) (α := ℂ) (a j)
  rw [this, Matrix.one_mulVec]

theorem mem_cmp {J : LocalLevelFamily E} {k : UUa E} (hk : k ∈ unitaryProductLevel₂ J) (w : Pl E) : unitaryLocalComponent w k ∈ J w :=
  Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk w)

def prj (J : LocalLevelFamily E) (w : Pl E) : unitaryProductLevel₂ J →* J w :=
  MonoidHom.codRestrict ((unitaryLocalComponent w).comp (unitaryProductLevel₂ J).subtype) (J w) fun k => mem_cmp k.2 w

theorem prj_val (J : LocalLevelFamily E) (w : Pl E) (k : unitaryProductLevel₂ J) : ((prj J w k : J w) : GLv (Fin (2 * Rank.r)) w) = unitaryLocalComponent w k.1 := rfl

def lev (J : LocalLevelFamily E) (w₀ : Pl E) {n : ℕ} (lam : J w₀ →* Multiplicative (ZMod n)) (ψ : Multiplicative (ZMod n) →* ℂˣ) :
    Level ℂ (UUa E) := ⟨unitaryProductLevel₂ J, ψ.comp (lam.comp (prj J w₀))⟩

end WeightZeroAndLevelComponent
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LocalTypeLevel
open WeightZeroAndLevelComponent
variable [Rank] {E : Fld} [NumberField E] [IsCMField E]

theorem isUnitaryLevel_characterLevel {p : ℕ} {S : Finset (Pl E)} {J : LocalLevelFamily E} (hJ : LevelShape p S S J) {w₀ : Pl E} (hw : w₀ ∈ S) {n : ℕ}
    (lam : J w₀ →* Multiplicative (ZMod n)) (ψ : Multiplicative (ZMod n) →* ℂˣ) (r₁ : ℕ)
    (hdeep : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) r₁, ∃ h : g ∈ J w₀, lam ⟨g, h⟩ = 1) :
    UnitaryProductLevel (lev J w₀ lam ψ) S := by
  refine ⟨⟨J, hJ.lev, rfl, hJ.off⟩, ⟨Function.update J w₀ (J w₀ ⊓ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) r₁), ⟨fun w => ?_, ?_⟩,
    fun w hw' => ?_, fun x hx => ?_⟩, hJ.split⟩
  · by_cases h : w = w₀
    · subst h
      rw [Function.update_self]
      exact ⟨(hJ.lev.1 w).1.inter (UnitaryTraceFormula.LocalRepresentationTraces.isOpen_principalCongruenceSubgroup₃ UnitaryTraceFormula.os0 r₁), inf_le_left.trans (hJ.lev.1 w).2⟩
    · rw [Function.update_of_ne h]; exact hJ.lev.1 w
  · refine (hJ.lev.2.insert w₀).subset fun w hw' => ?_
    by_cases h : w = w₀
    · exact Or.inl h
    · right; simpa [Function.update_of_ne h] using hw'
  · have : w ≠ w₀ := fun h => hw' (h ▸ hw)
    rw [Function.update_of_ne this]; exact hJ.off w hw'
  · have h1 := mem_cmp hx w₀
    rw [Function.update_self] at h1
    obtain ⟨h2, h3⟩ := hdeep _ h1.2
    show ψ (lam (prj J w₀ x)) = 1
    have : prj J w₀ x = ⟨unitaryLocalComponent w₀ x.1, h2⟩ := Subtype.ext rfl
    rw [this, h3, map_one]

theorem typeAt_lev (hloc : IwahoriModel.VH.LocalUnitaryEmbeddingUnique) {J : LocalLevelFamily E} {w₀ : Pl E} (hcP : cP w₀ ≠ w₀)
    (hc : ∀ x ∈ J w₀, ∀ j, IsLocalUnitaryEmbedding w₀ j → unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)) {n : ℕ}
    (lam : J w₀ →* Multiplicative (ZMod n)) (ψ : Multiplicative (ZMod n) →* ℂˣ) (hψ : ψ ≠ 1)
    (hcusp : ∀ ψ : Multiplicative (ZMod n) →* ℂˣ, ψ ≠ 1 → ∀ (z : GLv (Fin (2 * Rank.r)) w₀) (c : Fin (2 * Rank.r)),
      (∃ b, c < b) → ∃ u : J w₀, z⁻¹ * u * z ∈ SimpleTraceFormula.MaximalUnipotentRadical w₀ c ∧ ψ (lam u) ≠ 1) :
    TypeAt (lev J w₀ lam ψ) w₀ := by
  obtain ⟨j, hj, -⟩ := hloc E w₀ hcP
  refine ⟨j, hj, fun z c hb => ?_⟩
  obtain ⟨u, hu, hne⟩ := hcusp ψ hψ z c hb
  have hmem : j u.1 ∈ unitaryProductLevel₂ J := by
    refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
    by_cases h1 : w = w₀
    · subst h1; rw [hj.self]; exact u.2
    · by_cases h2 : w = cP w₀
      · subst h2; exact hc u.1 u.2 j hj
      · rw [hj.other u.1 w h1 h2]; exact one_mem _
  refine ⟨u.1, hmem, hu, ?_⟩
  show ψ (lam (prj J w₀ ⟨j u.1, hmem⟩)) ≠ 1
  have : prj J w₀ ⟨j u.1, hmem⟩ = u := Subtype.ext (hj.self u.1)
  rwa [this]

end LocalTypeLevel
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CyclotomicBaseChangeEquivariance
open RootOfUnityVandermonde

variable (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ)

theorem prime_pow_ne_zero₃ : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

abbrev zs (i : Fin (p ^ k - 1)) : ℂ := (zu (p ^ k) (prime_pow_ne_zero₃ p k) i : ℂˣ)

theorem eval_gs_zs_eq_zero (i : Fin (p ^ k - 1)) : (gs (Ol p) (p ^ k)).eval₂ (toC ι) (zs p k i) = 0 :=
  eval_geomSum_rootOfUnity _ (coe_zu_pow_eq_one _ _ i) (zu_ne_one _ _ i)

abbrev psi (i : Fin (p ^ k - 1)) : Multiplicative (ZMod (p ^ k)) →* ℂˣ :=
  chi (p ^ k) (prime_pow_ne_zero₃ p k) (zu (p ^ k) (prime_pow_ne_zero₃ p k) i) (zu_pow_eq_one _ _ i)

theorem psi_ne (i : Fin (p ^ k - 1)) : psi p k i ≠ 1 :=
  chi_ne _ _ _ _ fun h => zu_ne_one _ _ i (by rw [h, Units.val_one])

def uu (Q : Type) (i : Fin (p ^ k - 1)) : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k) →ₛₗ[toC ι] (Q → ℂ) where
  toFun a _ := ev (toC ι) (zs p k) (eval_gs_zs_eq_zero p ι k) i a
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp [ev_smul]

theorem uu_root_pow_mul (Q : Type) (i : Fin (p ^ k - 1)) (x : Multiplicative (ZMod (p ^ k))) (v : ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) :
    uu p ι k Q i (AdjoinRoot.root _ ^ (Multiplicative.toAdd x).val * v) = ((psi p k i x)⁻¹ : ℂˣ) • uu p ι k Q i v := by
  ext q
  rw [psi, chi_inv]
  simp [uu, ev_root_pow, Units.smul_def]

theorem uu_linearIndependent_span_top (Q : Type) [Unique Q] {m : ℕ} (b : Module.Basis (Fin m) (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) :
    LinearIndependent ℂ (fun j i => uu p ι k Q i (b j)) ∧ Submodule.span ℂ (Set.range fun j i => uu p ι k Q i (b j)) = ⊤ := by
  obtain ⟨h1, h2⟩ := van (toC ι) (zs p k) (eval_gs_zs_eq_zero p ι k) (prime_pow_ne_zero₃ p k) (by simp) (zu_injective _ (prime_pow_ne_zero₃ p k)) b
  let e : (Fin (p ^ k - 1) → ℂ) ≃ₗ[ℂ] (Fin (p ^ k - 1) → Q → ℂ) :=
    LinearEquiv.piCongrRight fun _ => (LinearEquiv.funUnique Q ℂ ℂ).symm
  have he : (fun j i => uu p ι k Q i (b j)) = e ∘ fun j i => ev (toC ι) (zs p k) (eval_gs_zs_eq_zero p ι k) i (b j) := by
    funext j i q; rfl
  rw [he]
  refine ⟨h1.map' e.toLinearMap e.ker, ?_⟩
  rw [Set.range_comp]
  change Submodule.span ℂ (e.toLinearMap '' _) = ⊤
  rw [Submodule.span_image, h2, Submodule.map_top, LinearMap.range_eq_top]
  exact e.surjective

end CyclotomicBaseChangeEquivariance
end AutomorphicCohomology
end
end
