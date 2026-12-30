import Mathlib
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnitRoots
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.PrescribedNormClasses
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.Descent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
section

open Filter Polynomial
open scoped Classical

noncomputable section
namespace Classicality.ScalarMatrixEigenvalues

theorem ev_const {α : Type*} (U : Ultrafilter ℕ) (f : ℕ → α) (s : Set α) (hs : s.Finite)
    (h : ∀ᶠ n in (U : Filter ℕ), f n ∈ s) : ∃ a, ∀ᶠ n in (U : Filter ℕ), f n = a := by
  have h2 : (⋃ a ∈ s, {n | f n = a}) ∈ U := by
    refine U.1.mem_of_superset h fun n hn => ?_
    exact Set.mem_biUnion (x := f n) hn rfl
  obtain ⟨a, -, ha⟩ := (Ultrafilter.finite_biUnion_mem_iff hs).1 h2
  exact ⟨a, ha⟩

def scG {K : Type*} [CommRing K] (m : ℕ) (c : Kˣ) : GL (Fin m) K := Units.map (Matrix.scalar (Fin m) : K →+* _).toMonoidHom c

theorem scalarGL_val {K : Type*} [CommRing K] (m : ℕ) (c : Kˣ) : (scG m c).val = Matrix.scalar (Fin m) (c : K) := rfl

theorem scalarGL_mul_val {K : Type*} [CommRing K] {m : ℕ} (c : Kˣ) (A : GL (Fin m) K) : (scG m c * A).val = (c : K) • A.val := by
  rw [Units.val_mul, scalarGL_val, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem scalarGL_mul₂ {K : Type*} [CommRing K] (m : ℕ) (c d : Kˣ) : scG m (c * d) = scG m c * scG m d := map_mul _ _ _

theorem scalarGL_comm {K : Type*} [CommRing K] {m : ℕ} (c : Kˣ) (A : GL (Fin m) K) : scG m c * A = A * scG m c := by
  ext1; rw [Units.val_mul, Units.val_mul, scalarGL_val]; exact (Matrix.scalar_commute _ (Commute.all _) _)

theorem charpoly_eq_prod_roots₃ {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    A.charpoly = (A.charpoly.roots.map fun x => X - C x).prod :=
  (IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic

theorem card_roots_charpoly₂ {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    Multiset.card A.charpoly.roots = m := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem eval_charpoly_smul {K : Type*} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (c t : K) (hc : c ≠ 0) :
    (c • A).charpoly.eval t = c ^ m * A.charpoly.eval (t / c) := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have : Matrix.scalar (Fin m) t - c • A = c • (Matrix.scalar (Fin m) (t / c) - A) := by
    rw [smul_sub, Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.diagonal_smul]
    congr 2; funext; simp [smul_eq_mul, mul_div_cancel₀ _ hc]
  rw [this, Matrix.det_smul, Fintype.card_fin]

theorem eig_smul {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (c : K) (hc : c ≠ 0) :
    (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  have key : (c • A).charpoly = ((A.charpoly.roots.map (c * ·)).map fun x => X - C x).prod := by
    apply Polynomial.funext; intro t
    have hcard := card_roots_charpoly₂ A
    have h1 := (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots (t / c)
    rw [A.charpoly_monic.leadingCoeff, one_mul] at h1
    rw [eval_charpoly_smul A c t hc, h1, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    set s := A.charpoly.roots
    have : ∀ x ∈ s, ((eval t ∘ fun x => X - C x) ∘ fun x => c * x) x = c * (t / c - x) := by
      intro x _; simp only [Function.comp, eval_sub, eval_X, eval_C]; field_simp
    rw [Multiset.map_congr rfl this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
  rw [key, Polynomial.roots_multiset_prod_X_sub_C]

theorem esymm_map_mul {K : Type*} [CommRing K] (s : Multiset K) (c : K) (k : ℕ) :
    (s.map (c * ·)).esymm k = c ^ k * s.esymm k := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1; apply Multiset.map_congr rfl; intro t ht
  show (t.map fun x => (fun _ => c) x * (fun x => x) x).prod = _
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', (Multiset.mem_powersetCard.1 ht).2]

theorem ex_fin {K : Type*} (s : Multiset K) : ∃ v : Fin (Multiset.card s) → K, s = Finset.univ.val.map v := by
  refine ⟨fun i => s.toList.get (i.cast (by simp)), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList s]
  congr 1
  apply List.ext_get (by simp)
  intro n h1 h2; simp

theorem esymm_fin_inv {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) (hv : ∀ i, v i ≠ 0) (a : K) (k : ℕ) (hk : k ≤ m) :
    (Finset.univ.val.map fun i => a / v i).esymm k = a ^ k * (Finset.univ.val.map v).esymm (m - k) / ∏ i, v i := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum, Finset.sum_div]
  have hp : (∏ i, v i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hv i
  refine Finset.sum_nbij' (fun t => tᶜ) (fun t => tᶜ) ?_ ?_ (fun t _ => compl_compl t) (fun t _ => compl_compl t) ?_
  · intro t ht
    simp only [Finset.mem_powersetCard] at ht ⊢
    refine ⟨Finset.subset_univ _, ?_⟩; rw [Finset.card_compl, ht.2, Fintype.card_fin]
  · intro t ht
    simp only [Finset.mem_powersetCard] at ht ⊢
    refine ⟨Finset.subset_univ _, ?_⟩; rw [Finset.card_compl, ht.2, Fintype.card_fin]; omega
  · intro t ht
    simp only [Finset.mem_powersetCard] at ht
    rw [eq_div_iff hp, ← Finset.prod_mul_prod_compl t (f := v), Finset.prod_div_distrib, Finset.prod_const, ht.2]
    have h1 : (∏ i ∈ t, v i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hv i
    field_simp

theorem esymm_inv {K : Type*} [Field K] (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0) (a : K) (k : ℕ) (hk : k ≤ Multiset.card s) :
    (s.map fun x => a / x).esymm k = a ^ k * s.esymm (Multiset.card s - k) / s.prod := by
  obtain ⟨v, hv⟩ := ex_fin s
  have e1 : s.map (fun x => a / x) = Finset.univ.val.map fun i => a / v i := by
    conv_lhs => rw [hv]
    rw [Multiset.map_map]; rfl
  have e2 : s.esymm (Multiset.card s - k) = (Finset.univ.val.map v).esymm (Multiset.card s - k) := by
    generalize Multiset.card s - k = j
    conv_lhs => rw [hv]
  have e3 : s.prod = ∏ i, v i := by
    conv_lhs => rw [hv]
    rfl
  have h0 : ∀ i, v i ≠ 0 := fun i => hs _ (by rw [hv]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
  rw [e1, e2, e3]
  exact esymm_fin_inv v h0 a k hk

end Classicality.ScalarMatrixEigenvalues
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace Classicality.UltrafilterThetaScalars
open Classicality.ScalarMatrixEigenvalues

def thU {l : ℕ} [Fact l.Prime] (U : Ultrafilter ℕ) (θ : G → (Ol l)ˣ) (γ : ℕ → G) : (Ql l)ˣ :=
  if h : ∃ z : (Ol l)ˣ, ∀ᶠ n in (U : Filter ℕ), θ (γ n) = z then Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom h.choose else 1

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬}

def cU (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (j : ℤ) (γ : ℕ → G) : (Ql l)ˣ := thU U Θ.θ γ * 𝒢.χU γ ^ j
def ultraTwistedRep (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (j : ℤ) (γ : ℕ → G) : GL (Fin Rank.r) (Ql l) := scG _ (cU 𝒢 Θ j γ) * 𝒢.ρ γ
def characterTwistedRep (𝒢 : GaloisInput X) (j : ℤ) : AutomorphyLiftingStatement.Rep Rank.r (Ol l) := fun g => scG _ (𝒢.χ g ^ j) * 𝒢.R' g

variable {S' : Finset (Pl L)} {J' : LvJ L Rank.r} {Jt : AutomorphicCohomology.LocalLevelFamily L} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S' Jt)}
  {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
  {Pt : HeckeMonoidDatum (IwahoriModel.VH.UUq L) (X.Lc.G (2 * Rank.r)) (IxU Rank.r)}

def twistedGaloisData (Z : TwistedFamilyData (X.fr S' J' Jt Λ₂ 𝒬t 𝒬₂ twistedPlaceIndex ix₂ Pt)) (𝒢 : GaloisInput X) (Θ : ThD l L Rank.r) (N₀ : ℕ) (j : ℤ)
    (τ₂ : PlaceRankIndex q (2 * Rank.r) → (OE E)ˣ) (η' : Fin q → OE E) (f : ℕ) (em : PadicHodge.Γ l → X.Lc.Emb) (T : Finset (PadicHodge.Γ l)) : PointGaloisData Z where
  ι := 𝒢.ι
  E₀ := 𝒢.E₀
  cx := 𝒢.cx
  c := 𝒢.c
  χ := 𝒢.χ
  χU := 𝒢.χU
  ρ := ultraTwistedRep 𝒢 Θ j
  R₁ := characterTwistedRep 𝒢 j
  θ := Θ.θ
  l₂ := Θ.l₂
  N₀ := N₀
  q₂ := Θ.q₂
  τ := τ₂
  η' := η'
  V₀ := 𝒢.V₀
  j := 𝒢.j
  f := f
  em := em
  T := T
end

theorem gal_bot (g : G) : g ∈ Gal (⊥ : Fld) := by
  rw [CharactersWithLocalConditions.Gal, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top g

theorem chi_frobenius_inv_eq_absNorm {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] (χ : G → (Ol l)ˣ)
    (h : AutomorphyLiftingStatement.IsHom (Gal ⊥) χ ∧ ContinuousOn (fun g => (((χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal ⊥) ∧
      ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal) :
    AutomorphyLiftingStatement.IsHom (Gal L) χ ∧ ContinuousOn (fun g => (((χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal L) ∧
      ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal :=
  ⟨fun a _ b _ => h.1 a (gal_bot a) b (gal_bot b), h.2.1.mono fun g _ => gal_bot g, h.2.2⟩

theorem theta_unramified_away_and_ramified_at {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {Θ : ThD l L m} {S : Finset (Pl L)} {N₀ : ℕ}
    {M E₀ : Fld} {cx : G} (h : Θ.Ok S N₀ M E₀ cx) :
    Θ.l₂.Prime ∧ (2 * m).choose m ≤ Θ.l₂ ∧ Θ.l₂ ≠ l ∧ N₀.Coprime Θ.l₂ ∧ AutomorphyLiftingStatement.IsHom (Gal L) Θ.θ ∧ LocalLiftingRing.Sm (Gal L) Θ.θ ∧
    (∀ g ∈ Gal L, Θ.θ g ^ Θ.l₂ = 1) ∧ (∀ (w : Pl L) P, w ≠ Θ.q₂ → TameTaylorWilesSystems.Ov w P → ∀ g ∈ CharactersWithLocalConditions.Ine P ⊓ Gal L, Θ.θ g = 1) ∧
    ∃ P, TameTaylorWilesSystems.Ov Θ.q₂ P ∧ ∃ g ∈ CharactersWithLocalConditions.Ine P ⊓ Gal L, Θ.θ g ≠ 1 :=
  ⟨h.pr.1, h.pr.2.1, h.pr.2.2.1, h.pr.2.2.2, h.hom.1, h.hom.2.1, h.hom.2.2, h.unr, Θ.Q₂, h.pl.2.1, h.ram⟩

theorem q2_off {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {Θ : ThD l L m} {S : Finset (Pl L)} {N₀ : ℕ}
    {M E₀ : Fld} {cx : G} (h : Θ.Ok S N₀ M E₀ cx) : Θ.q₂ ∉ UnitaryTraceFormula.ovP L l := fun hl =>
  (h.pl.2.2.2 l (Fact.out) hl).1 rfl

theorem sc_integralGLSubgroup {L : Fld} [NumberField L] {m : ℕ} {w : Pl L} (u : GL (Fin m) (Fv L w))
    (hu : ∃ x : Fv L w, ‖x‖ = 1 ∧ u.val = Matrix.scalar _ x) : u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  obtain ⟨x, hx, hux⟩ := hu
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hinv : (u⁻¹).val = Matrix.scalar _ x⁻¹ := by
    have h1 : u.val * (u⁻¹).val = 1 := u.mul_inv
    rw [hux] at h1
    have h2 : Matrix.scalar (Fin m) x * Matrix.scalar (Fin m) x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have h3 : Matrix.scalar (Fin m) x⁻¹ * (Matrix.scalar (Fin m) x * (u⁻¹).val) = Matrix.scalar (Fin m) x⁻¹ * 1 := by rw [h1]
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hx0, map_one, one_mul, mul_one] at h3
  refine Subgroup.subset_closure ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [hux, Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp [hx]
  · rw [hinv, Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp [hx]

end Classicality.UltrafilterThetaScalars
end
end
section

open Filter
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

noncomputable section
namespace Classicality.UltrafilterThetaConstancy
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars

variable {l : ℕ} [Fact l.Prime]

theorem fin_roots (k : ℕ) (hk : 0 < k) : {z : (Ol l)ˣ | z ^ k = 1}.Finite := by
  have hfin : {x : Ql l | x ∈ Polynomial.nthRoots k (1 : Ql l)}.Finite := (Polynomial.nthRoots k (1 : Ql l)).finite_toSet
  refine (hfin.preimage (f := fun z : (Ol l)ˣ => (((z : Ol l) : Ql l))) ?_).subset ?_
  · intro a _ b _ hab
    exact Units.ext (Subtype.ext hab)
  · intro z hz
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hz ⊢
    rw [Polynomial.mem_nthRoots hk]
    have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) hz
    simpa using this

theorem eventually_eq_ultraTheta_of_exists (U : Ultrafilter ℕ) (θ : G → (Ol l)ˣ) (γ : ℕ → G) (h : ∃ z : (Ol l)ˣ, ∀ᶠ n in (U : Filter ℕ), θ (γ n) = z) :
    ∀ᶠ n in (U : Filter ℕ), ((θ (γ n) : Ol l) : Ql l) = (thU U θ γ : Ql l) := by
  unfold thU; rw [dif_pos h]
  exact h.choose_spec.mono fun n hn => by rw [hn]; rfl

theorem exists_eventually_const_of_finite_order {L : Fld} (U : Ultrafilter ℕ) (θ : G → (Ol l)ˣ) (k : ℕ) (hk : 0 < k) (hθ : ∀ g ∈ Gal L, θ g ^ k = 1) (γ : ℕ → G)
    (hγ : ∀ n, γ n ∈ Gal L) : ∃ z : (Ol l)ˣ, ∀ᶠ n in (U : Filter ℕ), θ (γ n) = z :=
  ev_const U (fun n => θ (γ n)) _ (fin_roots k hk) (Eventually.of_forall fun n => hθ _ (hγ n))

theorem eventually_eq_ultraTheta {L : Fld} (U : Ultrafilter ℕ) (θ : G → (Ol l)ˣ) (k : ℕ) (hk : 0 < k) (hθ : ∀ g ∈ Gal L, θ g ^ k = 1) (γ : ℕ → G)
    (hγ : ∀ n, γ n ∈ Gal L) : ∀ᶠ n in (U : Filter ℕ), ((θ (γ n) : Ol l) : Ql l) = (thU U θ γ : Ql l) :=
  eventually_eq_ultraTheta_of_exists U θ γ (exists_eventually_const_of_finite_order U θ k hk hθ γ hγ)

theorem ultraTheta_const (U : Ultrafilter ℕ) (θ : G → (Ol l)ˣ) (g : G) : (thU U θ (fun _ => g) : Ql l) = ((θ g : Ol l) : Ql l) := by
  have h := eventually_eq_ultraTheta_of_exists U θ (fun _ => g) ⟨θ g, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨n, hn⟩ := h.exists
  exact hn.symm

theorem ultraTheta_relation {L : Fld} (U : Ultrafilter ℕ) (θ : G → (Ol l)ˣ) (k : ℕ) (hk : 0 < k) (hθ : ∀ g ∈ Gal L, θ g ^ k = 1)
    (γs : Fin 3 → ℕ → G) (hγ : ∀ i n, γs i n ∈ Gal L) (R : Ql l → Ql l → Ql l → Prop)
    (hR : ∀ᶠ n in (U : Filter ℕ), R ((θ (γs 0 n) : Ol l) : Ql l) ((θ (γs 1 n) : Ol l) : Ql l) ((θ (γs 2 n) : Ol l) : Ql l)) :
    R (thU U θ (γs 0) : Ql l) (thU U θ (γs 1) : Ql l) (thU U θ (γs 2) : Ql l) := by
  have h0 := eventually_eq_ultraTheta U θ k hk hθ _ (hγ 0)
  have h1 := eventually_eq_ultraTheta U θ k hk hθ _ (hγ 1)
  have h2 := eventually_eq_ultraTheta U θ k hk hθ _ (hγ 2)
  obtain ⟨n, hn, e0, e1, e2⟩ := (hR.and (h0.and (h1.and h2))).exists
  rwa [e0, e1, e2] at hn

end Classicality.UltrafilterThetaConstancy
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.UnramifiedTwistCharacter
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy

theorem isFrobenius_mul_inertia {L : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {φ h : G} (hφ : CharactersWithLocalConditions.IsFrob L P φ) (hh : h ∈ Ine P ⊓ Gal L) :
    CharactersWithLocalConditions.IsFrob L P (φ * h) := by
  refine ⟨mul_mem hφ.1 hh.2, fun x => ?_⟩
  set N := Nat.card (𝓞 L ⧸ P.under (𝓞 L))
  have hN : N ≠ 0 := by
    intro h0
    have := hφ.2 0
    change φ • (0 : Zb) - 0 ^ N ∈ P at this
    rw [h0, pow_zero, smul_zero, zero_sub, neg_mem_iff] at this
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hy : h • x - x ∈ P := hh.1 x
  have hφy : φ • (h • x - x) ∈ P := by
    have e := hφ.2 (h • x - x)
    have : (φ • (h • x - x) - (h • x - x) ^ N) + (h • x - x) ^ N ∈ P := P.add_mem e (P.pow_mem_of_mem hy N (Nat.pos_of_ne_zero hN))
    rwa [sub_add_cancel] at this
  have : (φ * h) • x - x ^ N = φ • (h • x - x) + (φ • x - x ^ N) := by
    rw [mul_smul, smul_sub]; ring
  rw [this]; exact P.add_mem hφy (hφ.2 x)

theorem chi_unr {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] (χ : G → (Ol l)ˣ)
    (hh : AutomorphyLiftingStatement.IsHom (Gal ⊥) χ)
    (hF : ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    (w : Pl L) (P : Ideal Zb) (hw : w ∉ UnitaryTraceFormula.ovP L l) (hP : TameTaylorWilesSystems.Ov w P) (g : G) (hg : g ∈ Ine P ⊓ Gal L) : χ g = 1 := by
  have hmul : ∀ a b, χ (a * b) = χ a * χ b := fun a b => hh a (gal_bot a) b (gal_bot b)
  have := hP.1
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  have e1 := hF w φ hw ⟨P, hP, hφ⟩
  have e2 := hF w (φ * g) hw ⟨P, hP, isFrobenius_mul_inertia hP.1 hφ hg⟩
  rw [mul_inv_rev, hmul, Units.val_mul, ← e1] at e2
  have e3 : χ g⁻¹ = 1 := by
    have : χ g⁻¹ * χ φ⁻¹ = 1 * χ φ⁻¹ := Units.ext (by rw [Units.val_mul, one_mul]; exact e2)
    exact mul_right_cancel this
  have e4 : χ 1 = 1 := by
    have : χ 1 * χ 1 = 1 * χ 1 := by rw [← hmul, mul_one, one_mul]
    exact mul_right_cancel this
  have : χ g * χ g⁻¹ = 1 := by rw [← hmul, mul_inv_cancel, e4]
  rwa [e3, mul_one] at this

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ}

omit [Rank] in
theorem zpow_val (u : (Ol l)ˣ) (j : ℤ) : (((u ^ j : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l) ^ j := by
  have := map_zpow (Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom) u j
  have h2 := congrArg Units.val this
  rw [Units.val_zpow_eq_zpow_val] at h2
  exact h2

theorem gen_characterTwistedRep (𝒢 : GaloisInput X) (j : ℤ) (g : G) :
    (AutomorphyLiftingStatement.gen (characterTwistedRep 𝒢 j) g).val = ((((𝒢.χ g : Ol l) : Ql l)) ^ j) • (AutomorphyLiftingStatement.gen 𝒢.R' g).val := by
  ext a b
  change algebraMap (Ol l) (Ql l) ((characterTwistedRep 𝒢 j g).val a b) =
    ((((𝒢.χ g : Ol l) : Ql l)) ^ j) * algebraMap (Ol l) (Ql l) ((𝒢.R' g).val a b)
  rw [characterTwistedRep, scalarGL_mul_val, Matrix.smul_apply, smul_eq_mul, map_mul, ← zpow_val]; rfl

theorem characterTwistedRep_unramified (𝒢 : GaloisInput X) (j : ℤ) {S : Finset (Pl L)} (h : 𝒢.Ok S ix Θ N₀) (P : Ideal Zb) (w : Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l)
    (hS : w ∉ S) (hP : TameTaylorWilesSystems.Ov w P) : AutomorphyLiftingStatement.Unram L P (characterTwistedRep 𝒢 j) := fun g hg => by
  have h1 : 𝒢.χ g = 1 := chi_unr 𝒢.χ h.chi.1 h.chi.2.2 w P hw hP g hg
  have h2 : 𝒢.R' g = 1 := h.res.2.1 w P hS hP g hg
  simp only [characterTwistedRep, h1, h2, one_zpow, mul_one]
  exact map_one _

omit [Rank] in
theorem unit_ne (u : (Ol l)ˣ) : ((u : Ol l) : Ql l) ≠ 0 := fun h0 => u.ne_zero (Subtype.ext h0)

theorem chi_mul {S : Finset (Pl L)} (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (a b : G) : 𝒢.χ (a * b) = 𝒢.χ a * 𝒢.χ b :=
  h.chi.1 a (gal_bot a) b (gal_bot b)

theorem characterTwistedRep_isRep {S : Finset (Pl L)} (𝒢 : GaloisInput X) (j : ℤ) (h : 𝒢.Ok S ix Θ N₀) : AutomorphyLiftingStatement.IsRep (Gal L) (characterTwistedRep 𝒢 j) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [characterTwistedRep]
    rw [chi_mul 𝒢 h, mul_zpow, scalarGL_mul₂, h.res.1.1 a ha b hb, mul_assoc (scG _ _), ← mul_assoc (scG _ (𝒢.χ b ^ j)),
      scalarGL_comm (𝒢.χ b ^ j) (𝒢.R' a)]
    simp only [mul_assoc]
  · have e : (fun g => (AutomorphyLiftingStatement.gen (characterTwistedRep 𝒢 j) g).val) = fun g => ((((𝒢.χ g : Ol l) : Ql l)) ^ j) • (AutomorphyLiftingStatement.gen 𝒢.R' g).val :=
      funext fun g => gen_characterTwistedRep 𝒢 j g
    rw [e]
    exact ((h.chi.2.1.mono fun g _ => gal_bot g).zpow₀ j fun g _ => Or.inl (unit_ne _)).smul h.res.1.2

theorem characterTwistedRep_unramified_of_subset {S S' : Finset (Pl L)} {M : Fld} (𝒢 : GaloisInput X) (j : ℤ) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx)
    (hS : S ⊆ S') (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S') :
    ∀ (w : Pl L) P, w ∉ S' ∨ w = Θ.q₂ ∨ w = cP Θ.q₂ → TameTaylorWilesSystems.Ov w P → AutomorphyLiftingStatement.Unram L P (characterTwistedRep 𝒢 j) := by
  intro w P hw hP
  obtain ⟨r, hr, hrq⟩ := UnitarySimilitudeShimura.B1.exists_prime_mem Θ.q₂
  have hoff := hΘ.pl.2.2.2 r hr hrq
  rcases hw with hw | rfl | rfl
  · exact characterTwistedRep_unramified 𝒢 j h P w (fun h' => hw (hl w h')) (fun h' => hw (hS h')) hP
  · exact characterTwistedRep_unramified 𝒢 j h P _ (q2_off hΘ) (fun h' => hoff.2.2.1 _ h' hrq) hP
  · refine characterTwistedRep_unramified 𝒢 j h P _ (fun h' => q2_off hΘ ((UnitarySimilitudeShimura.E.nat_mem_cPl _ l).1 h')) (fun h' => hoff.2.2.1 _ h' ?_) hP
    exact (UnitarySimilitudeShimura.E.nat_mem_cPl _ r).2 hrq

end

end Classicality.UnramifiedTwistCharacter
end
end
section

open Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.IntegralCharacterApproximation
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter

variable {l : ℕ} [Fact l.Prime]

theorem mem_integerRing_iff_norm_le_one (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_integerRing_le_one (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := (mem_integerRing_iff_norm_le_one _).1 x.2

theorem norm_unit (u : (Ol l)ˣ) : ‖((u : Ol l) : Ql l)‖ = 1 := by
  have h1 := norm_integerRing_le_one (u : Ol l)
  have h2 := norm_integerRing_le_one ((u⁻¹ : (Ol l)ˣ) : Ol l)
  have h3 : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  nlinarith [norm_nonneg ((u : Ol l) : Ql l), norm_nonneg (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)]

theorem um (x y : Ql l) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem norm_lim (U : Ultrafilter ℕ) (f : ℕ → (Ol l)ˣ) (c : Ql l) (h : Tendsto (fun n => ((f n : Ol l) : Ql l)) (U : Filter ℕ) (𝓝 c)) :
    ‖c‖ = 1 := by
  have h2 := (continuous_norm.tendsto c).comp h
  have h3 : (fun n => ‖((f n : Ol l) : Ql l)‖) = fun _ => (1 : ℝ) := funext fun n => norm_unit _
  simp only [Function.comp_def, h3] at h2
  exact (tendsto_nhds_unique tendsto_const_nhds h2).symm

section
variable [Rank] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M : Fld}

theorem gen_le (R : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (g : G) (a b : Fin Rank.r) : ‖(AutomorphyLiftingStatement.gen R g).val a b‖ ≤ 1 :=
  norm_integerRing_le_one ((R g).val a b)

theorem norm_ultraChi (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (γ : ℕ → G) (hγ : IsGaloisSequence L γ) : ‖(𝒢.χU γ : Ql l)‖ = 1 :=
  norm_lim U (fun n => 𝒢.χ (γ n)) _ (h.chU γ hγ)

theorem eventually_norm_zpow_sub_ultraChi_lt_one (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (γ : ℕ → G) (hγ : IsGaloisSequence L γ) (j : ℤ) :
    ∀ᶠ n in (U : Filter ℕ), ‖(((𝒢.χ (γ n) : Ol l) : Ql l)) ^ j - (𝒢.χU γ : Ql l) ^ j‖ < 1 := by
  have hT : Tendsto (fun n => (((𝒢.χ (γ n) : Ol l) : Ql l)) ^ j) (U : Filter ℕ) (𝓝 ((𝒢.χU γ : Ql l) ^ j)) :=
    ((continuousAt_zpow₀ _ j (Or.inl (Units.ne_zero _))).tendsto).comp (h.chU γ hγ)
  have := (Metric.tendsto_nhds.1 hT) 1 one_pos
  exact this.mono fun n hn => by rwa [dist_eq_norm] at hn

theorem eventually_norm_rho2_sub_lt_one (𝒢 : GaloisInput X) (j : ℤ) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx) (γ : ℕ → G) (hγ : IsGaloisSequence L γ) :
    ∀ᶠ n in (U : Filter ℕ), ∀ a b,
      ‖(ultraTwistedRep 𝒢 Θ j γ).val a b - ((Θ.θ (γ n) : Ol l) : Ql l) * (AutomorphyLiftingStatement.gen (characterTwistedRep 𝒢 j) (γ n)).val a b‖ < 1 := by
  have e1 := eventually_eq_ultraTheta U Θ.θ Θ.l₂ hΘ.pr.1.pos hΘ.hom.2.2 γ hγ
  filter_upwards [e1, h.res.2.2 γ hγ, eventually_norm_zpow_sub_ultraChi_lt_one 𝒢 h γ hγ j] with n h1 h2 h3 a b
  rw [ultraTwistedRep, scalarGL_mul_val, Matrix.smul_apply, smul_eq_mul, gen_characterTwistedRep, Matrix.smul_apply, smul_eq_mul, cU, Units.val_mul,
    Units.val_zpow_eq_zpow_val, ← h1]
  set t := ((Θ.θ (γ n) : Ol l) : Ql l)
  set d := (𝒢.χU γ : Ql l) ^ j
  set c := (((𝒢.χ (γ n) : Ol l) : Ql l)) ^ j
  set x := (𝒢.ρ γ).val a b
  set y := (AutomorphyLiftingStatement.gen 𝒢.R' (γ n)).val a b
  have e : t * d * x - t * (c * y) = t * (d * (x - y) + (d - c) * y) := by ring
  have hd : ‖d‖ = 1 := by rw [norm_zpow, norm_ultraChi 𝒢 h γ hγ, one_zpow]
  rw [e, norm_mul, norm_unit, one_mul]
  refine lt_of_le_of_lt (um _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hd, one_mul]; exact h2 a b
  · rw [norm_mul, norm_sub_rev]
    calc ‖c - d‖ * ‖y‖ ≤ ‖c - d‖ * 1 := mul_le_mul_of_nonneg_left (gen_le _ _ a b) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h3
end

end Classicality.IntegralCharacterApproximation
end
end
section

open Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.TwistedRepMultiplicativity
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M : Fld}

theorem ultraTheta_mul (hΘ : Θ.Ok S N₀ M E₀ cx) (a b : ℕ → G) (ha : IsGaloisSequence L a) (hb : IsGaloisSequence L b) :
    thU U Θ.θ (a * b) = thU U Θ.θ a * thU U Θ.θ b := by
  have hab : IsGaloisSequence L (a * b) := fun n => mul_mem (ha n) (hb n)
  refine Units.ext ?_
  rw [Units.val_mul]
  refine ultraTheta_relation U Θ.θ Θ.l₂ hΘ.pr.1.pos hΘ.hom.2.2 ![a, b, a * b] ?_ (fun x y z => z = x * y) ?_
  · intro i n; fin_cases i
    exacts [ha n, hb n, hab n]
  · refine Eventually.of_forall fun n => ?_
    show ((Θ.θ (a n * b n) : Ol l) : Ql l) = ((Θ.θ (a n) : Ol l) : Ql l) * ((Θ.θ (b n) : Ol l) : Ql l)
    rw [hΘ.hom.1 _ (ha n) _ (hb n), Units.val_mul, Subring.coe_mul]

theorem ultraChi_mul (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (a b : ℕ → G) (ha : IsGaloisSequence L a) (hb : IsGaloisSequence L b) :
    𝒢.χU (a * b) = 𝒢.χU a * 𝒢.χU b := by
  have hab : IsGaloisSequence L (a * b) := fun n => mul_mem (ha n) (hb n)
  refine Units.ext ?_
  rw [Units.val_mul]
  refine tendsto_nhds_unique (h.chU _ hab) ?_
  have e : (fun n => (((𝒢.χ ((a * b) n) : Ol l) : Ql l))) = fun n => ((𝒢.χ (a n) : Ol l) : Ql l) * ((𝒢.χ (b n) : Ol l) : Ql l) :=
    funext fun n => by rw [Pi.mul_apply, chi_mul 𝒢 h, Units.val_mul, Subring.coe_mul]
  rw [e]; exact (h.chU _ ha).mul (h.chU _ hb)

theorem ultraTwistScalar_mul (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M E₀ cx) (j : ℤ) (a b : ℕ → G) (ha : IsGaloisSequence L a) (hb : IsGaloisSequence L b) :
    cU 𝒢 Θ j (a * b) = cU 𝒢 Θ j a * cU 𝒢 Θ j b := by
  simp only [cU]; rw [ultraTheta_mul hΘ a b ha hb, ultraChi_mul 𝒢 h a b ha hb, mul_zpow]; exact mul_mul_mul_comm _ _ _ _

theorem ultraTwistedRep_mul (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M E₀ cx) (j : ℤ) (a b : ℕ → G) (ha : IsGaloisSequence L a) (hb : IsGaloisSequence L b) :
    ultraTwistedRep 𝒢 Θ j (a * b) = ultraTwistedRep 𝒢 Θ j a * ultraTwistedRep 𝒢 Θ j b := by
  simp only [ultraTwistedRep]
  rw [ultraTwistScalar_mul 𝒢 h hΘ j a b ha hb, h.seq.mul a b ha hb, scalarGL_mul₂, mul_assoc (scG _ _), ← mul_assoc (scG _ (cU 𝒢 Θ j b)),
    scalarGL_comm (cU 𝒢 Θ j b) (𝒢.ρ a)]
  simp only [mul_assoc]

theorem span_ultraTwistedRep_eq_top (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (j : ℤ) :
    Submodule.span (Ql l) ((fun γ => (ultraTwistedRep 𝒢 Θ j γ).val) '' {γ | IsGaloisSequence L γ}) = ⊤ := by
  rw [eq_top_iff, ← h.irr]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have e : (𝒢.ρ γ).val = ((cU 𝒢 Θ j γ)⁻¹ : (Ql l)ˣ).val • (ultraTwistedRep 𝒢 Θ j γ).val := by
    rw [ultraTwistedRep, scalarGL_mul_val, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  simp only [SetLike.mem_coe]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγ, rfl⟩)

end Classicality.TwistedRepMultiplicativity
end
end
section

open Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb Zb)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

noncomputable section
namespace Classicality.ClosedCharacterValues
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation

variable {l : ℕ} [Fact l.Prime]

theorem isClosed_range_algebraMap_padic₄ : IsClosed (Set.range (algebraMap ℚ_[l] (Ql l))) := by
  have hi : Isometry (algebraMap ℚ_[l] (Ql l)) :=
    AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[l] (Ql l)) fun x => PadicAlgCl.norm_extends l x
  exact hi.isUniformInducing.isComplete_range.isClosed

theorem near_one (f : G → Ql l) (hf : ContinuousOn f (Gal ⊥)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal M, ‖f h - f 1‖ < ε := by
  have hc : ContinuousAt f 1 := hf.continuousAt (by
    have : (Gal (⊥ : Fld) : Set G) = Set.univ := Set.eq_univ_of_forall gal_bot
    rw [this]; exact Filter.univ_mem)
  have h1 : f ⁻¹' Metric.ball (f 1) ε ∈ 𝓝 (1 : G) := hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  obtain ⟨M, hM, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h1
  exact ⟨M, hM, fun h hh => by have := hsub hh; rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this⟩

theorem hom_one (χ : G → (Ol l)ˣ) (hh : AutomorphyLiftingStatement.IsHom (Gal ⊥) χ) : χ 1 = 1 := by
  have : χ 1 * χ 1 = 1 * χ 1 := by rw [← hh 1 (gal_bot 1) 1 (gal_bot 1), mul_one, one_mul]
  exact mul_right_cancel this

theorem hom_inv (χ : G → (Ol l)ˣ) (hh : AutomorphyLiftingStatement.IsHom (Gal ⊥) χ) (g : G) : χ g⁻¹ = (χ g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hh _ (gal_bot _) _ (gal_bot _), inv_mul_cancel, hom_one χ hh]

theorem chi_mem {L : Fld} [NumberField L] (χ : G → (Ol l)ˣ) (hh : AutomorphyLiftingStatement.IsHom (Gal ⊥) χ)
    (hc : ContinuousOn (fun g => ((χ g : Ol l) : Ql l)) (Gal ⊥))
    (hF : ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    (g : G) (hg : g ∈ Gal L) : ((χ g : Ol l) : Ql l) ∈ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  rw [← isClosed_range_algebraMap_padic₄.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, hM, hnear⟩ := near_one _ hc ε hε
  have hN : FiniteDimensional ℚ (L ⊔ M : Fld) := IntermediateField.finiteDimensional_sup L M
  obtain ⟨P, hPm, hoff, -, -, φ, hφ, hrel⟩ := TotallyRealModularity.chebotarevDegreeOne_holds L (L ⊔ M) le_sup_left hN g hg {l}
  obtain ⟨w, hw⟩ := SimpleTraceFormula.Aux.under_place L P hPm
  have hOv : TameTaylorWilesSystems.Ov w P := ⟨hPm, hw⟩
  have hwl : w ∉ UnitaryTraceFormula.ovP L l := fun h => by
    refine hoff l (Finset.mem_singleton_self l) Fact.out ?_
    have h2 : ((l : ℕ) : 𝓞 L) ∈ Ideal.under (𝓞 L) P := by rw [hw]; exact h
    rw [Ideal.under, Ideal.mem_comap, map_natCast] at h2
    exact h2
  have e1 := hF w φ hwl ⟨P, hOv, hφ⟩
  refine ⟨((χ φ : Ol l) : Ql l), ⟨(Ideal.absNorm w.asIdeal : ℚ_[l])⁻¹, ?_⟩, ?_⟩
  · have e1' : (((χ φ⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = (Ideal.absNorm w.asIdeal : Ql l) := by rw [e1]; simp
    rw [map_inv₀, map_natCast, ← e1', hom_inv χ hh]
    have h3 : ((χ φ : Ol l) : Ql l) * ((((χ φ)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    rw [eq_inv_of_mul_eq_one_right h3, inv_inv]
  · have hmem : φ⁻¹ * g ∈ Gal M := IntermediateField.fixingSubgroup_antitone le_sup_right hrel
    have e2 : χ g = χ φ * χ (φ⁻¹ * g) := by rw [← hh _ (gal_bot _) _ (gal_bot _), mul_inv_cancel_left]
    have hn := hnear _ hmem
    rw [hom_one χ hh] at hn
    rw [dist_eq_norm, e2, Units.val_mul, Subring.coe_mul]
    have : ((χ φ : Ol l) : Ql l) * ((χ (φ⁻¹ * g) : Ol l) : Ql l) - ((χ φ : Ol l) : Ql l) =
        ((χ φ : Ol l) : Ql l) * (((χ (φ⁻¹ * g) : Ol l) : Ql l) - ((1 : (Ol l)ˣ) : Ol l)) := by
      rw [Units.val_one]; push_cast; ring
    rw [this, norm_mul, norm_unit, one_mul]; exact hn

end Classicality.ClosedCharacterValues
end
end
section

open Filter Topology NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb Zb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.TwistedRepFiniteCoefficients
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.ClosedCharacterValues

variable {l : ℕ} [Fact l.Prime]

theorem mem_subfieldIntegers_iff₂ {E : Cf l} (x : Ql l) : x ∈ OE E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := by
  rw [LocalLiftingRing.OE, Subring.mem_inf, ← mem_integerRing_iff_norm_le_one]; rfl

def muF (k : ℕ) : Cf l := IntermediateField.adjoin ℚ_[l] {x : Ql l | x ^ k = 1}

theorem rootsOfUnityField_finiteDimensional (k : ℕ) (hk : 0 < k) : FiniteDimensional ℚ_[l] (muF (l := l) k) := by
  have hfin : {x : Ql l | x ^ k = 1}.Finite := by
    refine ((Polynomial.nthRoots k (1 : Ql l)).finite_toSet).subset fun x hx => ?_
    show x ∈ Polynomial.nthRoots k (1 : Ql l)
    rw [Polynomial.mem_nthRoots hk]; exact hx
  have : Finite {x : Ql l | x ^ k = 1} := hfin.to_subtype
  refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
  refine ⟨X ^ k - 1, monic_X_pow_sub_C 1 hk.ne', ?_⟩
  have hx' : x ^ k = 1 := hx
  simp [hx']

theorem mem_rootsOfUnityField (k : ℕ) (x : Ql l) (hx : x ^ k = 1) : x ∈ muF (l := l) k := IntermediateField.subset_adjoin _ _ hx

theorem ultraTheta_pow_eq_one {L : Fld} (U : Ultrafilter ℕ) (θ : G → (Ol l)ˣ) (k : ℕ) (hk : 0 < k) (hθ : ∀ g ∈ Gal L, θ g ^ k = 1) (γ : ℕ → G)
    (hγ : ∀ n, γ n ∈ Gal L) : (thU U θ γ : Ql l) ^ k = 1 := by
  obtain ⟨n, hn⟩ := (eventually_eq_ultraTheta U θ k hk hθ γ hγ).exists
  rw [← hn]
  have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hθ _ (hγ n))
  simpa using this

theorem norm_ultraTheta {L : Fld} (U : Ultrafilter ℕ) (θ : G → (Ol l)ˣ) (k : ℕ) (hk : 0 < k) (hθ : ∀ g ∈ Gal L, θ g ^ k = 1)
    (γ : ℕ → G) (hγ : ∀ n, γ n ∈ Gal L) : ‖(thU U θ γ : Ql l)‖ = 1 := by
  have h := congrArg norm (ultraTheta_pow_eq_one U θ k hk hθ γ hγ)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 h

section
variable [Rank] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M E₀ : Fld} {cx : G}

theorem ultraChi_mem_range (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (γ : ℕ → G) (hγ : IsGaloisSequence L γ) :
    (𝒢.χU γ : Ql l) ∈ Set.range (algebraMap ℚ_[l] (Ql l)) :=
  isClosed_range_algebraMap_padic₄.mem_of_tendsto (h.chU γ hγ) (Eventually.of_forall fun n => chi_mem 𝒢.χ h.chi.1 h.chi.2.1 h.chi.2.2 _ (hγ n))

theorem ultraTwistedRep_entries_mem_integers (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M E₀ cx) (j : ℤ) :
    ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ a, (∀ n, a n ∈ Gal L) → ∀ i i', (ultraTwistedRep 𝒢 Θ j a).val i i' ∈ OE E' := by
  obtain ⟨E₁, hfd, hE₁⟩ := h.seq.fin
  have hk := hΘ.pr.1.pos
  have := rootsOfUnityField_finiteDimensional (l := l) Θ.l₂ hk
  refine ⟨E₁ ⊔ muF Θ.l₂, IntermediateField.finiteDimensional_sup _ _, fun a ha i i' => ?_⟩
  have h1 := (mem_subfieldIntegers_iff₂ _).1 (hE₁ a ha i i')
  rw [ultraTwistedRep, scalarGL_mul_val, Matrix.smul_apply, smul_eq_mul, cU, Units.val_mul, Units.val_zpow_eq_zpow_val, mem_subfieldIntegers_iff₂]
  obtain ⟨y, hy⟩ := ultraChi_mem_range 𝒢 h a ha
  have hχ : ‖(𝒢.χU a : Ql l)‖ = 1 := norm_ultraChi 𝒢 h a ha
  refine ⟨mul_mem (mul_mem ?_ (zpow_mem ?_ j)) ?_, ?_⟩
  · exact (le_sup_right : muF Θ.l₂ ≤ E₁ ⊔ muF Θ.l₂) (mem_rootsOfUnityField _ _ (ultraTheta_pow_eq_one U Θ.θ _ hk hΘ.hom.2.2 a ha))
  · rw [← hy]; exact IntermediateField.algebraMap_mem _ y
  · exact (le_sup_left : E₁ ≤ E₁ ⊔ muF Θ.l₂) h1.1
  · rw [norm_mul, norm_mul, norm_zpow, hχ, one_zpow, mul_one, norm_ultraTheta U Θ.θ _ hk hΘ.hom.2.2 a ha, one_mul]
    exact h1.2
end

end Classicality.TwistedRepFiniteCoefficients
end
end
section

open Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.TwistedMatrixEntries
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.ClosedCharacterValues Classicality.TwistedRepFiniteCoefficients

variable {l : ℕ} [Fact l.Prime]

theorem um2 (x y : Ql l) (ε : ℝ) (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) : ‖x + y‖ ≤ ε := (um x y).trans (max_le hx hy)

def tw (θ χ : G → (Ol l)ˣ) (j : ℤ) (g : G) : (Ol l)ˣ := θ g * χ g ^ j

def twistedLevelMatrix {m : ℕ} (θ χ : G → (Ol l)ˣ) (j : ℤ) (ρ : G → Matrix (Fin m) (Fin m) (Ol l)) (g : G) : Matrix (Fin m) (Fin m) (Ol l) :=
  ((tw θ χ j g : (Ol l)ˣ) : Ol l) • ρ g

theorem twistedLevelMatrix_map {m : ℕ} (θ χ : G → (Ol l)ˣ) (j : ℤ) (ρ : G → Matrix (Fin m) (Fin m) (Ol l)) (g : G) :
    ((twistedLevelMatrix θ χ j ρ g).map (↑) : Matrix (Fin m) (Fin m) (Ql l)) =
      (((tw θ χ j g : (Ol l)ˣ) : Ol l) : Ql l) • ((ρ g).map (↑) : Matrix (Fin m) (Fin m) (Ql l)) := by
  ext a b; simp [twistedLevelMatrix, Matrix.map_apply, Matrix.smul_apply]

theorem est (u t x x' : Ql l) (ε : ℝ) (hu : ‖u‖ = 1) (ht : ‖t - 1‖ ≤ ε) (hx' : ‖x'‖ ≤ 1) (hxx : ‖x' - x‖ ≤ ε) :
    ‖u * t * x' - u * x‖ ≤ ε := by
  have e : u * t * x' - u * x = u * ((t - 1) * x' + (x' - x)) := by ring
  rw [e, norm_mul, hu, one_mul]
  refine um2 _ _ ε ?_ hxx
  rw [norm_mul]
  calc ‖t - 1‖ * ‖x'‖ ≤ ε * 1 := mul_le_mul ht hx' (norm_nonneg _) ((norm_nonneg _).trans ht)
    _ = ε := mul_one ε

theorem tw_mul {L : Fld} (θ χ : G → (Ol l)ˣ) (j : ℤ) (hθ : AutomorphyLiftingStatement.IsHom (Gal L) θ) (hχ : ∀ a b, χ (a * b) = χ a * χ b)
    (g h : G) (hg : g ∈ Gal L) (hh : h ∈ Gal L) : tw θ χ j (g * h) = tw θ χ j g * tw θ χ j h := by
  simp only [tw]; rw [hθ g hg h hh, hχ, mul_zpow]; exact mul_mul_mul_comm _ _ _ _

theorem tw_val (θ χ : G → (Ol l)ˣ) (j : ℤ) (g : G) :
    (((tw θ χ j g : (Ol l)ˣ) : Ol l) : Ql l) = ((θ g : Ol l) : Ql l) * (((χ g : Ol l) : Ql l)) ^ j := by
  rw [tw, Units.val_mul, Subring.coe_mul, zpow_val]

theorem ent {m : ℕ} (θ χ : G → (Ol l)ˣ) (j : ℤ) (ρ ρ' : G → Matrix (Fin m) (Fin m) (Ol l)) (g g' : G) (a b : Fin m) :
    ((twistedLevelMatrix θ χ j ρ g - twistedLevelMatrix θ χ j ρ' g').map (↑) : Matrix (Fin m) (Fin m) (Ql l)) a b =
      (((tw θ χ j g : (Ol l)ˣ) : Ol l) : Ql l) * ((ρ g a b : Ol l) : Ql l) -
        (((tw θ χ j g' : (Ol l)ˣ) : Ol l) : Ql l) * ((ρ' g' a b : Ol l) : Ql l) := by
  simp [twistedLevelMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]

theorem lp_pos (K : ℕ) : 0 < ‖(l : Ql l)‖ ^ K := by
  apply pow_pos; rw [norm_pos_iff]; exact_mod_cast (Fact.out : l.Prime).ne_zero

end Classicality.TwistedMatrixEntries
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb Zb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace UniformiserComparison
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
  {Lc : Classicality.LocalDataAtPrime l (OE E) E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

theorem unif_eq (hloc : Classicality.IsLoc Lc pv κ) (v : Lc.V) (e : Fv L (pv v) →+* Ql l) (h3 : ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1) :
    ‖e (SymplecticTransfer.unif (pv v) : (Fv L (pv v))ˣ)‖ = ‖e (κ v (Lc.ϖ v : Lc.K v))‖ := by
  have hle : ∀ y : Lc.K v, y ∈ Lc.Ov v → ‖e (κ v y)‖ ≤ 1 := fun y hy => (h3 _).1 ((hloc.int v y).1 hy)
  have hϖ0 : κ v (Lc.ϖ v : Lc.K v) ≠ 0 := (map_ne_zero (κ v)).2 (Lc.ϖ v).ne_zero
  have h1 : ‖κ v (Lc.ϖ v : Lc.K v)‖ < 1 := by
    have hn : ¬ Valued.v (κ v ((Lc.ϖ v)⁻¹ : (Lc.K v)ˣ).val) ≤ 1 := fun h => (Lc.mem v).2 ((hloc.int v _).2 h)
    rw [← NonPolarizableAndCovers.TeichmullerRepresentatives.nle, Units.val_inv_eq_inv_val, map_inv₀, norm_inv, not_le] at hn
    exact (one_lt_inv₀ (norm_pos_iff.2 hϖ0)).1 hn
  have hab := NonPolarizableAndCovers.TeichmullerRepresentatives.e_unif e h3 _ h1
  have hb1 := NonPolarizableAndCovers.UniformiserEmbeddings.e_unif_lt e h3
  have ha0 : 0 < ‖e (κ v (Lc.ϖ v : Lc.K v))‖ := norm_pos_iff.2 ((map_ne_zero e).2 hϖ0)
  set U := (SymplecticTransfer.unif (pv v) : (Fv L (pv v))ˣ) with hU
  have hx0 : (κ v).symm (U : Fv L (pv v)) ≠ 0 := (map_ne_zero _).2 U.ne_zero
  obtain ⟨k, u, hu1, hu2, hx⟩ := Lc.fac v (Units.mk0 _ hx0)
  have hUk : (U : Fv L (pv v)) = κ v (Lc.ϖ v : Lc.K v) ^ k * κ v (u : Lc.K v) := by
    have := congrArg (fun z : (Lc.K v)ˣ => κ v z.val) hx
    simp only [Units.val_mk0, RingEquiv.apply_symm_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul,
      map_zpow₀] at this
    exact this
  have hu : ‖e (κ v (u : Lc.K v))‖ = 1 := by
    have a1 := hle _ hu1
    have a2 := hle _ hu2
    have a3 : ‖e (κ v (u : Lc.K v))‖ * ‖e (κ v (u⁻¹ : (Lc.K v)ˣ).val)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, norm_one]
    refine le_antisymm a1 ?_
    calc (1 : ℝ) = _ := a3.symm
      _ ≤ ‖e (κ v (u : Lc.K v))‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ = _ := mul_one _
  have hk : ‖e (U : Fv L (pv v))‖ = ‖e (κ v (Lc.ϖ v : Lc.K v))‖ ^ k := by
    rw [hUk, map_mul, map_zpow₀, norm_mul, norm_zpow, hu, mul_one]
  exact NonPolarizableAndCovers.LocalUniformizer.unif_real ha0 hab hb1 hk

end UniformiserComparison
end NonPolarizableAndCovers
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb Zb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace DecompositionEmbedding
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
  {Lc : Classicality.LocalDataAtPrime l (OE E) E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}
  {v₀ : Lc.V} {j : Qb →+* Ql l} {em : PadicHodge.Γ l → Lc.Emb} {T : Finset (PadicHodge.Γ l)}

theorem embeddingData_of_embeddingMatch (hloc : Classicality.IsLoc Lc pv κ) (V₀ : UnitarySimilitudeShimura.Over L (pv v₀)) (hj : PadicHodge.Ind j V₀.P) (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T)
    (hD : EichlerShimuraIwahori.RDw) {f : ℕ} (hq : UnitarySimilitudeShimura.qw (pv v₀) = l ^ f) :
    Classicality.EmbeddingRepresentatives (PadicHodge.localGaloisComap j L V₀.P) f T (fun δ => Classicality.piE Lc (em δ)) := by
  obtain ⟨e, σ₀, hc, he, h3, hσ⟩ := CompletionEmbeddingExistence.exists_completion_embedding_extension hloc v₀ V₀ hj
  have hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x) := fun x => by
    rw [hσ, RingEquiv.apply_symm_apply, he]
  have hlP : (l : Zb) ∈ V₀.P := (hj _).2 (by simpa using DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := l))
  have hRD := ((hD l L (pv v₀) V₀ hlP).2 j hj f hq).1
  have fixL : ∀ g ∈ PadicHodge.localGaloisComap j L V₀.P, ∀ x : L, g (j (algebraMap L Qb x)) = j (algebraMap L Qb x) :=
    fun g hg x => NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_k V₀ hj hg x
  have sameK : ∀ δ δ' : PadicHodge.Γ l, em δ' = em δ → Classicality.SameFixedFieldEmbedding (PadicHodge.localGaloisComap j L V₀.P) δ δ' := by
    intro δ δ' hee a ha
    have hγ : δ⁻¹ * δ' ∈ PadicHodge.localGaloisComap j L V₀.P := NonPolarizableAndCovers.LocalUniformizer.mem_localSubgroup_of_fixes hj fun x => by
      rw [← hσ₀, AlgEquiv.mul_apply, EmbeddingOfField.same_of_em hloc hM σ₀ hσ₀ hee, AlgEquiv.aut_inv,
        AlgEquiv.symm_apply_apply]
    have h2 := congrArg δ (ha _ hγ)
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  refine ⟨NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj, ⟨hRD, fun f' h' => NonPolarizableAndCovers.LocalUniformizer.min_div hRD.1
    (fun g hg ζ hζ => NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_root V₀ hj hRD.1 hq hg hζ) h'⟩, fun δ => ?_, ?_⟩
  · obtain ⟨δ', hδ'T, hee⟩ := hM.bij.surjOn (hM.pl δ)
    refine ⟨δ', ⟨hδ'T, sameK δ δ' hee⟩, fun δ'' h'' => ?_⟩
    refine hM.bij.injOn h''.1 hδ'T (EmbeddingOfField.emb_of_L hloc hM σ₀ hσ₀ fun x => ?_)
    rw [← h''.2 _ (fixL · · x), ← sameK δ δ' hee _ (fixL · · x)]
  · intro δ hδ
    obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
    let τ₀ : L →+* ℂ := ι.toRingHom.comp (j.comp (algebraMap L Qb))
    have h₀ : NonPolarizableAndCovers.OvT ι τ₀ (pv v₀) := fun x => by
      rw [NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_w V₀ hj]
      simp [τ₀]
    have hEx : NonPolarizableAndCovers.IsEx ι τ₀ (pv v₀) e := ⟨hc, fun x => by simp [τ₀, he]⟩
    have hU := NonPolarizableAndCovers.UniformiserPowerNorm.unif_pow ι hq h₀
    rw [NonPolarizableAndCovers.UniformiserEmbeddings.uniformiserImage_eq_of_extends hEx, NonPolarizableAndCovers.UniformiserComparison.unif_eq hloc v₀ e h3] at hU
    have hpi : Classicality.piE Lc (em δ) = δ (σ₀ (Lc.ϖ v₀ : Lc.K v₀)) :=
      EmbeddingOfField.full hloc hM σ₀ hσ₀ δ (fun u => (Lc.ϖ u : Lc.K u))
    have hcard : T.card = (Finset.univ.filter fun τ => NonPolarizableAndCovers.OvT ι τ (pv v₀)).card := by
      refine Finset.card_bij (fun δ _ => NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j L δ)
        (fun δ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, NonPolarizableAndCovers.SurjectiveEmbeddingMap.embedding_liesOver ι j V₀ hj δ⟩)
        (fun δ₁ h₁ δ₂ h₂ hh => hM.bij.injOn h₁ h₂ (EmbeddingOfField.emb_of_L hloc hM σ₀ hσ₀ fun x =>
          ι.injective (RingHom.congr_fun hh x))) (fun τ hτ => ?_)
      obtain ⟨γ, hγ⟩ := NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_surj ι j V₀ hj (Finset.mem_filter.1 hτ).2
      obtain ⟨δ, hδT, hee⟩ := hM.bij.surjOn (hM.pl γ)
      refine ⟨δ, hδT, ?_⟩
      rw [← hγ]
      ext y
      show ι (δ (j (algebraMap L Qb y))) = ι (γ (j (algebraMap L Qb y)))
      rw [← hσ₀, EmbeddingOfField.same_of_em hloc hM σ₀ hσ₀ hee]
    rw [hpi, PadicHodge.norm_gal, hσ, hcard]
    exact hU

end DecompositionEmbedding
end NonPolarizableAndCovers
end
end
section

namespace Classicality

theorem a2Emb_holds : LimitRepresentationStatements.A2EmbOf := by
  intro hD _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨hj, hq, hM⟩ := h𝒢.loc
  exact NonPolarizableAndCovers.DecompositionEmbedding.embeddingData_of_embeddingMatch hF.loc 𝒢.V₀ hj hM hD hq

theorem embEx_holds : T.EmbEx := NonPolarizableAndCovers.CompletionEmbeddingExistence.embEx_holds

theorem dirEx_holds : T.DirEx := NonPolarizableAndCovers.DigitIndicator.dir_holds

end Classicality

end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace UZeroValueAtPoint
open Classicality
section ind
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (Fn : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (N : FiniteCoefficientModule A P.Δ)

theorem ind_X (a : σ) (ha : (P.t a : 𝒢) = 1) (g : Ind P Fn N) : (MvPolynomial.X a : MvPolynomial σ R) • g = g := by
  have key : ∀ f : IndS P Fn N, indU P Fn N a f = f := fun f => by
    apply Subtype.ext
    funext x
    rw [CentralActionProducts.inducedHecke_apply_of_commute P Fn N a (fun k _ => by rw [ha]; exact Commute.one_left k)]
    have h1 : P.t a = 1 := Subtype.ext ha
    rw [h1, Submonoid.coe_one, mul_one]
    exact CentralActionProducts.fm_act_one P Fn N _
  show indA P Fn N (MvPolynomial.X a) g = g
  rw [indA_X]
  exact key g
end ind

theorem tor_zero {l : ℕ} [Fact l.Prime] {O E' : Type} [CommRing O] [Field E'] [Algebra O E'] [Algebra ℚ_[l] E']
    (Lc : LocalDataAtPrime l O E') {m : ℕ} : Lc.tor (0 : Lc.V → Fin m → ℤ) = 1 := by
  funext v
  apply Units.ext
  simp [LocalDataAtPrime.tor]

theorem exG_zero {V : Type} {m : ℕ} (x : V × Bool) (k : Fin (m + 1)) (hk : k.val = 0) :
    exG (.inr (.inl (x, k)) : IxG V m) = 0 := by
  funext v i
  simp [exG, hk]

section pk
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F)

theorem zetaZ_eq_zero_of_kil (hF : F.Ok) (hZ : Z.Ok) (b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))
    (hb : ∀ (M₀ : ProfiniteCoefficientModule (OE E) F.PG.Δ) θ j,
      ((Z.Pk₂.𝒟.cy (Y := GLLines L Rank.r) F.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone θ).KillsCohomology₂ U j b) : Z.ζ b = 0 := by
  have hg : CompleteLocalCoefficient (OE E) ((PowerSeries.constantCoeff : PowerSeries (OE E) →+* OE E) (PowerSeries.C F.ϖ)) := by
    rw [PowerSeries.constantCoeff_C]; exact CentralMonomialValueUnit.goodBase_integers_of_coefficientRingConditions hF.coefficientConditions
  obtain ⟨M₀, hM₀⟩ := (monoA_holds _ (OE E) _ _ _ _ _ Z.𝔟 PowerSeries.constantCoeff hg).1
  obtain ⟨j, hj⟩ := hZ.occ M₀ hM₀
  by_contra hne
  exact hj fun x => ⟨b, fun h => hne (RingHom.mem_ker.1 h), (Classicality.twLaw_holds _ U).2.2.2.1 _ j b (hb M₀ _ j) x⟩

theorem zeta_U0 (hF : F.Ok) (hZ : Z.Ok) (x : F.Lc.V × Bool) (k : Fin (Rank.r + 1)) (hk : k.val = 0) :
    Z.ζ (fun _ => MvPolynomial.X (.inr (.inl (x, k)))) = 1 := by
  have ht : (F.PG.t (.inr (.inl (x, k))) : F.Lc.dbl.G Rank.r) = 1 := by
    rw [hF.tg, exG_zero x k hk, tor_zero]
  have h := zetaZ_eq_zero_of_kil Z hF hZ ((fun _ => MvPolynomial.X (.inr (.inl (x, k)))) - 1) fun M₀ θ j =>
    ConeAnnihilation.cone_kil_of_kills_induced _ _ _ _ _ _ _ (fun n N g => by
      rw [Pi.sub_apply, Pi.one_apply, sub_smul, one_smul, ind_X F.PG _ N _ ht, sub_self]) j
  rwa [map_sub, map_one, sub_eq_zero] at h
end pk
end UZeroValueAtPoint
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace SignOneIwahoriOperator
open Classicality
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {o : F.Lc.V → Bool}

theorem eps_one {Φ : PowerSeriesCellFamily Z o} (hΦ : Φ.Ok) : Φ.ε (.inr ⟨0, by omega⟩) = 1 := by
  obtain ⟨r, hr⟩ := hΦ.eps (.inr ⟨0, by omega⟩)
  simp [exU] at hr
  have hn : ‖((Φ.ε (.inr 0) : ℤ_[l]) : ℚ_[l])‖ = 1 := by
    rw [PadicInt.padic_norm_e_of_padicInt]
    exact PadicInt.isUnit_iff.1 (Units.isUnit _)
  cases r with
  | zero =>
    apply Units.ext
    apply PadicInt.ext
    simpa using hr
  | succ r =>
    rw [hr, norm_pow] at hn
    have h1 : ‖(l : ℚ_[l])‖ ^ (r + 1) < 1 := pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by omega)
    linarith
end

theorem uZeroEqOneAtPoint_proof : LimitRepresentationStatements.UZeroEqOneAtPoint := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  unfold UnitaryHeckeFrame.yU
  rw [dif_pos (by omega)]
  simp only [PowerSeriesCellFamily.pointOnThirdRing, PowerSeriesCellFamily.pointOnSecondRing, PowerSeriesCellFamily.pointOnFirstRing, RingHom.comp_apply]
  have key : (piPolynomialAugmentation (fun n => F.𝒬₂.WeylInvariantLevelRing F.I n) (IxG F.Lc.V Rank.r) Φ.aug)
        ((RingHom.pi fun n => (Φ.ρw n).comp
            (Pi.evalRingHom (fun n => MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n))) n))
          (Φ.ρ₀ fun x => MvPolynomial.X (Sum.inr ⟨0, by omega⟩))) =
      (fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, false), ⟨min 0 Rank.r, by omega⟩)))) *
        (fun _ => MvPolynomial.X (.inr (.inl ((F.v₀, true), ⟨0 - Rank.r, by omega⟩)))) := by
    funext n
    show MvPolynomial.map _ (Φ.ρw n ((Φ.ρ₀ fun x => MvPolynomial.X (Sum.inr ⟨0, by omega⟩)) n)) = _
    have h1 : (Φ.ρ₀ fun x => MvPolynomial.X (Sum.inr ⟨0, by omega⟩)) n = MvPolynomial.X (Sum.inr ⟨0, by omega⟩) :=
      MvPolynomial.map_X _ _
    rw [h1]
    show MvPolynomial.map _ (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _)) = _
    rw [MvPolynomial.eval₂Hom_X']
    dsimp only
    rw [eps_one hΦ, Units.val_one, map_one, map_one, MvPolynomial.map_monomial, map_one]
    simp only [monomialImages, Pi.mul_apply]
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [key, map_mul, UZeroValueAtPoint.zeta_U0 Z hF hZ _ _ (by simp), UZeroValueAtPoint.zeta_U0 Z hF hZ _ _ (by simp), one_mul]
end SignOneIwahoriOperator
end NonPolarizableAndCovers
end
end
section

namespace Classicality
theorem opRel_holds : T.OpRel := NonPolarizableAndCovers.SphericalOperatorRelation.opRel
theorem uZeroEqOneAtPoint_holds : LimitRepresentationStatements.UZeroEqOneAtPoint := NonPolarizableAndCovers.SignOneIwahoriOperator.uZeroEqOneAtPoint_proof
end Classicality
end
section

open Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.IntegralInertiaSequence
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.ClosedCharacterValues Classicality.TwistedRepFiniteCoefficients Classicality.TwistedMatrixEntries

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M E₀ : Fld} {cx : G}

theorem int_fin (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M E₀ cx) (j : ℤ) (K : ℕ)
    (ρ₀ : G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) (M₀ : Fld) (hM₀ : FiniteDimensional ℚ M₀)
    (hs : ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M₀, FramedDeformation.CrystallineBox.Small K ((ρ₀ (g * h) - ρ₀ g).map (↑) : Matrix _ _ (Ql l))) :
    ∃ M' : Fld, FiniteDimensional ℚ M' ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M',
      FramedDeformation.CrystallineBox.Small K ((twistedLevelMatrix Θ.θ 𝒢.χ j ρ₀ (g * h) - twistedLevelMatrix Θ.θ 𝒢.χ j ρ₀ g).map (↑) : Matrix _ _ (Ql l)) := by
  obtain ⟨Nθ, hNθ, hθN⟩ := hΘ.hom.2.1
  have hc : ContinuousOn (fun g => (((𝒢.χ g : Ol l) : Ql l)) ^ j) (Gal ⊥) := h.chi.2.1.zpow₀ j fun g _ => Or.inl (unit_ne _)
  obtain ⟨Mχ, hMχ, hnear⟩ := near_one _ hc _ (lp_pos (l := l) K)
  refine ⟨M₀ ⊔ Nθ ⊔ Mχ, IntermediateField.finiteDimensional_sup _ _, fun g hg h' hh a b => ?_⟩
  have hh1 : h' ∈ Gal L := hh.1
  have hh2 : h' ∈ Gal (M₀ ⊔ Nθ ⊔ Mχ) := hh.2
  have hM0 : h' ∈ Gal M₀ := IntermediateField.fixingSubgroup_antitone (le_sup_left.trans le_sup_left) hh2
  have hNt : h' ∈ Gal Nθ := IntermediateField.fixingSubgroup_antitone (le_sup_right.trans le_sup_left) hh2
  have hMc : h' ∈ Gal Mχ := IntermediateField.fixingSubgroup_antitone le_sup_right hh2
  rw [ent, tw_mul Θ.θ 𝒢.χ j hΘ.hom.1 (chi_mul 𝒢 h) g h' hg hh1, Units.val_mul, Subring.coe_mul]
  refine est _ _ _ _ _ (norm_unit _) ?_ (norm_integerRing_le_one _) (hs g hg h' ⟨hh1, hM0⟩ a b)
  rw [tw_val, hθN h' hh1 hNt, Units.val_one, OneMemClass.coe_one, one_mul]
  have := hnear h' hMc
  rw [hom_one 𝒢.χ h.chi.1, Units.val_one, OneMemClass.coe_one, one_zpow] at this
  exact this.le

theorem small_lev2_sub_at_inertia (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M E₀ cx) (j : ℤ) (K : ℕ)
    (ρ₀ : G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) (w : Pl L) (P : Ideal Zb) (hw : w ∉ UnitaryTraceFormula.ovP L l) (hq : w ≠ Θ.q₂)
    (hP : TameTaylorWilesSystems.Ov w P) (g : G) (hg : g ∈ Gal L) (h' : G) (hh : h' ∈ Ine P ⊓ Gal L)
    (hs : FramedDeformation.CrystallineBox.Small K ((ρ₀ (g * h') - ρ₀ g).map (↑) : Matrix _ _ (Ql l))) :
    FramedDeformation.CrystallineBox.Small K ((twistedLevelMatrix Θ.θ 𝒢.χ j ρ₀ (g * h') - twistedLevelMatrix Θ.θ 𝒢.χ j ρ₀ g).map (↑) : Matrix _ _ (Ql l)) := fun a b => by
  rw [ent, tw_mul Θ.θ 𝒢.χ j hΘ.hom.1 (chi_mul 𝒢 h) g h' hg hh.2, Units.val_mul, Subring.coe_mul]
  refine est _ _ _ _ _ (norm_unit _) ?_ (norm_integerRing_le_one _) (hs a b)
  rw [tw_val, hΘ.unr w P hq hP h' hh, chi_unr 𝒢.χ h.chi.1 h.chi.2.2 w P hw hP h' hh]
  simp only [Units.val_one, OneMemClass.coe_one, one_zpow, mul_one, sub_self, norm_zero]
  exact (lp_pos K).le

theorem int_seq (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M E₀ cx) (j : ℤ) (K : ℕ)
    (ρ₀ : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l)) (a : ℕ → G) (ha : ∀ n, a n ∈ Gal L)
    (hs : ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ₀ n (a n)).map (↑) - (𝒢.ρ a).val : Matrix _ _ (Ql l))) :
    ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((twistedLevelMatrix Θ.θ 𝒢.χ j (ρ₀ n) (a n)).map (↑) - (ultraTwistedRep 𝒢 Θ j a).val : Matrix _ _ (Ql l)) := by
  have hT : Tendsto (fun n => (((𝒢.χ (a n) : Ol l) : Ql l)) ^ j) (U : Filter ℕ) (𝓝 ((𝒢.χU a : Ql l) ^ j)) :=
    ((continuousAt_zpow₀ _ j (Or.inl (Units.ne_zero _))).tendsto).comp (h.chU a ha)
  have hT2 := (Metric.tendsto_nhds.1 hT) _ (lp_pos (l := l) K)
  filter_upwards [hs, eventually_eq_ultraTheta U Θ.θ Θ.l₂ hΘ.pr.1.pos hΘ.hom.2.2 a ha, hT2] with n h1 h2 h3 b c
  rw [twistedLevelMatrix_map, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ultraTwistedRep, scalarGL_mul_val, Matrix.smul_apply, smul_eq_mul, cU,
    Units.val_mul, Units.val_zpow_eq_zpow_val, tw_val, h2, Matrix.map_apply]
  rw [dist_eq_norm] at h3
  have hd : ‖(𝒢.χU a : Ql l) ^ j‖ = 1 := by rw [norm_zpow, norm_ultraChi 𝒢 h a ha, one_zpow]
  set t := (thU U Θ.θ a : Ql l)
  set c₁ := (((𝒢.χ (a n) : Ol l) : Ql l)) ^ j
  set d := (𝒢.χU a : Ql l) ^ j
  set x' := (((ρ₀ n (a n)) b c : Ol l) : Ql l)
  set x := (𝒢.ρ a).val b c
  have hx := h1 b c
  rw [Matrix.sub_apply, Matrix.map_apply] at hx
  have e : t * c₁ * x' - t * d * x = t * ((c₁ - d) * x' + d * (x' - x)) := by ring
  rw [e, norm_mul, norm_ultraTheta U Θ.θ _ hΘ.pr.1.pos hΘ.hom.2.2 a ha, one_mul]
  refine um2 _ _ _ ?_ ?_
  · rw [norm_mul]
    calc ‖c₁ - d‖ * ‖x'‖ ≤ ‖(l : Ql l)‖ ^ K * 1 := mul_le_mul h3.le (norm_integerRing_le_one _) (norm_nonneg _) (lp_pos K).le
      _ = _ := mul_one _
  · rw [norm_mul, hd, one_mul]; exact hx

end Classicality.IntegralInertiaSequence
end
end
section

open Filter Topology NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.TwistedRepSequence
open Classicality.ScalarMatrixEigenvalues Classicality.UltrafilterThetaScalars Classicality.UltrafilterThetaConstancy Classicality.UnramifiedTwistCharacter Classicality.IntegralCharacterApproximation Classicality.TwistedRepMultiplicativity Classicality.ClosedCharacterValues Classicality.TwistedRepFiniteCoefficients Classicality.TwistedMatrixEntries Classicality.IntegralInertiaSequence

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : GLmLevelInput l E L Λ 𝒬} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}
  {Θ : ThD l L Rank.r} {N₀ : ℕ} {S : Finset (Pl L)} {M E₀ : Fld} {cx : G}

theorem ultraTwistedRep_sequenceRep (𝒢 : GaloisInput X) (h : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M E₀ cx) (j : ℤ) (Sn : ℕ → Set (Pl L))
    (hSn : ∀ n w, w ∉ Sn n → (w ∉ S ∧ ∀ i, w ≠ Λ.w n i) ∧ w ∉ UnitaryTraceFormula.ovP L l ∧ w ≠ Θ.q₂) : IsInternalSequenceRep L U Sn (ultraTwistedRep 𝒢 Θ j) where
  mul a b ha hb := ultraTwistedRep_mul 𝒢 h hΘ j a b ha hb
  fin := ultraTwistedRep_entries_mem_integers 𝒢 h hΘ j
  int K := by
    obtain ⟨ρ₀, h1, h2⟩ := h.seq.int K
    refine ⟨fun n => twistedLevelMatrix Θ.θ 𝒢.χ j (ρ₀ n), ?_, fun a ha => int_seq 𝒢 h hΘ j K ρ₀ a ha (h2 a ha)⟩
    filter_upwards [h1] with n hn
    obtain ⟨⟨M₀, hM₀, hs⟩, hin⟩ := hn
    refine ⟨int_fin 𝒢 h hΘ j K (ρ₀ n) M₀ hM₀ hs, fun w P hw hP g hg h' hh => ?_⟩
    obtain ⟨⟨hwS, hwi⟩, hwl, hwq⟩ := hSn n w hw
    refine small_lev2_sub_at_inertia 𝒢 h hΘ j K (ρ₀ n) w P hwl hwq hP g hg h' hh (hin w P ?_ hP g hg h' hh)
    rintro (h3 | ⟨i, rfl⟩)
    exacts [hwS h3, hwi i rfl]

end Classicality.TwistedRepSequence
end
end
