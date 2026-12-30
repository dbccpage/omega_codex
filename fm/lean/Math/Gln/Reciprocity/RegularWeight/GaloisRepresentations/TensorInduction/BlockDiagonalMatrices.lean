import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.BlockDiagonalPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockDiagonalPolynomial₂

def yv {F I IM : Type} {s : ℕ} (mI : I → IM) (x : ((IM × Fin s) × Fin 2 × Fin 2) ⊕ I → F) (i : I) :
    Fin s → Matrix (Fin 2) (Fin 2) F := fun t a b => x (Sum.inl ((mI i, t), a, b))

def bdd {F I IM : Type} [CommRing F] {s D N : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    (eB : Fin N ≃ I × Fin D) (mI : I → IM) (P Q : I → Matrix (Fin D) (Fin D) F)
    (x : ((IM × Fin s) × Fin 2 × Fin 2) ⊕ I → F) : Matrix (Fin N) (Fin N) F :=
  fun u v => if (eB u).1 = (eB v).1 then (x (Sum.inr (eB u).1) •
    (Q (eB u).1 * phi k eZ (yv mI x (eB u).1) * P (eB u).1)) (eB u).2 (eB v).2 else 0

theorem phi_map {F R : Type} [CommRing F] [CommRing R] {s D : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    (f : R →+* F)
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* F) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (y : Fin s → Matrix (Fin 2) (Fin 2) R) : (phi k eZ y).map f = phi k eZ (fun t => (y t).map f) := by
  ext u v
  simp only [Matrix.map_apply, phi, map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  have := congrFun (congrFun (hsm R f (k t) (y t)) (eZ u t)) (eZ v t)
  simp only [Matrix.map_apply] at this
  exact this

theorem bdd_map {F R I IM : Type} [CommRing F] [CommRing R] {s D N : ℕ} (k : Fin s → ℕ)
    (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (mI : I → IM) (f : R →+* F)
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* F) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (P Q : I → Matrix (Fin D) (Fin D) R) (x : ((IM × Fin s) × Fin 2 × Fin 2) ⊕ I → R) :
    (bdd k eZ eB mI P Q x).map f = bdd k eZ eB mI (fun i => (P i).map f) (fun i => (Q i).map f) (f ∘ x) := by
  ext u v
  simp only [Matrix.map_apply, bdd]
  split_ifs
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    congr 1
    let y : Fin s → Matrix (Fin 2) (Fin 2) R := yv mI x (eB u).1
    have h := congrFun (congrFun (show (Q (eB u).1 * phi k eZ y * P (eB u).1).map f =
      (Q (eB u).1).map f * phi k eZ (fun t => (y t).map f) * (P (eB u).1).map f by
        rw [Matrix.map_mul, Matrix.map_mul, phi_map k eZ f hsm]) (eB u).2) (eB v).2
    rw [Matrix.map_apply] at h
    exact h
  · simp

theorem exists_poly_eval_eq_blockDiagonal {F I IM : Type} [Field F] {s D N : ℕ} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))
    (eB : Fin N ≃ I × Fin D) (mI : I → IM)
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* F) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (P Q : I → Matrix (Fin D) (Fin D) F) (f : MvPolynomial (Fin N × Fin N) F) (A : Matrix (Fin N) (Fin N) F) :
    ∃ F0 : MvPolynomial (((IM × Fin s) × Fin 2 × Fin 2) ⊕ I) F, ∀ x,
      MvPolynomial.eval x F0 = MvPolynomial.eval (fun q => (A * bdd k eZ eB mI P Q x) q.1 q.2) f := by
  let Pm : Matrix (Fin N) (Fin N) (MvPolynomial (((IM × Fin s) × Fin 2 × Fin 2) ⊕ I) F) :=
    A.map MvPolynomial.C * bdd k eZ eB mI (fun i => (P i).map MvPolynomial.C) (fun i => (Q i).map MvPolynomial.C)
      MvPolynomial.X
  obtain ⟨g, hg⟩ : ∃ g : Fin N × Fin N → MvPolynomial (((IM × Fin s) × Fin 2 × Fin 2) ⊕ I) F,
    g = fun q => Pm q.1 q.2 := ⟨_, rfl⟩
  refine ⟨MvPolynomial.bind₁ g f, fun x => ?_⟩
  have e1 := MvPolynomial.aeval_bind₁ x g f
  change MvPolynomial.aeval x _ = MvPolynomial.aeval (fun q => (A * bdd k eZ eB mI P Q x) q.1 q.2) f
  rw [e1]
  refine congrArg (fun v => MvPolynomial.aeval v f) (funext fun q => ?_)
  change MvPolynomial.eval x (g q) = _
  rw [hg]
  have h1 : Pm.map (MvPolynomial.eval x) = A * bdd k eZ eB mI P Q x := by
    simp only [Pm]
    rw [Matrix.map_mul, bdd_map k eZ eB mI _ hsm]
    congr 1
    · ext u v; simp
    · congr 1
      · funext i; ext u v; simp
      · funext i; ext u v; simp
      · funext q; simp
  exact congrFun (congrFun h1 q.1) q.2

theorem mul_bdd {F I IM : Type} [Field F] [Fintype I] {s D N : ℕ} (k : Fin s → ℕ)
    (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (eB : Fin N ≃ I × Fin D) (mI : I → IM) (π : Equiv.Perm I) (a : I → F)
    (α : I → Fin s → Matrix (Fin 2) (Fin 2) F) (P Q : I → Matrix (Fin D) (Fin D) F) (hPQ : ∀ i, P i * Q i = 1)
    (hΦ : ∀ y y' : Fin s → Matrix (Fin 2) (Fin 2) F, phi k eZ (y * y') = phi k eZ y * phi k eZ y')
    (A : Matrix (Fin N) (Fin N) F)
    (hA : ∀ u v, A u v = if π (eB u).1 = (eB v).1 then
      (a (eB u).1 • (Q (eB u).1 * phi k eZ (α (eB u).1) * P (eB v).1)) (eB u).2 (eB v).2 else 0)
    (x : ((IM × Fin s) × Fin 2 × Fin 2) ⊕ I → F) :
    A * bdd k eZ eB mI P Q x = Matrix.reindex eB.symm eB.symm (fun u v => if π u.1 = v.1 then
      ((a u.1 * x (Sum.inr v.1)) • (Q u.1 * phi k eZ (α u.1 * yv mI x v.1) * P v.1)) u.2 v.2 else 0) := by
  have e : ∀ (A1 A2 : Matrix (Fin D) (Fin D) F) (c1 c2 : F), (c1 • A1) * (c2 • A2) = (c1 * c2) • (A1 * A2) := by
    intros; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext u v
  change ∑ w, A u w * bdd k eZ eB mI P Q x w v = if π (eB u).1 = (eB v).1 then ((a (eB u).1 * x (Sum.inr (eB v).1)) •
    (Q (eB u).1 * phi k eZ (α (eB u).1 * yv mI x (eB v).1) * P (eB v).1)) (eB u).2 (eB v).2 else 0
  rw [← Equiv.sum_comp eB.symm, Fintype.sum_prod_type]
  simp only [hA, bdd, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (eB v).1]
  · by_cases h : π (eB u).1 = (eB v).1
    · simp only [h, if_true]
      rw [← Matrix.mul_apply, e, hΦ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P _) (Q _), hPQ, Matrix.one_mul]
    · simp [h]
  · intro i _ hi
    simp [hi]
  · simp

end SemistableCompatibility.BlockDiagonalPolynomial
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.InducedBlockMonomialMatrix
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.BlockDiagonalPolynomial₂ DeRhamReciprocity.F.ConjugationPermutation DeRhamReciprocity.F.RepresentationValueAtOne DeRhamReciprocity.F.PermutedBlockProducts SemistableCompatibility.BlockDiagonalPolynomial

def yg {p s : ℕ} [Fact p.Prime] (Y : Fin s → Rep 2 (Ol p)) (h : G) : Fin s → Matrix (Fin 2) (Fin 2) (Ql p) :=
  fun t => (gen (Y t) h).val

variable {p s D N : ℕ} [Fact p.Prime] {Y : Fin s → Rep 2 (Ol p)} {M : Fld}

theorem yg_map_mul_of_isRep (hY : ∀ t, IsRep (Gal M) (Y t)) {a b : G} (ha : a ∈ Gal M) (hb : b ∈ Gal M) :
    yg Y (a * b) = yg Y a * yg Y b := funext fun t => gen_mul (hY t) ha hb

theorem yg_map_one_of_isRep (hY : ∀ t, IsRep (Gal M) (Y t)) : yg Y 1 = 1 := funext fun t => gen_one (hY t)

theorem pq {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)}
    (hΦ : ∀ y y' : Fin s → Matrix (Fin 2) (Fin 2) (Ql p), phi k eZ (y * y') = phi k eZ y * phi k eZ y')
    (hΦ1 : phi k eZ (1 : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) = 1) (hY : ∀ t, IsRep (Gal M) (Y t)) {μ : G}
    (hμ : μ ∈ Gal M) : phi k eZ (yg Y μ) * phi k eZ (yg Y μ⁻¹) = 1 ∧ phi k eZ (yg Y μ⁻¹) * phi k eZ (yg Y μ) = 1 := by
  constructor
  · rw [← hΦ, ← yg_map_mul_of_isRep hY hμ (inv_mem hμ), mul_inv_cancel, yg_map_one_of_isRep hY, hΦ1]
  · rw [← hΦ, ← yg_map_mul_of_isRep hY (inv_mem hμ) hμ, inv_mul_cancel, yg_map_one_of_isRep hY, hΦ1]

theorem phi_inv_mul_mul {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)}
    (hΦ : ∀ y y' : Fin s → Matrix (Fin 2) (Fin 2) (Ql p), phi k eZ (y * y') = phi k eZ y * phi k eZ y')
    (hY : ∀ t, IsRep (Gal M) (Y t)) {μ h ν : G} (hμ : μ ∈ Gal M) (hh : h ∈ Gal M) (hν : ν ∈ Gal M) :
    phi k eZ (yg Y (μ⁻¹ * h * ν)) = phi k eZ (yg Y μ⁻¹) * phi k eZ (yg Y h) * phi k eZ (yg Y ν) := by
  rw [yg_map_mul_of_isRep hY (mul_mem (inv_mem hμ) hh) hν, yg_map_mul_of_isRep hY (inv_mem hμ) hh, hΦ, hΦ]

theorem e1 {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)}
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* Ql p) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f)) (h : G) (a b : Fin D) :
    algebraMap (Ol p) (Ql p) (∏ t, symMat (k t) (Y t h).val (eZ a t) (eZ b t)) = phi k eZ (yg Y h) a b := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  have := congrFun (congrFun (hsm (Ol p) (algebraMap (Ol p) (Ql p)) (k t) (Y t h).val) (eZ a t)) (eZ b t)
  rw [Matrix.map_apply] at this
  rw [this]
  rfl

theorem blk2 {L M'' : Fld} {IM I : Type} {σM : IM → G} {σ : I → G} {θ : G → (Ol p)ˣ} {k : Fin s → ℕ}
    {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D} {Z : Rep D (Ol p)} {B : Rep N (Ol p)}
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* Ql p) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (hΦ : ∀ y y' : Fin s → Matrix (Fin 2) (Fin 2) (Ql p), phi k eZ (y * y') = phi k eZ y * phi k eZ y')
    (hY : ∀ t, IsRep (Gal M) (Y t)) (hMM : Gal M'' ≤ Gal M) (hgalM : GalOver L M) (hgal : GalOver L M'')
    (hrpsM : IsCosetRepresentativeSystem L M σM) (hrps : IsCosetRepresentativeSystem L M'' σ) (hprd : IsPrd (Gal M'') θ Y k eZ Z) (hind : IsInducedInBasis L M'' σ eB Z B)
    (mI : I → IM) (hmI : ∀ i, (σM (mI i))⁻¹ * σ i ∈ Gal M) {g : G} (hg : g ∈ Gal M'') :
    (gen B g).val = bdd k eZ eB mI (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)))
      (fun i => phi k eZ (yg Y ((σM (mI i))⁻¹ * σ i)⁻¹)) (cz (fam σM Y) (conjugateCharacters σ θ) g 1) := by
  ext u v
  rw [gen_val, Matrix.map_apply, hind g (gal_le hgal hg) u v]
  simp only [bdd, cz, Sum.elim_inr, Pi.one_apply, Matrix.mul_one, fam, conjugateCharacters]
  by_cases hij : (eB u).1 = (eB v).1
  · have hm := (diag_iff hgal hrps hg _ _).2 hij
    rw [if_pos hm, if_pos hij, hprd _ hm, map_mul, ← hij, coe_am, Matrix.smul_apply, smul_eq_mul, e1 hsm]
    congr 1
    have hc : (σM (mI (eB u).1))⁻¹ * g * σM (mI (eB u).1) ∈ Gal M := conj_mem hgalM (hrpsM.1 _) (hMM hg)
    have e : (σ (eB u).1)⁻¹ * g * σ (eB u).1 = ((σM (mI (eB u).1))⁻¹ * σ (eB u).1)⁻¹ *
        ((σM (mI (eB u).1))⁻¹ * g * σM (mI (eB u).1)) * ((σM (mI (eB u).1))⁻¹ * σ (eB u).1) := by group
    rw [e, phi_inv_mul_mul hΦ hY (hmI _) hc (hmI _)]
    rfl
  · rw [if_neg (fun h => hij ((diag_iff hgal hrps hg _ _).1 h)), if_neg hij, map_zero]

theorem induced_entry_of_perm {L M'' : Fld} {IM I : Type} {σM : IM → G} {σ : I → G} {θ : G → (Ol p)ˣ} {k : Fin s → ℕ}
    {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D} {Z : Rep D (Ol p)} {B : Rep N (Ol p)}
    (hsm : ∀ (A : Type) [CommRing A] (f : A →+* Ql p) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A),
      (symMat k x).map f = symMat k (x.map f))
    (hΦ : ∀ y y' : Fin s → Matrix (Fin 2) (Fin 2) (Ql p), phi k eZ (y * y') = phi k eZ y * phi k eZ y')
    (hY : ∀ t, IsRep (Gal M) (Y t)) (hMM : Gal M'' ≤ Gal M) (hprd : IsPrd (Gal M'') θ Y k eZ Z)
    (hind : IsInducedInBasis L M'' σ eB Z B) (mI : I → IM) (hmI : ∀ i, (σM (mI i))⁻¹ * σ i ∈ Gal M) {g₀ : G} (hg₀ : g₀ ∈ Gal L)
    {π : Equiv.Perm I} (hπ : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M'' ↔ π i = j) (u v : Fin N) :
    (gen B g₀).val u v = if π (eB u).1 = (eB v).1 then
      ((((θ ((σ (eB u).1)⁻¹ * g₀ * σ (π (eB u).1)) : Ol p) : Ql p)) •
        (phi k eZ (yg Y ((σM (mI (eB u).1))⁻¹ * σ (eB u).1)⁻¹) *
          phi k eZ (yg Y ((σM (mI (eB u).1))⁻¹ * g₀ * σM (mI (π (eB u).1)))) *
          phi k eZ (yg Y ((σM (mI (eB v).1))⁻¹ * σ (eB v).1)))) (eB u).2 (eB v).2 else 0 := by
  rw [gen_val, Matrix.map_apply, hind g₀ hg₀ u v]
  by_cases h : π (eB u).1 = (eB v).1
  · rw [if_pos ((hπ _ _).2 h), if_pos h, ← h]
    have hm : (σ (eB u).1)⁻¹ * g₀ * σ (π (eB u).1) ∈ Gal M'' := (hπ _ _).2 rfl
    rw [hprd _ hm, map_mul, coe_am, Matrix.smul_apply, smul_eq_mul, e1 hsm]
    congr 1
    have hc : (σM (mI (eB u).1))⁻¹ * g₀ * σM (mI (π (eB u).1)) ∈ Gal M := by
      have e : (σM (mI (eB u).1))⁻¹ * g₀ * σM (mI (π (eB u).1)) = ((σM (mI (eB u).1))⁻¹ * σ (eB u).1) *
          ((σ (eB u).1)⁻¹ * g₀ * σ (π (eB u).1)) * ((σM (mI (π (eB u).1)))⁻¹ * σ (π (eB u).1))⁻¹ := by group
      rw [e]
      exact mul_mem (mul_mem (hmI _) (hMM hm)) (inv_mem (hmI _))
    have e : (σ (eB u).1)⁻¹ * g₀ * σ (π (eB u).1) = ((σM (mI (eB u).1))⁻¹ * σ (eB u).1)⁻¹ *
        ((σM (mI (eB u).1))⁻¹ * g₀ * σM (mI (π (eB u).1))) * ((σM (mI (π (eB u).1)))⁻¹ * σ (π (eB u).1)) := by
      group
    rw [e, phi_inv_mul_mul hΦ hY (hmI _) hc (hmI _)]
  · rw [if_neg (fun hm => h ((hπ _ _).1 hm)), if_neg h, map_zero]

end SemistableCompatibility.InducedBlockMonomialMatrix
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.CharacterOrbitTelescope
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.ConjugationPermutation

theorem chr_mul {p : ℕ} [Fact p.Prime] {H : Subgroup G} {θ : G → (Ol p)ˣ} (hθ : IsRep H (c1 θ)) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : θ (a * b) = θ a * θ b := by
  have h1 := congrArg (fun u : GL (Fin 1) (Ol p) => u.val 0 0) (hθ.1 a ha b hb)
  simp only [c1, TensorProductLifting.dg, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at h1
  exact Units.ext (by simpa using h1)

theorem chr_one' {p : ℕ} [Fact p.Prime] {H : Subgroup G} {θ : G → (Ol p)ˣ} (hθ : IsRep H (c1 θ)) :
    θ 1 = 1 := by
  have h := chr_mul hθ (Subgroup.one_mem H) (Subgroup.one_mem H)
  rw [one_mul] at h
  exact mul_eq_left.mp h.symm

theorem pow_iff {I : Type} {L M : Fld} {σ : I → G} (hgal : GalOver L M) (hr : IsCosetRepresentativeSystem L M σ) {g₀ : G}
    {π : Equiv.Perm I} (hπ : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M ↔ π i = j) :
    ∀ n : ℕ, ∀ i j, (σ i)⁻¹ * g₀ ^ n * σ j ∈ Gal M ↔ (π ^ n) i = j := by
  intro n
  induction n with
  | zero =>
    intro i j
    simp only [pow_zero, mul_one, Equiv.Perm.one_apply]
    have := diag_iff hgal hr (Subgroup.one_mem _) i j
    rwa [mul_one] at this
  | succ n ih =>
    intro i j
    have e : (σ i)⁻¹ * g₀ ^ (n + 1) * σ j = ((σ i)⁻¹ * g₀ * σ (π i)) * ((σ (π i))⁻¹ * g₀ ^ n * σ j) := by
      rw [pow_succ']; group
    rw [e, Subgroup.mul_mem_cancel_left _ ((hπ i (π i)).2 rfl), ih, pow_succ, Equiv.Perm.mul_apply]

theorem pow_card {I : Type} [Fintype I] {L M : Fld} {σ : I → G} (hgal : GalOver L M) (hr : IsCosetRepresentativeSystem L M σ) {g₀ : G}
    (hg : g₀ ∈ Gal L) : g₀ ^ Fintype.card I ∈ Gal M := by
  let H' : Subgroup (Gal L) := (Gal M).subgroupOf (Gal L)
  have hN : H'.Normal := ⟨fun n hn g => by
    change ((g * n * g⁻¹ : Gal L) : G) ∈ Gal M
    simpa using hgal.2 g g.2 n hn⟩
  let f : I → Gal L ⧸ H' := fun i => QuotientGroup.mk ⟨σ i, hr.1 i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h1 : (σ i)⁻¹ * σ j ∈ Gal M := by
        have := QuotientGroup.eq.mp hij
        simpa [H', Subgroup.mem_subgroupOf] using this
      have h2 : (σ j)⁻¹ * σ j ∈ Gal M := by simp
      exact (hr.2 (σ j) (hr.1 j)).unique h1 h2
    · intro q
      induction q using QuotientGroup.induction_on with
      | H x =>
        obtain ⟨i, hi, -⟩ := hr.2 x x.2
        refine ⟨i, QuotientGroup.eq.mpr ?_⟩
        simpa [H', Subgroup.mem_subgroupOf] using hi
  have hc : Nat.card (Gal L ⧸ H') = Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_eq_of_bijective f hf).symm
  have h1 : (QuotientGroup.mk (⟨g₀, hg⟩ : Gal L) : Gal L ⧸ H') ^ Fintype.card I = 1 := by
    rw [← hc]; exact pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
  simpa [H', Subgroup.mem_subgroupOf] using h1

theorem perm_pow {I : Type} [Fintype I] {L M : Fld} {σ : I → G} (hgal : GalOver L M) (hr : IsCosetRepresentativeSystem L M σ) {g₀ : G}
    (hg : g₀ ∈ Gal L) {π : Equiv.Perm I} (hπ : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M ↔ π i = j)
    (hcyc : ∀ n : ℕ, (∃ i, (π ^ n) i = i) → π ^ n = 1) : π ^ Fintype.card I = 1 := by
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    exact hcyc _ ⟨i, (pow_iff hgal hr hπ _ i i).1 (conj_mem hgal (hr.1 i) (pow_card hgal hr hg))⟩
  · ext i; exact absurd ⟨i⟩ hI

theorem exists_equivariant_coset_index_map {I IM : Type} {L M M'' : Fld} {σM : IM → G} {σ : I → G} (hMM : Gal M'' ≤ Gal M)
    (hrM : IsCosetRepresentativeSystem L M σM) (hr : IsCosetRepresentativeSystem L M'' σ) {g₀ : G} {π : Equiv.Perm I} {πM : Equiv.Perm IM}
    (hπ : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M'' ↔ π i = j)
    (hπM : ∀ m m', (σM m)⁻¹ * g₀ * σM m' ∈ Gal M ↔ πM m = m') :
    ∃ mI : I → IM, (∀ i, (σM (mI i))⁻¹ * σ i ∈ Gal M) ∧ ∀ i, mI (π i) = πM (mI i) := by
  choose mI hmI using fun i => (hrM.2 (σ i) (hr.1 i)).exists
  refine ⟨mI, hmI, fun i => ((hπM _ _).1 ?_).symm⟩
  have e : (σM (mI i))⁻¹ * g₀ * σM (mI (π i)) = ((σM (mI i))⁻¹ * σ i) * ((σ i)⁻¹ * g₀ * σ (π i)) *
      ((σM (mI (π i)))⁻¹ * σ (π i))⁻¹ := by group
  rw [e]
  exact mul_mem (mul_mem (hmI i) (hMM ((hπ i (π i)).2 rfl))) (inv_mem (hmI (π i)))

theorem orb {p : ℕ} [Fact p.Prime] {I : Type} {L M : Fld} {σ : I → G} (hgal : GalOver L M) (hr : IsCosetRepresentativeSystem L M σ)
    {θ : G → (Ol p)ˣ} (hθ : IsRep (Gal M) (c1 θ)) {g₀ g₁ : G} (hg₁ : g₁ ∈ Gal M) {π : Equiv.Perm I}
    (hπ : ∀ i j, (σ i)⁻¹ * g₀ * σ j ∈ Gal M ↔ π i = j) (c : I → (Ol p)ˣ)
    (hc : ∀ x, c x = θ ((σ x)⁻¹ * g₀ * σ (π x)) * θ ((σ (π x))⁻¹ * g₁ * σ (π x))) :
    ∀ n : ℕ, ∀ i, (σ i)⁻¹ * (g₀ * g₁) ^ n * σ ((π ^ n) i) ∈ Gal M ∧
      ∏ j ∈ Finset.range n, c ((π ^ j) i) = θ ((σ i)⁻¹ * (g₀ * g₁) ^ n * σ ((π ^ n) i)) := by
  intro n i
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, Equiv.Perm.one_apply, Finset.range_zero, Finset.prod_empty, inv_mul_cancel]
    exact ⟨Subgroup.one_mem _, by rw [chr_one' hθ]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    set x := (π ^ n) i
    have hx : (π ^ (n + 1)) i = π x := by rw [pow_succ', Equiv.Perm.mul_apply]
    have hb1 : (σ x)⁻¹ * g₀ * σ (π x) ∈ Gal M := (hπ x (π x)).2 rfl
    have hb2 : (σ (π x))⁻¹ * g₁ * σ (π x) ∈ Gal M := conj_mem hgal (hr.1 _) hg₁
    have e : (σ i)⁻¹ * (g₀ * g₁) ^ (n + 1) * σ ((π ^ (n + 1)) i) =
        ((σ i)⁻¹ * (g₀ * g₁) ^ n * σ x) * (((σ x)⁻¹ * g₀ * σ (π x)) * ((σ (π x))⁻¹ * g₁ * σ (π x))) := by
      rw [hx, pow_succ]; group
    rw [e, Finset.prod_range_succ, h2, hc, chr_mul hθ h1 (mul_mem hb1 hb2), chr_mul hθ hb1 hb2]
    exact ⟨mul_mem h1 (mul_mem hb1 hb2), rfl⟩

theorem character_mul_pow_eq_prod_conj {p : ℕ} [Fact p.Prime] {L M : Fld} (hgal : GalOver L M) {θ : G → (Ol p)ˣ}
    (hθ : IsRep (Gal M) (c1 θ)) {g₀ g₁ a : G} (hg₀ : g₀ ∈ Gal L) (hg₁ : g₁ ∈ Gal M) (ha : a ∈ Gal L) :
    ∀ n : ℕ, a⁻¹ * ((g₀ * g₁) ^ n * (g₀ ^ n)⁻¹) * a ∈ Gal M ∧ θ (a⁻¹ * ((g₀ * g₁) ^ n * (g₀ ^ n)⁻¹) * a) =
      ∏ t ∈ Finset.range n, θ ((g₀⁻¹ ^ t * (g₀⁻¹ * a))⁻¹ * g₁ * (g₀⁻¹ ^ t * (g₀⁻¹ * a))) := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, inv_one, Finset.range_zero, Finset.prod_empty, inv_mul_cancel]
    exact ⟨Subgroup.one_mem _, by rw [chr_one' hθ]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hb : (g₀⁻¹ ^ n * (g₀⁻¹ * a))⁻¹ * g₁ * (g₀⁻¹ ^ n * (g₀⁻¹ * a)) ∈ Gal M :=
      conj_mem hgal (mul_mem (pow_mem (inv_mem hg₀) _) (mul_mem (inv_mem hg₀) ha)) hg₁
    have e : a⁻¹ * ((g₀ * g₁) ^ (n + 1) * (g₀ ^ (n + 1))⁻¹) * a = (a⁻¹ * ((g₀ * g₁) ^ n * (g₀ ^ n)⁻¹) * a) *
        ((g₀⁻¹ ^ n * (g₀⁻¹ * a))⁻¹ * g₁ * (g₀⁻¹ ^ n * (g₀⁻¹ * a))) := by
      rw [pow_succ, pow_succ', inv_pow]; group
    rw [e, Finset.prod_range_succ, chr_mul hθ h1 hb, h2]
    exact ⟨mul_mem h1 hb, rfl⟩

end SemistableCompatibility.CharacterOrbitTelescope
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.TracePairingDedekind
open DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity DeRhamReciprocity.F.BlockFamilyCore.BlockSignSeparation

section gen
variable {F : Type} [Field F] {D : ℕ}

theorem pair_sum {ι : Type} (c : Matrix (Fin D) (Fin D) F) (T : Finset ι) (f : ι → Matrix (Fin D) (Fin D) F) :
    pair c (∑ i ∈ T, f i) = ∑ i ∈ T, pair c (f i) := by
  simp only [pair, Matrix.sum_apply, Finset.mul_sum]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => Finset.sum_comm)).symm

theorem sum_pair {ι : Type} (T : Finset ι) (u : ι → F) (Λ : ι → Matrix (Fin D) (Fin D) F) (X : Matrix (Fin D) (Fin D) F) :
    pair (∑ i ∈ T, u i • Λ i) X = ∑ i ∈ T, u i * pair (Λ i) X := by
  simp only [pair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => Finset.sum_comm)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

def twist (Λ Q P : Matrix (Fin D) (Fin D) F) : Matrix (Fin D) (Fin D) F :=
  fun a b => pair Λ (Q * Matrix.single a b 1 * P)

theorem pair_twist (Λ Q P X : Matrix (Fin D) (Fin D) F) : pair (twist Λ Q P) X = pair Λ (Q * X * P) := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [Finset.mul_sum, Finset.sum_mul, pair_sum]
  show ∑ a, ∑ b, twist Λ Q P a b * X a b = _
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hs : Matrix.single a b (X a b) = X a b • Matrix.single a b (1 : F) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, Matrix.mul_smul, Matrix.smul_mul, pair_smul, twist, mul_comm]

theorem pair_single (Λ : Matrix (Fin D) (Fin D) F) (a b : Fin D) : pair Λ (Matrix.single a b 1) = Λ a b := by
  simp [pair, Matrix.single_apply, ite_and]

theorem eq_zero_of_twist_eq_zero (Λ Q P : Matrix (Fin D) (Fin D) F) (hQP : Q * P = 1) (h : twist Λ Q P = 0) : Λ = 0 := by
  ext a b
  have := pair_twist Λ Q P (P * Matrix.single a b 1 * Q)
  rw [h] at this
  have e1 : Q * (P * Matrix.single a b 1 * Q) * P = Matrix.single a b 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.mul_assoc, hQP, Matrix.mul_one]
  rw [e1, pair_single] at this
  rw [← this]
  simp [pair]

theorem dedekind {H I : Type} [Group H] (T : Finset I) (χ : I → H →* F)
    (hχ : ∀ i ∈ T, ∀ j ∈ T, χ i = χ j → i = j)
    (Λ : I → Matrix (Fin D) (Fin D) F) (h : ∀ g : H, ∑ i ∈ T, χ i g • Λ i = 0) (i : I) (hi : i ∈ T) : Λ i = 0 := by
  have hli := (linearIndependent_monoidHom H F).comp (fun j : T => χ j)
    fun x y hxy => Subtype.ext (hχ x x.2 y y.2 hxy)
  ext a b
  have := Fintype.linearIndependent_iff.mp hli (fun j => Λ j a b) (by
    funext g
    have := congrFun (congrFun (h g) a) b
    rw [← Finset.sum_coe_sort T] at this
    simpa [Finset.sum_apply, Matrix.sum_apply, mul_comm] using this) ⟨i, hi⟩
  simpa using this
end gen

end SemistableCompatibility.TracePairingDedekind
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.DeterminantCosetSeparation
open DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity DeRhamReciprocity.F.BlockFamilyCore.BlockSignSeparation SemistableCompatibility.TracePairingDedekind

section alg
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {s D : ℕ} {k : Fin s → ℕ} {e : Fin D ≃ ∀ t, Fin (k t + 1)}

theorem sl_of_det (hS : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra) (Λ : Matrix (Fin D) (Fin D) F) (A : Fin s → Matrix (Fin 2) (Fin 2) F)
    (hA : ∀ t, (A t).det ≠ 0)
    (h : ∀ w : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (w t).det = 1) → pair Λ (phi k e (A * w)) = 0) : Λ = 0 := by
  obtain ⟨hmul, -, -⟩ := unpack (F := F) hS k e
  refine key (k := k) (e := e) hS Λ fun y hy => ?_
  choose c hc using fun t => IsAlgClosed.exists_pow_nat_eq ((A t).det) two_pos
  have hc0 : ∀ t, c t ≠ 0 := fun t h0 => hA t (by rw [← hc t, h0]; simp)
  let w : Fin s → Matrix (Fin 2) (Fin 2) F := fun t => (A t)⁻¹ * (c t • y t)
  have hw : ∀ t, (w t).det = 1 := by
    intro t
    simp only [w, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_smul, Fintype.card_fin, hc t, hy t, mul_one,
      Ring.inverse_eq_inv']
    exact inv_mul_cancel₀ (hA t)
  have hAw : A * w = (fun t => c t • (1 : Matrix (Fin 2) (Fin 2) F)) * y := by
    funext t
    simp only [Pi.mul_apply, w]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hA t)), Matrix.one_mul,
      Matrix.smul_mul, Matrix.one_mul]
  have := h w hw
  rw [hAw, hmul, phi_scal, smul_mul_assoc, one_mul, pair_smul] at this
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (hc0 t))
  · exact h0

theorem sep_coset (hS : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra) {I IM : Type} [Fintype I] (t0 : Fin s) (ht0 : ¬ 2 ∣ k t0) (mI : I → IM)
    (u : I → F) (Λ : I → Matrix (Fin D) (Fin D) F) (A : IM → Fin s → Matrix (Fin 2) (Fin 2) F)
    (hA : ∀ m t, (A m t).det ≠ 0)
    (h : ∀ z : IM → Fin s → Matrix (Fin 2) (Fin 2) F, (∀ m t, (z m t).det = 1) →
      ∑ i, u i * pair (Λ i) (phi k e (A (mI i) * z (mI i))) = 0)
    (m0 : IM) : ∑ i ∈ Finset.univ.filter (fun i => mI i = m0), u i • Λ i = 0 := by
  refine sl_of_det (k := k) (e := e) hS _ (A m0) (hA m0) fun w hw => ?_
  let sg : Fin s → Matrix (Fin 2) (Fin 2) F := fun t => (if t = t0 then (-1 : F) else 1) • (1 : Matrix (Fin 2) (Fin 2) F)
  have hz : ∀ w' : Fin s → Matrix (Fin 2) (Fin 2) F, (∀ t, (w' t).det = 1) →
      pair (∑ i ∈ Finset.univ.filter (fun i => mI i = m0), u i • Λ i) (phi k e (A m0 * w')) +
      ∑ i ∈ Finset.univ.filter (fun i => ¬ mI i = m0), u i * pair (Λ i) (phi k e (A (mI i))) = 0 := by
    intro w' hw'
    have := h (Function.update 1 m0 w') (fun m t => by
      by_cases hm : m = m0
      · subst hm; simp [hw' t]
      · simp [hm])
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => mI i = m0)] at this
    refine Eq.trans ?_ this
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [sum_pair]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, Function.update_self]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_filter.mp hi).2, Pi.one_apply, mul_one]
  have h1 := hz w hw
  have h2 := hz (sg * w) (fun t => by rw [Pi.mul_apply, Matrix.det_mul, det_sign, hw t, one_mul])
  have hc : A m0 * (sg * w) = sg * (A m0 * w) := by
    funext t
    simp only [Pi.mul_apply, sg, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [hc, phi_sign hS t0 ht0, pair_neg] at h2
  have h3 : 2 * pair (∑ i ∈ Finset.univ.filter (fun i => mI i = m0), u i • Λ i) (phi k e (A m0 * w)) = 0 := by
    linear_combination h1 - h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
end alg

end SemistableCompatibility.DeterminantCosetSeparation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.BlockGaloisProduct
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity DeRhamReciprocity.F.BlockFamilyCore.PolynomialConjugateUniqueness DeRhamReciprocity.F.BlockFamilyCore.BlockDiagonalEntries SemistableCompatibility.TracePairingDedekind

variable {p : ℕ} [Fact p.Prime]

theorem gal_le {M M'' : Fld} (h : M ≤ M'') : Gal M'' ≤ Gal M := by
  intro g hg
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

theorem gen_mul {m : ℕ} {K : Fld} {Y : Rep m (Ol p)} (hY : IsRep (Gal K) Y) {a b : G} (ha : a ∈ Gal K)
    (hb : b ∈ Gal K) : (gen Y (a * b)).val = (gen Y a).val * (gen Y b).val := by
  show (Matrix.GeneralLinearGroup.map _ (Y (a * b))).val =
    (Matrix.GeneralLinearGroup.map _ (Y a)).val * (Matrix.GeneralLinearGroup.map _ (Y b)).val
  rw [hY.1 a ha b hb, map_mul, Units.val_mul]

theorem gen_one {m : ℕ} {K : Fld} {Y : Rep m (Ol p)} (hY : IsRep (Gal K) Y) : (gen Y 1).val = 1 := by
  have hY1 : Y 1 = 1 := by
    have := hY.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact mul_left_cancel (this.symm.trans (mul_one _).symm)
  show (Matrix.GeneralLinearGroup.map _ (Y 1)).val = 1
  rw [hY1, map_one]
  rfl

theorem th_mul {K : Fld} {θ : G → (Ol p)ˣ} (h : IsRep (Gal K) (PolarisedDeformation.c1 θ)) {a b : G} (ha : a ∈ Gal K)
    (hb : b ∈ Gal K) : θ (a * b) = θ a * θ b := by
  have h1 := congrArg (fun X : GL (Fin 1) (Ol p) => X.val 0 0) (h.1 a ha b hb)
  simp [PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.mul_apply] at h1
  exact Units.ext (by simpa using h1)

theorem th_one {K : Fld} {θ : G → (Ol p)ˣ} (h : IsRep (Gal K) (PolarisedDeformation.c1 θ)) : θ 1 = 1 := by
  have := th_mul h (one_mem (Gal K)) (one_mem (Gal K))
  rw [one_mul] at this
  exact mul_left_cancel (this.symm.trans (mul_one _).symm)

section phi
variable {s D : ℕ} {M : Fld} {Y : Fin s → Rep 2 (Ol p)} (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1))

theorem phi_conj (hS : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra) (hY : ∀ t, IsRep (Gal M) (Y t)) {n x : G} (hn : n ∈ Gal M) (hx : x ∈ Gal M) :
    phi k eZ (fun t => (gen (Y t) (n⁻¹ * x * n)).val) =
      phi k eZ (fun t => (gen (Y t) n⁻¹).val) * phi k eZ (fun t => (gen (Y t) x).val) *
        phi k eZ (fun t => (gen (Y t) n).val) := by
  obtain ⟨hmul, -, -⟩ := unpack (F := Ql p) hS k eZ
  rw [← hmul, ← hmul]
  refine congrArg (phi k eZ) (funext fun t => ?_)
  simp only [Pi.mul_apply]
  rw [gen_mul (hY t) (mul_mem (inv_mem hn) hx) hn, gen_mul (hY t) (inv_mem hn) hx]

theorem phi_inv (hS : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra) (hY : ∀ t, IsRep (Gal M) (Y t)) {n : G} (hn : n ∈ Gal M) :
    phi k eZ (fun t => (gen (Y t) n⁻¹).val) * phi k eZ (fun t => (gen (Y t) n).val) = 1 := by
  obtain ⟨hmul, -, -⟩ := unpack (F := Ql p) hS k eZ
  have h1 : phi k eZ (1 : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) = 1 := by
    have h := hS (Ql p) s D k eZ
    dsimp only at h
    exact h.2.1
  rw [← hmul, ← h1]
  refine congrArg (phi k eZ) (funext fun t => ?_)
  simp only [Pi.mul_apply, Pi.one_apply]
  rw [← gen_mul (hY t) (inv_mem hn) hn, inv_mul_cancel, gen_one (hY t)]
end phi

theorem block2 (hS : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra) {s D N : ℕ} {L M M'' : Fld} {IM I : Type} [Fintype I] {σM : IM → G} {σ : I → G}
    {Y : Fin s → Rep 2 (Ol p)} {θ : G → (Ol p)ˣ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)}
    {eB : Fin N ≃ I × Fin D} {Z : Rep D (Ol p)} {B : Rep N (Ol p)} (hMM : M ≤ M'') (hGM : GalOver L M)
    (hG : GalOver L M'') (hR : IsCosetRepresentativeSystem L M'' σ) (hP : IsPrd (Gal M'') θ Y k eZ Z) (hI : IsInducedInBasis L M'' σ eB Z B)
    (hY : ∀ t, IsRep (Gal M) (Y t)) (mI : I → IM) (hmI : ∀ i, (σM (mI i))⁻¹ * σ i ∈ Gal M)
    (hσM : ∀ m, σM m ∈ Gal L) (c : Matrix (Fin N) (Fin N) (Ql p)) {g : G} (hg : g ∈ Gal M'') :
    ∑ u, ∑ v, c u v * (gen B g).val u v = ∑ i, ((conjugateCharacters σ θ i g : Ol p) : Ql p) *
      pair (twist (fun a b => c (eB.symm (i, a)) (eB.symm (i, b)))
          (phi k eZ fun t => (gen (Y t) ((σM (mI i))⁻¹ * σ i)⁻¹).val)
          (phi k eZ fun t => (gen (Y t) ((σM (mI i))⁻¹ * σ i)).val))
        (phi k eZ fun t => (gen (fam σM Y (mI i, t)) g).val) := by
  rw [block hS hG hR hP hI c hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (HMul.hMul _) ?_
  refine Eq.trans ?_ (pair_twist _ _ _ _).symm
  refine congrArg (pair _) ?_
  have hx : (σM (mI i))⁻¹ * g * σM (mI i) ∈ Gal M := conj_gal hGM (hσM _) (gal_le hMM hg)
  have e1 : (σ i)⁻¹ * g * σ i =
      ((σM (mI i))⁻¹ * σ i)⁻¹ * ((σM (mI i))⁻¹ * g * σM (mI i)) * ((σM (mI i))⁻¹ * σ i) := by group
  show phi k eZ (fun t => (gen (Y t) ((σ i)⁻¹ * g * σ i)).val) = _
  rw [e1, phi_conj k eZ hS hY (hmI i) hx]
  rfl

end SemistableCompatibility.BlockGaloisProduct
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.CharacterPolynomialNonvanishing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity

variable {p : ℕ} [Fact p.Prime]

def blockPairingPoly {I IM : Type} [Fintype I] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (mI : I → IM)
    (Λ : I → Matrix (Fin D) (Fin D) (Ql p)) : MvPolynomial (((IM × Fin s) × Fin 2 × Fin 2) ⊕ I) (Ql p) :=
  ∑ i, MvPolynomial.X (Sum.inr i) * ∑ a, ∑ b, MvPolynomial.C (Λ i a b) *
    ∏ t, DeRhamReciprocity.F.symMat (k t) (fun r c => MvPolynomial.X (Sum.inl ((mI i, t), r, c))) (e a t) (e b t)

theorem eval_blockPairingPoly (hS : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra) {I IM : Type} [Fintype I] {s D : ℕ} (k : Fin s → ℕ)
    (e : Fin D ≃ ∀ t, Fin (k t + 1)) (mI : I → IM) (Λ : I → Matrix (Fin D) (Fin D) (Ql p))
    (x : (((IM × Fin s) × Fin 2 × Fin 2) ⊕ I) → Ql p) :
    MvPolynomial.eval x (blockPairingPoly k e mI Λ) =
      ∑ i, x (Sum.inr i) * pair (Λ i) (phi k e fun t r c => x (Sum.inl ((mI i, t), r, c))) := by
  obtain ⟨-, -, hmap⟩ := unpack (F := Ql p) hS k e
  simp only [blockPairingPoly, pair, phi, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (HMul.hMul _) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (HMul.hMul _) ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  have h1 := congrFun (congrFun (hmap _ (MvPolynomial.eval x) (k t)
    (fun r c => (MvPolynomial.X (Sum.inl ((mI i, t), r, c)) :
      MvPolynomial (((IM × Fin s) × Fin 2 × Fin 2) ⊕ I) (Ql p)))) (e a t)) (e b t)
  refine h1.trans ?_
  exact congrArg (fun m => DeRhamReciprocity.F.symMat (k t) m (e a t) (e b t)) (by funext r c; exact MvPolynomial.eval_X _)

theorem chi_ne (hCI : SemistableCompatibility.T.CharacterRatioInfiniteImage) {L M M'' : Fld} {I : Type} [Fintype I] {σ : I → G} {θ : G → (Ol p)ˣ}
    {aθ : (Qb →+* Ql p) → ℤ} (hfL : FiniteDimensional ℚ L) (hfM : FiniteDimensional ℚ M'') (hG : GalOver L M'')
    (hR : IsCosetRepresentativeSystem L M'' σ) (hθ : IsRep (Gal M'') (PolarisedDeformation.c1 θ)) (hW : IsPotCrystallineWithWeights M'' (fun j => {aθ j}) (PolarisedDeformation.c1 θ))
    (hCS : SemistableCompatibility.WeightsSeparateCycles L M M'' (Fintype.card I) aθ) {i j : I} (hij : (σ i)⁻¹ * σ j ∈ Gal M) (hne : i ≠ j) :
    ∃ h ∈ CyclotomicTowerGalois p M'', conjugateCharacters σ θ i h ≠ conjugateCharacters σ θ j h := by
  by_contra hall
  push Not at hall
  have hw := hCS 1 (one_mem _) (σ i) (hR.1 i) (σ j) (hR.1 j) hij (fun t ht => hne (by
    rw [one_pow, one_mul] at ht
    obtain ⟨i0, -, hu⟩ := hR.2 (σ j) (hR.1 j)
    rw [hu i ht, hu j (show (σ j)⁻¹ * σ j ∈ Gal M'' by rw [inv_mul_cancel]; exact one_mem _)]))
  have hinf := hCI p L M'' M'' θ aθ (Fintype.card I) 1 (σ i) (σ j) hfL hfM hfM hG.1 hG hθ hW (one_mem _)
    (hR.1 i) (hR.1 j) hw
  apply hinf
  refine (Set.finite_singleton (1 : (Ol p)ˣ)).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  rw [sup_idem] at hh
  simp only [one_pow, one_mul, Set.mem_singleton_iff]
  rw [div_eq_one]
  exact Finset.prod_congr rfl fun t _ => hall h hh

end SemistableCompatibility.CharacterPolynomialNonvanishing
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.ConjugateCharacterDiagonal
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity DeRhamReciprocity.F.BlockFamilyCore.PolynomialConjugateUniqueness SemistableCompatibility.TracePairingDedekind SemistableCompatibility.DeterminantCosetSeparation SemistableCompatibility.BlockGaloisProduct SemistableCompatibility.CharacterPolynomialNonvanishing

variable {p : ℕ} [Fact p.Prime]

def conjugateCharacterHom {M'' : Fld} (θ : G → (Ol p)ˣ) (si : G) (hθ : IsRep (Gal M'') (PolarisedDeformation.c1 θ))
    (hc : ∀ h ∈ Gal M'', si⁻¹ * h * si ∈ Gal M'') : DeRhamReciprocity.F.CyclotomicIrreducibilityIff.hSub p M'' →* Ql p where
  toFun h := ((θ (si⁻¹ * h.1 * si) : Ol p) : Ql p)
  map_one' := by
    show ((θ (si⁻¹ * 1 * si) : Ol p) : Ql p) = 1
    rw [mul_one, inv_mul_cancel, th_one hθ]
    rfl
  map_mul' a b := by
    show ((θ (si⁻¹ * (a.1 * b.1) * si) : Ol p) : Ql p) =
      ((θ (si⁻¹ * a.1 * si) : Ol p) : Ql p) * ((θ (si⁻¹ * b.1 * si) : Ol p) : Ql p)
    have e1 : si⁻¹ * (a.1 * b.1) * si = (si⁻¹ * a.1 * si) * (si⁻¹ * b.1 * si) := by group
    rw [e1, th_mul hθ (hc _ a.2.1) (hc _ b.2.1), Units.val_mul]
    rfl

theorem diag2 (hCI : SemistableCompatibility.T.CharacterRatioInfiniteImage) (hS : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra) {s D N : ℕ} {L M M'' : Fld} {IM I : Type} [Fintype IM]
    [Fintype I] {σM : IM → G} {σ : I → G} {Y : Fin s → Rep 2 (Ol p)} {θ : G → (Ol p)ˣ}
    {aθ : (Qb →+* Ql p) → ℤ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)} (hfL : FiniteDimensional ℚ L) (hfM : FiniteDimensional ℚ M'')
    (hMM : M ≤ M'') (hGM : GalOver L M) (hG : GalOver L M'') (hRM : IsCosetRepresentativeSystem L M σM) (hR : IsCosetRepresentativeSystem L M'' σ)
    (hP : IsPrd (Gal M'') θ Y k eZ Z) (hI : IsInducedInBasis L M'' σ eB Z B) (hY : ∀ t, IsRep (Gal M) (Y t))
    (hθ : IsRep (Gal M'') (PolarisedDeformation.c1 θ)) (hW : IsPotCrystallineWithWeights M'' (fun j => {aθ j}) (PolarisedDeformation.c1 θ)) (hodd : ∃ t, ¬ 2 ∣ k t)
    (hJ : IsJointlyZariskiDense M'' (fam σM Y) (conjugateCharacters σ θ)) (hCS : SemistableCompatibility.WeightsSeparateCycles L M M'' (Fintype.card I) aθ)
    (c : Matrix (Fin N) (Fin N) (Ql p)) (hc : ∀ g ∈ CyclotomicTowerGalois p M'', ∑ u, ∑ v, c u v * (gen B g).val u v = 0)
    (i : I) (a b : Fin D) : c (eB.symm (i, a)) (eB.symm (i, b)) = 0 := by
  obtain ⟨t0, ht0⟩ := hodd
  choose mI hmI using fun i => (hRM.2 (σ i) (hR.1 i)).exists
  let Λ : I → Matrix (Fin D) (Fin D) (Ql p) := fun i a b => c (eB.symm (i, a)) (eB.symm (i, b))
  let Q : I → Matrix (Fin D) (Fin D) (Ql p) := fun i => phi k eZ fun t => (gen (Y t) ((σM (mI i))⁻¹ * σ i)⁻¹).val
  let P : I → Matrix (Fin D) (Fin D) (Ql p) := fun i => phi k eZ fun t => (gen (Y t) ((σM (mI i))⁻¹ * σ i)).val
  let Λ' : I → Matrix (Fin D) (Fin D) (Ql p) := fun i => twist (Λ i) (Q i) (P i)
  have hblk : ∀ g ∈ Gal M'', ∑ u, ∑ v, c u v * (gen B g).val u v =
      ∑ i, ((conjugateCharacters σ θ i g : Ol p) : Ql p) * pair (Λ' i) (phi k eZ fun t => (gen (fam σM Y (mI i, t)) g).val) :=
    fun g hg => block2 hS hMM hGM hG hR hP hI hY mI hmI hRM.1 c hg
  have hvan : ∀ g ∈ CyclotomicTowerGalois p (M'' ⊔ M''),
      MvPolynomial.eval (DeRhamReciprocity.F.cz (fam σM Y) (conjugateCharacters σ θ) g 1) (blockPairingPoly k eZ mI Λ') = 0 := by
    intro g hg
    rw [sup_idem] at hg
    rw [eval_blockPairingPoly hS, ← hc g hg, hblk g hg.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [DeRhamReciprocity.F.cz, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Matrix.mul_one]
    try rfl
  have hcos : ∀ g ∈ CyclotomicTowerGalois p M'', ∀ m0 : IM,
      ∑ j ∈ Finset.univ.filter (fun j => mI j = m0), ((conjugateCharacters σ θ j g : Ol p) : Ql p) • Λ' j = 0 := by
    intro g hg m0
    have hJ1 := hJ M'' hfM _ hvan g (by rw [sup_idem]; exact hg)
    refine sep_coset (k := k) (e := eZ) hS t0 ht0 mI _ Λ' (fun m t => (gen (fam σM Y (m, t)) g).val)
      (fun m t => ?_) (fun z hz => ?_) m0
    · exact ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
    · have := hJ1 (fun q => z q.1 q.2) (fun q => hz q.1 q.2)
      rw [eval_blockPairingPoly hS] at this
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [DeRhamReciprocity.F.cz, Sum.elim_inl, Sum.elim_inr]
      try rfl
  have hconj : ∀ j, ∀ h ∈ Gal M'', (σ j)⁻¹ * h * σ j ∈ Gal M'' := fun j h hh => conj_gal hG (hR.1 j) hh
  let χ : I → DeRhamReciprocity.F.CyclotomicIrreducibilityIff.hSub p M'' →* Ql p := fun j => conjugateCharacterHom θ (σ j) hθ (hconj j)
  have hL0 : Λ' i = 0 := by
    refine dedekind (Finset.univ.filter fun j => mI j = mI i) χ ?_ Λ' (fun g => hcos g.1 g.2 (mI i)) i (by simp)
    intro j hj j' hj' hχ
    by_contra hne
    have hjj : (σ j)⁻¹ * σ j' ∈ Gal M := by
      have e1 : (σ j)⁻¹ * σ j' = ((σM (mI j))⁻¹ * σ j)⁻¹ * ((σM (mI j'))⁻¹ * σ j') := by
        rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj').2]
        group
      rw [e1]
      exact mul_mem (inv_mem (hmI j)) (hmI j')
    obtain ⟨h, hh, hne'⟩ := chi_ne hCI hfL hfM hG hR hθ hW hCS hjj hne
    apply hne'
    have := congrArg (fun f : DeRhamReciprocity.F.CyclotomicIrreducibilityIff.hSub p M'' →* Ql p => f ⟨h, hh⟩) hχ
    exact Units.ext (Subtype.ext this)
  have hΛ := eq_zero_of_twist_eq_zero (Λ i) (Q i) (P i) (phi_inv k eZ hS hY (hmI i)) hL0
  exact congrFun (congrFun hΛ a) b

end SemistableCompatibility.ConjugateCharacterDiagonal
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.BlockPolynomialVanishing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.BlockFamilyCore.BlockPairIdentity DeRhamReciprocity.F.BlockFamilyCore.PolynomialConjugateUniqueness DeRhamReciprocity.F.BlockFamilyCore.BlockDiagonalEntries
open DeRhamReciprocity.F.BlockFamilyCore.TraceVanishing SemistableCompatibility.ConjugateCharacterDiagonal

variable {p : ℕ} [Fact p.Prime]

theorem van2 (hCI : SemistableCompatibility.T.CharacterRatioInfiniteImage) (hS : DeRhamReciprocity.F.SymmetricPowerBlockAlgebra) {s D N : ℕ} {L M M'' : Fld} {IM I : Type} [Fintype IM]
    [Fintype I] {σM : IM → G} {σ : I → G} {Y : Fin s → Rep 2 (Ol p)} {θ : G → (Ol p)ˣ}
    {aθ : (Qb →+* Ql p) → ℤ} {k : Fin s → ℕ} {eZ : Fin D ≃ ∀ t, Fin (k t + 1)} {eB : Fin N ≃ I × Fin D}
    {Z : Rep D (Ol p)} {B : Rep N (Ol p)} (hfL : FiniteDimensional ℚ L) (hfM : FiniteDimensional ℚ M'')
    (hMM : M ≤ M'') (hGM : GalOver L M) (hG : GalOver L M'') (hRM : IsCosetRepresentativeSystem L M σM) (hR : IsCosetRepresentativeSystem L M'' σ)
    (hP : IsPrd (Gal M'') θ Y k eZ Z) (hI : IsInducedInBasis L M'' σ eB Z B) (hY : ∀ t, IsRep (Gal M) (Y t))
    (hθ : IsRep (Gal M'') (PolarisedDeformation.c1 θ)) (hW : IsPotCrystallineWithWeights M'' (fun j => {aθ j}) (PolarisedDeformation.c1 θ)) (hodd : ∃ t, ¬ 2 ∣ k t)
    (hJ : IsJointlyZariskiDense M'' (fam σM Y) (conjugateCharacters σ θ)) (hCS : SemistableCompatibility.WeightsSeparateCycles L M M'' (Fintype.card I) aθ)
    (hcyc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M'') (hB : IsRep (Gal L) B)
    (c : Matrix (Fin N) (Fin N) (Ql p))
    (hc : ∀ g ∈ CyclotomicTowerGalois p L, ∑ u, ∑ v, c u v * (gen B g).val u v = 0) : c = 0 := by
  have key : ∀ i a j b, c (eB.symm (i, a)) (eB.symm (j, b)) = 0 := by
    intro i a j b
    obtain ⟨h, hh, hm⟩ := hcyc (σ i * (σ j)⁻¹) (mul_mem (hR.1 i) (inv_mem (hR.1 j)))
    have hij : (σ i)⁻¹ * h * σ j ∈ Gal M'' := by
      have := conj_gal hG (hR.1 j) (inv_mem hm)
      have e1 : (σ i)⁻¹ * h * σ j = (σ j)⁻¹ * (h⁻¹ * (σ i * (σ j)⁻¹))⁻¹ * σ j := by group
      rw [e1]
      exact this
    set Bh := (gen B h).val with hBh
    set c' : Matrix (Fin N) (Fin N) (Ql p) := Bhᵀ * c with hc'def
    have hc' : ∀ g ∈ CyclotomicTowerGalois p M'', ∑ u, ∑ v, c' u v * (gen B g).val u v = 0 := by
      intro g hg
      have hhg : h * g ∈ CyclotomicTowerGalois p L := (DeRhamReciprocity.F.CyclotomicIrreducibilityIff.hSub p L).mul_mem hh ⟨le_gal hG hg.1, hg.2⟩
      have hmul : (gen B (h * g)).val = Bh * (gen B g).val := by
        show (Matrix.GeneralLinearGroup.map _ (B (h * g))).val =
          (Matrix.GeneralLinearGroup.map _ (B h)).val * (Matrix.GeneralLinearGroup.map _ (B g)).val
        rw [hB.1 h hh.1 g (le_gal hG hg.1), map_mul, Units.val_mul]
      have := hc _ hhg
      rw [tr_eq, hmul, ← Matrix.mul_assoc] at this
      rw [tr_eq, hc'def, Matrix.transpose_mul, Matrix.transpose_transpose]
      exact this
    have hd := fun a' => diag2 hCI hS hfL hfM hMM hGM hG hRM hR hP hI hY hθ hW hodd hJ hCS c' hc' j a' b
    let x : Fin D → Ql p := fun a'' => c (eB.symm (i, a'')) (eB.symm (j, b))
    have hx : Matrix.vecMul x (gen Z ((σ i)⁻¹ * h * σ j)).val = 0 := by
      funext a'
      have := hd a'
      simp only [hc'def, Matrix.mul_apply, Matrix.transpose_apply] at this
      rw [sum_re eB, Finset.sum_eq_single i ?_ (by simp)] at this
      · simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
        refine Eq.trans ?_ this
        refine Finset.sum_congr rfl fun a'' _ => ?_
        have hBe : Bh (eB.symm (i, a'')) (eB.symm (j, a')) = (gen Z ((σ i)⁻¹ * h * σ j)).val a'' a' := by
          show algebraMap (Ol p) (Ql p) ((B h).val _ _) = _
          rw [hI h hh.1]
          simp only [Equiv.apply_symm_apply, if_pos hij]
          rfl
        rw [hBe]
        simp only [x]
        ring
      · intro i'' _ hi''
        refine Finset.sum_eq_zero fun a'' _ => ?_
        have hz : Bh (eB.symm (i'', a'')) (eB.symm (j, a')) = 0 := by
          show algebraMap (Ol p) (Ql p) ((B h).val _ _) = 0
          rw [hI h hh.1]
          simp only [Equiv.apply_symm_apply]
          rw [if_neg, map_zero]
          intro h2
          apply hi''
          have hx : h * σ j ∈ Gal L := mul_mem hh.1 (hR.1 j)
          obtain ⟨i0, -, hu⟩ := hR.2 _ hx
          rw [hu i'' (show (σ i'')⁻¹ * (h * σ j) ∈ Gal M'' by rw [← mul_assoc]; exact h2),
            hu i (show (σ i)⁻¹ * (h * σ j) ∈ Gal M'' by rw [← mul_assoc]; exact hij)]
        rw [hz, zero_mul]
    have hx0 : x = 0 := by
      have := congrArg (fun v => Matrix.vecMul v (gen Z ((σ i)⁻¹ * h * σ j))⁻¹.val) hx
      simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at this
      rwa [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one] at this
    exact congrFun hx0 a
  ext u v
  have := key (eB u).1 (eB u).2 (eB v).1 (eB v).2
  simpa using this

end SemistableCompatibility.BlockPolynomialVanishing
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility

theorem coIrr2 : SemistableCompatibility.T.CoIrr2 := by
  intro hCI hS p s D N _ L M M'' IM I _ _ σM σ Y θ aθ k eZ eB Z B hfL hfM _ hMM hGM hG hRM hR hcyc hP hI hB _ hY
    hθ hW hodd hJ hCS
  unfold DeRhamReciprocity.IsIrreducibleOnCyclotomicTower DeRhamReciprocity.Spans
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let c : Matrix (Fin N) (Fin N) (Ql p) := fun u v => f (Matrix.single u v 1)
  have hfX : ∀ X, f X = ∑ u, ∑ v, c u v * X u v := by
    intro X
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : Matrix.single u v (X u v) = X u v • Matrix.single u v (1 : Ql p) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul, mul_comm]
  have hc : c = 0 := SemistableCompatibility.BlockPolynomialVanishing.van2 hCI hS hfL hfM hMM hGM hG hRM hR hP hI hY hθ hW hodd hJ hCS hcyc hB c
    fun g hg => by
      rw [← hfX]
      exact hle (Submodule.subset_span ⟨g, hg, rfl⟩)
  apply hf0
  refine LinearMap.ext fun X => ?_
  rw [hfX]
  simp [hc]

end SemistableCompatibility
end
end
