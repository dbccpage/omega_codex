import Gln.Results.AllFields.Transfers.TwistedSteps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq.Geo
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Fld Gal Qb)
open FunctorialOperations.Galois LGroupGaloisRepresentations.Coef

section
variable {X R : Type} [Field R] {S : Subalgebra R (X → R)}

theorem sum_entry {κ : Type} [Fintype κ] {φ : κ → X → R} (h : ∀ i, φ i ∈ S) : (fun x => ∑ i, φ i x) ∈ S := Finset.sum_fn _ φ ▸ sum_mem fun i _ => h i

theorem mul_entry {p q r : Type} [Fintype q] {A : X → Matrix p q R} {B : X → Matrix q r R} (a : ∀ i j, (fun x => A x i j) ∈ S) (b : ∀ i j, (fun x => B x i j) ∈ S) (i j) :
    (fun x => (A x * B x) i j) ∈ S := sum_entry (φ := fun l x => A x i l * B x l j) fun l => mul_mem (a i l) (b l j)

theorem const_mem (c : R) : (fun _ => c) ∈ S := S.algebraMap_mem c
end

section
variable {k K : Fld} [NumberField k] [NumberField K] {ℓ d m : ℕ} [Fact ℓ.Prime]

variable (k ℓ) in
def entries : Subalgebra (PadicAlgCl ℓ) (Γ k → PadicAlgCl ℓ) :=
  (Submodule.span (PadicAlgCl ℓ) {φ | ∃ (N : ℕ) (R : AdicRepresentation k ℓ N) (a b : Fin N), IsGeometric R ∧ ∀ g, φ g = (R g).val a b}).toSubalgebra
  (Submodule.subset_span ⟨1, 1, 0, 0, geometric_one, fun _ => rfl⟩) fun _ _ a b => by
    refine span_mul ?_ a b
    rintro φ ⟨N, R, a, b, g, e⟩ φ' ⟨N', R', a', b', g', e'⟩
    obtain ⟨T, t⟩ := System.exists_isTensor R R'
    refine ⟨_, T, finProdFinEquiv (a, a'), finProdFinEquiv (b, b'), System.isGeometric_tensor t g g', fun x => ?_⟩
    rw [t x, Pi.mul_apply, e, e']
    simp

theorem entries_iff {τ : AdicRepresentation k ℓ d} : IsGeometric τ ↔ ∀ a b, (fun x => (τ x).val a b) ∈ entries k ℓ := by
  refine ⟨fun g a b => Submodule.subset_span ⟨d, τ, a, b, g, fun _ => rfl⟩, fun h => geometric_of_coefficient fun a b =>
    Submodule.span_induction (p := fun φ _ => IsCoefficient φ) ?_ ⟨0, 1, 0, geometric_one, fun _ => rfl⟩ (fun φ φ' _ _ a b => ?_) ?_ (h a b)⟩
  · rintro φ ⟨N, R, a, b, g, e⟩
    exact ⟨N, R, entryLinearMap _ _ a b, g, e⟩
  · obtain ⟨N, R, L, g, e⟩ := common ![φ, φ'] (Fin.forall_fin_two.2 ⟨a, b⟩)
    exact ⟨N, R, L 0 + L 1, g, fun x => congrArg₂ (· + ·) (e 0 x) (e 1 x)⟩
  · rintro c φ - ⟨N, R, L, g, e⟩
    exact ⟨N, R, c • L, g, fun x => congrArg (c • ·) (e x)⟩

theorem le_entries : coefficients k ℓ ≤ entries k ℓ := fun _ h => Submodule.span_mono (by rintro _ ⟨N, R, a, b, g, e⟩; exact ⟨N, R, a, b, g.1, e⟩) h

theorem equivariant {h : k ≤ K} {res : Γ K →* Γ k} (t : MainClauses.ArithmeticGeometry.IsRestriction h res) {ρ : AdicRepresentation K ℓ d} (g : IsGeometric ρ)
    (Φ : Γ k → Matrix (Fin d) (Fin m) (PadicAlgCl ℓ)) (eq : ∀ y x, Φ (res y * x) = (ρ y).val * Φ x) (u : Γ k) (a b) : (fun x => Φ (u * x) a b) ∈ entries k ℓ := by
  obtain ⟨N, T, ind⟩ := System.exists_induced t ρ
  have gT : IsGeometric T := ⟨System.continuous_induced t g ind, System.ramified_induced t g ind, System.isDeRham_induced t g.deRham ind⟩
  obtain ⟨_, _, hr⟩ := t
  have := System.Clifford.finiteIndex hr
  have inj := System.Induce.injective hr
  have := Fintype.ofFinite (Γ k ⧸ res.range)
  obtain ⟨e, he⟩ := ind
  have sum (x) : Φ x = ∑ y : Γ k ⧸ res.range, System.Induce.ext res ρ (x * y.out) * Φ y.out⁻¹ := by
    rw [Finset.sum_eq_single ((x⁻¹ : Γ k) : Γ k ⧸ res.range)]
    · obtain ⟨z, hz⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((x⁻¹ : Γ k) : Γ k ⧸ res.range)).symm
      rw [inv_inv] at hz
      rw [← hz, System.Induce.ext_res inj, ← eq, hz, mul_inv_cancel_right]
    · intro y _ k
      rw [System.Induce.ext_of_notMem fun mem => k ((QuotientGroup.eq.2 (by rwa [inv_inv])).trans (QuotientGroup.out_eq' y)).symm, Matrix.zero_mul]
    · simp
  simp only [sum (u * _), Matrix.sum_apply]
  refine sum_entry fun y => mul_entry (A := fun x => System.Induce.ext res ρ (u * x * y.out)) (B := fun _ => Φ y.out⁻¹) (fun c d => ?_) (fun _ _ => const_mem _) a b
  have val (x) : System.Induce.ext res ρ (u * x * y.out) c d = ((T (y.out * u)).val * (T x).val) (e (y, c)) (e (y, d)) := by
    rw [← Units.val_mul, ← map_mul, he, show y.out⁻¹ * (y.out * u * x) * y.out = u * x * y.out by group]
    rfl
  simp only [val]
  exact mul_entry (A := fun _ => (T (y.out * u)).val) (fun _ _ => const_mem _) (entries_iff.1 gT) _ _

open LGroupGaloisRepresentations (gal)
variable {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {n : Fin s → ℕ} (c : Qb ≃ₐ[k] AlgebraicClosure k) {j : ∀ i, Qb ≃ₐ[E i] AlgebraicClosure (E i)}
  {ρ : LGroupGaloisRepresentations.Admissible (PadicAlgCl ℓ) k E n} {τ : ∀ i, AdicRepresentation (E i) ℓ (n i)} (h : ∀ i, k ≤ E i) (ent : LGroupGaloisRepresentations.HasEntries j ρ τ)
include h ent

theorem left_entries (good : ∀ i, IsGeometric (τ i)) (i t a b) :
    (fun g => ((ρ.1 (gal c g)).left i t).val a b) ∈ entries k ℓ ∧ (fun g => ((ρ.1 (gal c g)).left i t)⁻¹.val a b) ∈ entries k ℓ := by
  obtain ⟨res, rs, e⟩ := exists_res (h i) c (j i)
  let Ψ (g : Γ k) : GL (Fin (n i)) (PadicAlgCl ℓ) := (ρ.1 (gal c g)).left i (1 : Gal k)
  have eq (y x) : Ψ (res y * x) = τ i y * Ψ x := by
    have mem : (((gal c (res y))⁻¹ : Gal k) : CharactersWithLocalConditions.G) ∈ Gal (E i) := inv_mem (e y ▸ (gal (j i) y).2)
    show (ρ.1 (gal c (res y * x))).left i _ = _
    rw [map_mul, left_mul, LGroupGaloisRepresentations.Coef.smul_one mem, ← ent i y _ (e y)]
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨u, rfl⟩ : ∃ u, v = (gal c u)⁻¹ := ⟨(gal c).symm v⁻¹, by
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext (_root_.inv_inv (v : CharactersWithLocalConditions.G)).symm⟩
  have val (g) : (ρ.1 (gal c g)).left i ((gal c u)⁻¹ : Gal k) = (Ψ u)⁻¹ * Ψ (u * g) := by
    rw [eq_inv_mul_iff_mul_eq]
    show _ = (ρ.1 (gal c (u * g))).left i _
    rw [map_mul, left_mul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  simp only [val, _root_.mul_inv_rev, _root_.inv_inv, Units.val_mul]
  exact ⟨mul_entry (A := fun _ => (Ψ u)⁻¹.val) (B := fun g => (Ψ (u * g)).val) (fun _ _ => const_mem _) (equivariant rs (good i) (fun g => (Ψ g).val) (fun y x => by rw [eq, Units.val_mul]) u) a b,
    mul_entry (A := fun g => (Ψ (u * g))⁻¹.val) (B := fun _ => (Ψ u).val) (fun p q => equivariant rs (DualFunctionalEquation.st_geometric _ ℓ _ _ (good i)) (fun g => (Ψ g)⁻¹.valᵀ)
      (fun y x => by rw [eq, _root_.mul_inv_rev, Units.val_mul, transpose_mul, DualFunctionalEquation.dual_val_eq, map_inv]) u q p) (fun _ _ => const_mem _) a b⟩

theorem geometric_model (σ : PadicAlgCl ℓ ≃+* ℂ) : (∀ m (r : _ →* GL (Fin m) ℂ), LGroupGaloisRepresentations.IsAlgebraicLGroupRep r → IsGeometric (LGroupGaloisRepresentations.composite c σ ρ r)) ↔ ∀ i, IsGeometric (τ i) := by
  refine ⟨fun all i => entries_iff.2 fun p q => ?_, fun good m r alg => entries_iff.2 fun p q => ?_⟩
  · obtain ⟨⟨r, std⟩, -, each⟩ := LGroupGaloisRepresentations.representations k s E h n i
    have g := all _ r ((each _ r).1 std).2.1
    obtain ⟨res, rs, e⟩ := exists_res (h i) c (j i)
    obtain ⟨b, hb⟩ := std
    have val (y) : (τ i y).val p q = (((LGroupGaloisRepresentations.composite c σ ρ r).comp res) y).val (b ((1 : Gal k), p)) (b ((1 : Gal k), q)) := by
      show _ = σ.symm ((r (LGroupGaloisRepresentations.toComplex σ.toRingHom (ρ.1 (gal c (res y))))).val _ _)
      rw [hb, ite_eq_left, ent i y _ (e y)]
      · exact (σ.symm_apply_apply _).symm
      · refine LGroupGaloisRepresentations.Coef.smul_one ?_
        show ((ρ.1 (gal c (res y))).right : CharactersWithLocalConditions.G) ∈ _
        rw [ρ.2, e]
        exact (gal (j i) y).2
    simp only [val]
    exact entries_iff.1 (System.isGeometric_restrict rs g) _ _
  let a (g : Γ k) : FunctorialOperations.ComplexDualGroup k E n := (LGroupGaloisRepresentations.toComplex σ.toRingHom (ρ.1 (gal c g))).left
  have val (g) : (LGroupGaloisRepresentations.composite c σ ρ r g).val p q = ((r ⟨a g, 1⟩).val.map σ.symm * (r ⟨1, gal c g⟩).val.map σ.symm) p q := by
    have mul : LGroupGaloisRepresentations.toComplex σ.toRingHom (ρ.1 (gal c g)) = ⟨a g, 1⟩ * ⟨1, gal c g⟩ := by
      refine (SemidirectProduct.inl_left_mul_inr_right _).symm.trans ?_
      rw [show (LGroupGaloisRepresentations.toComplex σ.toRingHom (ρ.1 (gal c g))).right = gal c g from ρ.2 _]
      rfl
    rw [← Matrix.map_mul, ← Units.val_mul, ← map_mul, ← mul]
    rfl
  simp only [val]
  refine mul_entry (A := fun g => (r ⟨a g, 1⟩).val.map σ.symm) (B := fun g => (r ⟨1, gal c g⟩).val.map σ.symm) (fun p q => ?_) (fun p q => le_entries (right_mem c σ alg p q)) p q
  refine Algebra.adjoin_induction (p := fun φ _ => (fun g => σ.symm (φ (a g))) ∈ entries k ℓ) ?_ (fun z => const_mem (σ.symm z)) (fun _ _ _ _ x y => ?_) (fun _ _ _ _ x y => ?_) (alg.2 p q)
  · rintro _ ⟨i, t, b, d, rfl | rfl⟩
    · convert (left_entries c h ent good i t b d).1 using 2
      exact σ.symm_apply_apply _
    · convert (left_entries c h ent good i t b d).2 using 2
      exact σ.symm_apply_apply _
  · simp only [Pi.add_apply, map_add]
    exact add_mem x y
  · simp only [Pi.mul_apply, map_mul]
    exact mul_mem x y
end

open Model (Geometric IsTransport)
variable {F : Type} [Field F] {ℓ m : ℕ} [Fact ℓ.Prime]

theorem move {k : Fld} [NumberField k] {σ : k ≃+* F} {θ} (t : IsTransport σ θ) (ρ : AdicRepresentation F ℓ m) : Geometric ρ ↔ IsGeometric (ρ.comp θ.toMonoidHom) :=
  (Model.geometric_iff t).trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

variable [NumberField F]

theorem geometric_iff {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {j} {ρ : Admissible (PadicAlgCl ℓ) F E n} {τ}
    (ent : HasEntries j ρ τ) (ι : PadicAlgCl ℓ ≃+* ℂ) : (∀ m (r : _ →* GL (Fin m) ℂ), IsAlgebraicLRepresentation r → Geometric (composite r ι ρ)) ↔ ∀ i, Geometric (τ i) := by
  obtain ⟨C, j', θ, t, en⟩ := exists_fitted n j
  obtain ⟨ρ, rfl⟩ := C.push_surjective ρ
  obtain ⟨c⟩ := nonempty_closure C.k
  have onto (m) : Function.Surjective fun r : LGroup ℂ F E n →* GL (Fin m) ℂ => r.comp C.Φ.toMonoidHom :=
    fun r => ⟨r.comp C.Φ.symm.toMonoidHom, MonoidHom.ext fun a => congrArg r (C.Φ.symm_apply_apply a)⟩
  refine ((forall_congr' fun i => move (t i) _).trans ((geometric_model c C.le ((en ℓ ρ τ).1 ent) ι).symm.trans
    (forall_congr' fun m => (onto m).forall.trans (forall_congr' fun r => imp_congr (C.algebraic_iff r).symm ?_)))).symm
  rw [move (C.isTransport c), C.composite_push]

theorem unramified {τ : AdicRepresentation F ℓ m} (geo : Geometric τ) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ c (w : (LocalCorrespondence.lf v).W) g, IsOver v c → (∀ z, c (g z) = w.1.1 (c z)) → LocalCorrespondence.LF.deg w = 0 → τ g = 1 := by
  obtain ⟨k, _, ⟨σ⟩⟩ := LiftsAlongModels.exists_model F
  obtain ⟨J, lies⟩ := exists_lies σ
  obtain ⟨i⟩ := nonempty_closure k
  filter_upwards [(AutomorphicRepresentationsGL.plE σ).injective.tendsto_cofinite.eventually (Rest.WeilDeligneOperations₂.good (i := i) ((move (isTransport_galOf lies i) τ).1 geo))] with v H c w g o e d
  obtain ⟨_, c₀, h, -, alg⟩ := FinitePlaceParameters.pre σ v
  obtain ⟨t, ht⟩ := LocalCorrespondence.emb (LocalCorrespondence.lf v) c₀ (c.comp J.toRingHom)
  replace ht (z) : c₀ z = c (J (t z)) := ht z
  lift t to Gal k using mem_gal.2 fun a => J.injective (c.injective ((ht a).symm.trans (by rw [alg, lies, o])))
  let M := h.toModel₂ LocalCorrespondence.Fin0.dw3
  have mem := (Place.GrothendieckMonodromyTheorem.inertia M w).1 d
  obtain ⟨y, hy⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := k) mem.2
  rw [← hy] at mem
  have one : τ (galOf lies (LGroupGaloisRepresentations.gal i (i.autCongr y))) = 1 := H.2 y mem.1
  have eq : g * galOf lies t = galOf lies t * galOf lies (LGroupGaloisRepresentations.gal i (i.autCongr y)) := AlgEquiv.ext (J.surjective.forall.2 fun z => c.injective (by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, galOf_apply, galOf_apply, galOf_apply, e, ← ht, ← ht, LGroupGaloisRepresentations.gal, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    exact (M.eq w z).symm.trans (congrArg c₀ (AlgEquiv.congr_fun hy z).symm)))
  rw [eq_mul_inv_of_mul_eq eq, map_mul, map_mul, one, mul_one, map_inv, mul_inv_cancel]

end SectionsAndComplements.Close.Gq.Geo
