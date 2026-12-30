import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped Classical

namespace FrobeniusSlope

section lie
variable {R : Type} [CommRing R] {X : Over (Spec (.of R))} [GrpObj X] {Ω : Type} [AddCommGroup Ω] [Module R Ω] (𝔇 : LieData X Ω)

def dualNumberRetraction (S : Type) [CommRing S] : DualNumber S →+* DualNumber S := (algebraMap S (DualNumber S)).comp (TrivSqZeroExt.fstHom S S S).toRingHom

theorem kill_apply (S : Type) [CommRing S] (z : DualNumber S) : dualNumberRetraction S z = TrivSqZeroExt.inl z.fst := rfl

theorem kill_comp (S : Type) [CommRing S] [Algebra R S] (l : Ω →ₗ[R] S) : (𝔇.i S 0).left = Spec.map (CommRingCat.ofHom (dualNumberRetraction S)) ≫ (𝔇.i S l).left :=
  𝔇.natural S S (dualNumberRetraction S) (AlgHom.id R S) 0 (fun z => by simp [kill_apply]) l 0 (fun w => by simp)

theorem i_zero (S : Type) [CommRing S] [Algebra R S] : 𝔇.i S 0 = 1 := by
  have h1 := (𝔇.range S (𝔇.i S 0)).1 ⟨0, rfl⟩
  let w : specAlongRingHom (algebraMap R (DualNumber S)) ⟶ specAlongRingHom (algebraMap R S) := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S (DualNumber S)))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl)
  have h2 : Spec.map (CommRingCat.ofHom (dualNumberRetraction S)) =
      Spec.map (CommRingCat.ofHom (algebraMap S (DualNumber S))) ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R S S).toRingHom) := by
    rw [← Spec.map_comp]
    rfl
  refine Over.OverMorphism.ext ?_
  rw [kill_comp 𝔇 S 0, h2, Category.assoc, h1]
  exact congrArg (·.left) (MonObj.comp_one (M := X) w)

theorem induces_one : 𝔇.Induces 1 0 := fun S _ _ l => by rw [LinearMap.comp_zero, MonObj.comp_one, i_zero]

theorem induces_id : 𝔇.Induces (𝟙 X) LinearMap.id := fun S _ _ l => by rw [LinearMap.comp_id, Category.comp_id]

variable {𝔇}

theorem induces_comp {φ ψ : X ⟶ X} {d e : Ω →ₗ[R] Ω} (h : 𝔇.Induces φ d) (h' : 𝔇.Induces ψ e) : 𝔇.Induces (φ ≫ ψ) (d ∘ₗ e) := fun S _ _ l => by
  rw [← LinearMap.comp_assoc, h', h, Category.assoc]

theorem induces_mul (H : St_lie_add) {φ ψ : X ⟶ X} {d e : Ω →ₗ[R] Ω} (h : 𝔇.Induces φ d) (h' : 𝔇.Induces ψ e) : 𝔇.Induces (φ * ψ) (d + e) := fun S _ _ l => by
  rw [LinearMap.comp_add, (H R X Ω 𝔇).1, h', h, MonObj.comp_mul]

theorem induces_pow (H : St_lie_add) {φ : X ⟶ X} {d : Ω →ₗ[R] Ω} (h : 𝔇.Induces φ d) (n : ℕ) : 𝔇.Induces (φ ^ n) (n • d) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact induces_one 𝔇
  | succ n ih => rw [pow_succ, succ_nsmul]; exact induces_mul H ih h
end lie

theorem induces_unique {R : Type} [CommRing R] {X : Over (Spec (.of R))} [GrpObj X] {g : ℕ} {𝔇 : LieData X (Fin g → R)} {φ : X ⟶ X} {d e : (Fin g → R) →ₗ[R] (Fin g → R)}
    (h : 𝔇.Induces φ d) (h' : 𝔇.Induces φ e) : d = e := by
  refine LinearMap.ext fun x => funext fun j => ?_
  exact LinearMap.congr_fun (𝔇.inj R ((h R (LinearMap.proj j)).trans (h' R (LinearMap.proj j)).symm)) x

section ring
variable {K : Type} [Field K] {A : AbelianVariety K}

theorem isMonHom_mul {φ ψ : A.X ⟶ A.X} (h : IsMonHom φ) (h' : IsMonHom ψ) : IsMonHom (φ * ψ) := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  exact inferInstanceAs (IsMonHom (CartesianMonoidalCategory.lift φ ψ ≫ μ))

theorem isMonHom_one : IsMonHom (1 : A.X ⟶ A.X) := inferInstanceAs (IsMonHom (CartesianMonoidalCategory.toUnit A.X ≫ η))

theorem isMonHom_pow {φ : A.X ⟶ A.X} (h : IsMonHom φ) (n : ℕ) : IsMonHom (φ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonHom_one
  | succ n ih => rw [pow_succ]; exact isMonHom_mul ih h
end ring

theorem bar_pow {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {v : Place K} {g : ℕ} (𝓡 : Reduction A v g) {c : A.X ⟶ A.X} (hc : IsMonHom c) (n : ℕ) :
    𝓡.bar (c ^ n) = 𝓡.bar c ^ n := by
  induction n with
  | zero =>
    have := (𝓡.bar_ring 1 1 isMonHom_one isMonHom_one).1
    rw [_root_.mul_one] at this
    rw [pow_zero, pow_zero]
    exact mul_eq_left.1 this.symm
  | succ n ih => rw [pow_succ, pow_succ, (𝓡.bar_ring _ _ (isMonHom_pow hc n) hc).1, ih]

section rank
variable {k L : Type} [Field k] [Field L] {g : ℕ}

theorem rank_map_le (f : k →+* L) (D : Matrix (Fin g) (Fin g) k) : (D.map f).rank ≤ D.rank := by
  let b := Module.finBasis k (LinearMap.range D.mulVecLin)
  let P : Matrix (Fin g) (Fin D.rank) k := Matrix.of fun i j => (b j).1 i
  let Q : Matrix (Fin D.rank) (Fin g) k := Matrix.of fun j l => b.repr ⟨D.mulVecLin (Pi.single l 1), LinearMap.mem_range_self _ _⟩ j
  have e : D = P * Q := by
    ext i l
    have := congrArg (fun z : LinearMap.range D.mulVecLin => z.1 i) (b.sum_repr ⟨D.mulVecLin (Pi.single l 1), LinearMap.mem_range_self _ _⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ (this.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _))
    simp
  calc (D.map f).rank = (P.map f * Q.map f).rank := by rw [← Matrix.map_mul, ← e]
    _ ≤ (P.map f).rank := Matrix.rank_mul_le_left _ _
    _ ≤ D.rank := Matrix.rank_le_width _

theorem le_rank_add (D : Matrix (Fin g) (Fin g) k) : g ≤ D.rank + (1 - D).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have h2 : LinearMap.ker D.mulVecLin ≤ LinearMap.range (1 - D).mulVecLin := fun x hx => ⟨x, by
    have : D *ᵥ x = 0 := hx
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, this, sub_zero]⟩
  have h3 := Submodule.finrank_mono h2
  rw [Module.finrank_fin_fun] at h1
  unfold Matrix.rank
  omega

theorem rank_map (f : k →+* L) (D : Matrix (Fin g) (Fin g) k) (h : D * D = D) : (D.map f).rank = D.rank := by
  have h1 := rank_map_le f D
  have h2 := rank_map_le f (1 - D)
  have h3 := le_rank_add (D.map f)
  have h4 := Matrix.rank_add_rank_le_card_of_mul_eq_zero (A := D) (B := 1 - D) (by rw [mul_sub, h, _root_.mul_one, sub_self])
  have h5 : (1 - D).map f = 1 - D.map f := by
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (_root_.map_one f)]
  rw [h5] at h2
  rw [Fintype.card_fin] at h4
  omega
end rank

theorem coeff_zero_abs (P : ℤ[X]) (p g : ℕ) (hm : P.Monic) (hd : P.natDegree = 2 * g) (h : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p) : (P.coeff 0).natAbs = p ^ g := by
  have hm' := hm.map (Int.castRingHom ℂ)
  have hs := IsAlgClosed.splits (P.map (Int.castRingHom ℂ))
  have h1 := hs.coeff_zero_eq_prod_roots_of_monic hm'
  have h2 := hs.natDegree_eq_card_roots
  rw [hm.natDegree_map, hd] at h1 h2
  have h3 : ∀ w : Multiset ℂ, (∀ z ∈ w, ‖z‖ ^ 2 = p) → ‖w.prod‖ ^ 2 = (p : ℝ) ^ w.card := fun w => by
    induction w using Multiset.induction_on with
    | empty => simp
    | cons a w ih =>
      intro hw
      rw [Multiset.prod_cons, norm_mul, mul_pow, hw a (Multiset.mem_cons_self _ _), ih fun z hz => hw z (Multiset.mem_cons_of_mem hz), Multiset.card_cons, pow_succ']
  have h4 := h3 (P.map (Int.castRingHom ℂ)).roots fun z hz => h z (by
    have := (Polynomial.mem_roots hm'.ne_zero).1 hz
    rwa [IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← aeval_def] at this)
  rw [← h2] at h4
  have h5 : (((P.coeff 0).natAbs : ℕ) : ℝ) = ‖(P.map (Int.castRingHom ℂ)).roots.prod‖ := by
    have := congrArg norm h1
    rw [coeff_map, norm_mul, norm_pow, norm_neg, norm_one, one_pow, _root_.one_mul, eq_intCast, Complex.norm_intCast] at this
    rw [← this, Nat.cast_natAbs, Int.cast_abs]
  rw [← h5, pow_mul'] at h4
  have h6 : (P.coeff 0).natAbs ^ 2 = (p ^ g) ^ 2 := by exact_mod_cast h4
  exact Nat.pow_left_injective two_ne_zero h6

theorem deg_frobenius (h₁ : St_charpoly) (h₂ : St_weil_bound) (h₃ : St_lift) (h₄ : St_coord_exists) (h₅ : St_count) (k : Type) [Field k] [Finite k] (p g : ℕ) [Fact p.Prime]
    [CharP (AlgebraicClosure k) p] (A₀ : AbelianVariety k) (B : AbelianVariety (AlgebraicClosure k)) (pr : B.X.left ⟶ A₀.X.left) (π₀ : A₀.X ⟶ A₀.X) (π : B.X ⟶ B.X) (hk : Nat.card k = p)
    (hs : SmoothOfRelativeDimension g B.X.hom) (hb : IsBaseChange (algebraMap _ _) A₀.X B.X pr) (hp : IsPowerMap A₀ π₀ (Nat.card k)) (hm : IsMonHom π) (hl : π.left ≫ pr = pr ≫ π₀.left) :
    B.deg π = p ^ g := by
  obtain ⟨P, hP, hd, hc⟩ := h₁ _ p B g π hs hm
  have hw := h₂ k A₀ B pr π₀ π P hb hp hl hc
  rw [hk] at hw
  obtain ⟨ℓ, hℓ, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hq⟩
  have h0 : (ℓ : AlgebraicClosure k) ≠ 0 := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq Fact.out hq).1 ((CharP.cast_eq_zero_iff _ p ℓ).1 e)
    omega
  have := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  obtain ⟨S⟩ := h₄ ℓ (2 * g) B.Pt (fun a b => mul_comm a b) fun m => h₅ _ _ (algebraMap _ _) B g (ℓ ^ m) hs (by rw [Nat.cast_pow]; exact pow_ne_zero _ h0)
  obtain ⟨F, hF, -⟩ := (h₃ ℓ _ _ _ _ S S (MonoidHom.mk' (fun y : B.Pt => y ≫ π) fun a b => MonObj.mul_comp a b π)).1
  obtain ⟨e1, e2⟩ := hc ℓ _ S F h0 hF
  rw [Matrix.det_eq_sign_charpoly_coeff, e1, coeff_map, Fintype.card_fin, pow_mul, neg_one_sq, one_pow, _root_.one_mul, eq_intCast] at e2
  have e3 : P.coeff 0 = (B.deg π : ℤ) := by exact_mod_cast e2
  rw [← coeff_zero_abs P p g hP hd hw, e3, Int.natAbs_natCast]

end FrobeniusSlope
open FrobeniusSlope

theorem lie_frobenius : St_lie_frobenius := by
  intro k _ _ g A₀ B pr π₀ π 𝔇 hb hp hl S _ _ l
  have := hp.1
  have := hb.isMonHom hb π₀ π hl
  have := Fintype.ofFinite k
  let f : k →+* DualNumber S := (algebraMap (AlgebraicClosure k) (DualNumber S)).comp (algebraMap k _)
  let τ : DualNumber S →+* DualNumber S := letI := f.toAlgebra; (FiniteField.frobeniusAlgHom k (DualNumber S)).toRingHom
  have hτ : ∀ x, τ x = x ^ Nat.card k := fun x => by rw [Nat.card_eq_fintype_card]; rfl
  have hk : τ.comp (dualNumberRetraction S) = τ := RingHom.ext fun x => by
    have h2 : (x - dualNumberRetraction S x) ^ 2 = 0 := by ext <;> simp [kill_apply, pow_two]
    have h3 : τ (x - dualNumberRetraction S x) = 0 := by rw [hτ]; exact pow_eq_zero_of_le Finite.one_lt_card h2
    rw [map_sub] at h3
    exact (sub_eq_zero.1 h3).symm
  obtain ⟨e, he⟩ := hb.points (specAlongRingHom (algebraMap (AlgebraicClosure k) (DualNumber S))) (Spec.map (CommRingCat.ofHom f))
    (Spec.map_comp (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) (CommRingCat.ofHom (algebraMap (AlgebraicClosure k) (DualNumber S))))
  have key : ∀ y : specAlongRingHom (algebraMap (AlgebraicClosure k) (DualNumber S)) ⟶ B.X, (y ≫ π).left ≫ pr = Spec.map (CommRingCat.ofHom τ) ≫ y.left ≫ pr := fun y => by
    have := hp.2 _ f τ hτ (e y)
    rw [Over.comp_left, he] at this
    rw [Over.comp_left, Category.assoc, hl, ← Category.assoc]
    exact this
  have h4 : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom (dualNumberRetraction S)) = Spec.map (CommRingCat.ofHom τ) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hk]
  have h5 : 𝔇.i S 0 ≫ π = 𝔇.i S l ≫ π := hb.hom_ext (by
    rw [key, key, kill_comp 𝔇 S l, Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom τ)), h4])
  rw [LinearMap.comp_zero, ← h5, i_zero, MonObj.one_comp]

theorem slope (h₁ : St_degree_product) (h₂ : St_degree_bound) (h₃ : St_lie_add) (h₄ : St_lie_base) (h₅ : St_charpoly) (h₆ : St_weil_bound) (h₇ : St_lift) (h₈ : St_coord_exists)
    (h₉ : St_count) : St_slope := by
  intro K _ _ A v g M 𝓡 a b c 𝔇 D hp ha hb hc hab habc hM hD
  have hk := 𝓡.card
  have : Finite (IsLocalRing.ResidueField (ringAt v)) := Nat.finite_of_card_ne_zero (hk ▸ hp.ne_zero)
  have : Fact (ResidueFieldCard₂ v).Prime := ⟨hp⟩
  have : CharP (IsLocalRing.ResidueField (ringAt v)) (ResidueFieldCard₂ v) := by
    have := Fintype.ofFinite (IsLocalRing.ResidueField (ringAt v))
    exact charP_of_card_eq_prime (Nat.card_eq_fintype_card.symm.trans hk)
  have hπ := 𝓡.lifts.1
  have hpw : IsPowerMap 𝓡.A₀ 𝓡.π₀ (Nat.card (IsLocalRing.ResidueField (ringAt v))) := hk ▸ 𝓡.power
  have hdeg := deg_frobenius h₅ h₆ h₇ h₈ h₉ _ (ResidueFieldCard₂ v) g 𝓡.A₀ 𝓡.B 𝓡.pr₁ 𝓡.π₀ 𝓡.π hk 𝓡.smoothB 𝓡.geometric hpw hπ 𝓡.lifts.2
  obtain ⟨a1, a2, a3⟩ := 𝓡.bar_spec a ha
  have b1 := (𝓡.bar_spec b hb).1
  have c1 := (𝓡.bar_spec c hc).1
  have e1 : 𝓡.bar a * 𝓡.bar b = 𝟙 _ := by rw [← (𝓡.bar_ring a b ha hb).1, hab, 𝓡.bar_one]
  have e2 : 𝓡.bar a ≫ 𝓡.bar b = 𝓡.bar c ^ ResidueFieldCard₂ v ^ M := by rw [← (𝓡.bar_ring a b ha hb).2, habc, bar_pow 𝓡 hc]
  obtain ⟨u, hu, u1, u2, u3, u4, u5⟩ := h₁ _ (ResidueFieldCard₂ v) 𝓡.B g M 𝓡.π _ _ _ 𝓡.smoothB hπ a1 b1 c1 e1 e2 a3 hM hdeg
  obtain ⟨𝔈, hE⟩ := h₄ _ _ _ _ _ _ g 𝔇 (base_change.2 _ _ _ _ _ _ _ _ _ _ 𝓡.special 𝓡.geometric)
  have dA := hE (𝓡.ext a) (𝓡.bar a) D (by rw [Category.assoc]; exact a2) hD
  generalize 𝓡.bar a = α, 𝓡.bar b = β, 𝓡.bar c = ξ at *
  have hDD : D.map ((algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))).comp (IsLocalRing.residue (ringAt v))) =
      (D.map (IsLocalRing.residue _)).map (algebraMap _ _) := rfl
  rw [hDD] at dA
  generalize D.map (IsLocalRing.residue (ringAt v)) = D₀ at dA ⊢
  obtain ⟨db, dB, -⟩ := (h₃ _ _ _ 𝔈).2 β b1
  obtain ⟨dc, dC, -⟩ := (h₃ _ _ _ 𝔈).2 ξ c1
  have dπ := lie_frobenius _ g 𝓡.A₀ 𝓡.B 𝓡.pr₁ 𝓡.π₀ 𝓡.π 𝔈 𝓡.geometric hpw 𝓡.lifts.2
  have f1 := induces_unique (e1 ▸ induces_mul h₃ dA dB) (induces_id 𝔈)
  have f2 := induces_unique (e2 ▸ induces_comp dA dB) (induces_pow h₃ dC (ResidueFieldCard₂ v ^ M))
  have hz : (ResidueFieldCard₂ v ^ M) • dc = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v))), Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega), zero_smul]
  have f3 : db = Matrix.toLin' (1 - D₀.map (algebraMap _ _)) := by rw [map_sub, Matrix.toLin'_one, ← f1, add_sub_cancel_left]
  rw [hz, f3, ← Matrix.toLin'_mul, map_eq_zero_iff _ (LinearEquiv.injective _), mul_sub, _root_.mul_one, sub_eq_zero, ← Matrix.map_mul] at f2
  have idem : D₀ * D₀ = D₀ := (Matrix.map_injective (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))).injective f2).symm
  have m1 : IsMonHom ((α ≫ 𝓡.π) * β) := isMonHom_mul inferInstance b1
  have m2 : IsMonHom ((β ≫ 𝓡.π) * α) := isMonHom_mul inferInstance a1
  have d1 := induces_mul h₃ (induces_comp dA dπ) dB
  have d2 := induces_mul h₃ (induces_comp dB dπ) dA
  rw [LinearMap.comp_zero, zero_add] at d1 d2
  rw [f3] at d1
  have hu0 : 𝓡.B.deg u ≠ 0 := fun e => by
    rw [e, Nat.coprime_zero_right] at u4
    exact hp.ne_one u4
  have hn : 𝓡.B.deg ((α ≫ 𝓡.π) * β) * 𝓡.B.deg ((β ≫ 𝓡.π) * α) ≠ 0 := u5 ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) hu0
  obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 hn
  have g1 := h₂ _ (ResidueFieldCard₂ v) g 𝓡.A₀ 𝓡.B 𝓡.pr₁ 𝓡.π₀ 𝓡.π _ _ u 𝔈 _ hp hk 𝓡.geometric 𝓡.power 𝓡.lifts.2 m1 m2 hu u1 u3 n1 u4 d1
  have g2 := h₂ _ (ResidueFieldCard₂ v) g 𝓡.A₀ 𝓡.B 𝓡.pr₁ 𝓡.π₀ 𝓡.π _ _ u 𝔈 _ hp hk 𝓡.geometric 𝓡.power 𝓡.lifts.2 m2 m1 hu u2 u3 n2 u4 d2
  have g3 := congrArg (padicValNat (ResidueFieldCard₂ v)) u5
  rw [padicValNat.mul n1 n2, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd hp).1 u4)] at g3
  have g4 := le_rank_add (D₀.map (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))))
  have g5 := rank_map (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField (ringAt v)))) D₀ idem
  exact ⟨idem, n1, by omega⟩

end MainClauses.AbelianCuspForms
