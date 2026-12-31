import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial

namespace EndomorphismDegreeProduct

section algebra
variable {L : Type} [Field L] {n : ℕ}

theorem aeval_mem (𝒪 : Subring (Matrix (Fin n) (Fin n) L)) {F : Matrix (Fin n) (Fin n) L} (hF : F ∈ 𝒪) (q : ℤ[X]) : aeval F q ∈ 𝒪 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact 𝒪.add_mem hp hq
  | monomial m a => rw [aeval_monomial, eq_intCast]; exact 𝒪.mul_mem (intCast_mem 𝒪 a) (𝒪.pow_mem hF m)

theorem exists_adjugate (𝒪 : Subring (Matrix (Fin n) (Fin n) L)) {F : Matrix (Fin n) (Fin n) L} (hF : F ∈ 𝒪) (P : ℤ[X]) (hP : F.charpoly = P.map (Int.castRingHom L)) :
    ∃ H ∈ 𝒪, F * H = F.det • 1 ∧ H * F = F.det • 1 := by
  have h0 : aeval F P = 0 := by
    have := Matrix.aeval_self_charpoly F
    rwa [hP, ← algebraMap_int_eq, aeval_map_algebraMap] at this
  obtain ⟨c, hc⟩ : ∃ c : ℤ, F.det = ((c * P.coeff 0 : ℤ) : L) :=
    ⟨(-1) ^ n, by rw [Matrix.det_eq_sign_charpoly_coeff, hP, coeff_map, Fintype.card_fin, eq_intCast]; push_cast; rfl⟩
  have key : X * (C (-c) * P.divX) = C (c * P.coeff 0) - C c * P := by
    have := X_mul_divX_add P
    rw [C_mul, C_neg]
    linear_combination (-(C c)) * this
  have h1 : aeval F (X * (C (-c) * P.divX)) = F.det • 1 := by
    rw [key, map_sub, map_mul (aeval F) (C c) P, h0, mul_zero, sub_zero, aeval_C, hc, Int.cast_smul_eq_zsmul, Algebra.algebraMap_eq_smul_one]
  refine ⟨aeval F (C (-c) * P.divX), aeval_mem 𝒪 hF _, ?_, ?_⟩
  · rw [← h1, map_mul _ X, aeval_X]
  · rw [← h1, mul_comm X, map_mul _ _ X, aeval_X]

theorem det_one_add (W : Matrix (Fin n) (Fin n) L) (Q : ℤ[X]) (hQ : Q.Monic) (h : W.charpoly = Q.map (Int.castRingHom L)) (p : ℕ) :
    ∃ t : ℤ, (1 + p • W).det = ((1 + p * t : ℤ) : L) := by
  have h1 : W.charpolyRev = Q.reverse.map (Int.castRingHom L) := by
    rw [← Matrix.reverse_charpoly, h, Polynomial.reverse, Polynomial.reverse, hQ.natDegree_map, reflect_map]
  have h2 : (1 + p • W).det = W.charpolyRev.eval (-(p : L)) := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det, ← Nat.cast_smul_eq_nsmul L]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_comm (W _ _)]
  have h3 := congrArg (Polynomial.eval (-(p : ℤ))) (X_mul_divX_add Q.reverse)
  rw [coeff_zero_reverse, hQ.leadingCoeff, eval_add, eval_mul, eval_X, eval_C] at h3
  refine ⟨-(Q.reverse.divX.eval (-(p : ℤ))), ?_⟩
  have h4 : (-(p : L)) = Int.castRingHom L (-(p : ℤ)) := by simp
  rw [h2, h1, h4, Polynomial.eval_map, eval₂_hom, ← h3, eq_intCast]
  congr 1
  ring

theorem product_eq [CharZero L] (A B C P H : Matrix (Fin n) (Fin n) L) (p g e : ℕ) (hp : p ≠ 0) (h1 : A + B = 1) (h2 : B * A = p ^ (g + e + 1) • C) (h3 : P * A = A * P)
    (h4 : P * H = p ^ g • 1) (h5 : H * P = p ^ g • 1) (U : Matrix (Fin n) (Fin n) L) (hU : U = 1 + p • (p ^ (g + e) • (P * C - C - C) + p ^ e • (C * H))) :
    (P * B + A) * (P * A + B) = U * P ∧ (P * A + B) * (P * B + A) = U * P ∧ U * P = P * U := by
  have h6 : U * P = P * (B * A) * P + P - (B * A) * P - (B * A) * P + B * A := by
    rw [hU, h2]
    simp only [smul_add, smul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, h5, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [show p * p ^ (g + e) = p ^ (g + e + 1) by ring, show p * p ^ e * p ^ g = p ^ (g + e + 1) by ring]
    abel
  obtain rfl : B = 1 - A := by rw [← h1]; abel
  have h3' : ∀ Y : Matrix (Fin n) (Fin n) L, P * (A * Y) = A * (P * Y) := fun Y => by rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [h6]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc, h3, h3', Matrix.one_mul, Matrix.mul_one]
    abel
  · rw [h6]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc, h3, h3', Matrix.one_mul, Matrix.mul_one]
    abel
  · have h7 : (U * P) * P = P * (U * P) := by
      rw [h6]
      simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc, h3, h3', Matrix.one_mul]
    have h8 : (U * P) * (P * H) = (P * U) * (P * H) := by rw [← Matrix.mul_assoc, h7, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [h4, mul_smul_comm, mul_smul_comm, Matrix.mul_one, Matrix.mul_one, ← Nat.cast_smul_eq_nsmul L, ← Nat.cast_smul_eq_nsmul L] at h8
    exact smul_right_injective _ (Nat.cast_ne_zero.2 (pow_ne_zero g hp)) h8
end algebra

section tate
variable {k : Type} [Field k] {A : AbelianVariety k} {ℓ n : ℕ} [Fact ℓ.Prime] {S : Coord ℓ n A.Pt}

variable (S) in
def Rel (φ : A.X ⟶ A.X) (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Prop := IsMonHom φ ∧ S.Induces S (· ≫ φ) F

variable {φ ψ : A.X ⟶ A.X} {F G : Matrix (Fin n) (Fin n) ℚ_[ℓ]}

theorem Rel.id : Rel S (𝟙 A.X) 1 := ⟨inferInstance, fun x => by simp only [Matrix.one_mulVec, Category.comp_id]⟩

theorem Rel.one : Rel S 1 0 := ⟨inferInstanceAs (IsMonHom (CartesianMonoidalCategory.toUnit A.X ≫ η)), fun x => by
  simp only [Matrix.zero_mulVec, ofAdd_zero, _root_.map_one, MonObj.comp_one]⟩

theorem Rel.mul (h : Rel S φ F) (h' : Rel S ψ G) : Rel S (φ * ψ) (F + G) := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  have := h.1
  have := h'.1
  refine ⟨inferInstanceAs (IsMonHom (CartesianMonoidalCategory.lift φ ψ ≫ μ)), fun x => ?_⟩
  rw [Matrix.add_mulVec, ofAdd_add, map_mul, h.2 x, h'.2 x]
  exact (MonObj.comp_mul _ _ _).symm

theorem Rel.inv (h : Rel S φ F) : Rel S φ⁻¹ (-F) := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  have := h.1
  refine ⟨isMonHom_of_mul _ fun T x y => ?_, fun x => ?_⟩
  · simp only [GrpObj.comp_inv, MonObj.mul_comp]
    exact mul_inv _ _
  · rw [Matrix.neg_mulVec, ofAdd_neg, map_inv, h.2 x]
    exact (GrpObj.comp_inv _ _).symm

theorem Rel.comp (h : Rel S φ F) (h' : Rel S ψ G) : Rel S (φ ≫ ψ) (G * F) := by
  have := h.1
  have := h'.1
  refine ⟨inferInstance, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec, h'.2, h.2 x]
  exact Category.assoc _ _ _

theorem Rel.pow (h : Rel S φ F) (m : ℕ) : Rel S (φ ^ m) (m • F) := by
  induction m with
  | zero => rw [pow_zero, zero_smul]; exact Rel.one
  | succ m ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

variable (S) in
def order : Subring (Matrix (Fin n) (Fin n) ℚ_[ℓ]) where
  carrier := {F | ∃ φ, Rel S φ F}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h'.comp h⟩
  one_mem' := ⟨_, Rel.id⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  zero_mem' := ⟨_, Rel.one⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.inv⟩

theorem exists_rel (H : St_lift) (h : IsMonHom φ) : ∃ F, Rel S φ F := by
  obtain ⟨F, hF, -⟩ := (H ℓ _ _ _ _ S S (MonoidHom.mk' (fun y : A.Pt => y ≫ φ) fun a b => MonObj.mul_comp a b φ)).1
  exact ⟨F, h, hF⟩

theorem Rel.unique (H : St_lift) (h : Rel S φ F) (h' : Rel S φ G) : F = G := by
  have := h.1
  exact (H ℓ _ _ _ _ S S (MonoidHom.mk' (fun y : A.Pt => y ≫ φ) fun a b => MonObj.mul_comp a b φ)).1.unique h.2 h'.2

theorem Rel.faithful [IsAlgClosed k] (H : St_torsion_dense) (h0 : (ℓ : k) ≠ 0) (h : Rel S φ F) (h' : Rel S ψ F) : φ = ψ := by
  refine H k A ℓ φ ψ Fact.out h0 fun y hy => ?_
  obtain ⟨x, rfl⟩ := (S.range y).2 hy
  exact (h.2 x.toAdd).symm.trans (h'.2 x.toAdd)
end tate

theorem exists_coord (h₁ : St_coord_exists) (h₂ : St_count) (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (B : AbelianVariety k) (g : ℕ)
    (hs : SmoothOfRelativeDimension g B.X.hom) : ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), (ℓ : k) ≠ 0 ∧ Nonempty (Coord ℓ (2 * g) B.Pt) := by
  obtain ⟨ℓ, hℓ, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hq⟩
  have h0 : (ℓ : k) ≠ 0 := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq Fact.out hq).1 ((CharP.cast_eq_zero_iff _ p ℓ).1 e)
    omega
  have := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  exact ⟨ℓ, inferInstance, h0, h₁ ℓ (2 * g) B.Pt (fun a b => mul_comm a b) fun m => h₂ _ _ (algebraMap _ _) B g (ℓ ^ m) hs (by rw [Nat.cast_pow]; exact pow_ne_zero _ h0)⟩

theorem exists_dual (h₁ : St_charpoly) (h₂ : St_torsion_dense) (h₃ : St_lift) (h₄ : St_coord_exists) (h₅ : St_count) (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (B : AbelianVariety k) (g : ℕ) (hs : SmoothOfRelativeDimension g B.X.hom) (u : B.X ⟶ B.X) (hu : IsMonHom u) : ∃ u' : B.X ⟶ B.X, IsMonHom u' ∧ u ≫ u' = 𝟙 B.X ^ B.deg u := by
  obtain ⟨ℓ, _, h0, ⟨S⟩⟩ := exists_coord h₄ h₅ k p B g hs
  obtain ⟨U, hU⟩ := exists_rel (S := S) h₃ hu
  obtain ⟨P, -, -, hP⟩ := h₁ k p B g u hs hu
  obtain ⟨e1, e2⟩ := hP ℓ _ S U h0 hU.2
  obtain ⟨H, ⟨u', hu'⟩, -, e3⟩ := exists_adjugate (order S) ⟨u, hU⟩ P e1
  refine ⟨u', hu'.1, (hU.comp hu').faithful h₂ h0 ?_⟩
  rw [e3, e2, Nat.cast_smul_eq_nsmul]
  exact Rel.id.pow _

section kernel
variable {K : Type} [Field K] {A B : AbelianVariety K}

abbrev kerIncl (φ : A.X ⟶ B.X) := pullback.fst φ.left (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left

theorem kerIncl_hom (φ : A.X ⟶ B.X) : kerIncl φ ≫ A.X.hom = AbelianVariety.kerStr φ := by
  have he : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left ≫ B.X.hom = 𝟙 _ := Over.w _
  rw [← Over.w φ, pullback.condition_assoc, he, Category.comp_id]

theorem one_left (T : Over (Spec (.of K))) : (1 : T ⟶ B.X).left = T.hom ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left := by
  let c : T ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk T.hom (Category.comp_id _)
  exact congrArg (fun z : T ⟶ B.X => z.left) (MonObj.comp_one c).symm

theorem mem_ker (φ : A.X ⟶ B.X) {T : Over (Spec (.of K))} (x : T ⟶ A.X) : (∃ t, t ≫ kerIncl φ = x.left) ↔ x ≫ φ = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, one_left, ← Over.w x, ← ht, Category.assoc, Category.assoc, pullback.condition, Category.assoc, ← Category.assoc (kerIncl φ), kerIncl_hom]
  · intro h
    exact ⟨pullback.lift x.left T.hom ((congrArg (·.left) h).trans (one_left T)), pullback.lift_fst _ _ _⟩

theorem isSubgroupScheme_ker (φ : A.X ⟶ B.X) [IsMonHom φ] : IsSubgroupScheme A (kerIncl φ) := by
  have he : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left ≫ B.X.hom = 𝟙 _ := Over.w _
  have : IsClosedImmersion ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left ≫ B.X.hom) := by rw [he]; infer_instance
  have : IsClosedImmersion (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left := IsClosedImmersion.of_comp _ B.X.hom
  refine ⟨inferInstance, fun T => ⟨(mem_ker φ 1).2 (MonObj.one_comp φ), fun x y hx hy => (mem_ker φ _).2 ?_⟩⟩
  rw [MonObj.mul_comp, GrpObj.inv_comp, (mem_ker φ x).1 hx, (mem_ker φ y).1 hy, mul_inv_cancel]

theorem reduces {R : Type} [CommRing R] [IsLocalRing R] [Algebra K R] (hR : Function.Surjective (algebraMap K (IsLocalRing.ResidueField R))) (y : specAlong (algebraMap K R) ⟶ A.X)
    (hy : IsSubgroupScheme A y.left) (r : R →ₐ[K] K) : Spec.map (CommRingCat.ofHom (r : R →+* K)) ≫ y.left = (1 : A.Pt).left := by
  obtain ⟨t, ht⟩ := (hy.2 (specAlong (algebraMap K K))).1
  obtain ⟨s, rfl⟩ : ∃ s : CommRingCat.of R ⟶ CommRingCat.of K, Spec.map s = t := Spec.map_surjective t
  have h1 : CommRingCat.ofHom (algebraMap K R) ≫ s = CommRingCat.ofHom (algebraMap K K) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    have := congrArg (· ≫ A.X.hom) ht
    simp only [Category.assoc, Over.w] at this
    exact this
  have h2 : ∀ c, s.hom (algebraMap K R c) = c := fun c => congrArg (fun z : CommRingCat.of K ⟶ CommRingCat.of K => z.hom c) h1
  have h3 : ∀ f : R →+* K, (∀ c, f (algebraMap K R c) = c) → ∀ x ∈ IsLocalRing.maximalIdeal R, f x = 0 := fun f hf x hx => by
    rw [← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f fun c => ⟨_, hf c⟩)] at hx
    exact hx
  have h4 : CommRingCat.ofHom (r : R →+* K) = s := by
    ext x
    obtain ⟨c, hc⟩ := hR (IsLocalRing.residue R x)
    have hm : x - algebraMap K R c ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← hc]
      exact sub_self _
    have e1 := h3 (r : R →+* K) r.commutes _ hm
    have e2 := h3 s.hom h2 _ hm
    rw [map_sub, sub_eq_zero] at e1 e2
    exact (e1.trans (r.commutes c)).trans (e2.trans (h2 c)).symm
  rw [h4]
  exact ht
end kernel

theorem frobenius_injective (H : St_base_hom) (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP (AlgebraicClosure k) p] (A₀ : AbelianVariety k) (B : AbelianVariety (AlgebraicClosure k))
    (pr : B.X.left ⟶ A₀.X.left) (π₀ : A₀.X ⟶ A₀.X) (π : B.X ⟶ B.X) (hb : IsBaseChange (algebraMap _ _) A₀.X B.X pr) (hp : IsPowerMap A₀ π₀ p) (hl : π.left ≫ pr = pr ≫ π₀.left)
    (x : B.Pt) (hx : x ≫ π = 1) : x = 1 := by
  have := hp.1
  obtain ⟨e, he⟩ := (H _ _ _ _ _ _ _ pr pr hb hb).1 _ (algebraMap (AlgebraicClosure k) (AlgebraicClosure k))
  let τ := frobeniusEquiv (AlgebraicClosure k) p
  have key := hp.2 _ ((algebraMap (AlgebraicClosure k) (AlgebraicClosure k)).comp (algebraMap k _)) τ.toRingHom fun _ => rfl
  have h1 : e x ≫ π₀ = 1 := by
    rw [← _root_.map_one e, ← hx]
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, he, he, Over.comp_left, Category.assoc, Category.assoc, hl]
  have h2 := key (e x)
  have h3 := key 1
  rw [MonObj.one_comp] at h3
  rw [h1, h3] at h2
  have : IsIso (CommRingCat.ofHom τ.toRingHom) := τ.toCommRingCatIso.isIso_hom
  exact e.injective ((Over.OverMorphism.ext ((cancel_epi _).1 h2)).symm.trans (_root_.map_one e).symm)

end EndomorphismDegreeProduct
open EndomorphismDegreeProduct

theorem degree_product (h₁ : St_charpoly) (h₂ : St_torsion_dense) (h₃ : St_lift) (h₄ : St_coord_exists) (h₅ : St_count) : St_degree_product := by
  intro k _ _ p _ _ B g M π a b c hs hπ ha hb hc h1 h2 h3 hM hd
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hM
  obtain ⟨ℓ, _, h0, ⟨S⟩⟩ := exists_coord h₄ h₅ k p B g hs
  have hdet : ∀ φ F, Rel S φ F → ∃ P : ℤ[X], P.Monic ∧ F.charpoly = P.map (Int.castRingHom _) ∧ F.det = B.deg φ := fun φ F h => by
    obtain ⟨P, hP, -, hc⟩ := h₁ k p B g φ hs h.1
    exact ⟨P, hP, hc ℓ _ S F h0 h.2⟩
  obtain ⟨Mπ, rπ⟩ := exists_rel (S := S) h₃ hπ
  obtain ⟨Ma, ra⟩ := exists_rel (S := S) h₃ ha
  obtain ⟨Mb, rb⟩ := exists_rel (S := S) h₃ hb
  obtain ⟨Mc, rc⟩ := exists_rel (S := S) h₃ hc
  obtain ⟨P, -, e1, e2⟩ := hdet _ _ rπ
  obtain ⟨H, hH, e3, e4⟩ := exists_adjugate (order S) ⟨π, rπ⟩ P e1
  rw [e2, hd, Nat.cast_smul_eq_nsmul] at e3 e4
  have mπ : Mπ ∈ order S := ⟨_, rπ⟩
  have mc : Mc ∈ order S := ⟨_, rc⟩
  obtain ⟨w, rw'⟩ : p ^ (g + e) • (Mπ * Mc - Mc - Mc) + p ^ e • (Mc * H) ∈ order S :=
    add_mem (nsmul_mem (sub_mem (sub_mem (mul_mem mπ mc) mc) mc) _) (nsmul_mem (mul_mem mc hH) _)
  have ru := Rel.id.mul (rw'.pow p)
  obtain ⟨q1, q2, q3⟩ := product_eq Ma Mb Mc Mπ H p g e (Fact.out : p.Prime).ne_zero ((ra.mul rb).unique h₃ (h1 ▸ Rel.id)) ((ra.comp rb).unique h₃ (h2 ▸ rc.pow _))
    ((ra.comp rπ).unique h₃ (h3 ▸ rπ.comp ra)) e3 e4 _ rfl
  have r1 := (ra.comp rπ).mul rb
  have r2 := (rb.comp rπ).mul ra
  obtain ⟨Q, hQ, e5, -⟩ := hdet _ _ rw'
  obtain ⟨t, ht⟩ := det_one_add _ Q hQ e5 p
  obtain ⟨-, -, -, du⟩ := hdet _ _ ru
  obtain ⟨-, -, -, d1⟩ := hdet _ _ r1
  obtain ⟨-, -, -, d2⟩ := hdet _ _ r2
  refine ⟨_, ru.1, (r1.comp r2).faithful h₂ h0 (q1 ▸ rπ.comp ru), (r2.comp r1).faithful h₂ h0 (q2 ▸ rπ.comp ru), (rπ.comp ru).faithful h₂ h0 (q3 ▸ ru.comp rπ), ?_, ?_⟩
  · have e6 : (B.deg (𝟙 B.X * w ^ p) : ℤ) = 1 + p * t := by exact_mod_cast du.symm.trans ht
    rw [← Nat.isCoprime_iff_coprime, e6]
    exact ⟨-t, 1, by ring⟩
  · have e7 := congrArg Matrix.det q2
    rw [Matrix.det_mul, Matrix.det_mul, d1, d2, du, e2, hd, mul_comm (B.deg (𝟙 B.X * w ^ p) : ℚ_[ℓ])] at e7
    exact_mod_cast e7

theorem degree_bound (h₁ : St_rank_local) (h₂ : St_infinitesimal) (h₃ : St_height) (h₄ : St_height_one) (h₅ : St_cotangent_kernel) (h₆ : St_base_hom)
    (h₇ : St_charpoly) (h₈ : St_torsion_dense) (h₉ : St_lift) (h₁₀ : St_coord_exists) (h₁₁ : St_count) (h₁₂ : St_dimension) : St_degree_bound := by
  intro k _ _ p g A₀ B pr π₀ π β β' u 𝔇 D hp hk hb hπ₀ hl hβ hβ' hu h1 h2 hd hc hD
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite k
  have : CharP k p := charP_of_card_eq_prime (Nat.card_eq_fintype_card.symm.trans hk)
  have hπ : IsMonHom π := (((h₆ _ _ _ _ _ _ _ pr pr hb hb).2.2 π₀ π hl).1) hπ₀.1
  obtain ⟨g', hs, -⟩ := h₁₂ _ B
  obtain ⟨u', hu', h3⟩ := exists_dual h₇ h₈ h₉ h₁₀ h₁₁ _ p B g' hs u hu
  have kill : ∀ (T : Over (Spec (.of (AlgebraicClosure k)))) (x : T ⟶ B.X) (m : ℕ), x ≫ β = 1 → (x ≫ π) ^ p ^ m = 1 → x ≫ π = 1 := fun T x m hx hm => by
    have e1 : (x ≫ π) ^ B.deg u = 1 := by
      have : (x ≫ π) ≫ u ≫ u' = 1 := by
        rw [← Category.assoc, Category.assoc x, ← h1, ← Category.assoc, hx, MonObj.one_comp, MonObj.one_comp]
      rwa [h3, MonObj.comp_pow, Category.comp_id] at this
    exact (pow_eq_one_iff_of_coprime (hc.pow_left m)).1 ⟨hm, e1⟩
  have hf : IsFinite (AbelianVariety.kerStr β) := by
    by_contra h
    exact hd (ite_eq_right h)
  have hdeg : B.deg β = schemeRank B (kerIncl β) := by
    rw [AbelianVariety.deg, ite_eq_left hf, schemeRank, kerIncl_hom]
  obtain ⟨R, _, _, _, _, y, i, hi, -, hy, -, hr⟩ := h₁ _ B _ (kerIncl β) (isSubgroupScheme_ker β) (kerIncl_hom β ▸ hf)
  have hR : Function.Surjective (algebraMap (AlgebraicClosure k) (IsLocalRing.ResidueField R)) := IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have hyβ : y ≫ β = 1 := (mem_ker β y).1 ⟨i, hi⟩
  have hred := reduces hR y hy
  have hyπ : y ≫ π = 1 := by
    obtain ⟨m, hm⟩ := h₂ _ R p B (y ≫ π) fun r => by
      rw [Over.comp_left, ← Category.assoc, hred r, ← Over.comp_left, MonObj.one_comp]
    exact kill _ y m hyβ hm
  have b1 := h₄ _ R p hp.pos hR (h₃ k R p A₀ B pr π₀ π y hp hk hb hπ₀ hl hy.1 hyπ)
  have b2 := h₅ _ R B g 𝔇 β D y hD hy.1 hyβ hred
  let f : B.Pt →* B.Pt := MonoidHom.mk' (fun x => x ≫ β) fun a b => MonObj.mul_comp a b β
  have hN : Nat.card {x : B.Pt // ∃ t, t ≫ kerIncl β = x.left} = Nat.card f.ker := Nat.card_congr (Equiv.subtypeEquivRight fun x => mem_ker β x)
  rw [← hdeg, hN] at hr
  have n0 := mul_ne_zero_iff.1 (hr ▸ hd)
  have nd : ¬ p ∣ Nat.card f.ker := fun h => by
    have : Finite f.ker := Nat.finite_of_card_ne_zero n0.1
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
    have e1 : x.1 ^ p = 1 := by rw [← hx]; exact congrArg Subtype.val (pow_orderOf_eq_one x)
    have e2 : x.1 ≫ π = 1 := kill _ x.1 1 x.2 (by rw [pow_one, ← MonObj.pow_comp, e1, MonObj.one_comp])
    have e3 : x = 1 := Subtype.ext (frobenius_injective h₆ k p A₀ B pr π₀ π hb hπ₀ hl x.1 e2)
    rw [e3, orderOf_one] at hx
    exact hp.one_lt.ne hx
  rw [hr, padicValNat.mul n0.1 n0.2, padicValNat.eq_zero_of_not_dvd nd, zero_add]
  have b3 := (Nat.pow_le_pow_iff_right hp.one_lt).1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero n0.2) pow_padicValNat_dvd).trans b1)
  omega

end MainClauses.AbelianCuspForms
