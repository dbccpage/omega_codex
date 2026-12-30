import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial

namespace IsogenyInvariance

section geometry
variable {K : Type} [Field K] {A B : AbelianVariety K}

theorem isMonHom_one : IsMonHom (1 : A.X ⟶ B.X) := by
  rw [Hom.one_def]
  infer_instance

theorem isMonHom_mul {φ ψ : A.X ⟶ B.X} (h : IsMonHom φ) (h' : IsMonHom ψ) : IsMonHom (φ * ψ) := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  rw [Hom.mul_def]
  infer_instance

theorem isMonHom_pow {φ : A.X ⟶ B.X} (h : IsMonHom φ) (k : ℕ) : IsMonHom (φ ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isMonHom_one
  | succ k ih => rw [pow_succ]; exact isMonHom_mul ih h

def centreNatMul (e : A.Centre) (k : ℕ) : A.Centre :=
  ⟨e.1 ^ k, isMonHom_pow e.2.1 k, fun f hf => by rw [MonObj.pow_comp, MonObj.comp_pow, e.2.2 f hf]⟩

theorem phi_cpow (P : Pair K ℂ) (e : P.A.Centre) (k : ℕ) : P.φ (centreNatMul e k) = k * P.φ e := by
  induction k with
  | zero =>
    have h := P.map_add (centreNatMul e 0) (centreNatMul e 0) (centreNatMul e 0) (by simp [centreNatMul])
    simpa using h
  | succ k ih =>
    rw [P.map_add (centreNatMul e k) e (centreNatMul e (k + 1)) (pow_succ _ _), ih]
    push_cast
    ring

structure QuasiInverse (f : A.X ⟶ B.X) (g : B.X ⟶ A.X) (m : ℕ) : Prop where
  hf : IsMonHom f
  hg : IsMonHom g
  pos : 0 < m
  fg : f ≫ g = 𝟙 A.X ^ m
  gf : g ≫ f = 𝟙 B.X ^ m

theorem QuasiInverse.symm {f : A.X ⟶ B.X} {g : B.X ⟶ A.X} {m : ℕ} (q : QuasiInverse f g m) : QuasiInverse g f m :=
  ⟨q.hg, q.hf, q.pos, q.gf, q.fg⟩
end geometry

variable {K : Type} [Field K] [NumberField K] {A B : AbelianVariety K}

omit [NumberField K] in
theorem r_pow (Λ : HomologyLattice A) {φ : A.X ⟶ A.X} (h : IsMonHom φ) (k : ℕ) : Λ.r (φ ^ k) = k • Λ.r φ := by
  induction k with
  | zero =>
    have h1 := Λ.add 1 1 isMonHom_one isMonHom_one
    rw [_root_.mul_one] at h1
    simpa using h1
  | succ k ih => rw [pow_succ, Λ.add _ _ (isMonHom_pow h k) h, ih, succ_nsmul]

omit [NumberField K] in
theorem pow_cancel (Λ : HomologyLattice A) {φ ψ : A.X ⟶ A.X} (h : IsMonHom φ) (h' : IsMonHom ψ) {m : ℕ} (hm : 0 < m) (e : φ ^ m = ψ ^ m) : φ = ψ := by
  apply Λ.inj _ _ h h'
  have h1 := congrArg Λ.r e
  rw [r_pow Λ h, r_pow Λ h'] at h1
  ext i j
  exact nsmul_right_injective hm.ne' (congrFun (congrFun h1 i) j)

omit [NumberField K] in
theorem exists_conj (Λ : HomologyLattice A) {f : A.X ⟶ B.X} {g : B.X ⟶ A.X} {m : ℕ} (q : QuasiInverse f g m) (e' : B.Centre) :
    ∃ e : A.Centre, e.1 = f ≫ e'.1 ≫ g := by
  have := q.hf
  have := q.hg
  have := e'.2.1
  refine ⟨⟨f ≫ e'.1 ≫ g, inferInstance, fun h hh => ?_⟩, rfl⟩
  apply pow_cancel Λ inferInstance inferInstance q.pos
  have h1 := e'.2.2 (g ≫ h ≫ f) inferInstance
  calc ((f ≫ e'.1 ≫ g) ≫ h) ^ m = ((f ≫ e'.1 ≫ g) ≫ h) ≫ f ≫ g := by rw [q.fg, MonObj.comp_pow, Category.comp_id]
    _ = f ≫ (e'.1 ≫ g ≫ h ≫ f) ≫ g := by simp only [Category.assoc]
    _ = (f ≫ g) ≫ h ≫ f ≫ e'.1 ≫ g := by rw [h1]; simp only [Category.assoc]
    _ = (h ≫ f ≫ e'.1 ≫ g) ^ m := by rw [q.fg, MonObj.pow_comp, Category.id_comp]

variable {ℓ : ℕ} [Fact ℓ.Prime]

omit [NumberField K] in
theorem induces_comp {C : AbelianVariety K} {S : Tate ℓ A} {T : Tate ℓ B} {U : Tate ℓ C} {φ : A.X ⟶ B.X} {ψ : B.X ⟶ C.X} {M N}
    (h : S.Induces T φ M) (h' : T.Induces U ψ N) : S.Induces U (φ ≫ ψ) (N * M) := fun x => by
  rw [← Matrix.mulVec_mulVec, h', h, Category.assoc]

omit [NumberField K] in
theorem induces_pow (S : Tate ℓ A) (m : ℕ) : S.Induces S (𝟙 A.X ^ m) (m • 1) := fun x => by
  rw [MonObj.comp_pow, Category.comp_id, ← map_pow, Matrix.smul_mulVec, Matrix.one_mulVec, ofAdd_nsmul]

theorem mul_eq (hi : St_induced) {f : A.X ⟶ B.X} {g : B.X ⟶ A.X} {m : ℕ} (q : QuasiInverse f g m) {S : Tate ℓ A} {T : Tate ℓ B} {F G}
    (hF : S.Induces T f F) (hG : T.Induces S g G) (y : Fin S.N → PadicAlgCl ℓ) :
    G.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ (F.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ y) = (m : PadicAlgCl ℓ) • y := by
  have h1 := induces_comp hF hG
  rw [q.fg] at h1
  have h2 : G * F = m • 1 := (hi K ℓ A A S S _ (isMonHom_pow inferInstance m)).1.unique h1 (induces_pow S m)
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h2]
  have h3 : (m • (1 : Matrix (Fin S.N) (Fin S.N) ℚ_[ℓ])).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) = (m : PadicAlgCl ℓ) • 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h3, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem eigen (hi : St_induced) (Λ : HomologyLattice A) {f : A.X ⟶ B.X} {g : B.X ⟶ A.X} {m : ℕ} (q : QuasiInverse f g m) {S : Tate ℓ A} {T : Tate ℓ B} {F G}
    (hF : S.Induces T f F) (hG : T.Induces S g G) {lam : A.Centre → PadicAlgCl ℓ} {lam' : B.Centre → PadicAlgCl ℓ}
    (h : ∀ e e', e.1 = f ≫ e'.1 ≫ g → lam e = m * lam' e') (y : Fin S.N → PadicAlgCl ℓ)
    (hy : ∀ (e : A.Centre) M, S.Induces S e.1 M → M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ y = lam e • y) (e' : B.Centre) (M') (hM : T.Induces T e'.1 M') :
    M'.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ (F.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ y) = lam' e' • F.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ y := by
  obtain ⟨e, he⟩ := exists_conj Λ q e'
  have h1 := hy e (G * M' * F) (he ▸ induces_comp hF (induces_comp hM hG))
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h e e' he] at h1
  have h2 := congrArg (fun z => F.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ z) h1
  simp only [mul_eq hi q.symm hG hF, Matrix.mulVec_smul, mul_smul] at h2
  exact smul_right_injective _ (Nat.cast_ne_zero.2 q.pos.ne') h2

theorem constituent (hi : St_induced) (hl : St_lattice) {f : A.X ⟶ B.X} {g : B.X ⟶ A.X} {m : ℕ} (q : QuasiInverse f g m)
    {lam : A.Centre → PadicAlgCl ℓ} {lam' : B.Centre → PadicAlgCl ℓ} (h : ∀ e e', e.1 = f ≫ e'.1 ≫ g → lam e = m * lam' e')
    (h' : ∀ e' e, e'.1 = g ≫ e.1 ≫ f → lam' e' = m * lam e) {n d : ℕ} {t : Rep K ℓ n} (c : Constituent A lam d t) : Constituent B lam' d t := by
  obtain ⟨hd, ht, S, j, hj, hσ, hr⟩ := c
  obtain ⟨Λ⟩ := hl K A
  obtain ⟨Λ'⟩ := hl K B
  obtain ⟨T⟩ := (Λ'.tate ℓ).1
  obtain ⟨F, hF⟩ := (hi K ℓ A B S T f q.hf).1.exists
  obtain ⟨G, hG⟩ := (hi K ℓ B A T S g q.hg).1.exists
  have hm : (m : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 q.pos.ne'
  refine ⟨hd, ht, T, (F.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).mulVecLin ∘ₗ j, fun x y hxy => hj ?_, fun σ x => ?_, fun y => ⟨?_, fun hy => ?_⟩⟩
  · have h1 := congrArg (fun z => G.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ z) hxy
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, mul_eq hi q hF hG] at h1
    exact smul_right_injective _ hm h1
  · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [hσ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, (hi K ℓ A B S T f q.hf).2.1 F hF σ]
  · rintro ⟨x, rfl⟩ e' M' hM
    exact eigen hi Λ q hF hG h (j x) ((hr _).1 ⟨x, rfl⟩) e' M' hM
  · obtain ⟨x, hx⟩ := (hr _).2 (eigen hi Λ' q.symm hG hF h' y hy)
    refine ⟨(m : PadicAlgCl ℓ)⁻¹ • x, ?_⟩
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, map_smul]
    rw [hx, mul_eq hi q.symm hG hF, inv_smul_smul₀ hm]

omit [NumberField K] in
theorem field_le {P P' : Pair K ℂ} (Λ : HomologyLattice P.A) {f : P.A.X ⟶ P'.A.X} {g : P'.A.X ⟶ P.A.X} {m : ℕ} (q : QuasiInverse f g m)
    (h : ∀ e e', e.1 = f ≫ e'.1 ≫ g → P.φ e = m * P'.φ e') : P'.E ≤ P.E := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨e', rfl⟩
  obtain ⟨e, he⟩ := exists_conj Λ q e'
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.pos.ne'
  have h1 : P'.φ e' = (m : ℂ)⁻¹ * P.φ e := by rw [h e e' he, inv_mul_cancel_left₀ hm]
  rw [h1]
  exact mul_mem (inv_mem (natCast_mem P.E m)) (P.toImageField e).2

theorem exists_hom {E E' : Subfield ℂ} (h : E = E') : ∃ u : E →+* E', ∀ a, (u a : ℂ) = a := by
  subst h
  exact ⟨RingHom.id _, fun _ => rfl⟩

end IsogenyInvariance

open IsogenyInvariance in
theorem transport_constituent (h₁ : ClassicalFacts) (h₂ : St_induced) (h₃ : St_lattice) : St_transport_constituent := by
  rintro K _ _ P P' ⟨f, hf, hfin, hsur, hφ⟩
  obtain ⟨g, m, hg, hm, fg, gf⟩ := (h₁ K).inverse P.A P'.A f hf hfin hsur
  have q : QuasiInverse f g m := ⟨hf, hg, hm, fg, gf⟩
  have h : ∀ (e : P.A.Centre) (e' : P'.A.Centre), e.1 = f ≫ e'.1 ≫ g → P.φ e = m * P'.φ e' := fun e e' he => by
    rw [← phi_cpow]
    apply hφ
    change _ = f ≫ (e'.1 ^ m)
    rw [he, Category.assoc, Category.assoc, gf, MonObj.comp_pow (𝟙 _), Category.comp_id]
  have h' : ∀ (e' : P'.A.Centre) (e : P.A.Centre), e'.1 = g ≫ e.1 ≫ f → P'.φ e' = m * P.φ e := fun e' e he => by
    have := e.2.1
    rw [← phi_cpow]
    symm
    apply hφ
    change (e.1 ^ m) ≫ f = _
    rw [he, ← Category.assoc, fg, MonObj.pow_comp, MonObj.pow_comp, Category.id_comp]
  obtain ⟨Λ⟩ := h₃ K P.A
  obtain ⟨Λ'⟩ := h₃ K P'.A
  refine ⟨le_antisymm (field_le Λ' q.symm h') (field_le Λ q h), fun ℓ _ ψ ψ' n d t hψ => constituent h₂ h₃ q (fun e e' he => ?_) fun e' e he => ?_⟩
  · rw [← map_natCast ψ', ← map_mul]
    exact hψ _ _ (h e e' he)
  · rw [← map_natCast ψ, ← map_mul]
    exact (hψ _ _ (h' e' e he).symm).symm

theorem transport (h₁ : St_transport_constituent) : St_transport := by
  rintro K _ _ P P' α hP ⟨Q, hQ, hr⟩
  obtain ⟨hE, hc⟩ := h₁ K P P' hP
  obtain ⟨u, hu⟩ := IsogenyInvariance.exists_hom hE
  refine ⟨fun v => (Q v).map u, hQ.mono fun v hv => ?_, fun ℓ _ ψ' => ?_⟩
  · have h1 : P'.E.subtype.comp u = P.E.subtype := RingHom.ext hu
    rw [Polynomial.map_map, h1, hv]
  · obtain ⟨n, d, t, ht, hv⟩ := hr ℓ (ψ'.comp u)
    refine ⟨n, d, t, hc ℓ (ψ'.comp u) ψ' n d t (fun a a' ha => ?_) ht, hv.mono fun v hv => ?_⟩
    · exact congrArg ψ' (Subtype.ext ((hu a).trans ha))
    · rwa [Polynomial.map_map]

end MainClauses.AbelianCuspForms
