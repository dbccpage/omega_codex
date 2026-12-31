import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped ComplexConjugate Classical

namespace EndomorphismAlgebraCentre
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} (Λ : HomologyLattice A)

def R (φ : A.X ⟶ A.X) : Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℚ := (Λ.r φ).map Int.cast

def Z : Subalgebra ℚ (Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℚ) := Λ.D ⊓ Subalgebra.centralizer ℚ (Λ.D : Set _)

theorem mem_Z (x) : x ∈ Z Λ ↔ x ∈ Λ.D ∧ ∀ y ∈ Λ.D, x * y = y * x := by
  simp only [Z, Algebra.mem_inf, Subalgebra.mem_centralizer_iff, SetLike.mem_coe]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => eq_comm

theorem hom_mul {φ ψ : A.X ⟶ A.X} (h : IsMonHom φ) (h' : IsMonHom ψ) : IsMonHom (φ * ψ) := by
  have : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  rw [Hom.mul_def]
  infer_instance

theorem hom_zero : IsMonHom (1 : A.X ⟶ A.X) := by
  rw [Hom.one_def]
  infer_instance

theorem hom_comp {φ ψ : A.X ⟶ A.X} (h : IsMonHom φ) (h' : IsMonHom ψ) : IsMonHom (φ ≫ ψ) := inferInstance

theorem R_inj {φ ψ : A.X ⟶ A.X} (h : IsMonHom φ) (h' : IsMonHom ψ) (e : R Λ φ = R Λ ψ) : φ = ψ :=
  Λ.inj φ ψ h h' (Matrix.map_injective Int.cast_injective e)

theorem R_add {φ ψ : A.X ⟶ A.X} (h : IsMonHom φ) (h' : IsMonHom ψ) : R Λ (φ * ψ) = R Λ φ + R Λ ψ := by
  ext i j
  simp [R, Λ.add φ ψ h h']

theorem R_comp {φ ψ : A.X ⟶ A.X} (h : IsMonHom φ) (h' : IsMonHom ψ) : R Λ (φ ≫ ψ) = R Λ ψ * R Λ φ := by
  ext i j
  simp [R, Λ.comp φ ψ h h', Matrix.mul_apply]

theorem R_one : R Λ (𝟙 A.X) = 1 := by
  ext i j
  simp [R, Λ.one, Matrix.one_apply]

theorem R_zero : R Λ (1 : A.X ⟶ A.X) = 0 := by
  have h := R_add Λ (hom_zero (A := A)) (hom_zero (A := A))
  rw [_root_.mul_one] at h
  exact left_eq_add.mp h

theorem R_mem {φ : A.X ⟶ A.X} (h : IsMonHom φ) : R Λ φ ∈ Λ.D := Algebra.subset_adjoin ⟨φ, h, rfl⟩

theorem R_centre (e : A.Centre) : R Λ e.1 ∈ Z Λ := by
  refine (mem_Z Λ _).2 ⟨R_mem Λ e.2.1, fun y hy => ?_⟩
  have : Λ.D ≤ Subalgebra.centralizer ℚ {R Λ e.1} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨φ, hφ, rfl⟩
    simp only [SetLike.mem_coe, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    change R Λ e.1 * R Λ φ = R Λ φ * R Λ e.1
    rw [← R_comp Λ hφ e.2.1, ← R_comp Λ e.2.1 hφ, e.2.2 φ hφ]
  exact (Subalgebra.mem_centralizer_iff _).1 (this hy) _ rfl

def mk (φ : A.X ⟶ A.X) (h : IsMonHom φ) (hz : R Λ φ ∈ Z Λ) : A.Centre :=
  ⟨φ, h, fun f hf => R_inj Λ (hom_comp h hf) (hom_comp hf h) (by
    rw [R_comp Λ h hf, R_comp Λ hf h, ((mem_Z Λ _).1 hz).2 _ (R_mem Λ hf)])⟩

theorem exists_add (a b : A.Centre) : ∃ c : A.Centre, c.1 = a.1 * b.1 ∧ R Λ c.1 = R Λ a.1 + R Λ b.1 :=
  ⟨mk Λ _ (hom_mul a.2.1 b.2.1) (by rw [R_add Λ a.2.1 b.2.1]; exact add_mem (R_centre Λ a) (R_centre Λ b)), rfl, R_add Λ a.2.1 b.2.1⟩

theorem exists_mul (a b : A.Centre) : ∃ c : A.Centre, c.1 = a.1 ≫ b.1 ∧ R Λ c.1 = R Λ a.1 * R Λ b.1 :=
  ⟨mk Λ _ (hom_comp a.2.1 b.2.1) (by rw [R_comp Λ a.2.1 b.2.1]; exact mul_mem (R_centre Λ b) (R_centre Λ a)), rfl, by
    change R Λ (a.1 ≫ b.1) = _
    rw [a.2.2 b.1 b.2.1, R_comp Λ b.2.1 a.2.1]⟩

theorem exists_one : ∃ c : A.Centre, c.1 = 𝟙 A.X ∧ R Λ c.1 = 1 :=
  ⟨mk Λ (𝟙 A.X) inferInstance (by rw [R_one]; exact one_mem _), rfl, R_one Λ⟩

theorem exists_nsmul (e : A.Centre) (m : ℕ) : ∃ c : A.Centre, R Λ c.1 = m • R Λ e.1 := by
  induction m with
  | zero => exact ⟨mk Λ 1 hom_zero (by rw [R_zero]; exact zero_mem _), by rw [zero_smul]; exact R_zero Λ⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', -, h⟩ := exists_add Λ c e
    exact ⟨c', by rw [h, hc, succ_nsmul]⟩

theorem exists_quot (hfree : St_end_free) (x : Z Λ) : ∃ p : ℕ × A.Centre, 0 < p.1 ∧ p.1 • x.1 = R Λ p.2.1 := by
  obtain ⟨m, φ, hm, hφ, h⟩ := ((hfree K A Λ).2 x.1).1 ((mem_Z Λ _).1 x.2).1
  exact ⟨(m, mk Λ φ hφ (by change (Λ.r φ).map Int.cast ∈ Z Λ; rw [← h]; exact nsmul_mem x.2 m)), hm, h⟩

theorem exists_inv (hdiv : St_division) (hA : A.Simple) (x : Z Λ) (hx : x ≠ 0) : ∃ y : Z Λ, x * y = 1 := by
  obtain ⟨hD, hc⟩ := (mem_Z Λ _).1 x.2
  obtain ⟨y, hy, h⟩ := (hdiv K A Λ hA).2 x.1 hD fun h => hx (Subtype.ext h)
  have h' : y * x.1 = 1 := by rw [← hc y hy, h]
  refine ⟨⟨y, (mem_Z Λ _).2 ⟨hy, fun w hw => ?_⟩⟩, Subtype.ext h⟩
  calc y * w = y * w * (x.1 * y) := by rw [h, _root_.mul_one]
    _ = y * (w * x.1) * y := by simp only [_root_.mul_assoc]
    _ = y * (x.1 * w) * y := by rw [hc w hw]
    _ = (y * x.1) * (w * y) := by simp only [_root_.mul_assoc]
    _ = w * y := by rw [h', _root_.one_mul]

theorem Z_comm (x y : Z Λ) : x * y = y * x := Subtype.ext (((mem_Z Λ _).1 x.2).2 _ ((mem_Z Λ _).1 y.2).1)

theorem exists_embedding (hdiv : St_division) (hA : A.Simple) : Nonempty (Z Λ →+* ℂ) := by
  have hg := (hdiv K A Λ hA).1
  have : Nonempty (Fin (2 * Λ.g)) := ⟨⟨0, by omega⟩⟩
  let : CommRing (Z Λ) := { (inferInstance : Ring (Z Λ)) with mul_comm := Z_comm Λ }
  have hF : IsField (Z Λ) := ⟨exists_pair_ne _, Z_comm Λ, fun {a} ha => exists_inv Λ hdiv hA a ha⟩
  have : IsDomain (Z Λ) := hF.isDomain
  have : Module.Finite ℚ (Z Λ) := FiniteDimensional.of_injective (Z Λ).val.toLinearMap Subtype.val_injective
  have : Algebra.IsAlgebraic ℚ (Z Λ) := Algebra.IsAlgebraic.of_finite ℚ _
  exact ⟨(IsAlgClosed.lift : Z Λ →ₐ[ℚ] ℂ).toRingHom⟩

section
variable (P : Pair K ℂ) (Λ : HomologyLattice P.A)

theorem phi_add (a b c : P.A.Centre) (h : R Λ c.1 = R Λ a.1 + R Λ b.1) : P.φ c = P.φ a + P.φ b :=
  P.map_add a b c (R_inj Λ c.2.1 (hom_mul a.2.1 b.2.1) (by rw [h, R_add Λ a.2.1 b.2.1]))

theorem phi_nsmul (e : P.A.Centre) (m : ℕ) : ∀ c : P.A.Centre, R Λ c.1 = m • R Λ e.1 → P.φ c = m * P.φ e := by
  induction m with
  | zero =>
    intro c hc
    have := phi_add P Λ c c c (by rw [hc]; simp)
    rw [Nat.cast_zero, zero_mul]
    exact left_eq_add.mp this
  | succ m ih =>
    intro c hc
    obtain ⟨c', h'⟩ := exists_nsmul Λ e m
    rw [phi_add P Λ c' e c (by rw [hc, h', succ_nsmul]), ih c' h']
    push_cast
    ring

theorem exists_extension (hfree : St_end_free) : ∃ f : Z Λ →+* ℂ,
    ∀ (x : Z Λ) (m : ℕ) (e : P.A.Centre), m • x.1 = R Λ e.1 → m * f x = P.φ e := by
  choose p hp hq using exists_quot Λ hfree
  have hp' : ∀ x, ((p x).1 : ℂ) ≠ 0 := fun x => Nat.cast_ne_zero.2 (hp x).ne'
  let f : Z Λ → ℂ := fun x => P.φ (p x).2 / (p x).1
  have spec : ∀ (x : Z Λ) (m : ℕ) (e : P.A.Centre), m • x.1 = R Λ e.1 → m * f x = P.φ e := by
    intro x m e h
    obtain ⟨c, hc⟩ := exists_nsmul Λ e (p x).1
    have h1 := phi_nsmul P Λ e _ c hc
    have h2 := phi_nsmul P Λ (p x).2 m c (by rw [hc, ← h, ← hq x, smul_comm])
    have := hp' x
    simp only [f]
    field_simp
    rw [← h2, h1, mul_comm]
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨a, ha⟩ := exists_nsmul Λ (p x).2 (p y).1
    obtain ⟨b, hb⟩ := exists_nsmul Λ (p y).2 (p x).1
    obtain ⟨c, -, hc⟩ := exists_add Λ a b
    have ha' : ((p y).1 * (p x).1) • x.1 = R Λ a.1 := by rw [ha, ← hq x, mul_smul]
    have hb' : ((p y).1 * (p x).1) • y.1 = R Λ b.1 := by rw [hb, ← hq y, mul_comm (p y).1, mul_smul]
    have h := spec (x + y) ((p y).1 * (p x).1) c (by rw [hc, ← ha', ← hb', ← smul_add]; rfl)
    rw [phi_add P Λ a b c hc, ← spec x _ a ha', ← spec y _ b hb', ← mul_add] at h
    exact mul_left_cancel₀ (by push_cast; exact mul_ne_zero (hp' y) (hp' x)) h
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    obtain ⟨c, hc', hc⟩ := exists_mul Λ (p x).2 (p y).2
    have h := spec (x * y) ((p x).1 * (p y).1) c (by rw [hc, ← hq x, ← hq y, smul_mul_smul_comm]; rfl)
    rw [P.map_mul _ _ c hc', ← spec x _ _ (hq x), ← spec y _ _ (hq y)] at h
    refine mul_left_cancel₀ (mul_ne_zero (hp' x) (hp' y)) ?_
    push_cast at h
    rw [h]
    ring
  have hone : f 1 = 1 := by
    obtain ⟨c, hc', hc⟩ := exists_one Λ
    have h := spec 1 1 c (by rw [hc, one_smul]; rfl)
    rw [P.map_one c hc'] at h
    simpa using h
  have hzero : f 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  exact ⟨⟨⟨⟨f, hone⟩, hmul⟩, hzero, hadd⟩, spec⟩
end

end EndomorphismAlgebraCentre
open EndomorphismAlgebraCentre

theorem centre_field (hdiv : St_division) (hlat : St_lattice) (hfree : St_end_free) : St_centre_field := by
  intro K _ _
  refine ⟨fun P Λ => ?_, fun A hA => ?_⟩
  · obtain ⟨f, hf⟩ := exists_extension P Λ hfree
    have hfe : ∀ e : P.A.Centre, f ⟨R Λ e.1, R_centre Λ e⟩ = P.φ e := fun e => by
      simpa using hf ⟨R Λ e.1, R_centre Λ e⟩ 1 e (one_smul _ _)
    have hinj : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
      by_contra h
      obtain ⟨y, hy⟩ := exists_inv Λ hdiv P.simple x h
      have := congrArg f hy
      rw [map_mul, hx, zero_mul, map_one] at this
      exact zero_ne_one this
    have hmem : ∀ x, f x ∈ P.E := by
      intro x
      obtain ⟨⟨m, e⟩, hm, h⟩ := exists_quot Λ hfree x
      have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      have : f x = P.φ e / m := by rw [← hf x m e h]; field_simp
      rw [this]
      exact div_mem (P.toImageField e).2 (natCast_mem _ m)
    let S : Subfield ℂ := { f.range with
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        by_cases hx : x = 0
        · exact ⟨0, by simp [hx]⟩
        · obtain ⟨y, hy⟩ := exists_inv Λ hdiv P.simple x hx
          exact ⟨y, eq_inv_of_mul_eq_one_right (by rw [← map_mul, hy, map_one])⟩ }
    have hS : P.E ≤ S := Subfield.closure_le.2 (by rintro _ ⟨e, rfl⟩; exact ⟨_, hfe e⟩)
    let u : Z Λ ≃+* P.E := RingEquiv.ofBijective (f.codRestrict P.E hmem)
      ⟨fun x y h => hinj (congrArg Subtype.val h), fun a => by
        obtain ⟨x, hx⟩ := hS a.2
        exact ⟨x, Subtype.ext hx⟩⟩
    have hu : ∀ x, (u x : ℂ) = f x := fun _ => rfl
    let z : P.E →ₐ[ℚ] Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℚ := ((Z Λ).val.toRingHom.comp u.symm.toRingHom).toRatAlgHom
    have hz : ∀ a, z a = (u.symm a).1 := fun _ => rfl
    have hzinj : Function.Injective z := fun a b h => u.symm.injective (Subtype.ext h)
    have : FiniteDimensional ℚ P.E := FiniteDimensional.of_injective z.toLinearMap hzinj
    refine ⟨⟨⟩, z, fun e => ?_, fun a => ?_, fun x => ?_⟩
    · have : P.toImageField e = u ⟨R Λ e.1, R_centre Λ e⟩ := Subtype.ext (hfe e).symm
      rw [hz, this, u.symm_apply_apply]
      rfl
    · obtain ⟨x, rfl⟩ := u.surjective a
      obtain ⟨⟨m, e⟩, hm, h⟩ := exists_quot Λ hfree x
      refine ⟨m, e, hm, Subtype.ext ?_⟩
      rw [nsmul_eq_mul]
      exact hf x m e h
    · rw [← mem_Z]
      exact ⟨by rintro ⟨a, rfl⟩; exact (u.symm a).2, fun hx => ⟨u ⟨x, hx⟩, by rw [hz, u.symm_apply_apply]⟩⟩
  · obtain ⟨Λ⟩ := hlat K A
    obtain ⟨f⟩ := exists_embedding Λ hdiv hA
    refine ⟨⟨A, hA, fun e => f ⟨R Λ e.1, R_centre Λ e⟩, fun e he => ?_, fun a b c h => ?_, fun a b c h => ?_⟩, rfl⟩
    · rw [← map_one f]
      exact congrArg f (Subtype.ext (by change R Λ e.1 = 1; rw [he, R_one]))
    · rw [← map_add]
      exact congrArg f (Subtype.ext (by change R Λ c.1 = R Λ a.1 + R Λ b.1; rw [h, R_add Λ a.2.1 b.2.1]))
    · rw [← map_mul]
      exact congrArg f (Subtype.ext (by change R Λ c.1 = R Λ a.1 * R Λ b.1; rw [h, a.2.2 b.1 b.2.1, R_comp Λ b.2.1 a.2.1]))

theorem index (hlat : St_lattice) (hdiv : St_division) (hc : St_centre_field) (hfree : St_end_free) (hsq : St_square) : St_index := by
  intro K _ _ P
  obtain ⟨Λ⟩ := hlat K P.A
  obtain ⟨hE, z, -, -, hz⟩ := (hc K).1 P Λ
  obtain ⟨hg, hD⟩ := hdiv K P.A Λ P.simple
  obtain ⟨d, hd, hdvd⟩ := hsq P.E (2 * Λ.g) Λ.D z (by omega) hD hz
  have hpos : 0 < Module.finrank ℚ P.E := Module.finrank_pos
  have key : ∀ d', P.Index d' ↔ d' = d := fun d' => by
    rw [Pair.Index, (hfree K P.A Λ).1, hd.dim]
    exact ⟨fun h => Nat.pow_left_injective two_ne_zero (Nat.eq_of_mul_eq_mul_right hpos h), fun h => by rw [h]⟩
  exact ⟨hE, ⟨d, (key d).2 rfl, fun d' h => (key d').1 h⟩, fun d' h => ⟨Λ.g, Λ.dim, (key d').1 h ▸ hdvd⟩⟩

end MainClauses.AbelianCuspForms
