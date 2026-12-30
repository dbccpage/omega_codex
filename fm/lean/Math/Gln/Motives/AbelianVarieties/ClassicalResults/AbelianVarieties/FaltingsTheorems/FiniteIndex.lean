import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.FaltingsTheorems.FiniteIndexLemmas

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open ShtukaTheory.Abelian Matrix CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open AppellHumbert₂ (E Period lat)
open SiegelFamily (Frame)
open VersalFamily (sp AV Fibre Unif cpt)
open MainClauses.AbelianCuspForms (IsBaseChange AbelianScheme GaloisGroup Coord)
open PeriodTheorem

namespace Bar
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ}

theorem base_id {k : Type} [Field k] (A : AV k) : IsBaseChange (RingHom.id k) A.X A.X (𝟙 _) := by
  have e : Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 _ := Spec.map_id _
  refine ⟨by rw [e]; exact .of_horiz_isIso ⟨by simp⟩, fun T x y x' y' hx hy => ?_⟩
  let w : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom (RingHom.id k))) ⟶ T := Over.homMk (𝟙 _) (by rw [e]; simp)
  have h₁ : x' = w ≫ x := Over.OverMorphism.ext (hx.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  have h₂ : y' = w ≫ y := Over.OverMorphism.ext (hy.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  rw [h₁, h₂, ← MonObj.comp_mul]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem descend (hs : SSpread) {k : Type} [Field k] [IsAlgClosed k] (κ : k →+* ℂ) {A : AV k} {B : AV ℂ} {pr : B.X.left ⟶ A.X.left}
    (h : IsBaseChange κ A.X B.X pr) (dim : SmoothOfRelativeDimension g B.X.hom) (u : Unif B g) (T : Coord ℓ (g + g) B.Pt)
    (hT : ∀ (a : HomologyBasisIndex g → ℤ) (j : ℕ), cpt T (fun i => a i / ℓ ^ j) = u.e (.ofAdd (u.period fun i => a i / ℓ ^ j))) {M : Mx g ℤ}
    (hM : M ∈ ends u.period) : ∃ φ : A.X ⟶ A.X, IsMonHom φ ∧ ∀ (x) (y : A.Pt) (N : ℕ), 0 < N → y ^ N = 1 →
      (cpt T x).left ≫ pr = sp κ ≫ y.left → (cpt T (intMat ℚ_[ℓ] M *ᵥ x)).left ≫ pr = sp κ ≫ (y ≫ φ).left := by
  obtain ⟨L, hL⟩ := hM
  obtain ⟨Φ, m, hΦ⟩ := VersalFamily.chow VersalFamily.linear g g B B u u M L dim dim hL
  obtain ⟨F, hF⟩ := VersalFamily.TateModuleCoords.exists_matrix T T (MonoidHom.mk' (· ≫ Φ) fun a b => MonObj.mul_comp a b Φ)
  have e : F = intMat ℤ_[ℓ] M := VersalFamily.TateModuleCoords.matrix_unique T _ _ fun a j => by
    rw [hF]
    change _ ≫ Φ = cpt T (toQ _ *ᵥ _)
    rw [toQ_int, div_mulVec, hT, hT, ← hΦ, hL, div_mulVec]
  obtain ⟨g', sm, -⟩ := MainClauses.AbelianCuspForms.dimension k A
  have : Smooth A.X.hom := SmoothOfRelativeDimension.smooth g' _
  obtain ⟨i, hi, H⟩ := hs k k κ A B pr ⟨A.X⟩ κ ∅ ⟨B, pr, h⟩ Φ h (isCommMonObj_of_isProper_of_geometricallyIntegral _)
    (fun r => Subring.subset_closure (.inl ⟨r, rfl⟩)) m
  obtain rfl : i = .id k := RingHom.ext fun r => hi r r rfl
  obtain ⟨φ, mφ, hφ⟩ := H ⟨A, 𝟙 _, base_id A⟩
  refine ⟨φ, mφ, fun x y N pos tor k => ?_⟩
  have := (hφ y (cpt T x) N pos tor k).2 rfl
  rw [← toQ_int, ← e, hF]
  exact this.trans (congrArg (sp κ ≫ ·) (Category.comp_id _))

theorem torsion {K L : Type} [Field K] [Field L] {i : K →+* L} {A : AV K} {B : AV L} {pr : B.X.left ⟶ A.X.left}
    (h : IsBaseChange i A.X B.X pr) {y : B.Pt} {x : MainClauses.AbelianCuspForms.specAlong i ⟶ A.X} (hy : y.left ≫ pr = x.left) {N : ℕ}
    (hx : x ^ N = 1) : y ^ N = 1 := by
  obtain ⟨c, hc⟩ := h.points (MainClauses.AbelianCuspForms.specAlong (algebraMap L L)) (sp i)
    (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom (algebraMap L L)))
  have cy : c y = x := Over.OverMorphism.ext ((hc y).trans hy)
  exact c.injective (by rw [map_pow, cy, map_one]; exact hx)

end Bar
open Bar

theorem bar : AlgebraicClosureFaltingsOfTori := by
  intro torus short acts ext isog spread K _ _ A ℓ _ n ρ S A' pr' h'
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := .trans ℚ K _
  let κ : AlgebraicClosure K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure K) (M := ℂ)).toRingHom
  clear_value κ
  have : Epi (sp κ) := Flat.epi_of_flat_of_surjective _
  obtain ⟨B, pb, hb, -⟩ := MainClauses.AbelianCuspForms.base_change.1 _ ℂ κ A'.X
  have h := MainClauses.AbelianCuspForms.base_change.2 _ _ _ _ _ _ _ _ _ _ h' hb
  obtain ⟨g, dim, -⟩ := MainClauses.AbelianCuspForms.dimension ℂ B
  obtain ⟨u, N, F, k, f, L, _, hk, ov, hf, hL, cj⟩ := isog K κ g A B _ h dim
  obtain ⟨X, hX⟩ := ((short g).choose_spec F.Ω).1
  obtain ⟨k', b, le, _, -, -, -, three⟩ := (torus g 3).choose_spec N k F X inferInstance ov hX
  obtain ⟨inj, ex, -, -, -, -, -, lim⟩ := acts g N 3 k F ov
  have fix : ∀ {σ}, Fix k' σ → Fix k σ := fun p a q => p a (le q)
  choose r hr using fun σ : {σ // Fix k' σ} => (lim ℓ σ.1 (fix σ.2)).exists
  have t := three ℓ r hr
  obtain ⟨down, H, index, hH⟩ := (ext K _ κ).2.2 k' inferInstance fun a => le (hk a)
  obtain ⟨T, hT, -⟩ := VersalFamily.bettiCoord ℓ (VersalFamily.lift ℓ) g B u
  obtain ⟨e, he⟩ := betti S κ h T
  have unit : IsUnit (intMat ℚ_[ℓ] f) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (Int.cast_det (R := ℚ_[ℓ]) f).symm.trans_ne (Int.cast_ne_zero.2 hf)
  obtain ⟨U, hU⟩ := unit
  let Ψ₀ : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ]) ≃ₐ[ℚ_[ℓ]] Mx g ℚ_[ℓ] := (e.conjAlgEquiv ℚ_[ℓ]).trans LinearMap.toMatrixAlgEquiv'
  have app : ∀ x v, Ψ₀ x *ᵥ e v = e (x v) := fun x v => by
    change LinearMap.toMatrix' (e.conj x) *ᵥ e v = _
    rw [LinearMap.toMatrix'_mulVec]
    simp
  have tr₀ : ∀ x, (Ψ₀ x).trace = LinearMap.trace _ _ x := fun x => by
    rw [← LinearMap.trace_conj' x e, LinearMap.trace_eq_matrix_trace _ (Pi.basisFun _ _), LinearMap.toMatrix_eq_toMatrix']
    rfl
  clear_value Ψ₀
  let Ψ : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] Mx g ℚ_[ℓ] :=
    { toFun x := U.val * Ψ₀ x * U⁻¹.val
      invFun y := Ψ₀.symm (U⁻¹.val * y * U.val)
      map_add' x y := by simp only [map_add, mul_add, add_mul]
      map_smul' c x := by simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
      left_inv x := by simp only [_root_.mul_assoc, Units.inv_mul, _root_.mul_one, Units.inv_mul_cancel_left, AlgEquiv.symm_apply_apply]
      right_inv y := by simp only [_root_.mul_assoc, Units.mul_inv, _root_.mul_one, Units.mul_inv_cancel_left, AlgEquiv.apply_symm_apply] }
  have val : ∀ x, Ψ x = U.val * Ψ₀ x * U⁻¹.val := fun _ => rfl
  clear_value Ψ
  have mul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y := fun x y => by
    simp only [val, map_mul, _root_.mul_assoc, Units.inv_mul_cancel_left]
  have tr : ∀ x, (Ψ x).trace = LinearMap.trace _ _ x := fun x => by rw [val, trace_units_conj, tr₀]
  have one : ∀ v, cpt T (e v) = 1 ↔ S.point v = 1 := fun v => by
    have z : S.point 0 = 1 := left_eq_mul.1 ((congrArg S.point (add_zero 0)).symm.trans (S.point_add 0 0))
    have z' : cpt T (e 0) = 1 := (VersalFamily.TateModuleCoords.cpt_eq_one T _).2 fun i => by simp
    rw [← z, ← z']
    refine ⟨fun p => Over.OverMorphism.ext ?_, fun p => h.hom_ext ?_⟩
    · rw [← cancel_epi (sp κ), ← he, ← he, p]
    · rw [he, he, p]
  have gal : ∀ (σ : {σ // Fix k' σ}) (s : GaloisGroup K), (∀ a, σ.1 (κ a) = κ (s a)) → Ψ (ρ s) = toQ (r σ) := fun σ s c => by
    have sq : sp κ ≫ (MainClauses.AbelianCuspForms.specAut s).left = sp (σ.1 : ℂ →+* ℂ) ≫ sp κ := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      exact (c a).symm
    have := intertwine hL (fun v w => (inj v w).1) (fun j => ex σ.1 _ (fix σ.2) (pow_pos (Fact.out : ℓ.Prime).pos j)) (hr σ)
      (Ψ₀ (ρ s)) (fun a => ?_) fun a a' j p => cj σ.1 _ _ (fix σ.2) ?_
    · rw [val, hU, ← this, ← hU, Units.mul_inv_cancel_right]
    · obtain ⟨v, hv⟩ := e.surjective fun i => (a i : ℚ_[ℓ])
      have p : S.point v = 1 := (one v).1 ((VersalFamily.TateModuleCoords.cpt_eq_one T _).2 fun i => by rw [hv]; exact Padic.norm_int_le_one _)
      rw [← hv, app, ← VersalFamily.TateModuleCoords.cpt_eq_one T, one, S.galois, p, MonObj.comp_one]
    · obtain ⟨v, hv⟩ := e.surjective fun i => (a i : ℚ_[ℓ]) / ℓ ^ j
      rw [← hT, ← hT, ← (VersalFamily.TateModuleCoords.cpt_eq_iff T _ _).2 p, ← hv, app, he, he, S.galois, ← Category.assoc, ← sq, Category.assoc]
      rfl
  have img : Ψ '' (ρ '' H) = toQ '' Set.range r := by
    ext y
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨σ, p, c⟩ := (hH s).1 hs
      exact ⟨_, ⟨⟨σ, p⟩, rfl⟩, (gal ⟨σ, p⟩ s c).symm⟩
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      obtain ⟨s, c⟩ := down σ.1 σ.2
      exact ⟨_, ⟨s, (hH s).2 ⟨σ.1, σ.2, c⟩, rfl⟩, gal σ s c⟩
  have mem : ∀ (s : Set _) x, Ψ x ∈ Submodule.span ℚ_[ℓ] (Ψ '' s) ↔ x ∈ Submodule.span ℚ_[ℓ] s := fun s x =>
    Submodule.apply_mem_span_image_iff_mem_span (f := Ψ.toLinearMap) Ψ.injective
  refine ⟨H, ⟨fun z => ?_⟩, fun x hx p => ?_, fun v hv => ?_⟩
  · rw [z, zero_mul] at index
    exact Module.finrank_pos.ne index
  · refine Ψ.map_eq_zero_iff.1 (t.nondeg _ (by rw [← img]; exact (mem _ _).2 hx) fun y hy => ?_)
    obtain ⟨y, rfl⟩ := Ψ.surjective y
    rw [← img, mem] at hy
    rw [← mul, tr, p y hy]
  · have := t.tate (Ψ v) fun y hy => by
      obtain ⟨_, ⟨s, hs, rfl⟩, q⟩ := img.ge ⟨y, hy, rfl⟩
      rw [← q, Commute, SemiconjBy, ← mul, ← mul, (hv s hs).eq]
    rw [← mem]
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨φ, mφ, hφ⟩ := descend spread κ hb dim u T hT (pull hL hf hM)
    have d : (f.det : ℚ_[ℓ]) ≠ 0 := Int.cast_ne_zero.2 hf
    have ml : ∀ a b : Mx g ℤ, intMat ℚ_[ℓ] (a * b) = intMat ℚ_[ℓ] a * intMat ℚ_[ℓ] b := fun a b =>
      Matrix.map_mul (f := Int.castRingHom ℚ_[ℓ])
    have sm : intMat ℚ_[ℓ] (f.det • (1 : Mx g ℤ)) = (f.det : ℚ_[ℓ]) • 1 :=
      ((map_zsmul (Int.castRingHom ℚ_[ℓ]).mapMatrix _ _).trans (congrArg _ (map_one _))).trans (Int.cast_smul_eq_zsmul _ _ _).symm
    refine (Submodule.smul_mem_iff _ d).1 (Submodule.subset_span
      ⟨Ψ₀.symm (intMat ℚ_[ℓ] (f.adjugate * M * f)), ⟨φ, mφ, fun a y hy => ?_⟩, ?_⟩)
    · obtain ⟨m, hm⟩ := (S.range _).1 ⟨a, rfl⟩
      have := hφ (e a) y (ℓ ^ m) (pow_pos (Fact.out : ℓ.Prime).pos m) (torsion h' hy hm) <| by
        refine h'.isPullback.hom_ext ?_ ?_
        · rw [Category.assoc, he, Category.assoc, hy]
        · rw [Category.assoc, hb.isPullback.w, ← Category.assoc, Over.w, Category.assoc, Over.w]
          exact (Spec.map_comp (CommRingCat.ofHom κ) (CommRingCat.ofHom (algebraMap ℂ ℂ))).symm.trans
            (Spec.map_comp (CommRingCat.ofHom (algebraMap (AlgebraicClosure K) (AlgebraicClosure K))) (CommRingCat.ofHom κ))
      rw [← cancel_epi (sp κ), ← he, ← app, AlgEquiv.apply_symm_apply, ← Category.assoc, ← this, Category.assoc]
    · rw [val, AlgEquiv.apply_symm_apply, ml, ml, ← hU, ← _root_.mul_assoc, Units.mul_inv_cancel_right, ← _root_.mul_assoc, hU, ← ml,
        mul_adjugate, sm, smul_mul_assoc, _root_.one_mul]

end AbelianMotives.ClassicalResults₂.FaltingsTheorems
