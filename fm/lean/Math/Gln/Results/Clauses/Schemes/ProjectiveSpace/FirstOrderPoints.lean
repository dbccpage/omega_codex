import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow.Match

theorem lift_unique {W Z X Y : Scheme.{0}} (i : W ⟶ Z) (hi : Function.Surjective i) (f : X ⟶ Y) [Etale f] {g g' : Z ⟶ X}
    (h : i ≫ g = i ≫ g') (h' : g ≫ f = g' ≫ f) : g = g' := by
  have range : Set.range (pullback.lift g g' h') ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hi z
    have e : (i ≫ g) ≫ pullback.diagonal f = i ≫ pullback.lift g g' h' := by
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd, h]
    exact ⟨(i ≫ g) w, by rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]⟩
  have e := IsOpenImmersion.lift_fac (pullback.diagonal f) _ range
  have e1 := e =≫ pullback.fst f f
  have e2 := e =≫ pullback.snd f f
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id, pullback.lift_fst, pullback.lift_snd] at e1 e2
  exact e1.symm.trans e2

theorem ring_lift {A B κ : Type} [CommRing A] [CommRing B] [CommRing κ] (p : A →+* κ) (hp : Function.Surjective p)
    (nil : IsNilpotent (RingHom.ker p)) (α : A →+* B) (hα : α.Etale) (β : B →+* κ) (h : β.comp α = p) :
    ∃ γ : B →+* A, γ.comp α = RingHom.id A ∧ p.comp γ = β := by
  algebraize [α, p]
  let β' : B →ₐ[A] κ := { β with commutes' := fun r => RingHom.congr_fun h r }
  let γ := Algebra.FormallySmooth.liftOfSurjective β' (Algebra.ofId A κ) hp nil
  exact ⟨γ.toRingHom, RingHom.ext fun r => γ.commutes r,
    RingHom.ext fun b => Algebra.FormallySmooth.liftOfSurjective_apply β' (Algebra.ofId A κ) hp nil b⟩

theorem lift_exists {A κ : Type} [CommRing A] [Field κ] (p : A →+* κ) (hp : Function.Surjective p) (nil : IsNilpotent (RingHom.ker p))
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] (z : Sp κ ⟶ X) (u : Sp A ⟶ Y) (h : z ≫ f = spectrumMap₂ p ≫ u) :
    ∃ v : Sp A ⟶ X, spectrumMap₂ p ≫ v = z ∧ v ≫ f = u := by
  let s : Spec (.of κ) ⟶ pullback f u := pullback.lift z (spectrumMap₂ p) h
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := (pullback f u).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (s default)) isOpen_univ
  have hU : IsAffineOpen U := hU
  have range : Set.range s ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨w, rfl⟩
    rw [hU.range_fromSpec, Subsingleton.elim w default]
    exact hx
  obtain ⟨β, hβ⟩ := Spec.map_surjective (IsOpenImmersion.lift _ s range)
  obtain ⟨α, hα⟩ := Spec.map_surjective (R := .of A) (hU.fromSpec ≫ pullback.snd f u)
  have hs : Spec.map β ≫ hU.fromSpec = s := by rw [hβ, IsOpenImmersion.lift_fac]
  have et : Etale (Spec.map α) := by rw [hα]; infer_instance
  have e : α ≫ β = CommRingCat.ofHom p := by
    apply Spec.map_injective
    rw [Spec.map_comp, hα, ← Category.assoc, hs]
    exact pullback.lift_snd _ _ _
  obtain ⟨γ, h1, h2⟩ := ring_lift p hp nil α.hom (HasRingHomProperty.Spec_iff.mp et) β.hom (congrArg CommRingCat.Hom.hom e)
  let γ' : Γ(pullback f u, U) ⟶ .of A := CommRingCat.ofHom γ
  have h1' : α ≫ γ' = 𝟙 _ := CommRingCat.hom_ext h1
  have h2' : γ' ≫ CommRingCat.ofHom p = β := CommRingCat.hom_ext h2
  refine ⟨Spec.map γ' ≫ hU.fromSpec ≫ pullback.fst f u, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom p) ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp, h2', ← Category.assoc, hs]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc hU.fromSpec, ← hα, ← Category.assoc, ← Spec.map_comp, h1',
      Spec.map_id, Category.id_comp]

section

variable (κ : Type) [Field κ] (W : Type) [AddCommGroup W] [Module κ W] [Module κᵐᵒᵖ W] [IsCentralScalar κ W]

abbrev red : TrivSqZeroExt κ W →+* κ := (TrivSqZeroExt.fstHom κ κ W).toRingHom

theorem red_surjective : Function.Surjective (red κ W) := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩

theorem red_nil : IsNilpotent (RingHom.ker (red κ W)) := ⟨2, TrivSqZeroExt.kerIdeal_sq κ W⟩

theorem spm_red_surjective : Function.Surjective (spectrumMap₂ (red κ W)) := by
  intro x
  have e := range_comap_of_surjective _ (red κ W) (red_surjective κ W)
  have m : (x : PrimeSpectrum (TrivSqZeroExt κ W)) ∈ Set.range (PrimeSpectrum.comap (red κ W)) := by
    rw [e]
    intro y hy
    have hy' : y.fst = 0 := hy
    have : IsNilpotent y := TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.mpr (hy' ▸ IsNilpotent.zero)
    obtain ⟨n, hn⟩ := this
    exact x.isPrime.mem_of_pow_mem n (hn ▸ zero_mem _)
  exact m

variable {κ W} {d : ℕ}

def pr (x : κ) (w : W) : TrivSqZeroExt κ W := (x, w)

theorem coords (y : Sp (TrivSqZeroExt κ W) ⟶ Space κ d) (a : Fin (d + 1) → κ) (h : HasCoords (B := .of κ) (spectrumMap₂ (red κ W) ≫ y) a) :
    ∃ v : Fin (d + 1) → W, HasCoords (B := .of (TrivSqZeroExt κ W)) y fun l => pr (a l) (v l) := by
  obtain ⟨i, hi⟩ := HomogeneousCoordinates.exists_chart ((spectrumMap₂ (red κ W) ≫ y) (default : Spec (.of κ)))
  obtain ⟨c, hc⟩ := HomogeneousCoordinates.coords_of_chart (B := .of (TrivSqZeroExt κ W)) y i fun x => by
    obtain ⟨w, rfl⟩ := spm_red_surjective κ W x
    rw [Subsingleton.elim (α := Spec (.of κ)) w default, ← Scheme.Hom.comp_apply]
    exact hi
  obtain ⟨u, hu, e⟩ := (hc.comp (CommRingCat.ofHom (red κ W))).exists_unit h
  have := hc.scale (u := (TrivSqZeroExt.inl u : TrivSqZeroExt κ W)) (TrivSqZeroExt.isUnit_inl_iff.mpr hu)
  refine ⟨fun l => TrivSqZeroExt.snd (TrivSqZeroExt.inl u * c l : TrivSqZeroExt κ W), ?_⟩
  have e' : (fun l => pr (a l) (TrivSqZeroExt.snd (TrivSqZeroExt.inl u * c l : TrivSqZeroExt κ W))) =
      fun l => (TrivSqZeroExt.inl u * c l : TrivSqZeroExt κ W) := funext fun l => TrivSqZeroExt.ext (e l) rfl
  rw [e']
  exact this

end

theorem exists_linear (maps : St_maps) {κ : Type} [Field κ] {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) κ) (M' : Matrix (Fin (d + 1)) (Fin (d + 1)) κ)
    (h : M' * M = 1) : ∃ g : Space κ d ⟶ Space κ d, IsLinearBy M (𝟙 _) g := by
  obtain ⟨U, k, -, hU, top⟩ := (maps κ).1 _ d d M (𝟙 (Space κ d))
  refine (top (top_le_iff.mp fun x _ => ?_)).imp fun _ e => e.1
  let s : Sp ((Space κ d).residueField x) ⟶ Space κ d := (Space κ d).fromSpecResidueField x
  obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base (B := .of ((Space κ d).residueField x)) (s ≫ 𝟙 _ ≫ Space.π κ d)
  obtain ⟨a, ha⟩ := exists_coords_field (s ≫ 𝟙 _)
  refine (hU _ ρ s a hρ ha).mpr (fun e => ?_) ⟨default, (Space κ d).fromSpecResidueField_apply x _⟩
  obtain ⟨i, hi⟩ := ha.unit
  have : a = 0 := by
    rw [← Matrix.one_mulVec a, ← Matrix.map_one ρ (map_zero _) (map_one _), ← h, Matrix.map_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  exact hi.ne_zero (congrFun this i)

theorem comp_eq_id {κ : Type} [Field κ] {d : ℕ} {M M' : Matrix (Fin (d + 1)) (Fin (d + 1)) κ} (h : M' * M = 1) {g g' : Space κ d ⟶ Space κ d}
    (hg : IsLinearBy M (𝟙 _) g) (hg' : IsLinearBy M' (𝟙 _) g') : g ≫ g' = 𝟙 _ := by
  have := Space.isProper κ d
  have := ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.integral_proj κ d
  have base : (g ≫ g') ≫ Space.π κ d = 𝟙 _ ≫ Space.π κ d := by rw [Category.assoc, hg'.1, Category.id_comp, hg.1, Category.id_comp]
  refine ext_of_fromSpecResidueField_eq _ _ (Space.π κ d) Set.univ dense_univ (fun x _ => ?_) base
  let s : Sp ((Space κ d).residueField x) ⟶ Space κ d := (Space κ d).fromSpecResidueField x
  obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base (B := .of ((Space κ d).residueField x)) (s ≫ 𝟙 _ ≫ Space.π κ d)
  obtain ⟨a, ha⟩ := exists_coords_field (s ≫ 𝟙 _)
  have h1 := hg.2 _ ρ s a hρ ha
  have h2 := hg'.2 _ ρ (s ≫ g) _ (by rw [Category.id_comp, Category.assoc, hg.1]; exact hρ) (by rw [Category.comp_id]; exact h1)
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one ρ (map_zero _) (map_one _), Matrix.one_mulVec, Category.assoc] at h2
  exact h2.ext ha (by rw [Category.assoc, base, Category.assoc])

theorem exists_matrix {κ : Type} [Field κ] {n : ℕ} (N : Matrix (Fin n) (Fin n) κ) (a a' : Fin n → κ) {i j : Fin n} (hi : a i ≠ 0) (hj : a' j ≠ 0)
    (h : ∀ v, (∃ t : κ, N *ᵥ v = t • a') ↔ ∃ t : κ, v = t • a) :
    ∃ M M' : Matrix (Fin n) (Fin n) κ, M' * M = 1 ∧ M * M' = 1 ∧ M *ᵥ a = a' ∧ ∀ v, ∃ t : κ, M *ᵥ v = N *ᵥ v + t • a' := by
  obtain ⟨c, hc⟩ := (h a).mpr ⟨1, (one_smul _ _).symm⟩
  let M := N + vecMulVec a' (Pi.single i ((1 - c) / a i))
  have hM (v : Fin n → κ) : M *ᵥ v = N *ᵥ v + ((1 - c) / a i * v i) • a' := by
    rw [Matrix.add_mulVec]
    congr 1
    funext l
    simp [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.single_apply, mul_comm, mul_left_comm]
  have ha : M *ᵥ a = a' := by rw [hM, hc, div_mul_cancel₀ _ hi, ← add_smul, add_sub_cancel, one_smul]
  have inj : Function.Injective M.mulVec := by
    refine (injective_iff_map_eq_zero M.mulVecLin).mpr fun v hv => ?_
    have hv' : M *ᵥ v = 0 := hv
    obtain ⟨t, rfl⟩ := (h v).mp ⟨-((1 - c) / a i * v i), by rw [neg_smul, eq_neg_iff_add_eq_zero, ← hM, hv']⟩
    rw [Matrix.mulVec_smul, ha] at hv'
    have : t = 0 := (mul_eq_zero.mp (congrFun hv' j)).resolve_right hj
    rw [this, zero_smul]
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp inj
  exact ⟨M, ↑u⁻¹, hu ▸ u.inv_mul, hu ▸ u.mul_inv, ha, fun v => ⟨_, hM v⟩⟩

end MainClauses.ArithmeticGeometry.Chow.Match
