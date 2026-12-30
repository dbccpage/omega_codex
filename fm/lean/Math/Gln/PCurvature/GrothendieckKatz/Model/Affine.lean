import Gln.PCurvature.GrothendieckKatz.Model.FractionField
import Gln.PCurvature.GrothendieckKatz.Model.Coordinates

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

namespace Affine

variable {k S L ι : Type} [Field k] [CommRing S] [Algebra k S] [Field L] [Algebra k L]

theorem injective_liftBaseChange_map {R : Type} [CommRing R] [Algebra R k] [Algebra R S]
    [Algebra R L] [IsScalarTower R k S] [IsScalarTower R k L] (B : Subalgebra R S)
    (φ : S →ₐ[k] L) (hφ : Function.Injective φ)
    (hB : Function.Injective (B.val.toLinearMap.liftBaseChange k)) :
    Function.Injective ((B.map (φ.restrictScalars R)).val.toLinearMap.liftBaseChange k) := by
  let e := (B.equivMapOfInjective (φ.restrictScalars R) hφ).toLinearEquiv.lTensor k
  have h : ((B.map (φ.restrictScalars R)).val.toLinearMap.liftBaseChange k).restrictScalars R ∘ₗ
      e.toLinearMap = (φ.toLinearMap ∘ₗ B.val.toLinearMap.liftBaseChange k).restrictScalars R :=
    TensorProduct.ext' fun c b => (map_smul φ c b.1).symm
  exact Function.Injective.of_comp_right (g := e) (fun x y hxy =>
    hB (hφ ((LinearMap.congr_fun h x).symm.trans (hxy.trans (LinearMap.congr_fun h y)))))
    e.surjective

variable [Algebra S L]

theorem iterate_of_extends {D : Derivation k S S} {D' : Derivation k L L} (hD : Extends D D')
    (m : ℕ) (z : S) : D'^[m] (algebraMap S L z) = algebraMap S L (D^[m] z) :=
  (Function.Semiconj.iterate_right (f := algebraMap S L) (fun z => (hD z).symm) m z).symm

theorem iterMatrix_of_extends [Fintype ι] [DecidableEq ι] {D : Derivation k S S}
    {D' : Derivation k L L} (hD : Extends D D') (N : Matrix ι ι S) (m : ℕ) :
    iterMatrix D' (N.map (algebraMap S L)) m = (iterMatrix D N m).map (algebraMap S L) := by
  induction m with
  | zero => simp [iterMatrix]
  | succ m ih =>
    ext i j
    simp [iterMatrix, ih, Matrix.mul_apply, hD _]

theorem extends_of_isFractionRing [IsFractionRing S L] {M : Type} [Field M] [Algebra k M]
    [Algebra S M] [Algebra L M] [IsScalarTower S L M] {D : Derivation k S S} {D' : Derivation k L L}
    {D'' : Derivation k M M} (h' : Extends D D') (h'' : Extends D D'') : Extends D' D'' := by
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) z
  simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀,
    ← IsScalarTower.algebraMap_apply, h' _, h'' _]

variable [IsScalarTower k S L]

theorem derivation_mem_range (𝓜 : Model k S) {D' : Derivation k L L}
    (h : Set.MapsTo D' (algebraMap S L '' 𝓜.B) (algebraMap S L '' 𝓜.B)) (a : S) :
    D' (algebraMap S L a) ∈ (algebraMap S L).range := by
  have hadjoin (z : S) (hz : z ∈ Algebra.adjoin k (𝓜.B : Set S)) :
      D' (algebraMap S L z) ∈ (algebraMap S L).range := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact Set.image_subset_range _ _ (h ⟨z, hz, rfl⟩)
    | algebraMap c => exact ⟨0, by simp [← IsScalarTower.algebraMap_apply]⟩
    | add y z _ _ hy hz => simpa only [map_add] using add_mem hy hz
    | mul y z _ _ hy hz =>
      rw [map_mul, Derivation.leibniz]
      exact add_mem (mul_mem (RingHom.mem_range_self _ y) hz)
        (mul_mem (RingHom.mem_range_self _ z) hy)
  obtain ⟨_, hs, ⟨s, rfl⟩, hsa⟩ := 𝓜.fraction a
  obtain ⟨u, hu⟩ := hadjoin _ hsa
  obtain ⟨v, hv⟩ := hadjoin _ hs
  refine ⟨(s⁻¹ : Sˣ) * (u - a * v), (s.isUnit.map (algebraMap S L)).mul_left_cancel ?_⟩
  rw [← map_mul, Units.mul_inv_cancel_left]
  simp only [map_sub, map_mul, hu, hv, Derivation.leibniz, smul_eq_mul, add_sub_cancel_right]

variable [IsFractionRing S L]

theorem exists_restriction (𝓜 : Model k S) {D' : Derivation k L L}
    (h : Set.MapsTo D' (algebraMap S L '' 𝓜.B) (algebraMap S L '' 𝓜.B)) :
    ∃ D : Derivation k S S, Extends D D' ∧ Set.MapsTo D 𝓜.B 𝓜.B := by
  choose δ hδ using fun a => RingHom.mem_range.1 (derivation_mem_range 𝓜 h a)
  have hi := IsFractionRing.injective S L
  let D : S →ₗ[k] S :=
    { toFun := δ
      map_add' a b := hi (by simp [hδ])
      map_smul' c a := hi (by simp [hδ, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]) }
  refine ⟨Derivation.mk' D fun a b => hi (by simp [D, hδ]), fun z => (hδ z).symm, fun z hz => ?_⟩
  have hmem := h ⟨z, hz, rfl⟩
  rwa [← hδ, hi.mem_set_image] at hmem

variable (L) in
theorem exists_model (𝓜 : Model k S) : ∃ 𝓝 : Model k L, (𝓝.B : Set L) = algebraMap S L '' 𝓜.B := by
  let φ := IsScalarTower.toAlgHom k S L
  have hφ : Function.Injective φ := IsFractionRing.injective S L
  have hmem (z : S) (hz : z ∈ Algebra.adjoin k (𝓜.B : Set S)) :
      algebraMap S L z ∈ Algebra.adjoin k (φ '' 𝓜.B) := by
    rw [← AlgHom.map_adjoin]
    exact ⟨z, hz, rfl⟩
  have := 𝓜.smooth
  refine ⟨⟨𝓜.R, 𝓜.B.map (φ.restrictScalars 𝓜.R), 𝓜.fg,
    .of_equiv (𝓜.B.equivMapOfInjective (φ.restrictScalars 𝓜.R) hφ),
    injective_liftBaseChange_map 𝓜.B φ hφ 𝓜.injective, fun z => ?_⟩, rfl⟩
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors S) z
  obtain ⟨s, hs, hsu, hsa⟩ := 𝓜.fraction a
  obtain ⟨t, ht, htu, htb⟩ := 𝓜.fraction b
  have h : algebraMap S L (s * (t * b)) * z = algebraMap S L (t * (s * a)) := by
    simp only [map_mul]
    linear_combination algebraMap S L s * algebraMap S L t * hz
  refine ⟨_, hmem _ (mul_mem hs htb), ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact (hsu.map _).mul ((htu.map _).mul (IsLocalization.map_units L b))
  · rw [h]
    exact hmem _ (mul_mem ht hsa)

variable [Fintype ι] [DecidableEq ι] {A : Derivation k S S → Matrix ι ι S}
  {A' : Derivation k L L → Matrix ι ι L}

theorem pCurvatureMem_image (hA' : ∀ D D', Extends D D' → A' D' = (A D).map (algebraMap S L))
    (𝓜 : Model k S) {p : ℕ} (h : PCurvatureMem A {0} 𝓜.B p) :
    PCurvatureMem A' {0} (algebraMap S L '' 𝓜.B) p := by
  intro D' E' hD' hE' hpow
  obtain ⟨D, hD, hDB⟩ := exists_restriction 𝓜 hD'
  obtain ⟨E, hE, hEB⟩ := exists_restriction 𝓜 hE'
  obtain ⟨_, rfl, hN⟩ := h D E hDB hEB fun f hf => by
    obtain ⟨_, ⟨b, hb, rfl⟩, e⟩ := hpow _ ⟨f, hf, rfl⟩
    refine ⟨b, hb, IsFractionRing.injective S L ?_⟩
    rw [← iterate_of_extends hD, e, hE f, map_add, map_mul, map_natCast]
  refine ⟨0, rfl, fun i j => ?_⟩
  obtain ⟨b, hb, e⟩ := hN i j
  refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
  rw [hA' _ _ hD, hA' _ _ hE, iterMatrix_of_extends hD]
  simpa using congrArg (algebraMap S L) e

theorem matrixPCurvaturesIn_genericFibre
    (hA' : ∀ D D', Extends D D' → A' D' = (A D).map (algebraMap S L))
    (h : MatrixPCurvaturesIn A {0}) : MatrixPCurvaturesIn A' {0} := by
  obtain ⟨𝓜, hdef, p₀, h⟩ := h
  obtain ⟨𝓝, h𝓝⟩ := exists_model L 𝓜
  refine ⟨𝓝, ?_⟩
  rw [h𝓝]
  refine ⟨fun D' hD' i j => ?_, p₀, fun p hle hp => pCurvatureMem_image hA' 𝓜 (h p hle hp)⟩
  obtain ⟨D, hD, hDB⟩ := exists_restriction 𝓜 hD'
  rw [hA' _ _ hD]
  exact ⟨_, hdef D hDB i j, rfl⟩

theorem isFundamental_of_genericFibre {M : Type} [Field M] [Algebra k M] [Algebra S M] [Algebra L M]
    [IsScalarTower S L M] (hA' : ∀ D D', Extends D D' → A' D' = (A D).map (algebraMap S L))
    {Z : Matrix ι ι M} (hZ : IsFundamental A' Z) : IsFundamental A Z := by
  refine ⟨hZ.1, fun D D'' h'' => ?_⟩
  have : Algebra.FormallyEtale S L := .of_isLocalization (nonZeroDivisors S)
  obtain ⟨D', h'⟩ := exists_extension L D
  rw [hZ.2 D' D'' (extends_of_isFractionRing h' h''), hA' D D' h', Matrix.map_map,
    IsScalarTower.algebraMap_eq S L M, RingHom.coe_comp]

end Affine

variable {k S L : Type} [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
  [Algebra.Smooth k S] [Field L] [Algebra k L] [Algebra S L] [IsScalarTower k S L]
  [IsFractionRing S L] {ι : Type} [Fintype ι] [DecidableEq ι]

variable (L) in
theorem MatrixPCurvaturesIn.exists_fundamental (hG : CoordinateForm)
    {A : Derivation k S S → Matrix ι ι S} (h : MatrixPCurvaturesIn A {0}) (hA : IsConnection A) :
    ∃ Z : Matrix ι ι (AlgebraicClosure L), IsFundamental A Z := by
  have : Algebra.EssFiniteType S L := .of_isLocalization L (nonZeroDivisors S)
  have : Algebra.EssFiniteType k L := .comp k S L
  obtain ⟨A', hconn, hA'⟩ := hA.exists_genericFibre L
  obtain ⟨d, x, D, hx, hD, hpow⟩ :=
    (Affine.matrixPCurvaturesIn_genericFibre hA' h).exists_coordinates hconn
  obtain ⟨Z, hZ⟩ := hG k L ι d x D A' hx hD hconn fun i a b =>
    hpow i (Matrix.entryLinearMap L L a b) (by simp)
  exact ⟨Z, Affine.isFundamental_of_genericFibre hA' hZ⟩

end GrothendieckKatz
