import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ArchimedeanWeights.StandardModule
import Gln.Results.AllFields.ArchimedeanWeights.LieDerivatives
import Gln.Results.AllFields.RestrictedTensorProducts.LocalGroups
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.TemperedBounds
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Main

set_option autoImplicit false

open NumberField Matrix Complex NumberField.InfinitePlace.Completion
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie infinitePlaceEmbedding InfAt SmoothAt)
open AutomorphicRepresentation (Rep UnitaryMatrices rt AtInf)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open Eigen (casimirValue value_le)

namespace Place
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {π : Rep F n} {ψ : G F n → ℂ} {τ : F →+* ℂ} {w : InfinitePlace F} {l : Multiset ℂ}

theorem smoothAt (B : Basic F n) (m : ψ ∈ π.V) : AtInf fun _ _ j => SmoothAt j ψ := fun w =>
  have s := ((B.smooth ψ).1.1 (π.aut ψ m).toSmFin).1
  ⟨fun e => (((B.place w).1 e).2.2.2.2 ψ s).1, fun e c => (((B.place w).2 e c).2.2.2.2 ψ s).1⟩

theorem inf_of (B : Basic F n) (u : AuxiliaryRepCondition π) {a b l s} (r : π.RecAt τ a) (wt : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s) (m : ψ ∈ π.V) :
    RamanujanSelberg.HasInfinitesimalCharacter τ ψ (Finset.univ.val.map fun i => s i + l i / 2) := by
  have k {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* G F n} (h : π.InfAt j (Finset.univ.val.map fun i => s i + l i / 2)) (sm : SmoothAt j ψ) :
      InfAt j ψ (Finset.univ.val.map fun i => s i + l i / 2) := ⟨by simp, sm, fun x g => by
    have := h x ψ m
    rw [u.1.2.1, Submodule.mem_bot, sub_eq_zero] at this
    exact congrFun this g⟩
  have h := infLink F n π τ a b l s r wt
  exact ⟨fun e => k (h.1 e) ((smoothAt B m _).1 e), fun e c x => k (h.2 e c x) ((smoothAt B m _).2 e c)⟩

theorem inf_real (h : InfinitePlace.mk τ = w) (e : w.Completion ≃+* ℝ) : RamanujanSelberg.HasInfinitesimalCharacter τ ψ l ↔ InfAt (infinitePlaceEmbedding w e) ψ l := by
  subst h
  exact ⟨fun h => h.1 e, fun h => ⟨fun e' => RamanujanSelberg.AdelicModelIsomorphism.real_unique e e' ▸ h,
    fun e' => (AutomorphicRepComparison.TemperedInfinitePlace.no_C (InfinitePlace.not_isComplex_iff_isReal.1 fun c => AutomorphicRepComparison.TemperedInfinitePlace.no_R c e) e').elim⟩⟩

theorem inf_complex (h : InfinitePlace.mk τ = w) (e : w.Completion ≃+* ℂ) (c : Continuous e) (x : ∀ y : F, e (algebraMap F _ y) = τ y) :
    RamanujanSelberg.HasInfinitesimalCharacter τ ψ l ↔ InfAt (infinitePlaceEmbedding w e) ψ l := by
  subst h
  exact ⟨fun h => h.2 e c x, fun h => ⟨fun e' => (AutomorphicRepComparison.TemperedInfinitePlace.no_C (InfinitePlace.not_isComplex_iff_isReal.1 fun c => AutomorphicRepComparison.TemperedInfinitePlace.no_R c e') e).elim,
    fun e' c' x' => RamanujanSelberg.AdelicModelIsomorphism.complex_unique _ e e' c c' (fun y => (x y).trans (x' y).symm) ▸ h⟩⟩

theorem inf_unique {l' : Multiset ℂ} (ne : ψ ≠ 0) (h : RamanujanSelberg.HasInfinitesimalCharacter τ ψ l) (h' : RamanujanSelberg.HasInfinitesimalCharacter τ ψ l') : l = l' := by
  obtain ⟨⟨e⟩⟩ | ⟨e, c, x⟩ := exists_iso τ
  · exact infAt_unique ne (h.1 e) (h'.1 e)
  · exact infAt_unique ne (h.2 e c x) (h'.2 e c x)

theorem selberg : GeneralLinearForms.Main.SelbergConj F := ((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).1.fields F).ramanujan.2

theorem selberg_real (pos : 0 < n) (cu : RamanujanSelberg.IsCuspForm ψ) (h : InfinitePlace.mk τ = w) (e : w.Completion ≃+* ℝ) (i : RamanujanSelberg.HasInfinitesimalCharacter τ ψ l) (f : GeneralLinearForms.SatakeSystemBackground.IsSpecialOrthogonalInvariant (infinitePlaceEmbedding w e) ψ) :
    ∀ z ∈ l, z.re = 0 := by
  subst h
  exact selberg τ ⟨n, pos, ψ, cu⟩ l i (.inl ⟨InfinitePlace.isReal_mk_iff.1 (InfinitePlace.not_isComplex_iff_isReal.1 fun c => AutomorphicRepComparison.TemperedInfinitePlace.no_R c e),
    fun e' => RamanujanSelberg.AdelicModelIsomorphism.real_unique e e' ▸ f⟩)

theorem selberg_complex (pos : 0 < n) (cu : RamanujanSelberg.IsCuspForm ψ) (h : InfinitePlace.mk τ = w) (e : w.Completion ≃+* ℂ) (c : Continuous e) (x : ∀ y : F, e (algebraMap F _ y) = τ y)
    (i : RamanujanSelberg.HasInfinitesimalCharacter τ ψ l) (f : ∀ κ ∈ UnitaryMatrices n ℂ, ∀ g, ψ (g * infinitePlaceEmbedding w e κ) = ψ g) : ∀ z ∈ l, z.re = 0 := by
  subst h
  exact selberg τ ⟨n, pos, ψ, cu⟩ l i (.inr ⟨fun r => AutomorphicRepComparison.TemperedInfinitePlace.no_C (InfinitePlace.isReal_mk_iff.2 r) e, fun e' c' x' o a =>
    RamanujanSelberg.AdelicModelIsomorphism.complex_unique _ e e' c c' (fun y => (x y).trans (x' y).symm) ▸ f o (mem_unitaryGroup_iff.2 a)⟩)

theorem infRe (w : RealPlace F) : RamanujanSelberg.HasInfinitesimalCharacter w.1.embedding ψ l ↔ InfAt (realPlaceEmbedding₂ w) ψ l := inf_real w.1.mk_embedding _
theorem infCo (w : ComplexPlace F) : RamanujanSelberg.HasInfinitesimalCharacter w.1.embedding ψ l ↔ InfAt (complexPlaceAdelicEmbedding w) ψ l := inf_complex w.1.mk_embedding _ (AutomorphicRepComparison.TemperedInfinitePlace.cont_r w.2) (extends_embedding w)

theorem conjugate_data (w : ComplexPlace F) : InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding) = w.1 ∧
    Continuous ((ringEquivComplexOfIsComplex w.2).trans starRingAut) ∧
    ∀ y : F, (ringEquivComplexOfIsComplex w.2).trans starRingAut (algebraMap F _ y) = ComplexEmbedding.conjugate w.1.embedding y :=
  ⟨(InfinitePlace.mk_conjugate_eq _).trans w.1.mk_embedding, continuous_conj.comp (AutomorphicRepComparison.TemperedInfinitePlace.cont_r w.2), fun y => congrArg (starRingEnd ℂ) (extends_embedding w y)⟩

theorem laplacianCo (w : ComplexPlace F) {l' : Multiset ℂ} (i : RamanujanSelberg.HasInfinitesimalCharacter w.1.embedding ψ l) (i' : RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.1.embedding) ψ l') :
    laplacian (complexPlaceAdelicEmbedding w) ψ = (-(casimirValue n l + casimirValue n l')) • ψ :=
  have d := conjugate_data w
  laplacian_complex (FlathDecomposition.Groups.lie_conj w.1 _) ((infCo w).1 i) ((inf_complex d.1 _ d.2.1 d.2.2).1 i')

theorem selbergCo (pos : 0 < n) (cu : RamanujanSelberg.IsCuspForm ψ) (w : ComplexPlace F) (f : FixedCo ψ w) : (RamanujanSelberg.HasInfinitesimalCharacter w.1.embedding ψ l → ∀ z ∈ l, z.re = 0) ∧
    (RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.1.embedding) ψ l → ∀ z ∈ l, z.re = 0) :=
  have d := conjugate_data w
  ⟨fun i => selberg_complex pos cu w.1.mk_embedding _ (AutomorphicRepComparison.TemperedInfinitePlace.cont_r w.2) (extends_embedding w) i f, fun i => selberg_complex pos cu d.1 _ d.2.1 d.2.2 i fun κ m g =>
    (congrArg (fun x => ψ (g * x)) (RamanujanSelberg.AdelicModelIsomorphism.jInf_conj w.1 _ κ)).trans (f _ (FlathDecomposition.Groups.map_mem (starRingEnd ℂ) (fun _ => rfl) m) g)⟩

theorem exponents (B : Basic F n) (u : AuxiliaryRepCondition π) (τ : F →+* ℂ) : ∃ L : Multiset ℂ, (∀ ψ ∈ π.V, RamanujanSelberg.HasInfinitesimalCharacter τ ψ L) ∧ (∀ z ∈ L, ∃ m : ℤ, 2 * z.re = m) ∧
    (Flat π → L = Multiset.replicate n 0) := by
  obtain ⟨⟨a, r⟩, p⟩ := pure u τ
  obtain ⟨b, l, s, wt, re⟩ := p a r
  refine ⟨_, fun ψ => inf_of B u r wt, fun z m => ?_, fun f => Multiset.eq_replicate.2 ⟨by simp, fun z m => ?_⟩⟩ <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
  · refine ⟨l i, ?_⟩
    rw [add_re, re, div_ofNat_re, intCast_re]
    ring
  · obtain ⟨p, q⟩ := flat_data wt (f τ a r) i
    simp [p, q]

theorem flat_of (B : Basic F n) (u : AuxiliaryRepCondition π) (m : ψ ∈ π.V) (ne : ψ ≠ 0) (h : ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ ψ (Multiset.replicate n 0)) : Flat π := fun τ a r x z e => by
  obtain ⟨b, l, s, wt, re⟩ := (pure u τ).2 a r
  refine b.ext fun i => ?_
  have o : s i + l i / 2 = 0 := Multiset.eq_of_mem_replicate (inf_unique ne (inf_of B u r wt m) (h τ) ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have p : l i = 0 := by
    have := congrArg Complex.re o
    rw [add_re, re, div_ofNat_re, intCast_re, zero_re] at this
    exact Int.cast_eq_zero.1 (by linarith : (l i : ℝ) = 0)
  have q : s i = 0 := by simpa [p] using o
  rw [wt.1 x z i e, p, q]
  simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]

end Place
open Place

theorem s_bounds (b : St_basic) (s : St_spectral) : St_bounds := by
  intro F _ _ n pos π u
  have B := b F n pos
  obtain ⟨η, -, me⟩ := (s F n pos).member π u
  choose L inf half fl using exponents B u
  have re (w : RealPlace F) (ψ) (m : ψ ∈ π.V) := laplacian_real ((infRe w).1 (inf _ ψ m))
  have co (w : ComplexPlace F) (ψ) (m : ψ ∈ π.V) := laplacianCo w (inf _ ψ m) (inf _ ψ m)
  refine ⟨⟨fun w => if w.IsReal then -(1 / 2) * casimirValue n (L w.embedding) else
      -(casimirValue n (L w.embedding) + casimirValue n (L (ComplexEmbedding.conjugate w.embedding))), fun ψ m => ⟨fun w => ?_, fun w => ?_⟩⟩,
    ⟨fun f τ ψ m => fl τ f ▸ inf τ ψ m, fun h => ?_⟩, fun ψ m ne => ⟨fun τ l i => inf_unique ne (inf τ ψ m) i ▸ half τ, fun τ l l' => inf_unique ne, fun w f => ?_, fun w f => ?_⟩⟩
  · rw [re w ψ m]
    exact congrArg (· • ψ) (ite_eq_left w.2).symm
  · rw [co w ψ m]
    exact congrArg (· • ψ) (ite_eq_right (InfinitePlace.not_isReal_iff_isComplex.2 w.2)).symm
  · obtain ⟨ψ, m, ne⟩ := SetLike.exists_of_lt π.irr.2.2.1
    exact flat_of B u m (fun z => ne (z ▸ π.W.zero_mem)) fun τ => h τ ψ m
  · have k (l) (i : InfAt (realPlaceEmbedding₂ w) ψ l) := selberg_real pos ((me ψ m).2.2 ne).1 w.1.mk_embedding _ ((infRe w).2 i) f
    refine ⟨k, fun c e => ?_⟩
    obtain ⟨x, le, eq⟩ := value_le n (k _ ((infRe w).1 (inf _ ψ m)))
    obtain rfl : c = (x / 2 : ℝ) := by
      rw [← smul_left_injective ℂ ne ((re w ψ m).symm.trans e), eq]
      push_cast
      ring
    exact ⟨ofReal_im _, by rw [ofReal_re]; linarith⟩
  · have k (l) := selbergCo (l := l) pos ((me ψ m).2.2 ne).1 w f
    refine ⟨fun l i => (k l).1 ((infCo w).2 i), fun c e => ?_⟩
    obtain ⟨x, le, eq⟩ := value_le n ((k _).1 (inf _ ψ m))
    obtain ⟨x', le', eq'⟩ := value_le n ((k _).2 (inf _ ψ m))
    obtain rfl : c = (x + x' : ℝ) := by
      rw [← smul_left_injective ℂ ne ((co w ψ m).symm.trans e), eq, eq']
      push_cast
      ring
    exact ⟨ofReal_im _, by rw [ofReal_re]; linarith⟩

end MainClauses.ArithmeticGeometry.Congruence
