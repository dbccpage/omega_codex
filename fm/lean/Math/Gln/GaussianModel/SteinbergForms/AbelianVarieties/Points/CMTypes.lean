import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InfinitePlaces

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Function Module ComplexConjugate

theorem mem_closure_of_mem_span {V E : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (f : V →+ E) {z} (h : z ∈ Submodule.span ℝ (Set.range f)) : z ∈ closure (Set.range f) := by
  induction h using Submodule.closure_induction with
  | zero => exact subset_closure ⟨0, map_zero f⟩
  | add x y _ _ a b => exact map_mem_closure₂ continuous_add a b (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨_, map_add ..⟩)
  | smul_mem r x h =>
    obtain ⟨a, rfl⟩ := h
    exact map_mem_closure (f := fun r : ℝ => r • f a) (by fun_prop) (Rat.denseRange_cast r)
      (by rintro _ ⟨q, rfl⟩; exact ⟨q • a, by simpa using map_ratCast_smul f ℚ ℝ q a⟩)

theorem exists_toComplex_comp {K : Type} [Field K] [NumberField K] (e : K →+* ℂ) : ∃ τ : K →+* Qbar, toC.comp τ = e := by
  have : Injective fun τ : K →+* Qbar => toC.comp τ := fun a b h => RingHom.ext fun x => toC.injective congr($h x)
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨this, by simp [Embeddings.card]⟩).2 e

variable [Base]

abbrev Col := InfinitePlace F × Fin n

abbrev Mats := InfinitePlace F → Mat ℂ

def embeddingQbar (w : InfinitePlace F) : M →+* Qbar := (exists_toComplex_comp (complexEmbeddingOver w)).choose

@[simp] theorem toComplex_embeddingQbar (w x) : toC (embeddingQbar w x) = complexEmbeddingOver w x := congr($((exists_toComplex_comp (complexEmbeddingOver w)).choose_spec) x)

open Classical in
def flip (s : Set Col) (c : Col) : ℂ →ₐ[ℝ] ℂ := if c ∈ s then Complex.conjAe else .id ℝ ℂ

variable {s : Set Col} {c : Col}

theorem flip_of_mem (h : c ∈ s) (z) : flip s c z = conj z := by simp [flip, h]
@[simp] theorem flip_of_notMem (h : c ∉ s) (z) : flip s c z = z := by simp [flip, h]
@[simp] theorem flip_flip (z) : flip s c (flip s c z) = z := by unfold flip; split <;> simp
@[simp] theorem norm_flip (z) : ‖flip s c z‖ = ‖z‖ := by unfold flip; split <;> simp
@[simp] theorem re_flip (z) : (flip s c z).re = z.re := by unfold flip; split <;> simp
theorem flip_conj (z) : flip s c (conj z) = conj (flip s c z) := by unfold flip; split <;> simp
@[simp] theorem flip_ofReal (r : ℝ) : flip s c r = r := (flip s c).commutes r
@[fun_prop] theorem continuous_flip : Continuous (flip s c) := (flip s c).toLinearMap.continuous_of_finiteDimensional

open Classical in
def type (s : Set Col) (c : Col) : M →+* Qbar :=
  ((embeddingQbar c.1).comp (frob ^ c.2.1 : M ≃ₐ[F] M)).comp (if c ∈ s then (IsCMField.complexConj M : M →+* M) else .id M)

theorem toComplex_complexConj (τ : M →+* Qbar) (x) : toC (τ (IsCMField.complexConj M x)) = conj (toC (τ x)) :=
  IsCMField.complexEmbedding_complexConj M (toC.comp τ) x

theorem type_empty (c : Col) (x) : type ∅ c x = embeddingQbar c.1 ((frob ^ c.2.1) x) := by simp [type]
theorem type_of_notMem (h : c ∉ s) : type s c = type ∅ c := by simp [type, h]
theorem type_of_mem (h : c ∈ s) (x) : type s c x = type ∅ c (IsCMField.complexConj M x) := by simp [type, h]

theorem toComplex_type (s c x) : toC (type s c x) = flip s c (complexEmbeddingOver c.1 ((frob ^ c.2.1) x)) := by
  by_cases h : c ∈ s
  · rw [type_of_mem h, toComplex_complexConj, type_empty, flip_of_mem h, toComplex_embeddingQbar]
  · rw [type_of_notMem h, type_empty, flip_of_notMem h, toComplex_embeddingQbar]

theorem type_bijective (s : Set Col) : Bijective (Sum.elim (type s) fun c => (type s c).comp (IsCMField.complexConj M : M →+* M)) := by
  have a : Injective (type ∅) := by
    rintro ⟨w, j⟩ ⟨w', j'⟩ h
    have e (x) : complexEmbeddingOver w ((frob ^ j.1) x) = complexEmbeddingOver w' ((frob ^ j'.1) x) := by simpa only [type_empty, toComplex_embeddingQbar] using congr(toC ($h x))
    obtain rfl : w = w' := by
      ext x
      simpa only [AlgEquiv.commutes, complexEmbeddingOver_algebraMap, norm_cmTwist, InfinitePlace.norm_embedding_eq] using congr(‖$(e (algebraMap F M x))‖)
    have : frob ^ j.1 = frob ^ j'.1 := AlgEquiv.ext fun x => (complexEmbeddingOver w).injective (e x)
    exact congrArg _ (Fin.ext (pow_injOn_Iio_orderOf (by rw [orderOf_frob]; exact j.2) (by rw [orderOf_frob]; exact j'.2) this))
  have b (c c') (h : ∀ x, type ∅ c x = type ∅ c' (IsCMField.complexConj M x)) : False := by
    have := congr((toC $(h (algebraMap F M imag))).im)
    rw [toComplex_complexConj] at this
    simp only [type_empty, AlgEquiv.commutes, toComplex_embeddingQbar, Complex.conj_im] at this
    linarith [im_complexEmbeddingOver_imag_pos c.1, im_complexEmbeddingOver_imag_pos c'.1]
  have k (c c') (h : ∀ x, type ∅ c (IsCMField.complexConj M x) = type ∅ c' (IsCMField.complexConj M x)) : c = c' :=
    a (RingHom.ext ((IsCMField.complexConj M).surjective.forall.2 h))
  have a' : Injective (type s) := fun c c' h => by
    have h := RingHom.congr_fun h
    by_cases m : c ∈ s <;> by_cases m' : c' ∈ s
    · exact k _ _ (by simpa only [type_of_mem m, type_of_mem m'] using h)
    · exact (b c' c fun x => by simpa only [type_of_mem m, type_of_notMem m'] using (h x).symm).elim
    · exact (b c c' (by simpa only [type_of_mem m', type_of_notMem m] using h)).elim
    · exact a (RingHom.ext (by simpa only [type_of_notMem m', type_of_notMem m] using h))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨a'.sumElim (fun c c' h => a' ((RingHom.cancel_right (IsCMField.complexConj M).surjective).1 h))
    fun c c' h => ?_, ?_⟩
  · have h (x) : type s c x = type s c' (IsCMField.complexConj M x) := congr($h x)
    by_cases m : c ∈ s <;> by_cases m' : c' ∈ s
    · exact b c' c fun x => by simpa [type_of_mem m, type_of_mem m'] using (h x).symm
    · exact m' (k c c' (by simpa only [type_of_mem m, type_of_notMem m'] using h) ▸ m)
    · exact m (a (a₁ := c) (a₂ := c') (RingHom.ext (by simpa [type_of_mem m', type_of_notMem m] using h)) ▸ m')
    · exact b c c' (by simpa only [type_of_notMem m', type_of_notMem m] using h)
  · rw [Embeddings.card, ← finrank_mul_finrank ℚ F M, finrank_M, IsTotallyComplex.finrank F, Fintype.card_sum, Fintype.card_prod,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, Fintype.card_fin]
    ring

theorem type_injective (s : Set Col) : Injective (type s) := (type_bijective s).1.comp Sum.inl_injective

theorem finrank_rat_M : finrank ℚ M = 2 * Fintype.card Col := by
  rw [← Embeddings.card M Qbar, ← Fintype.card_of_bijective (type_bijective ∅), Fintype.card_sum, two_mul]

theorem trace_eq_sum_type (s : Set Col) (x : M) : (Algebra.trace ℚ M x : ℝ) = 2 * ∑ c, (toC (type s c x)).re := by
  have := trace_eq_sum_embeddings (K := ℚ) Qbar (x := x)
  rw [← (RingHom.equivRatAlgHom M Qbar).sum_comp, ← (type_bijective s).sum_comp] at this
  simpa [toComplex_complexConj, two_mul] using congr((toC $this).re)

theorem dense_type (s : Set Col) : DenseRange fun (x : M) c => toC (type s c x) := fun z => by
  classical
  refine mem_closure_of_mem_span (RingHom.pi fun c => toC.comp (type s c)).toAddMonoidHom (by_contra fun h => ?_)
  obtain ⟨f, ne, e⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨a, k⟩ : ∃ a : Col → ℂ, ∀ z, (f z : ℂ) = ∑ c, (a c * z c + conj (a c) * conj (z c)) := by
    refine ⟨fun c => ⟨f (Pi.single c 1) / 2, -f (Pi.single c .I) / 2⟩, fun z => ?_⟩
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum, Complex.ofReal_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    have : (Pi.single c (z c) : Col → ℂ) = (z c).re • (Pi.single c 1 : Col → ℂ) + (z c).im • (Pi.single c .I : Col → ℂ) := by
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]; simp
    rw [this, map_add, map_smul, map_smul]; apply Complex.ext <;> simp <;> ring
  have i : Injective fun τ : M →+* Qbar => (toC.comp τ : M →* ℂ) := fun a b h => RingHom.ext fun x => toC.injective congr($h x)
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom M ℂ).comp _ (i.comp (type_bijective s).1)) (Sum.elim a fun c => conj (a c)) <| by
    ext x
    have := k fun c => toC (type s c x)
    rw [show f (fun c => toC (type s c x)) = 0 from e (Submodule.subset_span ⟨x, rfl⟩)] at this
    simpa [toComplex_complexConj, Finset.sum_add_distrib] using this.symm
  exact ne (by simpa [show ∀ c, a c = 0 from fun c => this (.inl c)] using k z)

theorem exists_separating : ∃ θ : M, Injective fun τ : M →+* Qbar => τ θ := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ M
  exact ⟨b.gen, fun f g h => (RingHom.equivRatAlgHom M Qbar).injective (b.algHom_ext h)⟩

variable {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

def mats : B →+* Mats := RingHom.pi fun w => (complexEmbeddingOver w).mapMatrix.comp (matM : B →ₐ[F] _).toRingHom

theorem mats_apply (d : B) (w i j) : mats d w i j = complexEmbeddingOver w (matM d i j) := rfl

@[simp] theorem realMat_of_eq {S} (d : B) : realMat (Alg.of (Away S) d) = mats d := funext fun w => realSplit_of w d

theorem mats_ofM (x w) : mats (ofM x : B) w = .diagonal fun j => complexEmbeddingOver w ((frob ^ j.1) x) := by
  ext i j; by_cases h : i = j <;> simp [mats_apply, matM_ofM, h]

variable (B) in
theorem dense_mats : DenseRange (mats (B := B)) := by
  classical
  let S := (mats (B := B)).range.topologicalClosure
  have d (z : Col → ℂ) : (fun w => .diagonal fun j => z (w, j)) ∈ S :=
    map_mem_closure (f := fun (z : Col → ℂ) w => Matrix.diagonal fun j => z (w, j)) (by fun_prop) (dense_type ∅ z)
      (by rintro _ ⟨x, rfl⟩; exact ⟨ofM x, funext fun w => by simp [mats_ofM, toComplex_type]⟩)
  have e (w : InfinitePlace F) (i : Fin n) (z : ℂ) : (Pi.single w (Matrix.single i i z) : Mats) ∈ S := by
    convert d (Pi.single (w, i) z) with u
    ext a b
    by_cases h : u = w <;> simp [h, Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply]
    grind
  have f (w : InfinitePlace F) (i : Fin n) : (Pi.single w (Matrix.single i (i + 1) (1 : ℂ)) : Mats) ∈ S := by
    have z : mats (Cyclic.gen : B) w i (i + 1) ≠ 0 := by
      rw [mats_apply, Cyclic.matM_gen, ite_eq_left rfl]; split <;> simp [Cyclic.param_ne_zero]
    convert mul_mem (mul_mem (e w i 1) (Subring.le_topologicalClosure _ ⟨Cyclic.gen, rfl⟩)) (e w (i + 1) (mats (Cyclic.gen : B) w i (i + 1))⁻¹)
    rw [← Pi.single_mul_left, ← Pi.single_mul]; simp [z]
  have g (w : InfinitePlace F) (i : Fin n) (z : ℂ) (k : Fin n) : (Pi.single w (Matrix.single i (i + k) z) : Mats) ∈ S := by
    induction k using Fin.induction with
    | zero => simpa using e w i z
    | succ k ih => simpa [← Pi.single_mul, add_assoc] using mul_mem ih (f w (i + k.castSucc))
  intro z
  rw [← Finset.univ_sum_single z]
  refine sum_mem (S := S) fun w _ => ?_
  induction z w using Matrix.induction_on with
  | h_add a b x y => rw [Pi.single_add]; exact add_mem x y
  | h_std_basis i j x => simpa using g w i x (j - i)

end SteinbergForms.Abelian
