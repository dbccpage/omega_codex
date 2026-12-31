import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.Basic
import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

noncomputable section
namespace RamanujanBound.Freyd
open CategoryTheory Limits

section
variable {C : Type*} [Category C] [Abelian C] {A A' M N N' X Y Z : C}

def IsExt (X Y Z : C) : Prop := ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact

theorem isExt_iff : IsExt X Y Z ↔ ∃ (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ g = 0 ∧ Mono f ∧ Epi g ∧
    ∀ T (y : T ⟶ Y), y ≫ g = 0 → ∃ x, x ≫ f = y :=
  ⟨fun ⟨f, g, w, h⟩ => ⟨f, g, w, h.mono_f, h.epi_g, fun _ y hy => have := h.mono_f; h.exact.lift' y hy⟩,
    fun ⟨f, g, w, m, e, h⟩ => ⟨f, g, w, .mk' (ShortComplex.exact_of_f_is_kernel _ <|
      KernelFork.IsLimit.ofι' f w fun y hy => Classical.indefiniteDescription _ (h _ y hy)) m e⟩⟩

theorem isExt_kernel (f : X ⟶ Y) [Epi f] : IsExt (kernel f) X Y := ⟨_, _, _, shortExact_kernel f⟩

theorem isExt_of_isPullback {f : A ⟶ N} {g : N ⟶ X} {g' : N' ⟶ X} {a : M ⟶ N} {b : M ⟶ N'} (p : IsPullback a b g g') [Mono f] [Epi b]
    (w : f ≫ g = 0) (h : ∀ T (y : T ⟶ N), y ≫ g = 0 → ∃ x, x ≫ f = y) : IsExt A M N' :=
  isExt_iff.2 ⟨p.lift f 0 (by simp [w]), b, by simp, mono_of_mono_fac (p.lift_fst ..), ‹_›, fun T y hy => by
    obtain ⟨x, e⟩ := h T (y ≫ a) (by simp [p.w, reassoc_of% hy])
    exact ⟨x, p.hom_ext (by simpa) (by simp [hy])⟩⟩

theorem IsExt.schanuel (h : IsExt A N X) (h' : IsExt A' N' X) : ∃ M, IsExt A M N' ∧ IsExt A' M N := by
  obtain ⟨f, g, w, _, _, h⟩ := isExt_iff.1 h
  obtain ⟨f', g', w', _, _, h'⟩ := isExt_iff.1 h'
  have p := IsPullback.of_hasPullback g g'
  exact ⟨_, isExt_of_isPullback p w h, isExt_of_isPullback p.flip w' h'⟩

theorem IsExt.preimage (h : IsExt A N Y) (h' : IsExt X Y Z) : ∃ M, IsExt A M X ∧ IsExt M N Z := by
  obtain ⟨f, g, w, _, _, h⟩ := isExt_iff.1 h
  obtain ⟨f', g', w', _, _, h'⟩ := isExt_iff.1 h'
  refine ⟨_, isExt_of_isPullback (.of_hasPullback g f') w h, isExt_iff.2 ⟨pullback.fst _ _, g ≫ g',
    by simp [pullback.condition_assoc, w'], inferInstance, inferInstance, fun T y hy => ?_⟩⟩
  obtain ⟨x, e⟩ := h' T (y ≫ g) (by simpa)
  exact ⟨pullback.lift y x e.symm, pullback.lift_fst ..⟩

def AddsOn (S : C → Prop) (χ : C → ℝ) : Prop := ∀ {X Y Z}, IsExt X Y Z → S X → S Y → S Z → χ Y = χ X + χ Z

end

variable {P : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] [HasKernels P]

theorem AddsOn.step {S : Freyd P → Prop} {χ : Freyd P → ℝ} (h : AddsOn S χ) (S' : Freyd P → Prop) (free : ∀ T, S ((of P).obj T))
    (ext : ∀ {X Y T}, IsExt X Y ((of P).obj T) → S X → S Y) (ker : ∀ {N T X}, IsExt N ((of P).obj T) X → S' X → S N) :
    ∃ χ', AddsOn S' χ' ∧ ∀ T, χ' ((of P).obj T) = χ ((of P).obj T) := by
  have k (X : Freyd P) := isExt_kernel X.π
  classical
  have key {A N X} (e : IsExt A N X) (a : S A) (n : S N) (x : S' X) : χ ((of P).obj X.G) - χ (kernel X.π) = χ N - χ A := by
    obtain ⟨M, p, q⟩ := e.schanuel (k X)
    linarith [h p a (ext p a) (free _), h q (ker (k X) x) (ext p a) n]
  refine ⟨fun X => if S' X then χ ((of P).obj X.G) - χ (kernel X.π) else χ X, fun {X Y Z} e x y z => ?_, fun T => ?_⟩
  · obtain ⟨M, p, q⟩ := (k Y).preimage e
    simp only [x, y, z, ↓reduceIte]
    linarith [key p (ker (k Y) y) (ker q z) x, key q (ker q z) (free _) z]
  · dsimp only
    split_ifs with t
    · linarith [h (k _) (ker (k _) t) (free _) (free _)]
    · rfl

theorem IsExt.split {X Y : Freyd P} {T : P} (h : IsExt X Y ((of P).obj T)) : Nonempty (Y ≅ X ⊞ (of P).obj T) := by
  obtain ⟨f, g, w, h⟩ := h
  have : Epi g := h.epi_g
  obtain ⟨s, e⟩ := exists_lift g (𝟙 _)
  exact ⟨(ShortComplex.Splitting.ofExactOfSection _ h.exact s e h.mono_f).isoBinaryBiproduct⟩

theorem exists_additive [HasBinaryBiproducts P] (μ : P → ℝ) (iso : ∀ {X Y}, (X ≅ Y) → μ X = μ Y)
    (sum : ∀ X Y, μ (X ⊞ Y) = μ X + μ Y) : ∃ χ : Freyd P → ℝ, IsAdditive χ ∧ ∀ T, χ ((of P).obj T) = μ T := by
  classical
  have := preservesBinaryBiproducts_of_preservesBiproducts (of P)
  let S (X : Freyd P) := ∃ T, Nonempty ((of P).obj T ≅ X)
  obtain ⟨χ, hχ⟩ : ∃ χ : Freyd P → ℝ, ∀ {T X}, ((of P).obj T ≅ X) → χ X = μ T :=
    ⟨fun X => if h : S X then μ h.choose else 0, fun {T X} e => by
      have h : S X := ⟨T, ⟨e⟩⟩
      simp only [h, ↓reduceDIte]
      exact iso ((of P).preimageIso (h.choose_spec.some ≪≫ e.symm))⟩
  have split {X Y T T'} (h : IsExt X Y ((of P).obj T')) (e : (of P).obj T ≅ X) : (of P).obj (T ⊞ T') ≅ Y :=
    (of P).mapBiprod _ _ ≪≫ biprod.mapIso e (.refl _) ≪≫ h.split.some.symm
  have h₀ : AddsOn S χ := by
    rintro X Y Z h ⟨T, ⟨e⟩⟩ - ⟨T', ⟨e'⟩⟩
    obtain ⟨f, g, w, _, _, h⟩ := isExt_iff.1 h
    rw [hχ e, hχ e', ← sum, hχ (split (isExt_iff.2 ⟨f, g ≫ e'.inv, by simp [reassoc_of% w], ‹_›, inferInstance,
      fun _ y hy => h _ y (zero_of_comp_mono e'.inv (by rwa [Category.assoc]))⟩) e)]
  obtain ⟨χ₁, h₁, e₁⟩ := AddsOn.step h₀ (fun X => ∃ (T : P) (i : X ⟶ (of P).obj T), Mono i) (fun T => ⟨T, ⟨.refl _⟩⟩)
    (fun h ⟨_, ⟨e⟩⟩ => ⟨_, ⟨split h e⟩⟩) (by
      rintro N T X ⟨f, g, w, h⟩ ⟨T', i, _⟩
      obtain ⟨d, e⟩ := (of P).map_surjective (g ≫ i)
      exact ⟨kernel d, ⟨(isLimitOfHasKernelOfPreservesLimit (of P) d).conePointUniqueUpToIso (isKernelCompMono h.fIsKernel i e)⟩⟩)
  obtain ⟨χ₂, h₂, e₂⟩ := AddsOn.step h₁ (fun _ => True) (fun T => ⟨T, 𝟙 _, inferInstance⟩)
    (fun {_ _ T'} h ⟨T, i, _⟩ => ⟨T ⊞ T', h.split.some.hom ≫ biprod.map i (𝟙 _) ≫ ((of P).mapBiprod _ _).inv, inferInstance⟩)
    fun ⟨f, _, _, h⟩ _ => ⟨_, f, h.mono_f⟩
  exact ⟨χ₂, fun S h => h₂ ⟨S.f, S.g, S.zero, h⟩ trivial trivial trivial, fun T => by rw [e₂, e₁, hχ (.refl _)]⟩

theorem additive_eq {χ : Freyd P → ℝ} (h : IsAdditive χ) (X : Freyd P) :
    χ X = χ ((of P).obj X.G) - χ ((of P).obj X.R) + χ ((of P).obj (kernel X.rel)) := by
  rw [h.congr (PreservesKernel.iso (of P) X.rel), h.kernel,
    h.congr (Y := cokernel ((of P).map X.rel)) (X := X) (X.isColimitπ.coconePointUniqueUpToIso (colimit.isColimit _)), h.cokernel]
  ring

end RamanujanBound.Freyd
