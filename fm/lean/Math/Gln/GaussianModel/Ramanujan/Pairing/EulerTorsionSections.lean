import Gln.GaussianModel.Ramanujan.Pairing.TorsionModules
import Gln.GaussianModel.Ramanujan.Stability.Mass
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.Sections
import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Mathlib.CategoryTheory.Abelian.ShortExact

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Real Slicing MeasureTheory ZeroObject
open ObjectProperty (homMk)

section
variable {C : Type*} [Category C] [Abelian C] {ι : Type*} (τ : ι → CatCenter C)

def nilp : ObjectProperty C := Nilp τ

instance : (nilp τ).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, fun _ => ⟨0, (isZero_zero C).eq_of_src ..⟩⟩
  prop_of_mono f _ h := Nilp.of_mono h f
  prop_of_epi f _ h := Nilp.of_epi h f
  prop_X₂_of_shortExact s a b := (isSES_of_shortExact s).nilp_iff.2 ⟨a, b⟩

end

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {ι : Type*} (τ : ι → CatCenter D) (σ : Stability D)

abbrev TorsionHeart := (nilp (onSub (σ.heart (-(π / 4))) ∘ τ)).FullSubcategory

structure Sector (X : D) : Prop where
  nilp : Nilp τ X
  between : σ.Between (-(π / 4)) (π / 4) X

variable {τ σ}

abbrev Sector.heart {X : D} (h : Sector τ σ X) : TorsionHeart τ σ := ⟨⟨X, h.between.mono⟩, nilp_onSub.2 h.nilp⟩

theorem TorsionHeart.shortExact_iff {S : ShortComplex (TorsionHeart τ σ)} : S.ShortExact ↔ IsTri S.f.hom.hom S.g.hom.hom :=
  Iff.trans ⟨(·.map_of_exact (nilp _).ι), CategoryTheory.ShortExact.reflects_shortExact_of_faithful _⟩ Heart.shortExact_iff

variable {ν : TorsionHeart τ σ → ℝ} {c : ℝ} (pos : 0 ≤ c) (near : ∀ X, |ν X - 2 * c * σ.proj 0 X.obj.obj| ≤ c * σ.mass X.obj.obj)
include pos near

theorem Sector.positive {X : D} (h : Sector τ σ X) : NuPositive ν h.heart := fun Q p _ => by
  have := σ.mass_mul_cos_le' (θ := 0) (w := π / 3) (E := Q.obj.obj)
    ⟨Q.obj.property.above.mono, (Heart.below_of_epi ((Pairing.nilp _).ι.map p) h.between.below).mono⟩ (by positivity) (by angles)
  rw [cos_pi_div_three] at this
  nlinarith [(abs_le.1 (near Q)).1]

theorem isEuler (add : IsAdditive ν) : IsEuler ν := by
  have p : 0 < cos (11 * π / 24) := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩
  refine ⟨add, fun X => ⟨c * (3 / cos (11 * π / 24) * σ.rk (5 * π / 24) X.obj.obj), fun A i _ => ?_⟩⟩
  have l := σ.rk_le₁ (TorsionHeart.shortExact_iff.1 (shortExact_cokernel i)).isExt (5 * π / 24)
  rw [σ.rk_of_above (θ := 5 * π / 24 - π) (cokernel i).obj.property.above, add_zero] at l
  have : 2 * σ.proj 0 A.obj.obj + σ.mass A.obj.obj ≤ 3 / cos (11 * π / 24) * σ.rk (5 * π / 24) A.obj.obj := by
    have := integral_mono_ae (σ.integrable (f := fun t => 2 * cos (t - 0) + 1) (by fun_prop) A.obj.obj)
      (σ.integrable (f := fun t => 3 / cos (11 * π / 24) * Stability.arch (t - 5 * π / 24)) (by unfold Stability.arch; fun_prop) _) <|
      (σ.ae_of_between A.obj.property).mono fun t ⟨a, b⟩ => by
        simp only [Stability.arch, sub_zero]
        obtain h | h := le_total t (2 * π / 3)
        · grw [cos_le_one t, ← cos_le_cos_of_nonneg_of_le_pi (x := min _ _) (y := 11 * π / 24) (by positivity) (by angles)
            (min_le_of_left_le (abs_le.2 ⟨by angles, by angles⟩)), div_mul_cancel₀ _ p.ne']
          norm_num
        · grw [cos_le_cos_of_nonneg_of_le_pi (x := π - π / 3) (y := t) (by angles) (by angles) (by angles), cos_pi_sub, cos_pi_div_three,
            ← cos_le_cos_of_nonneg_of_le_pi (x := min _ _) (by positivity) (by angles) (min_le_right _ (π / 2))]
          norm_num
    rwa [integral_add (σ.integrable (by fun_prop) _) (integrable_const _), integral_const_mul, integral_const_mul, ← σ.proj_eq_integral,
      integral_const, σ.meas_real_univ, smul_eq_mul, mul_one] at this
  grw [← l, ← this]
  linarith [(abs_le.1 (near A)).2]

omit near in
theorem exists_phi (K : Type) [Field K] [Linear K D] {P : Type*} [Category P] [Preadditive P] [Linear K P] [EssentiallySmall.{0} P]
    (J : P ⥤ D) [J.Additive] [J.Linear K] (sector : ∀ M, Sector τ σ (J.obj M)) (α : σ.Heart (-(π / 4)) → ℝ)
    (add : ∀ A X B, IsSES A X B → Nilp τ X.obj → α X = α A + α B) (le : ∀ X, Nilp τ X.obj → |α X| ≤ c * σ.mass X.obj) :
    ∃ (C : LenCat K) (Φ : P ⥤ C) (_ : Φ.Additive), Φ.Linear K ∧ (∀ M, len (Φ.obj M) = 2 * c * (σ.Z (J.obj M)).re + α (sector M).heart.obj) ∧
      (∀ {M N} (f : M ⟶ N) {Q} (g : _ ⟶ Q), IsTri (J.map f) g → Sector τ σ Q → Mono (Φ.map f)) ∧
      ∀ (S : ShortComplex P) {K₀ K₁ K₂ K₃} (i₁ : K₀ ⟶ _) (p₁ : _ ⟶ K₁) (i₂) (p₂ : _ ⟶ K₂) (i₃) (p₃ : _ ⟶ K₃), p₁ ≫ i₂ = J.map S.f →
        p₂ ≫ i₃ = J.map S.g → IsTri i₁ p₁ → IsTri i₂ p₂ → IsTri i₃ p₃ → Sector τ σ K₀ → Sector τ σ K₁ → Sector τ σ K₂ → Sector τ σ K₃ →
        (S.map Φ).Exact := by
  let ν (X : TorsionHeart τ σ) := 2 * c * σ.proj 0 X.obj.obj + α X.obj
  have near X : |ν X - 2 * c * σ.proj 0 X.obj.obj| ≤ c * σ.mass X.obj.obj := by simpa [ν] using le _ (nilp_onSub.1 X.property)
  have euler : IsEuler ν := isEuler pos near fun S s => by
    have a := add _ _ _ (isSES_of_shortExact (s.map_of_exact (nilp _).ι)) (nilp_onSub.1 S.X₂.property)
    have b := σ.proj_additive 0 (TorsionHeart.shortExact_iff.1 s).isExt
    dsimp [ν] at a ⊢
    rw [a, b]; ring
  let F : P ⥤ TorsionHeart τ σ := (nilp _).lift ((σ.heart _).lift J fun M => (sector M).heart.obj.property) fun M => (sector M).heart.property
  have : F.Additive := ⟨by intros; ext; exact J.map_add⟩
  have : F.Linear K := ⟨by intros; ext; exact J.map_smul ..⟩
  obtain ⟨C, Φ, _, lin, h⟩ := euler.exists_sections K F
  have ses {A X B : D} (a : Sector τ σ A) (x : Sector τ σ X) (b : Sector τ σ B) {f : A ⟶ X} {g : X ⟶ B} (t : IsTri f g) :
      (ShortComplex.mk (X₁ := a.heart) (X₂ := x.heart) (X₃ := b.heart) (homMk (homMk f)) (homMk (homMk g))
        (by ext; exact t.zero)).ShortExact := TorsionHeart.shortExact_iff.2 t
  have ln M : len (Φ.obj M) = ν (sector M).heart := h.len_of_positive ((sector M).positive pos near)
  have rk {M N} (f : M ⟶ N) {K₀ K₁ K₂} {i : K₀ ⟶ _} {p : _ ⟶ K₁} {j} {q : _ ⟶ K₂} (e : p ≫ j = J.map f) (t : IsTri i p) (t' : IsTri j q)
      (k₀ : Sector τ σ K₀) (k₁ : Sector τ σ K₁) (k₂ : Sector τ σ K₂) : rank (Φ.map f) = ν k₁.heart := by
    have s := ses k₀ (sector M) k₁ t
    let p' : F.obj M ⟶ k₁.heart := ⟨⟨p⟩⟩
    let j' : k₁.heart ⟶ F.obj N := ⟨⟨j⟩⟩
    have : Mono j' := (ses k₁ (sector N) k₂ t').mono_f
    have e : kernel (F.map f) ≅ k₀.heart := kernelIsoOfEq (g := p' ≫ j') (by ext; exact e.symm) ≪≫ kernelCompMono p' j' ≪≫
      (by exact (kernelIsKernel p').conePointUniqueUpToIso s.fIsKernel)
    rw [h.rank_map, ← h.len_obj, ln, euler.plus_congr e, euler.plus_of_positive (k₀.positive pos near)]
    exact sub_eq_of_eq_add' (euler.additive _ s)
  refine ⟨C, Φ, ‹_›, lin, fun M => by simp [ln, ν, Stability.proj], fun {M N} f Q g t q => ?_,
    fun S K₀ K₁ K₂ K₃ i₁ p₁ i₂ p₂ i₃ p₃ e e' t₁ t₂ t₃ k₀ k₁ k₂ k₃ => (exact_iff_len _).2 ?_⟩
  · rw [mono_iff_rank, ln]
    exact rk f (Category.id_comp _) (.zero_id (isZero_zero D) _) t ⟨fun _ => ⟨0, (isZero_zero D).eq_of_src ..⟩, .zero (isZero_zero D)⟩ _ q
  · dsimp
    rw [ln, rk _ e t₁ t₂ k₀ k₁ k₂, rk _ e' t₂ t₃ k₁ k₂ k₃]
    exact euler.additive _ (ses k₁ (sector _) k₂ t₂)

end RamanujanBound.Pairing
