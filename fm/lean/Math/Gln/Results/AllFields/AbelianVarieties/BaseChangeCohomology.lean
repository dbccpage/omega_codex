import Gln.Results.AllFields.AbelianVarieties.AdicCohomologyBasis
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry MonObj EtaleCohomologyTheory Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry.Limit
open MainClauses.AbelianCuspForms (AbelianVariety Coord IsBaseChange specAlong exists_baseChange)

variable {K Ω : Type} [Field K] [Field Ω] {f : K →+* Ω} {A B : AbelianVariety K} {A' B' : AbelianVariety Ω} {pr : A'.X.left ⟶ A.X.left} {qr : B'.X.left ⟶ B.X.left}
  {ℓ N : ℕ} [Fact ℓ.Prime]

theorem spec_id : Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)) = 𝟙 _ := Spec.map_id _

theorem id_pow_comp_baseChange_proj (h : IsBaseChange f A.X A'.X pr) (k : ℕ) : (𝟙 A'.X ^ k).left ≫ pr = pr ≫ (𝟙 A.X ^ k).left := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (h.one_left A'.X A.X pr h.isPullback.w).symm
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (h.mul_left A'.X A.X pr h.isPullback.w _ _ _ _ ih.symm ((Category.comp_id _).trans (Category.id_comp _).symm)).symm

theorem pow_comm (h : IsBaseChange f A.X A'.X pr) (h' : IsBaseChange f B.X B'.X qr) (φ : A.X ⟶ B.X) [IsMonHom φ] (g : A'.X.left ⟶ B'.X.left)
    (s : Spec (.of Ω) ⟶ Spec (.of Ω)) (h1 : g ≫ qr = pr ≫ φ.left) (h2 : g ≫ B'.X.hom = A'.X.hom ≫ s) (k : ℕ) : g ≫ (𝟙 B'.X ^ k).left = (𝟙 A'.X ^ k).left ≫ g := by
  refine h'.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, id_pow_comp_baseChange_proj h', h1, reassoc_of% h1, reassoc_of% (id_pow_comp_baseChange_proj h k), pow_left φ k, ← Over.comp_left, MonObj.pow_comp, Category.id_comp]
  · rw [Category.assoc, Category.assoc, Over.w, h2, Over.w_assoc]

theorem point_eq {P Q Y Z U : Scheme.{0}} {q : Q ⟶ Y} {π' : Q ⟶ U} {y : Y ⟶ Z} {t : U ⟶ Z} (h : IsPullback q π' y t) {π : P ⟶ U} {g : P ⟶ Q} {s : U ⟶ U} (h2 : g ≫ π' = π ≫ s)
    {X : Scheme.{0}} {p : P ⟶ X} {φ : X ⟶ Y} (h1 : g ≫ q = p ≫ φ) (a : U ⟶ P) (b : U ⟶ Q) (ha : a ≫ π = 𝟙 _) (hb : b ≫ π' = 𝟙 _) {a' : U ⟶ X} {b' : U ⟶ Y}
    (ea : a ≫ p = a') (eb : b ≫ q = b') (e : a' ≫ φ = s ≫ b') : a ≫ g = s ≫ b := by
  refine h.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, h1, eb, ← e, ← ea, Category.assoc]
  · rw [Category.assoc, Category.assoc, h2, hb, ← Category.assoc, ha, Category.id_comp, Category.comp_id]

theorem exists_coord (h : IsBaseChange f A.X A'.X pr) (S : Coord ℓ N (specAlong f ⟶ A.X)) : ∃ S' : Coord ℓ N A'.Pt, ∀ x, (S'.p x).left ≫ pr = (S.p x).left := by
  obtain ⟨e, he⟩ : ∃ e : A'.Pt ≃* (specAlong f ⟶ A.X), ∀ y, (e y).left = y.left ≫ pr :=
    h.points (specAlong (algebraMap Ω Ω)) (Spec.map (CommRingCat.ofHom f)) ((congrArg (· ≫ Spec.map (CommRingCat.ofHom f)) spec_id).trans (Category.id_comp _)).symm
  refine ⟨⟨e.symm.toMonoidHom.comp S.p, fun x => e.symm.map_eq_one_iff.trans (S.ker x), fun y => ?_⟩,
    fun x => (he _).symm.trans (congrArg (fun z : specAlong f ⟶ A.X => z.left) (e.apply_symm_apply (S.p x)))⟩
  refine (exists_congr fun x => e.symm_apply_eq).trans ((S.range (e y)).trans (exists_congr fun m => ?_))
  rw [← map_pow, e.map_eq_one_iff]

variable (f A) in
def bar : AbelianVariety Ω := @AbelianVariety.mk Ω _ (Over.mk (pullback.snd A.X.hom (Spec.map (CommRingCat.ofHom f)))) (exists_baseChange f A.X).choose
  (inferInstanceAs (IsProper (pullback.snd _ _))) (inferInstanceAs (GeometricallyIntegral (pullback.snd _ _)))

variable (f A) in
theorem bar_spec : IsBaseChange f A.X (bar f A).X (pullback.fst A.X.hom (Spec.map (CommRingCat.ofHom f))) := (exists_baseChange f A.X).choose_spec

variable (f ℓ) in
theorem exists_basis_baseChange [IsAlgClosed Ω] [CharZero Ω] (l : St_level) (k : St_kill) :
    ∃ b : ∀ (A : AbelianVariety K) (N : ℕ), Coord ℓ N (specAlong f ⟶ A.X) → Module.Basis (Fin N) ℚ_[ℓ] ((W ℓ).H (UnitarySimilitudeShimura.bc A.X.hom f) 1),
      ∀ (A B : AbelianVariety K) N N' S T (φ : A.X ⟶ B.X) (g : UnitarySimilitudeShimura.bc A.X.hom f ⟶ UnitarySimilitudeShimura.bc B.X.hom f) (s : Spec (.of Ω) ⟶ Spec (.of Ω)) (F : Matrix (Fin N') (Fin N) ℚ_[ℓ]),
        IsMonHom φ → g ≫ pullback.fst B.X.hom (UnitarySimilitudeShimura.spectrumMap₂ f) = pullback.fst A.X.hom (UnitarySimilitudeShimura.spectrumMap₂ f) ≫ φ.left → g ≫ pullback.snd B.X.hom (UnitarySimilitudeShimura.spectrumMap₂ f) = pullback.snd A.X.hom (UnitarySimilitudeShimura.spectrumMap₂ f) ≫ s →
        (∀ x y, S.p (.ofAdd x) = S.p (.ofAdd y) → T.p (.ofAdd (F *ᵥ x)) = T.p (.ofAdd (F *ᵥ y))) →
        (∀ x, (S.p (.ofAdd x)).left ≫ φ.left = s ≫ (T.p (.ofAdd (F *ᵥ x))).left) → LinearMap.toMatrix (b B N' T) (b A N S) ((W ℓ).pull g 1) = Fᵀ := by
  have H := exists_basis Ω ℓ l k
  revert H
  generalize W ℓ = V
  rintro ⟨b, hb⟩
  choose c hc using fun (A : AbelianVariety K) (N : ℕ) (S : Coord ℓ N (specAlong f ⟶ A.X)) => exists_coord (bar_spec f A) S
  refine ⟨fun A N S => b (bar f A) N (c A N S), fun A B N N' S T φ g s F hφ h1 h2 hF h => ?_⟩
  exact hb (bar f A) (bar f B) N N' _ _ g s F (integral S T F hF) (pow_comm (bar_spec f A) (bar_spec f B) φ g s h1 h2) fun x =>
    point_eq (bar_spec f B).isPullback h2 h1 _ _ ((Over.w ((c A N S).p (.ofAdd x))).trans spec_id) ((Over.w ((c B N' T).p (.ofAdd (F *ᵥ x)))).trans spec_id)
      (hc A N S _) (hc B N' T _) (h x)

end MainClauses.ArithmeticGeometry.AbelGeometry.Limit
