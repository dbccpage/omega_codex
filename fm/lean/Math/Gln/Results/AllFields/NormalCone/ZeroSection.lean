import Gln.Results.AllFields.NormalCone.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Conic

variable {Λ : Type} [CommRing Λ] {T X Y Z O O' W W' : Scheme.{0}}

theorem fn_mul (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s * t) = fn a s * fn a t := map_mul a.appTop.hom s t

theorem fn_one (a : X ⟶ Y) : fn a 1 = 1 := map_one a.appTop.hom

theorem fn_zero (a : X ⟶ Y) : fn a 0 = 0 := map_zero a.appTop.hom

section

variable {p : W ⟶ O} {s t : Γ(W, ⊤)} {u : Γ(O, ⊤)} (h : IsConic p s t u)
include h

theorem ext {a b : T ⟶ W} (h₁ : a ≫ p = b ≫ p) (h₂ : fn a s = fn b s) (h₃ : fn a t = fn b t) : a = b :=
  (h.2 T (b ≫ p) (fn b s) (fn b t) (by rw [← fn_mul, h.1, gam_fn_comp])).unique ⟨h₁, h₂, h₃⟩ ⟨rfl, rfl, rfl⟩

theorem bc {g' : W' ⟶ W} {p' : W' ⟶ O'} {g : O' ⟶ O} (sq : IsPullback g' p' p g) : IsConic p' (fn g' s) (fn g' t) (fn g u) := by
  refine ⟨by rw [← fn_mul, h.1, ← gam_fn_comp, sq.w, gam_fn_comp], fun T c σ τ e => ?_⟩
  obtain ⟨a, a₁, a₂, a₃⟩ := (h.2 T (c ≫ g) σ τ (by rw [gam_fn_comp, e])).exists
  refine ⟨sq.lift a c a₁, ⟨sq.lift_snd _ _ _, by rw [← gam_fn_comp, sq.lift_fst, a₂], by rw [← gam_fn_comp, sq.lift_fst, a₃]⟩, fun b ⟨b₁, b₂, b₃⟩ => ?_⟩
  refine sq.hom_ext ?_ (by rw [sq.lift_snd, b₁])
  rw [sq.lift_fst]
  exact ext h (by rw [Category.assoc, sq.w, ← Category.assoc, b₁, a₁]) (by rw [gam_fn_comp, b₂, a₂]) (by rw [gam_fn_comp, b₃, a₃])

theorem square {p' : W' ⟶ O'} {s' t' : Γ(W', ⊤)} (g : O' ⟶ O) (h' : IsConic p' s' t' (fn g u)) : ∃ g', IsPullback g' p' p g := by
  obtain ⟨g', w, e₁, e₂⟩ := (h.2 W' (p' ≫ g) s' t' (by rw [gam_fn_comp, h'.1])).exists
  have key (c : PullbackCone p g) : ∃ a : c.pt ⟶ W', a ≫ p' = c.snd ∧ fn a s' = fn c.fst s ∧ fn a t' = fn c.fst t :=
    (h'.2 c.pt c.snd _ _ (by rw [← fn_mul, h.1, ← gam_fn_comp, c.condition, gam_fn_comp])).exists
  choose a a₁ a₂ a₃ using key
  refine ⟨g', ⟨w⟩, ⟨PullbackCone.IsLimit.mk w a (fun c => ?_) a₁ fun c b b₁ b₂ => ?_⟩⟩
  · exact ext h (by rw [Category.assoc, w, ← Category.assoc, a₁, c.condition]) (by rw [gam_fn_comp, e₁, a₂]) (by rw [gam_fn_comp, e₂, a₃])
  · exact ext h' (by rw [a₁, b₂]) (by rw [a₂, ← b₁, gam_fn_comp, e₁]) (by rw [a₃, ← b₁, gam_fn_comp, e₂])

theorem scale {v : Γ(O, ⊤)} (hv : v * u = 1) : IsConic p (fn p v * s) t 1 := by
  refine ⟨by rw [mul_assoc, h.1, ← fn_mul, hv], fun T c σ τ e => ?_⟩
  have hc : fn c v * fn c u = 1 := by rw [← fn_mul, hv, fn_one]
  obtain ⟨a, a₁, a₂, a₃⟩ := (h.2 T c (fn c u * σ) τ (by rw [mul_assoc, e, fn_one, mul_one])).exists
  refine ⟨a, ⟨a₁, by rw [fn_mul, ← gam_fn_comp, a₁, a₂, ← mul_assoc, hc, one_mul], a₃⟩, fun b ⟨b₁, b₂, b₃⟩ => ?_⟩
  refine ext h (b₁.trans a₁.symm) ?_ (b₃.trans a₃.symm)
  rw [a₂, ← b₂, fn_mul, ← gam_fn_comp, b₁, ← mul_assoc, mul_comm (fn c u), hc, one_mul]

end

theorem exists_a1 (X : Scheme.{0}) : ∃ (A : Scheme.{0}) (r : A ⟶ X) (y : Γ(A, ⊤)), IsAffineLineOver r y ∧ IsAffineHom r := by
  obtain ⟨A, r, y, h⟩ := exists_isAff X Unit
  exact ⟨A, r, y (), h, h.isAffineHom⟩

theorem exists_zero {r : X ⟶ Y} {y : Γ(X, ⊤)} (h : IsAffineLineOver r y) :
    ∃ i : Y ⟶ X, i ≫ r = 𝟙 Y ∧ fn i y = 0 ∧ IsClosedImmersion i ∧ Set.range i = (X.basicOpen y : Set X)ᶜ := by
  obtain ⟨i, i₁, i₂⟩ := gam_A1_ex h (𝟙 Y) 0
  have := IsAff.isAffineHom h
  have : IsClosedImmersion (i ≫ r) := by rw [i₁]; infer_instance
  refine ⟨i, i₁, i₂, IsClosedImmersion.of_comp i r, ?_⟩
  rw [← zer_eq_range_of_section h i₁ fun _ => i₂]
  exact Set.ext fun x => ⟨fun hx => hx (), fun hx _ => hx⟩

theorem assoc {e : T ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {m : ℤ} {J : D Λ T} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L)
    (ψ : DerivedArrowOver g m L M) {ef fg efg} (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg m h₃ = α.comp (φ.comp ψ fg m h₂) efg m h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (add_zero 0) (zero_add m) (zero_add m)

theorem factor {e : T ⟶ X} {f : X ⟶ Y} {ef : T ⟶ Y} (h : e ≫ f = ef) {J : D Λ T} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree)
    (χ : DerivedArrowOver ef 0 J L) : ∃ α : DerivedArrowOver e 0 J K, α.comp φ ef 0 h = χ :=
  (hφ.bij e ef h 0 0 (add_zero 0) J).2 χ

theorem van_range (f : X ⟶ Y) {K : D Λ Y} (h : IsZero ((derivedEtalePullback Λ f).obj K)) : VanOn K (Set.range f) := by
  rintro x ⟨w, hw⟩
  obtain ⟨y, hy, -⟩ := exists_small w
  refine isZero_of_pt_eq K (y.map f) x (by rw [GPt.res_map_pt, hy, hw]) ?_
  exact ((derivedEtalePullback Λ y.x).map_isZero h).of_iso ((derivedPullbackCompIso Λ y.x f _ rfl).app K).symm

end Conic

end MainClauses.ArithmeticGeometry.Mixed
