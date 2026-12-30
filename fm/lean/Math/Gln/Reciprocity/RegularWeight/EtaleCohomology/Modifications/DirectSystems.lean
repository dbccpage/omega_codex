import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Mathlib.Algebra.Group.Basic
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.RelativeModifications
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
universe u
namespace NearbyCycles
namespace AbelianDirectSystem
structure DirectSystemCocone where
  A : ℕ → Type u
  [g : ∀ m, AddCommGroup (A m)]
  A₀ : Type u
  [g₀ : AddCommGroup A₀]
  r : ∀ m m', m ≤ m' → A m →+ A m'
  b : ∀ m, A m →+ A₀
  br : ∀ m m' (h : m ≤ m') y, b m' (r m m' h y) = b m y
  rr : ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m'') y, r m' m'' h' (r m m' h y) = r m m'' (Nat.le_trans h h') y
instance (S : DirectSystemCocone.{u}) (m : ℕ) : AddCommGroup (S.A m) := S.g m
instance (S : DirectSystemCocone.{u}) : AddCommGroup S.A₀ := S.g₀
def DirectSystemCocone.IsColimitOfSystem (S : DirectSystemCocone.{u}) : Prop :=
  (∀ z : S.A₀, ∃ m, ∃ y : S.A m, S.b m y = z) ∧ ∀ m (y : S.A m), S.b m y = 0 → ∃ m', ∃ h : m ≤ m', S.r m m' h y = 0
structure DirectSystemHom (S T : DirectSystemCocone.{u}) where
  f : ∀ m, S.A m →+ T.A m
  f₀ : S.A₀ →+ T.A₀
  fr : ∀ m m' (h : m ≤ m') y, f m' (S.r m m' h y) = T.r m m' h (f m y)
  fb : ∀ m y, f₀ (S.b m y) = T.b m (f m y)
variable {S T : DirectSystemCocone.{u}}
theorem ci_fwd (M : DirectSystemHom S T) (hf : ∀ m, Function.Bijective (M.f m)) (h₀ : Function.Bijective M.f₀)
    (hS : S.IsColimitOfSystem) : T.IsColimitOfSystem := by
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨z', rfl⟩ := h₀.2 z
    obtain ⟨m, y, rfl⟩ := hS.1 z'
    exact ⟨m, M.f m y, (M.fb m y).symm⟩
  · obtain ⟨y', rfl⟩ := (hf m).2 y
    have : S.b m y' = 0 := h₀.1 (by rw [M.fb, hy, map_zero])
    obtain ⟨m', h, e⟩ := hS.2 m y' this
    exact ⟨m', h, by rw [← M.fr, e, map_zero]⟩
theorem ci_of_bijective (M : DirectSystemHom S T) (hf : ∀ m, Function.Bijective (M.f m)) (h₀ : Function.Bijective M.f₀)
    (hT : T.IsColimitOfSystem) : S.IsColimitOfSystem := by
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨m, y, e⟩ := hT.1 (M.f₀ z)
    obtain ⟨y', rfl⟩ := (hf m).2 y
    exact ⟨m, y', h₀.1 (by rw [M.fb, e])⟩
  · obtain ⟨m', h, e⟩ := hT.2 m (M.f m y) (by rw [← M.fb, hy, map_zero])
    exact ⟨m', h, (hf m').1 (by rw [M.fr, e, map_zero])⟩
theorem ci_sub (hA : ∀ m, Subsingleton (S.A m)) (h₀ : Subsingleton S.A₀) : S.IsColimitOfSystem :=
  ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩, fun m _ _ => ⟨m, Nat.le_refl _, Subsingleton.elim _ _⟩⟩
theorem five {S₁ S₂ S₃ S₄ S₅ : DirectSystemCocone.{u}} (f₁ : DirectSystemHom S₁ S₂) (f₂ : DirectSystemHom S₂ S₃) (f₃ : DirectSystemHom S₃ S₄) (f₄ : DirectSystemHom S₄ S₅)
    (c₀ : ∀ z, f₄.f₀ (f₃.f₀ z) = 0) (c₁ : ∀ m y, f₂.f m (f₁.f m y) = 0)
    (x₄ : ∀ m y, f₄.f m y = 0 → ∃ x, f₃.f m x = y) (x₃₀ : ∀ z, f₃.f₀ z = 0 → ∃ w, f₂.f₀ w = z)
    (x₃ : ∀ m y, f₃.f m y = 0 → ∃ x, f₂.f m x = y) (x₂₀ : ∀ z, f₂.f₀ z = 0 → ∃ w, f₁.f₀ w = z)
    (h₁ : S₁.IsColimitOfSystem) (h₂ : S₂.IsColimitOfSystem) (h₄ : S₄.IsColimitOfSystem) (h₅ : S₅.IsColimitOfSystem) : S₃.IsColimitOfSystem := by
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨m, y₄, e₄⟩ := h₄.1 (f₃.f₀ z)
    have : S₅.b m (f₄.f m y₄) = 0 := by rw [← f₄.fb, e₄, c₀]
    obtain ⟨m', hm, e₅⟩ := h₅.2 m _ this
    rw [← f₄.fr] at e₅
    obtain ⟨y₃, e₃⟩ := x₄ m' _ e₅
    have : f₃.f₀ (S₃.b m' y₃ - z) = 0 := by
      rw [map_sub, f₃.fb, e₃, S₄.br, e₄, sub_self]
    obtain ⟨w, ew⟩ := x₃₀ _ this
    obtain ⟨m'', y₂, e₂⟩ := h₂.1 w
    refine ⟨max m' m'', S₃.r m' _ (Nat.le_max_left _ _) y₃ - f₂.f _ (S₂.r m'' _ (Nat.le_max_right _ _) y₂), ?_⟩
    rw [map_sub, S₃.br, ← f₂.fb, S₂.br, e₂, ew, sub_sub_cancel]
  · have : S₄.b m (f₃.f m y) = 0 := by rw [← f₃.fb, hy, map_zero]
    obtain ⟨m', hm, e₄⟩ := h₄.2 m _ this
    rw [← f₃.fr] at e₄
    obtain ⟨y₂, e₂⟩ := x₃ m' _ e₄
    have : f₂.f₀ (S₂.b m' y₂) = 0 := by rw [f₂.fb, e₂, S₃.br, hy]
    obtain ⟨w, ew⟩ := x₂₀ _ this
    obtain ⟨m'', y₁, e₁⟩ := h₁.1 w
    have : S₂.b (max m' m'') (S₂.r m' _ (Nat.le_max_left _ _) y₂ - f₁.f _ (S₁.r m'' _ (Nat.le_max_right _ _) y₁)) = 0 := by
      rw [map_sub, S₂.br, ← f₁.fb, S₁.br, e₁, ew, sub_self]
    obtain ⟨M, hM, e⟩ := h₂.2 _ _ this
    refine ⟨M, Nat.le_trans hm (Nat.le_trans (Nat.le_max_left _ _) hM), ?_⟩
    rw [← S₃.rr m m' M hm (Nat.le_trans (Nat.le_max_left _ _) hM), ← e₂, ← f₂.fr, ← S₂.rr m' (max m' m'') M (Nat.le_max_left _ _) hM]
    rw [map_sub, sub_eq_zero] at e
    rw [e, ← f₁.fr, c₁]
end AbelianDirectSystem
end NearbyCycles
namespace NearbyCycles
namespace AbelianDirectSystem
variable {Λ : Type} [CommRing Λ]
theorem ca {Y : SmallScheme₂} {K L M N : D Λ Y} {a b c ab bc abc : ℤ} (α : DerivedArrowOver (𝟙 Y) a K L) (φ : DerivedArrowOver (𝟙 Y) b L M)
    (ψ : DerivedArrowOver (𝟙 Y) c M N) (h₁ : a + b = ab) (h₂ : b + c = bc) (h₃ : ab + c = abc) :
    (α.comp φ (𝟙 Y) ab).comp ψ (𝟙 Y) abc = α.comp (φ.comp ψ (𝟙 Y) bc) (𝟙 Y) abc :=
  DerivedArrowOver.comp_assoc α φ ψ (by simp) (by simp) (by simp) h₁ h₂ h₃
def cL {Y : SmallScheme₂} {K L : D Λ Y} {d : ℤ} (φ : DerivedArrowOver (𝟙 Y) d K L) (n k : ℤ) (h : d + n = k) : EtaleHypercohomology L n →+ EtaleHypercohomology K k where
  toFun c := φ.comp c (𝟙 Y) k
  map_zero' := DerivedArrowOver.comp_zero φ _ _
  map_add' x y := DerivedArrowOver.comp_add φ x y _ _
theorem cL_apply {Y : SmallScheme₂} {K L : D Λ Y} {d : ℤ} (φ : DerivedArrowOver (𝟙 Y) d K L) (n k : ℤ) (h : d + n = k) (c : EtaleHypercohomology L n) :
    cL φ n k h c = φ.comp c (𝟙 Y) k := rfl
theorem cL_bijective_of_isCartesian {Y : SmallScheme₂} {K L : D Λ Y} {d : ℤ} (φ : DerivedArrowOver (𝟙 Y) d K L) (hφ : φ.IsCartesianOfDegree) (n k : ℤ) (h : d + n = k) :
    Function.Bijective (cL φ n k h) :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 hφ).bij (𝟙 Y) (𝟙 Y) (by simp) n k h (done Λ Y)
variable (Λ) in
structure DerivedDirectSystem (Y : SmallScheme₂) where
  W : ℕ → D Λ Y
  W₀ : D Λ Y
  ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 Y) 0 (W m') (W m)
  β : ∀ m, DerivedArrowOver (𝟙 Y) 0 W₀ (W m)
  hβ : ∀ m m' (h : m ≤ m'), (β m').comp (ρ m m' h) (𝟙 Y) 0 = β m
  hρ : ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), (ρ m' m'' h').comp (ρ m m' h) (𝟙 Y) 0 = ρ m m'' (Nat.le_trans h h')
variable {Y : SmallScheme₂}
def DerivedDirectSystem.hs (S : DerivedDirectSystem Λ Y) (n : ℤ) : AbelianDirectSystem.DirectSystemCocone.{1} where
  A m := EtaleHypercohomology (S.W m) n
  A₀ := EtaleHypercohomology S.W₀ n
  r m m' h := cL (S.ρ m m' h) n n (zero_add n)
  b m := cL (S.β m) n n (zero_add n)
  br m m' h y := by
    simp only [cL_apply]
    rw [← ca _ _ _ (add_zero 0) (zero_add n) (zero_add n), S.hβ]
  rr m m' m'' h h' y := by
    simp only [cL_apply]
    rw [← ca _ _ _ (add_zero 0) (zero_add n) (zero_add n), S.hρ]
def DerivedDirectSystem.IsColimitInDegree (S : DerivedDirectSystem Λ Y) (n : ℤ) : Prop := (S.hs n).IsColimitOfSystem
structure DerivedSystemHom (S S' : DerivedDirectSystem Λ Y) (d : ℤ) where
  φ : ∀ m, DerivedArrowOver (𝟙 Y) d (S.W m) (S'.W m)
  φ₀ : DerivedArrowOver (𝟙 Y) d S.W₀ S'.W₀
  hr : ∀ m m' (h : m ≤ m'), (S.ρ m m' h).comp (φ m) (𝟙 Y) d = (φ m').comp (S'.ρ m m' h) (𝟙 Y) d
  hb : ∀ m, (S.β m).comp (φ m) (𝟙 Y) d = φ₀.comp (S'.β m) (𝟙 Y) d
variable {S S' : DerivedDirectSystem Λ Y} {d : ℤ}
def DerivedSystemHom.mo (M : DerivedSystemHom S S' d) (n k : ℤ) (h : d + n = k) : AbelianDirectSystem.DirectSystemHom (S'.hs n) (S.hs k) where
  f m := cL (M.φ m) n k h
  f₀ := cL M.φ₀ n k h
  fr m m' hm (y : EtaleHypercohomology (S'.W m) n) := by
    change (M.φ m').comp ((S'.ρ m m' hm).comp y (𝟙 Y) n) (𝟙 Y) k = (S.ρ m m' hm).comp ((M.φ m).comp y (𝟙 Y) k) (𝟙 Y) k
    rw [← ca _ _ _ (add_zero d) (zero_add n) h, ← ca _ _ _ (zero_add d) h h, M.hr]
  fb m (y : EtaleHypercohomology (S'.W m) n) := by
    change M.φ₀.comp ((S'.β m).comp y (𝟙 Y) n) (𝟙 Y) k = (S.β m).comp ((M.φ m).comp y (𝟙 Y) k) (𝟙 Y) k
    rw [← ca _ _ _ (add_zero d) (zero_add n) h, ← ca _ _ _ (zero_add d) h h, M.hb]
theorem DerivedSystemHom.mo_f_apply (M : DerivedSystemHom S S' d) (n k : ℤ) (h : d + n = k) (m : ℕ) (c : EtaleHypercohomology (S'.W m) n) :
    (M.mo n k h).f m c = (M.φ m).comp c (𝟙 Y) k := rfl
theorem DerivedSystemHom.mo_f_zero_apply (M : DerivedSystemHom S S' d) (n k : ℤ) (h : d + n = k) (c : EtaleHypercohomology S'.W₀ n) :
    (M.mo n k h).f₀ c = M.φ₀.comp c (𝟙 Y) k := rfl
theorem DerivedSystemHom.ci_iff (M : DerivedSystemHom S S' d) (hc : ∀ m, (M.φ m).IsCartesianOfDegree) (h₀ : M.φ₀.IsCartesianOfDegree) (n k : ℤ) (h : d + n = k) :
    S'.IsColimitInDegree n ↔ S.IsColimitInDegree k :=
  ⟨AbelianDirectSystem.ci_fwd (M.mo n k h) (fun m => cL_bijective_of_isCartesian _ (hc m) n k h) (cL_bijective_of_isCartesian _ h₀ n k h),
   AbelianDirectSystem.ci_of_bijective (M.mo n k h) (fun m => cL_bijective_of_isCartesian _ (hc m) n k h) (cL_bijective_of_isCartesian _ h₀ n k h)⟩
end AbelianDirectSystem
end NearbyCycles
namespace NearbyCycles
namespace AbelianDirectSystem
open AbelianDirectSystem
variable {Λ : Type} [CommRing Λ] {X T : SmallScheme₂}
theorem exists_pullback_hom_comp_cart {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (a : T ⟶ X) :
    ∃ β : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ a).obj K) ((derivedEtalePullback Λ a).obj L),
      β.comp (DerivedArrowOver.cartesianArrow a L) a 0 = (DerivedArrowOver.cartesianArrow a K).comp α a 0 :=
  ((DerivedArrowOver.cart_isCartesianOfDegree a L).bij (𝟙 T) a (by simp) 0 0 (by simp) _).2 _
theorem apb_comp_cart₂ {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (a : T ⟶ X) :
    (auxTermNine Λ α a).comp (DerivedArrowOver.cartesianArrow a L) a 0 = (DerivedArrowOver.cartesianArrow a K).comp α a 0 :=
  Classical.epsilon_spec (exists_pullback_hom_comp_cart α a)
theorem eq_arrowPullback_of_comm {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (a : T ⟶ X)
    (β : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ a).obj K) ((derivedEtalePullback Λ a).obj L))
    (h : β.comp (DerivedArrowOver.cartesianArrow a L) a 0 = (DerivedArrowOver.cartesianArrow a K).comp α a 0) : β = auxTermNine Λ α a :=
  ((DerivedArrowOver.cart_isCartesianOfDegree a L).bij (𝟙 T) a (by simp) 0 0 (by simp) _).1 (h.trans (apb_comp_cart₂ α a).symm)
theorem apb_comp_eq_comp_apb {K L M : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (α' : DerivedArrowOver (𝟙 X) 0 L M) (a : T ⟶ X) :
    auxTermNine Λ (α.comp α' (𝟙 X) 0) a = (auxTermNine Λ α a).comp (auxTermNine Λ α' a) (𝟙 T) 0 := by
  refine (eq_arrowPullback_of_comm _ _ _ ?_).symm
  rw [DerivedArrowOver.comp_assoc (ef := 𝟙 T) (fg := a) (efg := a) _ _ _ (by simp) (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0), apb_comp_cart₂,
    ← DerivedArrowOver.comp_assoc (ef := a) (fg := a) (efg := a) _ _ _ (by simp) (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0), apb_comp_cart₂,
    DerivedArrowOver.comp_assoc (ef := a) (fg := 𝟙 X) (efg := a) _ _ _ (by simp) (by simp) (by simp) (add_zero 0) (add_zero 0) (add_zero 0)]
def pull (S : DerivedDirectSystem Λ X) (a : T ⟶ X) : DerivedDirectSystem Λ T where
  W m := (derivedEtalePullback Λ a).obj (S.W m)
  W₀ := (derivedEtalePullback Λ a).obj S.W₀
  ρ m m' h := auxTermNine Λ (S.ρ m m' h) a
  β m := auxTermNine Λ (S.β m) a
  hβ m m' h := by rw [← apb_comp_eq_comp_apb, S.hβ]
  hρ m m' m'' h h' := by rw [← apb_comp_eq_comp_apb, S.hρ]
theorem isCohomologyColimitAt_iff (S : DerivedDirectSystem Λ X) (a : T ⟶ X) : IsCohomologyColimitAt Λ S.W S.W₀ S.ρ S.β a ↔ ∀ n, (pull S a).IsColimitInDegree n := by
  unfold IsCohomologyColimitAt
  simp only [DerivedArrowOver.act_id_map]
  rfl
def idM (S : DerivedDirectSystem Λ X) : DerivedSystemHom (pull S (𝟙 X)) S 0 where
  φ m := DerivedArrowOver.cartesianArrow (𝟙 X) (S.W m)
  φ₀ := DerivedArrowOver.cartesianArrow (𝟙 X) S.W₀
  hr m m' h := apb_comp_cart₂ (S.ρ m m' h) (𝟙 X)
  hb m := apb_comp_cart₂ (S.β m) (𝟙 X)
theorem ci_id (S : DerivedDirectSystem Λ X) (n : ℤ) (h : S.IsColimitInDegree n) : (pull S (𝟙 X)).IsColimitInDegree n :=
  ((idM S).ci_iff (fun _ => DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) n n (zero_add n)).1 h
theorem pull_tri {K₁ K₂ K₃ : D Λ X} (Tr : Tri K₁ K₂ K₃) (a : T ⟶ X) :
    ∃ T' : Tri ((derivedEtalePullback Λ a).obj K₁) ((derivedEtalePullback Λ a).obj K₂) ((derivedEtalePullback Λ a).obj K₃),
      T'.a = auxTermNine Λ Tr.a a ∧ T'.b = auxTermNine Λ Tr.b a := by
  obtain ⟨T', h⟩ := Tri.exists_pull Tr a (DerivedArrowOver.cartesianArrow a K₁) (DerivedArrowOver.cartesianArrow a K₂) (DerivedArrowOver.cartesianArrow a K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact ⟨T', eq_arrowPullback_of_comm _ _ _ h.a, eq_arrowPullback_of_comm _ _ _ h.b⟩
end AbelianDirectSystem
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DirectSystemTruncation
open AbelianDirectSystem
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
theorem ge_mono {K : D Λ Y} {p q : ℤ} (h : p ≤ q) (hK : K.IsGE q) : K.IsGE p := by
  have := hK; exact DerivedCategory.TStructure.t.isGE_of_ge K p q h
theorem le_mono {K : D Λ Y} {p q : ℤ} (h : p ≤ q) (hK : K.IsLE p) : K.IsLE q := by
  have := hK; exact DerivedCategory.TStructure.t.isLE_of_le K p q h
theorem ca0 {K L M N : D Λ Y} (α : DerivedArrowOver (𝟙 Y) 0 K L) (φ : DerivedArrowOver (𝟙 Y) 0 L M) (ψ : DerivedArrowOver (𝟙 Y) 0 M N) :
    (α.comp φ (𝟙 Y) 0).comp ψ (𝟙 Y) 0 = α.comp (φ.comp ψ (𝟙 Y) 0) (𝟙 Y) 0 :=
  ca α φ ψ (add_zero 0) (add_zero 0) (add_zero 0)
theorem graded_comp_sub {K L M : D Λ Y} {p q r : ℤ} (φ : DerivedArrowOver (𝟙 Y) p K L) (ψ ψ' : DerivedArrowOver (𝟙 Y) q L M) (h : p + q = r) :
    φ.comp (ψ - ψ') (𝟙 Y) r = φ.comp ψ (𝟙 Y) r - φ.comp ψ' (𝟙 Y) r := by
  rw [eq_sub_iff_add_eq, ← DerivedArrowOver.comp_add, sub_add_cancel]
theorem graded_sub_comp {K L M : D Λ Y} {p q r : ℤ} (φ φ' : DerivedArrowOver (𝟙 Y) p K L) (ψ : DerivedArrowOver (𝟙 Y) q L M) (h : p + q = r) :
    (φ - φ').comp ψ (𝟙 Y) r = φ.comp ψ (𝟙 Y) r - φ'.comp ψ (𝟙 Y) r := by
  rw [eq_sub_iff_add_eq, ← DerivedArrowOver.add_comp, sub_add_cancel]
structure Tr (K : D Λ Y) (b : ℤ) where
  K₁ : D Λ Y
  K₃ : D Λ Y
  T : Tri K₁ K K₃
  le : K₁.IsLE b
  ge : K₃.IsGE (b + 1)
  ge₁ : ∀ a, K.IsGE a → K₁.IsGE a
  le₃ : ∀ c, K.IsLE c → K₃.IsLE c
theorem tr_ex (K : D Λ Y) (b : ℤ) : Nonempty (Tr K b) := by
  obtain ⟨K₁, K₃, T, h1, h3, h1', h3'⟩ := exists_trunc K b
  exact ⟨⟨K₁, K₃, T, h1, h3, h1', h3'⟩⟩
def tr (K : D Λ Y) (b : ℤ) : Tr K b := Classical.choice (tr_ex K b)
variable {b : ℤ} {K L M : D Λ Y}
theorem uniq₁ (tK : Tr K b) (tL : Tr L b) (γ γ' : DerivedArrowOver (𝟙 Y) 0 tK.K₁ tL.K₁)
    (h : tK.T.a.comp γ (𝟙 Y) 0 = tK.T.a.comp γ' (𝟙 Y) 0) : γ = γ' := by
  have e : tK.T.a.comp (γ - γ') (𝟙 Y) 0 = 0 := by rw [graded_comp_sub _ _ _ (add_zero 0), h, sub_self]
  obtain ⟨y, hy⟩ := tK.T.ex₁ (-1) 0 (by norm_num) tL.K₁ (γ - γ') e
  have := tK.ge; have := tL.le
  have : y = 0 := DerivedArrowOver.eq_zero_of_le y (b + 1) b (by omega)
  rw [this, DerivedArrowOver.comp_zero] at hy
  exact sub_eq_zero.1 hy.symm
theorem uniq₃ (tK : Tr K b) (tL : Tr L b) (γ γ' : DerivedArrowOver (𝟙 Y) 0 tK.K₃ tL.K₃)
    (h : γ.comp tL.T.b (𝟙 Y) 0 = γ'.comp tL.T.b (𝟙 Y) 0) : γ = γ' := by
  have e : (γ - γ').comp tL.T.b (𝟙 Y) 0 = 0 := by rw [graded_sub_comp _ _ _ (add_zero 0), h, sub_self]
  obtain ⟨y, hy⟩ := tL.T.triangle_coexact_third (𝟙 Y) (-1) 0 (by norm_num) tK.K₃ (γ - γ') e
  have := tK.ge; have := tL.le
  have : y = 0 := DerivedArrowOver.eq_zero_of_le y (b + 1) b (by omega)
  rw [this, DerivedArrowOver.zero_comp] at hy
  exact sub_eq_zero.1 hy.symm
theorem exists_truncation_triangle_arrow (tK : Tr K b) (tL : Tr L b) (α : DerivedArrowOver (𝟙 Y) 0 K L) :
    ∃ p : DerivedArrowOver (𝟙 Y) 0 tK.K₁ tL.K₁ × DerivedArrowOver (𝟙 Y) 0 tK.K₃ tL.K₃, tK.T.Arr tL.T (𝟙 Y) p.1 α p.2 := by
  have := tK.ge; have := tL.le
  have z : tK.T.b.comp (α.comp tL.T.a (𝟙 Y) 0) (𝟙 Y) 0 = 0 := DerivedArrowOver.eq_zero_of_le _ (b + 1) b (by omega)
  obtain ⟨φ₁, h₁⟩ := tK.T.ex₂ 0 tL.K₁ _ z
  obtain ⟨φ₃, h₃⟩ := tK.T.complete₃ tL.T φ₁ α h₁
  exact ⟨(φ₁, φ₃), h₃⟩
def ta (tK : Tr K b) (tL : Tr L b) (α : DerivedArrowOver (𝟙 Y) 0 K L) : DerivedArrowOver (𝟙 Y) 0 tK.K₁ tL.K₁ × DerivedArrowOver (𝟙 Y) 0 tK.K₃ tL.K₃ :=
  Classical.choose (exists_truncation_triangle_arrow tK tL α)
theorem arr_ta (tK : Tr K b) (tL : Tr L b) (α : DerivedArrowOver (𝟙 Y) 0 K L) :
    tK.T.Arr tL.T (𝟙 Y) (ta tK tL α).1 α (ta tK tL α).2 :=
  Classical.choose_spec (exists_truncation_triangle_arrow tK tL α)
theorem ta_fst_comp (tK : Tr K b) (tL : Tr L b) (tM : Tr M b) (α : DerivedArrowOver (𝟙 Y) 0 K L) (α' : DerivedArrowOver (𝟙 Y) 0 L M) :
    (ta tK tL α).1.comp (ta tL tM α').1 (𝟙 Y) 0 = (ta tK tM (α.comp α' (𝟙 Y) 0)).1 := by
  refine uniq₁ tK tM _ _ ?_
  rw [← ca0 tK.T.a (ta tK tL α).1 (ta tL tM α').1, (arr_ta tK tL α).a, ca0 α tL.T.a (ta tL tM α').1,
    (arr_ta tL tM α').a, ← ca0 α α' tM.T.a]
  exact (arr_ta tK tM _).a.symm
theorem ta_snd_comp (tK : Tr K b) (tL : Tr L b) (tM : Tr M b) (α : DerivedArrowOver (𝟙 Y) 0 K L) (α' : DerivedArrowOver (𝟙 Y) 0 L M) :
    (ta tK tL α).2.comp (ta tL tM α').2 (𝟙 Y) 0 = (ta tK tM (α.comp α' (𝟙 Y) 0)).2 := by
  refine uniq₃ tK tM _ _ ?_
  rw [ca0 (ta tK tL α).2 (ta tL tM α').2 tM.T.b, ← (arr_ta tL tM α').b, ← ca0 (ta tK tL α).2 tL.T.b α',
    ← (arr_ta tK tL α).b, ca0 tK.T.b α α']
  exact (arr_ta tK tM _).b
def lo (S : DerivedDirectSystem Λ Y) (b : ℤ) : DerivedDirectSystem Λ Y where
  W m := (tr (S.W m) b).K₁
  W₀ := (tr S.W₀ b).K₁
  ρ m m' h := (ta (tr (S.W m') b) (tr (S.W m) b) (S.ρ m m' h)).1
  β m := (ta (tr S.W₀ b) (tr (S.W m) b) (S.β m)).1
  hβ m m' h := by rw [ta_fst_comp, S.hβ]
  hρ m m' m'' h h' := by rw [ta_fst_comp, S.hρ]
def hi (S : DerivedDirectSystem Λ Y) (b : ℤ) : DerivedDirectSystem Λ Y where
  W m := (tr (S.W m) b).K₃
  W₀ := (tr S.W₀ b).K₃
  ρ m m' h := (ta (tr (S.W m') b) (tr (S.W m) b) (S.ρ m m' h)).2
  β m := (ta (tr S.W₀ b) (tr (S.W m) b) (S.β m)).2
  hβ m m' h := by rw [ta_snd_comp, S.hβ]
  hρ m m' m'' h h' := by rw [ta_snd_comp, S.hρ]
def ma (S : DerivedDirectSystem Λ Y) (b : ℤ) : DerivedSystemHom S (lo S b) 0 where
  φ m := (tr (S.W m) b).T.a
  φ₀ := (tr S.W₀ b).T.a
  hr m m' h := (arr_ta _ _ (S.ρ m m' h)).a.symm
  hb m := (arr_ta _ _ (S.β m)).a.symm
def mb (S : DerivedDirectSystem Λ Y) (b : ℤ) : DerivedSystemHom (hi S b) S 0 where
  φ m := (tr (S.W m) b).T.b
  φ₀ := (tr S.W₀ b).T.b
  hr m m' h := (arr_ta _ _ (S.ρ m m' h)).b.symm
  hb m := (arr_ta _ _ (S.β m)).b.symm
def mc (S : DerivedDirectSystem Λ Y) (b : ℤ) : DerivedSystemHom (lo S b) (hi S b) 1 where
  φ m := (tr (S.W m) b).T.c
  φ₀ := (tr S.W₀ b).T.c
  hr m m' h := (arr_ta _ _ (S.ρ m m' h)).c.symm
  hb m := (arr_ta _ _ (S.β m)).c.symm
end DirectSystemTruncation
end NearbyCycles
namespace NearbyCycles
namespace DirectSystemTruncation
open AbelianDirectSystem DirectSystemTruncation
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
theorem ci_five (S : DerivedDirectSystem Λ Y) (b n : ℤ) (h₁ : (hi S b).IsColimitInDegree (n - 1)) (h₂ : (lo S b).IsColimitInDegree n) (h₄ : (hi S b).IsColimitInDegree n)
    (h₅ : (lo S b).IsColimitInDegree (n + 1)) : S.IsColimitInDegree n := by
  refine AbelianDirectSystem.five ((mc S b).mo (n - 1) n (by omega)) ((ma S b).mo n n (zero_add n))
    ((mb S b).mo n n (zero_add n)) ((mc S b).mo n (n + 1) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ h₁ h₂ h₄ h₅
  · intro (z : EtaleHypercohomology S.W₀ n)
    change (tr S.W₀ b).T.c.comp ((tr S.W₀ b).T.b.comp z (𝟙 Y) n) (𝟙 Y) (n + 1) = 0
    rw [← ca (tr S.W₀ b).T.c (tr S.W₀ b).T.b z (add_zero 1) (zero_add n) (add_comm 1 n), Tri.c_b, DerivedArrowOver.zero_comp]
  · intro m (y : EtaleHypercohomology (tr (S.W m) b).K₃ (n - 1))
    change (tr (S.W m) b).T.a.comp ((tr (S.W m) b).T.c.comp y (𝟙 Y) n) (𝟙 Y) n = 0
    rw [← ca (tr (S.W m) b).T.a (tr (S.W m) b).T.c y (zero_add 1) (by omega) (by omega), Tri.a_c, DerivedArrowOver.zero_comp]
  · intro m (y : EtaleHypercohomology (tr (S.W m) b).K₃ n) h
    exact (tr (S.W m) b).T.ex₃ n (n + 1) (by omega) _ y h
  · intro (z : EtaleHypercohomology S.W₀ n) h
    exact (tr S.W₀ b).T.ex₂ n _ z h
  · intro m (y : EtaleHypercohomology (S.W m) n) h
    exact (tr (S.W m) b).T.ex₂ n _ y h
  · intro (z : EtaleHypercohomology (tr S.W₀ b).K₁ n) h
    exact (tr S.W₀ b).T.ex₁ (n - 1) n (by omega) _ z h
def pullbackSystemMapZero {S S' : DerivedDirectSystem Λ Y} (M : DerivedSystemHom S S' 0) {T : SmallScheme₂} (a : T ⟶ Y) : DerivedSystemHom (pull S a) (pull S' a) 0 where
  φ m := auxTermNine Λ (M.φ m) a
  φ₀ := auxTermNine Λ M.φ₀ a
  hr m m' h := by
    change (auxTermNine Λ _ a).comp (auxTermNine Λ _ a) (𝟙 T) 0 = (auxTermNine Λ _ a).comp (auxTermNine Λ _ a) (𝟙 T) 0
    rw [← apb_comp_eq_comp_apb, ← apb_comp_eq_comp_apb, M.hr]
  hb m := by
    change (auxTermNine Λ _ a).comp (auxTermNine Λ _ a) (𝟙 T) 0 = (auxTermNine Λ _ a).comp (auxTermNine Λ _ a) (𝟙 T) 0
    rw [← apb_comp_eq_comp_apb, ← apb_comp_eq_comp_apb, M.hb]
theorem a_bij {Z : SmallScheme₂} {K₁ K₂ K₃ : D Λ Z} (T : Tri K₁ K₂ K₃) (k : ℤ) (h : K₃.IsGE (k + 1)) :
    Function.Bijective (cL T.a k k (zero_add k)) := by
  have := h; exact T.bijective_HH_comp_of_isGE k
theorem b_bij {Z : SmallScheme₂} {K₁ K₂ K₃ : D Λ Z} (T : Tri K₁ K₂ K₃) (k : ℤ) (h₁ : Subsingleton (EtaleHypercohomology K₁ k))
    (h₂ : Subsingleton (EtaleHypercohomology K₁ (k + 1))) : Function.Bijective (cL T.b k k (zero_add k)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨w, rfl⟩ := T.ex₂ k _ y hy
    rw [Subsingleton.elim w 0, DerivedArrowOver.comp_zero]
  · obtain ⟨x, hx⟩ := T.ex₃ k (k + 1) (by omega) _ y (Subsingleton.elim _ _)
    exact ⟨x, hx⟩
theorem sub_le {Ω : Type} [Field Ω] [IsAlgClosed Ω] (K : D Λ (Sp Ω)) (b k : ℤ) (hK : K.IsLE b) (hk : b < k) :
    Subsingleton (EtaleHypercohomology K k) := (isLE_iff_hypercohomology K b).1 hK k hk
theorem sub_ge {Z : SmallScheme₂} (K : D Λ Z) (b k : ℤ) (hK : K.IsGE (b + 1)) (hk : k ≤ b) : Subsingleton (EtaleHypercohomology K k) := by
  have := hK
  exact ⟨fun c d => by rw [DerivedArrowOver.HH_eq_zero_of_isGE K b k hk c, DerivedArrowOver.HH_eq_zero_of_isGE K b k hk d]⟩
variable {T : SmallScheme₂}
theorem lo_pt (S : DerivedDirectSystem Λ Y) (b : ℤ) (a : T ⟶ Y) (k : ℤ) (hk : k ≤ b) (h : (pull S a).IsColimitInDegree k) :
    (pull (lo S b) a).IsColimitInDegree k := by
  refine AbelianDirectSystem.ci_of_bijective ((pullbackSystemMapZero (ma S b) a).mo k k (zero_add k)) (fun m => ?_) ?_ h
  · obtain ⟨T', ha, -⟩ := pull_tri (tr (S.W m) b).T a
    have := (tr (S.W m) b).ge
    have := a_bij T' k (ge_mono (by omega) (inferInstance : ((derivedEtalePullback Λ a).obj (tr (S.W m) b).K₃).IsGE (b + 1)))
    rw [ha] at this
    exact this
  · obtain ⟨T', ha, -⟩ := pull_tri (tr S.W₀ b).T a
    have := (tr S.W₀ b).ge
    have := a_bij T' k (ge_mono (by omega) (inferInstance : ((derivedEtalePullback Λ a).obj (tr S.W₀ b).K₃).IsGE (b + 1)))
    rw [ha] at this
    exact this
theorem hi_pt (S : DerivedDirectSystem Λ Y) (b : ℤ) (x : GPt Y) (k : ℤ) (hk : b < k) (h : (pull S x.x).IsColimitInDegree k) :
    (pull (hi S b) x.x).IsColimitInDegree k := by
  refine AbelianDirectSystem.ci_fwd ((pullbackSystemMapZero (mb S b) x.x).mo k k (zero_add k)) (fun m => ?_) ?_ h
  · obtain ⟨T', -, hb⟩ := pull_tri (tr (S.W m) b).T x.x
    have := (tr (S.W m) b).le
    have := b_bij T' k (sub_le _ b k inferInstance hk) (sub_le _ b (k + 1) inferInstance (by omega))
    rw [hb] at this
    exact this
  · obtain ⟨T', -, hb⟩ := pull_tri (tr S.W₀ b).T x.x
    have := (tr S.W₀ b).le
    have := b_bij T' k (sub_le _ b k inferInstance hk) (sub_le _ b (k + 1) inferInstance (by omega))
    rw [hb] at this
    exact this
theorem lo_all (S : DerivedDirectSystem Λ Y) (b : ℤ) (h : ∀ x : GPt Y, ∀ k, (pull S x.x).IsColimitInDegree k) (x : GPt Y) (k : ℤ) :
    (pull (lo S b) x.x).IsColimitInDegree k := by
  by_cases hk : k ≤ b
  · exact lo_pt S b x.x k hk (h x k)
  · refine AbelianDirectSystem.ci_sub (fun m => ?_) ?_
    · have := (tr (S.W m) b).le
      exact sub_le _ b k (inferInstance : ((derivedEtalePullback Λ x.x).obj (tr (S.W m) b).K₁).IsLE b) (by omega)
    · have := (tr S.W₀ b).le
      exact sub_le _ b k (inferInstance : ((derivedEtalePullback Λ x.x).obj (tr S.W₀ b).K₁).IsLE b) (by omega)
theorem hi_all (S : DerivedDirectSystem Λ Y) (b : ℤ) (h : ∀ x : GPt Y, ∀ k, (pull S x.x).IsColimitInDegree k) (x : GPt Y) (k : ℤ) :
    (pull (hi S b) x.x).IsColimitInDegree k := by
  by_cases hk : b < k
  · exact hi_pt S b x k hk (h x k)
  · refine AbelianDirectSystem.ci_sub (fun m => ?_) ?_
    · have := (tr (S.W m) b).ge
      exact sub_ge _ b k (inferInstance : ((derivedEtalePullback Λ x.x).obj (tr (S.W m) b).K₃).IsGE (b + 1)) (by omega)
    · have := (tr S.W₀ b).ge
      exact sub_ge _ b k (inferInstance : ((derivedEtalePullback Λ x.x).obj (tr S.W₀ b).K₃).IsGE (b + 1)) (by omega)
end DirectSystemTruncation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DirectSystemPullback
open AbelianDirectSystem DirectSystemTruncation
variable {Λ : Type} [CommRing Λ] {X T : SmallScheme₂}
theorem ci_tgt {S S' : AbelianDirectSystem.DirectSystemCocone.{1}} (M : AbelianDirectSystem.DirectSystemHom S S') (hf : ∀ m, Function.Bijective (M.f m)) (hS : S.IsColimitOfSystem)
    (hT : S'.IsColimitOfSystem) : Function.Bijective M.f₀ := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun z => ?_⟩
  · obtain ⟨m, y, rfl⟩ := hS.1 w
    rw [M.fb] at hw
    obtain ⟨m', h, e⟩ := hT.2 m _ hw
    rw [← M.fr] at e
    rw [← S.br m m' h, (injective_iff_map_eq_zero _).1 (hf m').1 _ e, map_zero]
  · obtain ⟨m, y, rfl⟩ := hT.1 z
    obtain ⟨y', rfl⟩ := (hf m).2 y
    exact ⟨S.b m y', M.fb m y'⟩
def pullbackHomOfDegree {K L : D Λ X} {d : ℤ} (α : DerivedArrowOver (𝟙 X) d K L) (a : T ⟶ X) : DerivedArrowOver (𝟙 T) d ((derivedEtalePullback Λ a).obj K) ((derivedEtalePullback Λ a).obj L) :=
  Classical.epsilon fun β => β.comp (DerivedArrowOver.cartesianArrow a L) a d = (DerivedArrowOver.cartesianArrow a K).comp α a d
theorem pullbackHomOfDegree_ex {K L : D Λ X} {d : ℤ} (α : DerivedArrowOver (𝟙 X) d K L) (a : T ⟶ X) :
    ∃ β : DerivedArrowOver (𝟙 T) d ((derivedEtalePullback Λ a).obj K) ((derivedEtalePullback Λ a).obj L), β.comp (DerivedArrowOver.cartesianArrow a L) a d = (DerivedArrowOver.cartesianArrow a K).comp α a d :=
  ((DerivedArrowOver.cart_isCartesianOfDegree a L).bij (𝟙 T) a (by simp) d d (add_zero d) _).2 _
theorem pullbackHomOfDegree_spec {K L : D Λ X} {d : ℤ} (α : DerivedArrowOver (𝟙 X) d K L) (a : T ⟶ X) :
    (pullbackHomOfDegree α a).comp (DerivedArrowOver.cartesianArrow a L) a d = (DerivedArrowOver.cartesianArrow a K).comp α a d :=
  Classical.epsilon_spec (pullbackHomOfDegree_ex α a)
theorem pullbackHomOfDegree_eq {K L : D Λ X} {d : ℤ} (α : DerivedArrowOver (𝟙 X) d K L) (a : T ⟶ X)
    (β : DerivedArrowOver (𝟙 T) d ((derivedEtalePullback Λ a).obj K) ((derivedEtalePullback Λ a).obj L))
    (h : β.comp (DerivedArrowOver.cartesianArrow a L) a d = (DerivedArrowOver.cartesianArrow a K).comp α a d) : β = pullbackHomOfDegree α a :=
  ((DerivedArrowOver.cart_isCartesianOfDegree a L).bij (𝟙 T) a (by simp) d d (add_zero d) _).1 (h.trans (pullbackHomOfDegree_spec α a).symm)
theorem pullbackHomOfDegree_zero {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (a : T ⟶ X) : pullbackHomOfDegree α a = auxTermNine Λ α a := rfl
theorem pullbackHomOfDegree_comp {K L M : D Λ X} {p q r : ℤ} (α : DerivedArrowOver (𝟙 X) p K L) (α' : DerivedArrowOver (𝟙 X) q L M) (h : p + q = r)
    (a : T ⟶ X) : pullbackHomOfDegree (α.comp α' (𝟙 X) r) a = (pullbackHomOfDegree α a).comp (pullbackHomOfDegree α' a) (𝟙 T) r := by
  refine (pullbackHomOfDegree_eq _ _ _ ?_).symm
  rw [DerivedArrowOver.comp_assoc (ef := 𝟙 T) (fg := a) (efg := a) _ _ _ (by simp) (by simp) (by simp) h (add_zero q) (add_zero r),
    pullbackHomOfDegree_spec,
    ← DerivedArrowOver.comp_assoc (ef := a) (fg := a) (efg := a) _ _ _ (by simp) (by simp) (by simp) (add_zero p) (zero_add q) h,
    pullbackHomOfDegree_spec,
    DerivedArrowOver.comp_assoc (ef := a) (fg := 𝟙 X) (efg := a) _ _ _ (by simp) (by simp) (by simp) (zero_add p) h h]
theorem pullbackHomOfDegree_isCartesian {K L : D Λ X} {d : ℤ} {α : DerivedArrowOver (𝟙 X) d K L} (hα : α.IsCartesianOfDegree) (a : T ⟶ X) : (pullbackHomOfDegree α a).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := a) (k := d) (by simp) (add_zero d)
    (by rw [pullbackHomOfDegree_spec]; exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree a K) hα (by simp) (zero_add d)) (DerivedArrowOver.cart_isCartesianOfDegree a L)
def pullbackSystemMap {S S' : DerivedDirectSystem Λ X} {d : ℤ} (M : DerivedSystemHom S S' d) (a : T ⟶ X) : DerivedSystemHom (pull S a) (pull S' a) d where
  φ m := pullbackHomOfDegree (M.φ m) a
  φ₀ := pullbackHomOfDegree M.φ₀ a
  hr m m' h := by
    change (pullbackHomOfDegree (S.ρ m m' h) a).comp (pullbackHomOfDegree (M.φ m) a) (𝟙 T) d =
      (pullbackHomOfDegree (M.φ m') a).comp (pullbackHomOfDegree (S'.ρ m m' h) a) (𝟙 T) d
    rw [← pullbackHomOfDegree_comp _ _ (zero_add d), ← pullbackHomOfDegree_comp _ _ (add_zero d), M.hr]
  hb m := by
    change (pullbackHomOfDegree (S.β m) a).comp (pullbackHomOfDegree (M.φ m) a) (𝟙 T) d = (pullbackHomOfDegree M.φ₀ a).comp (pullbackHomOfDegree (S'.β m) a) (𝟙 T) d
    rw [← pullbackHomOfDegree_comp _ _ (zero_add d), ← pullbackHomOfDegree_comp _ _ (add_zero d), M.hb]
def dF (F : ℕ → Sh Λ X) (P : Sh Λ X) (σ : ∀ m m', m ≤ m' → (F m ⟶ F m')) (ι : ∀ m, F m ⟶ P)
    (hβ : ∀ m m' h, σ m m' h ≫ ι m' = ι m)
    (hρ : ∀ m m' m'' h h', σ m m' h ≫ σ m' m'' h' = σ m m'' (Nat.le_trans h h')) : DerivedDirectSystem Λ X where
  W m := (singleTerm₂ Λ X).obj (F m)
  W₀ := (singleTerm₂ Λ X).obj P
  ρ m m' h := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (σ m m' h))
  β m := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (ι m))
  hβ m m' h := by rw [DerivedArrowOver.ofD₀_comp, ← Functor.map_comp, hβ]
  hρ m m' m'' h h' := by rw [DerivedArrowOver.ofD₀_comp, ← Functor.map_comp, hρ]
structure SingleDegreeSheaf (K : D Λ X) (c : ℤ) where
  F : Sh Λ X
  e : DerivedArrowOver (𝟙 X) c K ((singleTerm₂ Λ X).obj F)
  ce : e.IsCartesianOfDegree
theorem nonempty_singleDegree_of_isGE_isLE (K : D Λ X) (c : ℤ) (h₁ : K.IsGE c) (h₂ : K.IsLE c) : Nonempty (SingleDegreeSheaf K c) := by
  obtain ⟨F, e, h⟩ := exists_single_isCartesianOfDegree K c
  exact ⟨⟨F, e, h⟩⟩
variable {c : ℤ} {K L M : D Λ X}
theorem exists_sheafMap_comm (gK : SingleDegreeSheaf K c) (gL : SingleDegreeSheaf L c) (α : DerivedArrowOver (𝟙 X) 0 K L) :
    ∃ s : gL.F ⟶ gK.F, gK.e.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map s)) (𝟙 X) c = α.comp gL.e (𝟙 X) c := by
  obtain ⟨ψ, hψ⟩ := (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 gK.ce).bij (𝟙 X) (𝟙 X) (by simp) 0 c (add_zero c) _).2
    (α.comp gL.e (𝟙 X) c)
  obtain ⟨t, rfl⟩ := (DerivedArrowOver.ofD₀_bij _ _).2 ψ
  obtain ⟨s, rfl⟩ := (singleTerm₂ Λ X).map_surjective t
  exact ⟨s, hψ⟩
def sm (gK : SingleDegreeSheaf K c) (gL : SingleDegreeSheaf L c) (α : DerivedArrowOver (𝟙 X) 0 K L) : gL.F ⟶ gK.F := Classical.choose (exists_sheafMap_comm gK gL α)
theorem sheafMap_spec (gK : SingleDegreeSheaf K c) (gL : SingleDegreeSheaf L c) (α : DerivedArrowOver (𝟙 X) 0 K L) :
    gK.e.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (sm gK gL α))) (𝟙 X) c = α.comp gL.e (𝟙 X) c :=
  Classical.choose_spec (exists_sheafMap_comm gK gL α)
theorem eq_of_comp_sgl_map_eq (gK : SingleDegreeSheaf K c) {G : Sh Λ X} (s s' : G ⟶ gK.F)
    (h : gK.e.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map s)) (𝟙 X) c = gK.e.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map s')) (𝟙 X) c) : s = s' :=
  (singleTerm₂ Λ X).map_injective ((DerivedArrowOver.ofD₀_bij _ _).1
    ((((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 gK.ce).bij (𝟙 X) (𝟙 X) (by simp) 0 c (add_zero c) _).1 h))
theorem sheafMap_comp (gK : SingleDegreeSheaf K c) (gL : SingleDegreeSheaf L c) (gM : SingleDegreeSheaf M c) (α : DerivedArrowOver (𝟙 X) 0 K L) (α' : DerivedArrowOver (𝟙 X) 0 L M) :
    sm gL gM α' ≫ sm gK gL α = sm gK gM (α.comp α' (𝟙 X) 0) := by
  apply eq_of_comp_sgl_map_eq gK
  rw [sheafMap_spec gK gM, Functor.map_comp, ← DerivedArrowOver.ofD₀_comp,
    ← ca gK.e _ _ (add_zero c) (add_zero 0) (add_zero c), sheafMap_spec gK gL α,
    ca α gL.e _ (zero_add c) (add_zero c) (add_zero c), sheafMap_spec gL gM α',
    ← ca α α' gM.e (add_zero 0) (zero_add c) (zero_add c)]
end DirectSystemPullback
end NearbyCycles
namespace NearbyCycles
namespace DirectSystemPullback
open AbelianDirectSystem DirectSystemTruncation DirectSystemPullback
variable {Λ : Type} [CommRing Λ] {X T : SmallScheme₂}
theorem ci_dF [IsQuasiCompactSeparated X] (F : ℕ ⥤ Sh Λ X) (c : Cocone F) (hc : IsColimit c)
    (σ : ∀ m m', m ≤ m' → (F.obj m ⟶ F.obj m')) (hβ : ∀ m m' h, σ m m' h ≫ c.ι.app m' = c.ι.app m)
    (hρ : ∀ m m' m'' h h', σ m m' h ≫ σ m' m'' h' = σ m m'' (Nat.le_trans h h'))
    (hσ : ∀ m m' (h : m < m'), σ m m' h.le = F.map (homOfLE h.le)) (j : ℤ) :
    (dF F.obj c.pt σ c.ι.app hβ hρ).IsColimitInDegree j := by
  refine ⟨fun z => ?_, fun m (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj (F.obj m)) j) hy => ?_⟩
  · obtain ⟨m, y, e⟩ := colim_surj F c hc j z
    exact ⟨m, y, (DerivedArrowOver.act_id_map _ _ _).symm.trans e⟩
  · have hy' : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (c.ι.app m))).act y j = 0 := (DerivedArrowOver.act_id_map _ _ _).trans hy
    obtain ⟨k, a, e⟩ := colim_inj F c hc j m y hy'
    have hmk : m < k + 1 := Nat.lt_succ_of_le (leOfHom a)
    refine ⟨k + 1, hmk.le, ?_⟩
    change (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (σ m (k + 1) hmk.le))).comp y (𝟙 X) j = 0
    have : (homOfLE hmk.le : m ⟶ k + 1) = a ≫ homOfLE (Nat.le_succ k) := Subsingleton.elim _ _
    rw [hσ m (k + 1) hmk, this, F.map_comp, Functor.map_comp, ← DerivedArrowOver.ofD₀_comp,
      ca _ _ _ (add_zero 0) (zero_add j) (zero_add j), ← DerivedArrowOver.act_id_map _ y (zero_add j), e, DerivedArrowOver.comp_zero]
def psi (x : T ⟶ X) (G : Sh Λ X) : DerivedArrowOver (𝟙 T) 0 ((singleTerm₂ Λ T).obj ((pb Λ x).obj G)) ((derivedEtalePullback Λ x).obj ((singleTerm₂ Λ X).obj G)) :=
  Classical.choose (((DerivedArrowOver.cart_isCartesianOfDegree x ((singleTerm₂ Λ X).obj G)).bij (𝟙 T) x (by simp) 0 0 (by simp) _).2
    (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj G))))
theorem psi_spec (x : T ⟶ X) (G : Sh Λ X) :
    (psi x G).comp (DerivedArrowOver.cartesianArrow x ((singleTerm₂ Λ X).obj G)) x 0 = DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj G)) :=
  Classical.choose_spec (((DerivedArrowOver.cart_isCartesianOfDegree x ((singleTerm₂ Λ X).obj G)).bij (𝟙 T) x (by simp) 0 0 (by simp) _).2
    (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj G))))
theorem psi_isCartesian (x : T ⟶ X) (G : Sh Λ X) : (psi (Λ := Λ) x G).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x) (k := 0) (by simp) (add_zero 0) (by rw [psi_spec]; exact ofSh_id_isCartesianOfDegree x G)
    (DerivedArrowOver.cart_isCartesianOfDegree x _)
theorem psi_nat (x : T ⟶ X) {G G' : Sh Λ X} (s : G ⟶ G') :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ T).map ((pb Λ x).map s))).comp (psi x G) (𝟙 T) 0 =
      (psi x G').comp (auxTermNine Λ (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map s)) x) (𝟙 T) 0 := by
  apply ((DerivedArrowOver.cart_isCartesianOfDegree x ((singleTerm₂ Λ X).obj G)).bij (𝟙 T) x (by simp) 0 0 (by simp) _).1
  simp only
  rw [DerivedArrowOver.comp_assoc (ef := 𝟙 T) (fg := x) (efg := x) _ _ _ (by simp) (by simp) (by simp) (add_zero 0) (add_zero 0)
      (add_zero 0), psi_spec, ofD_map_comp_ofSh,
    DerivedArrowOver.comp_assoc (ef := 𝟙 T) (fg := x) (efg := x) _ _ _ (by simp) (by simp) (by simp) (add_zero 0) (add_zero 0)
      (add_zero 0), AbelianDirectSystem.apb_comp_cart₂,
    ← DerivedArrowOver.comp_assoc (ef := x) (fg := x) (efg := x) _ _ _ (by simp) (by simp) (by simp) (add_zero 0) (add_zero 0)
      (add_zero 0), psi_spec, ofSh_comp_ofD_map, Category.id_comp, Category.comp_id]
variable (x : T ⟶ X) (F : ℕ → Sh Λ X) (P : Sh Λ X) (σ : ∀ m m', m ≤ m' → (F m ⟶ F m')) (ι : ∀ m, F m ⟶ P)
    (hβ : ∀ m m' h, σ m m' h ≫ ι m' = ι m)
    (hρ : ∀ m m' m'' h h', σ m m' h ≫ σ m' m'' h' = σ m m'' (Nat.le_trans h h'))
include hβ in
theorem hβp : ∀ m m' h, (pb Λ x).map (σ m m' h) ≫ (pb Λ x).map (ι m') = (pb Λ x).map (ι m) := by
  intro m m' h; rw [← Functor.map_comp, hβ]
include hρ in
theorem hρp : ∀ m m' m'' h h', (pb Λ x).map (σ m m' h) ≫ (pb Λ x).map (σ m' m'' h') =
    (pb Λ x).map (σ m m'' (Nat.le_trans h h')) := by
  intro m m' m'' h h'; rw [← Functor.map_comp, hρ]
include hβ hρ
def pullbackSheafSystem : DerivedDirectSystem Λ T :=
  dF (fun m => (pb Λ x).obj (F m)) ((pb Λ x).obj P) (fun m m' h => (pb Λ x).map (σ m m' h))
    (fun m => (pb Λ x).map (ι m)) (hβp x F P σ ι hβ) (hρp x F σ hρ)
def cmp : DerivedSystemHom (pullbackSheafSystem x F P σ ι hβ hρ) (pull (dF F P σ ι hβ hρ) x) 0 where
  φ m := psi x (F m)
  φ₀ := psi x P
  hr m m' h := psi_nat x (σ m m' h)
  hb m := psi_nat x (ι m)
theorem ci_pt (j : ℤ) : (pull (dF F P σ ι hβ hρ) x).IsColimitInDegree j ↔ (pullbackSheafSystem x F P σ ι hβ hρ).IsColimitInDegree j :=
  (cmp x F P σ ι hβ hρ).ci_iff (fun _ => psi_isCartesian x _) (psi_isCartesian x _) j j (zero_add j)
end DirectSystemPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace IdentityCoverOver
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def covId (A : IntegralModel₂ O K) : Cov A A where
  π := 𝟙 _
  ov := Category.id_comp _
  d := 𝟙 _
  w := by simp
def overOfCovering {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (p : Cov μ'.B μ.B) (h : p.π ≫ μ.a = μ'.a) (hp : UniversalPushforwardBaseChange Λ p.π) : μ'.Over μ where
  r := p.π
  w := h
  pbc := hp
  d := p.d
  wd := p.w
theorem iso_comp_restrict {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (W : Z.Opens) [IsIso (g ∣_ W)] [IsIso (f ∣_ g ⁻¹ᵁ W)] :
    IsIso ((f ≫ g) ∣_ W) := by
  rw [morphismRestrict_comp]; exact IsIso.comp_isIso' ‹_› ‹_›
end IdentityCoverOver
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace DegreeNonneg
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic ValuationEvaluation DegreeLocusRepresentatives IdentityModificationPullback GraphCorrespondence₂ TraceOperatorComparison
set_option linter.unusedSectionVars false
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem deg_nonneg {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J)
    (hU : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) (j : J) (y : A.Pt) : 0 ≤ Δ.deg j y := by
  have := (inferInstance : Trait O K).dom
  obtain ⟨a, ha⟩ := Δ.cov y.red.pt
  have h := (hU _ y).1 ha
  rw [Δ.deg_eq a j y h, ev_eq]
  obtain ⟨t₀, ht₀, hd⟩ := Δ.dv a j
  have h2 := map_dvd (evR y h) hd
  rw [ev_cst] at h2
  exact v_nonneg ν (fun h0 => by rw [h0, zero_dvd_iff] at h2; exact ht₀ h2)

end DegreeNonneg
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic DegreeLocusRepresentatives IdentityModificationPullback GraphCorrespondence₂ TraceOperatorComparison DegreeNonneg

theorem modificationOverProperties_holds (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (hpc : PieceCalculus Λ) (hmd : ModelProperties Λ l)
    (_hod : OpDef Λ l) (_hdg : OperatorDiagonal Λ l) : ModificationOverProperties Λ l := by
  intro O K _ _ _ _ _ hl hlift ν A J Δ
  obtain ⟨h1, -, h3, h4, -⟩ := hmd O K hl hlift
  have hpsi : PsiDef Λ O K := fun A' A a d w => (h4 A' A a d w).1
  have hpush : ∀ B : IntegralModel₂ O K, (B.φΨ Λ).IsPush := fun B => (h1 B).2.2.2.1
  have hbdd : ∀ B : IntegralModel₂ O K, Bdd (B.Ψ Λ) := fun B => ⟨0, (h1 B).2.2.1⟩
  have hQ : ∀ B : IntegralModel₂ O K, ∀ x : B.SpecialFibrePoints₂, x.pt ∈ B.sp := fun B x => ((h1 B).2.2.2.2.1 x).1
  have hU : ∀ B : IntegralModel₂ O K, ∀ (U : B.M.Opens) (y : B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U :=
    fun B => (h1 B).2.2.2.2.2.2.2.1
  have hlc : ∀ B : IntegralModel₂ O K, ∀ (T : Set B.M), IsLocallyClosed T → T ⊆ B.sp → T.Nonempty →
      ∃ y : B.Pt, y.red.pt ∈ T := fun B => (h1 B).2.2.2.2.2.2.2.2
  refine ⟨fun μ' μ o => ?_, fun μ j r hc => ⟨rep_gt μ Δ j r hc (hQ μ.B) (hU μ.B), rep_lt μ Δ j r hc (hQ μ.B)
    (hU μ.B)⟩, fun μ => ⟨overId μ, rfl, fun s s' b => pul_overId hpsi μ (hpush μ.B) s s' b⟩, refl_fine A Δ,
    fun j y => deg_nonneg Δ (hU A) j y, fun μ T T' S h h' => rep_uniq μ (hlc μ.B) T T' S h h'⟩
  have hinj : Function.Injective (fun y : μ.B.Pt => y.map μ.a μ.ov) := (h3 A μ).2.1.1
  exact ⟨r_proper o, d_iso o, fun j r => cut_pull o Δ j r,
    fun T S => rep_pull o ((h4 _ _ o.r o.d o.wd).2 (over_comp_structureMap o)).2 T S,
    fun μ'' o' => ⟨overComp o' o, rfl, fun s s' s'' h h' b =>
      overComp_pullback hpc hpsi (hpush _) (hbdd _) (hbdd _) (hbdd _) o' o s s' s'' h h' b⟩,
    fun s b => pul_bijective hpc o (hbdd _) (h3 μ.B (relativeModification o)).2.2 s b,
    graphCorrespondence₃ o, fun y y' => grph_rel_iff o hinj y y', fun y y' h => grph_hk_single o hinj y y' h,
    fun s s' => ⟨grph_adm_iff o s s', fun _ b => op_eq hpc o (hpush _) (hbdd _) s s' b⟩⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ModificationMapUniqueness
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem d_same {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o₁ o₂ : μ'.Over μ) : o₁.d = o₂.d := by
  rw [← cancel_mono μ.d, d_eq, d_eq]

theorem g_same {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o₁ o₂ : μ'.Over μ) : μ'.B.g ≫ o₁.r = μ'.B.g ≫ o₂.r := by
  rw [← o₁.wd, ← o₂.wd, d_same o₁ o₂]

theorem range_eq {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o₁ o₂ : μ'.Over μ) :
    Set.range (equalizer.ι o₁.r o₂.r) = Set.univ := by
  have hcl : IsClosed (Set.range (equalizer.ι o₁.r o₂.r)) :=
    (equalizer.ι o₁.r o₂.r).isClosedEmbedding.isClosed_range
  have hsub : Set.range μ'.B.g ⊆ Set.range (equalizer.ι o₁.r o₂.r) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨equalizer.lift μ'.B.g (g_same o₁ o₂) p, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩
  have h := closure_minimal hsub hcl
  rw [μ'.B.dense.closure_eq] at h
  exact Set.eq_univ_of_univ_subset h

theorem pt_same {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o₁ o₂ : μ'.Over μ) (x : μ'.B.M) : o₁.r x = o₂.r x := by
  obtain ⟨z, rfl⟩ : x ∈ Set.range (equalizer.ι o₁.r o₂.r) := (range_eq o₁ o₂) ▸ Set.mem_univ x
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, equalizer.condition]

end ModificationMapUniqueness

theorem ovTop (Λ : Type) [CommRing Λ] (l : ℕ) : ModificationOverAgreeOnPoints Λ l := by
  intro O K _ _ _ _ _ _ _ A μ' μ o₁ o₂ x
  exact ModificationMapUniqueness.pt_same o₁ o₂ x

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace NearbyCyclesPullbackEquality
open IntegralModel₂ MiddleDegreeVanishing ModificationOverBasic IdentityModificationPullback ModificationMapUniqueness
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem pre_le {X Y : SmallScheme₂} (s : TruncationPiece X) (g : Y ⟶ X) : (s.pre g).TruncationPieceLeOver g s :=
  fun _ => ⟨id, fun hy _ => ⟨hy, id, id⟩⟩

theorem psi_gen {A' A : IntegralModel₂ O K} (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a)
    (h : (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w)
    (d' : A'.G ⟶ A.G) (hd : d = d') (fg : A'.G ⟶ A.M) (h₁ : A'.g ≫ a = fg) (h₂ : d' ≫ A.g = fg) :
    (A'.φΨ Λ).comp (psi Λ a d w) fg 0 h₁ = (DerivedArrowOver.u d').comp (A.φΨ Λ) fg 0 h₂ := by
  subst hd; subst h₁; exact h

theorem quasiSeparated_of_isClosedImmersion {X E : SmallScheme₂} [IsQuasiCompactSeparated X] (i : E ⟶ X) [IsClosedImmersion i] : IsQuasiCompactSeparated E := by
  have hc : CompactSpace E := i.isClosedEmbedding.compactSpace
  have hs : E.IsSeparated := by
    constructor
    have e : terminal.from E = i ≫ terminal.from X := terminal.hom_ext _ _
    rw [e]; infer_instance
  exact ⟨hc, hs⟩

theorem pul_eq_pul_of_le (hpc : PieceCalculus Λ) (hdef : PsiDef Λ O K) {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A}
    (hpush' : (μ'.B.φΨ Λ).IsPush) (hb' : Bdd (μ'.B.Ψ Λ)) (hb : Bdd (μ.B.Ψ Λ)) (o₁ o₂ : μ'.Over μ) {E : SmallScheme₂} [IsQuasiCompactSeparated E]
    (i : E ⟶ μ'.B.M) [IsClosedImmersion i] (hr : Set.range i = Set.univ) (hi : i ≫ o₁.r = i ≫ o₂.r)
    (l : μ'.B.G ⟶ E) (hl : l ≫ i = μ'.B.g) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M) (h₁ : s'.TruncationPieceLeOver o₁.r s)
    (h₂ : s'.TruncationPieceLeOver o₂.r s) (b : ℤ) : o₁.pul s s' b = o₂.pul s s' b := by
  have hφl := derivedPushArrow_push l (bounded_single₂ (Λ := Λ) (one Λ μ'.B.G))
  have hbP : Bdd (chosenDerivedPush l (done Λ μ'.B.G)) := hφl.bdd (bounded_single₂ _)
  have hχ := derivedPushArrow_push i hbP
  have hcomp := hφl.comp hχ (fg := μ'.B.g) (k := 0) hl (by simp)
  obtain ⟨ω, hω⟩ := (hcomp.bij (𝟙 _) μ'.B.g (by simp) 0 0 (by simp) (μ'.B.Ψ Λ)).2 (μ'.B.φΨ Λ)
  simp only at hω
  have hωp : ω.IsPush := DerivedArrowOver.IsPush.of_comp _ _ (by rw [hω]; exact hpush') hcomp
  have hωc : ω.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ω).1 hωp
  have hκc : ((derivedPushArrow i (chosenDerivedPush l (done Λ μ'.B.G))).comp ω i 0).IsCartesianOfDegree :=
    (DerivedArrowOver.IsPush.isCartesianOfDegree_closed hχ).comp hωc (by simp) (by simp)
  have hκp : ((derivedPushArrow i (chosenDerivedPush l (done Λ μ'.B.G))).comp ω i 0).IsPush := by
    refine hκc.isPush_closed ?_
    rw [hr, Set.compl_univ]
    intro x hx; exact absurd hx (Set.notMem_empty _)
  have hlκ : (derivedPushArrow l (done Λ μ'.B.G)).comp ((derivedPushArrow i (chosenDerivedPush l (done Λ μ'.B.G))).comp ω i 0) μ'.B.g 0 =
      μ'.B.φΨ Λ := by
    rw [← DerivedArrowOver.comp_assoc (derivedPushArrow l _) (derivedPushArrow i _) ω (ef := μ'.B.g) (fg := i) (efg := μ'.B.g) (a := 0) (b := 0)
      (c := 0) hl (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hω
  have key : ∀ (o : μ'.Over μ) (ho : i ≫ o.r = i ≫ o₁.r),
      (derivedPushArrow l (done Λ μ'.B.G)).comp (((derivedPushArrow i (chosenDerivedPush l (done Λ μ'.B.G))).comp ω i 0).comp
        (psi Λ o.r o.d o.wd) (i ≫ o₁.r) 0 ho) (μ'.B.g ≫ o₁.r) 0 (by rw [← hl, Category.assoc]) =
      (DerivedArrowOver.u o₁.d).comp (μ.B.φΨ Λ) (μ'.B.g ≫ o₁.r) 0 o₁.wd := by
    intro o ho
    have hgo : μ'.B.g ≫ o.r = μ'.B.g ≫ o₁.r := by rw [← hl, Category.assoc, ho, ← Category.assoc]
    rw [← DerivedArrowOver.comp_assoc (derivedPushArrow l _) _ (psi Λ o.r o.d o.wd) (ef := μ'.B.g) (fg := i ≫ o₁.r)
      (efg := μ'.B.g ≫ o₁.r) (a := 0) (b := 0) (c := 0) hl ho hgo (by simp) (by simp) (by simp), hlκ]
    exact psi_gen _ _ _ (hdef _ _ _ _ _) o₁.d (d_same o o₁) _ hgo o₁.wd
  have hξ : ((derivedPushArrow i (chosenDerivedPush l (done Λ μ'.B.G))).comp ω i 0).comp (psi Λ o₁.r o₁.d o₁.wd) (i ≫ o₁.r) 0 rfl =
      ((derivedPushArrow i (chosenDerivedPush l (done Λ μ'.B.G))).comp ω i 0).comp (psi Λ o₂.r o₂.d o₂.wd) (i ≫ o₁.r) 0 hi.symm :=
    (hφl.bij (i ≫ o₁.r) (μ'.B.g ≫ o₁.r) (by rw [← hl, Category.assoc]) 0 0 (by simp) _).1
      ((key o₁ rfl).trans (key o₂ hi.symm).symm)
  have hbK : Bdd (chosenDerivedPush l (done Λ μ'.B.G)) := hbP
  have hinj := (act_bij (hpc.push s' _ (universalPushforwardBaseChange_integral i) hbK hκp) b).1
  ext y
  apply hinj
  show (TruncationPiece.lo (s'.pre i) s' ((derivedPushArrow i (chosenDerivedPush l (done Λ μ'.B.G))).comp ω i 0)).act
      ((TruncationPiece.lo s' s (psi Λ o₁.r o₁.d o₁.wd)).act y b) b =
    (TruncationPiece.lo (s'.pre i) s' ((derivedPushArrow i (chosenDerivedPush l (done Λ μ'.B.G))).comp ω i 0)).act
      ((TruncationPiece.lo s' s (psi Λ o₂.r o₂.d o₂.wd)).act y b) b
  rw [DerivedArrowOver.act_act _ _ y (ef := i ≫ o₁.r) (a := b) (b := b) (d := 0) rfl (by simp) (by simp) (by simp),
    DerivedArrowOver.act_act _ _ y (ef := i ≫ o₁.r) (a := b) (b := b) (d := 0) hi.symm (by simp) (by simp) (by simp),
    hpc.comp (i ≫ o₁.r) rfl (by simp : (0 : ℤ) + 0 = 0) _ _ (pre_le s' i) h₁ hbK hb' hb,
    hpc.comp (i ≫ o₁.r) hi.symm (by simp : (0 : ℤ) + 0 = 0) _ _ (pre_le s' i) h₂ hbK hb' hb, hξ]

end NearbyCyclesPullbackEquality

theorem modificationPullbackUnique_holds (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (hpc : PieceCalculus Λ) (hmd : ModelProperties Λ l)
    (_hod : OpDef Λ l) (_hdg : OperatorDiagonal Λ l) : ModificationPullbackUnique Λ l := by
  intro O K _ _ _ _ _ hl hlift A μ' μ o₁ o₂ s s' h₁ h₂ b
  obtain ⟨h1, -, -, h4, -⟩ := hmd O K hl hlift
  have := NearbyCyclesPullbackEquality.quasiSeparated_of_isClosedImmersion (equalizer.ι o₁.r o₂.r)
  exact NearbyCyclesPullbackEquality.pul_eq_pul_of_le hpc (fun A' A a d w => (h4 A' A a d w).1) (h1 μ'.B).2.2.2.1 ⟨0, (h1 μ'.B).2.2.1⟩
    ⟨0, (h1 μ.B).2.2.1⟩ o₁ o₂ (equalizer.ι o₁.r o₂.r) (ModificationMapUniqueness.range_eq o₁ o₂) (equalizer.condition _ _)
    (equalizer.lift μ'.B.g (ModificationMapUniqueness.g_same o₁ o₂)) (equalizer.lift_ι _ _) s s' h₁ h₂ b

end NearbyCycles
end
end
