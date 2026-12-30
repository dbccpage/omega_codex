import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.Frobenius
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.AbelianSchemeProduct
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {R : Type} [CommRing R] {g : ℕ}
def prodAb (X Y : AbS R g) : AbS R (g + g) where
  A := pullback X.f Y.f
  f := prodStr X.f Y.f
  L := X.L.prod Y.L
  comm := RelativeGroupLaw.IsCommutative.prod X.comm Y.comm
  bundle := X.bundle.prodStr_commRing Y.bundle
  dim s := by
    have := X.bundle.smooth
    have := Y.bundle.smooth
    have := X.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g X.dim
    have := Y.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g Y.dim
    have hs := smoothOfRelativeDimension_isStableUnderBaseChange.{0} g
    have : SmoothOfRelativeDimension g (pullback.fst X.f Y.f) := MorphismProperty.pullback_fst _ _ ‹_›
    have : SmoothOfRelativeDimension (g + g) (prodStr X.f Y.f) := inferInstance
    exact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ _ s
      ((X.bundle.prodStr_commRing Y.bundle).connectedFibres s).nonempty
variable {X Y : AbS R g} {T T' : SmallScheme₄} {t : T ⟶ Sp R}
def prodPointFst (z : (prodAb X Y).Pt t) : X.Pt t := prodFstPt z
def prodPointSnd (z : (prodAb X Y).Pt t) : Y.Pt t := prodSndPt z
def prodPointPair (x : X.Pt t) (y : Y.Pt t) : (prodAb X Y).Pt t := prodPairPt x y
@[simp] theorem prodPointFst_prodPointPair (x : X.Pt t) (y : Y.Pt t) : prodPointFst (prodPointPair x y) = x := prodFstPt_prodPairPt x y
@[simp] theorem prodPointSnd_prodPointPair (x : X.Pt t) (y : Y.Pt t) : prodPointSnd (prodPointPair x y) = y := prodSndPt_prodPairPt x y
theorem zero_eq : (0 : (prodAb X Y).Pt t) = prodPointPair 0 0 := rfl
@[simp] theorem prodPointFst_zero : prodPointFst (0 : (prodAb X Y).Pt t) = 0 := by rw [zero_eq, prodPointFst_prodPointPair]
@[simp] theorem prodPointSnd_zero : prodPointSnd (0 : (prodAb X Y).Pt t) = 0 := by rw [zero_eq, prodPointSnd_prodPointPair]
theorem prodPointFst_restrict {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t') (z : (prodAb X Y).Pt t) :
    prodPointFst (Pt.res (prodAb X Y) ψ h z) = Pt.res X ψ h (prodPointFst z) := Subtype.ext (Category.assoc _ _ _)
theorem prodPointSnd_restrict {t' : T' ⟶ Sp R} (ψ : T' ⟶ T) (h : ψ ≫ t = t') (z : (prodAb X Y).Pt t) :
    prodPointSnd (Pt.res (prodAb X Y) ψ h z) = Pt.res Y ψ h (prodPointSnd z) := Subtype.ext (Category.assoc _ _ _)
theorem torsion_free [IsNoetherianRing R] (B : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R), X.Pt t → Y.Pt t → Pic T)
    (zl : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (y : Y.Pt t), B T t 0 y = 0)
    (zr : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x : X.Pt t), B T t x 0 = 0)
    (nat : ∀ (T T' : SmallScheme₄) (t : T ⟶ Sp R) (t' : T' ⟶ Sp R) (ψ : T' ⟶ T) (h : ψ ≫ t = t') (x : X.Pt t) (y : Y.Pt t),
      pbc ψ (B T t x y) = B T' t' (Pt.res X ψ h x) (Pt.res Y ψ h y))
    {n : ℕ} (hn : 0 < n) (tor : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x : X.Pt t) (y : Y.Pt t), n • B T t x y = 0)
    (T : SmallScheme₄) (t : T ⟶ Sp R) (x : X.Pt t) (y : Y.Pt t) : B T t x y = 0 := by
  let Q : Pic (pullback (prodAb X Y).f (prodAb X Y).f) := B _ _ (prodPointFst (p1 (prodAb X Y))) (prodPointSnd (p2 (prodAb X Y)))
  have hQ : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (a b : (prodAb X Y).Pt t), pbc (pair a b) Q = B T t (prodPointFst a) (prodPointSnd b) := by
    intro T t a b
    rw [nat _ _ _ t _ (pair_over a b), ← prodPointFst_restrict, ← prodPointSnd_restrict, res_pair_p1, res_pair_p2]
  have hB : IsBirigidified Q := fun T t a => ⟨by rw [hQ, prodPointSnd_zero, zr], by rw [hQ, prodPointFst_zero, zl]⟩
  have h0 : Q = 0 := eq_zero_of_nsmul bcEx_holds hB hn (tor _ _ _ _)
  have := hQ T t (prodPointPair x 0) (prodPointPair 0 y)
  rwa [h0, map_zero, prodPointFst_prodPointPair, prodPointSnd_prodPointPair, eq_comm] at this
end IwahoriModel.AbelianSchemeProduct
namespace IwahoriModel.AbelianSchemeProduct
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ} {X Y Z : AbS R g}
  {c : Pic X.A} {c' : Pic Y.A} {c'' : Pic Z.A}
omit [IsNoetherianRing R] in
theorem app_of_comp {f : Hom X Y} {f' : Hom Y X} {n : ℕ} (h : Hom.comp f' f = n • Hom.id X) {T : SmallScheme₄}
    (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app f' t (Hom.app f t x) = n • x := by
  rw [← Hom.comp_app, h, app_nsmul_id]
theorem adj_of {f : Hom X Y} {f' : Hom Y X} {m : ℕ} (hm : 0 < m) (hM : Mult c c' f m)
    (hc : Hom.comp f' f = m • Hom.id X) : Adj c c' f f' := by
  have hc' := (isogOf_holds R g X Y f f' m hm hc).2
  intro T s x y
  refine sub_eq_zero.1 (torsion_free (X := X) (Y := Y)
    (fun T t x y => bil c' (Hom.app f t x) y - bil c x (Hom.app f' t y)) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun T T' t t' ψ h x y => ?_) hm (fun T t x y => ?_) T s x y)
  · simp only [map_sub, picPullback_bil_eq_bil_res ψ h, Hom.app_res]
  · have e : m • y = Hom.app f t (Hom.app f' t y) := (app_of_comp hc' t y).symm
    rw [smul_sub, ← bil_nsmul_right, e, hM, sub_self]
theorem mult_of {f : Hom X Y} {f' : Hom Y X} {m : ℕ} (hm : 0 < m) (hM : Mult c c' f m)
    (hc : Hom.comp f' f = m • Hom.id X) : Mult c' c f' m := by
  have hc' := (isogOf_holds R g X Y f f' m hm hc).2
  intro T s x y
  rw [← adj_of hm hM hc, app_of_comp hc', bil_nsmul_left]
theorem mult_div {f : Hom X Y} {m n : ℕ} (hn : 0 < n) (h : Mult c c' (n • f) (n ^ 2 * m)) : Mult c c' f m := by
  intro T s x y
  refine sub_eq_zero.1 (torsion_free (X := X) (Y := X)
    (fun T t x y => bil c' (Hom.app f t x) (Hom.app f t y) - m • bil c x y) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun T T' t t' ψ h x y => ?_) (pow_pos hn 2) (fun T t x y => ?_) T s x y)
  · simp only [map_sub, map_nsmul, picPullback_bil_eq_bil_res ψ h, Hom.app_res]
  · have := h T t x y
    rw [Hom.app_nsmul, Hom.app_nsmul, bil_nsmul_left, bil_nsmul_right] at this
    rw [smul_sub, smul_smul, sub_eq_zero, ← this, sq, mul_smul]
theorem mult_cancel {f : Hom X Y} {f' : Hom Y X} {h : Hom Y Z} {m n N : ℕ} (hN : 0 < N)
    (hc : Hom.comp f' f = N • Hom.id X) (hM : Mult c c' f m) (hH : Mult c c'' (Hom.comp h f) (m * n)) :
    Mult c' c'' h n := by
  have hc' := (isogOf_holds R g X Y f f' N hN hc).2
  intro T s x y
  refine sub_eq_zero.1 (torsion_free (X := Y) (Y := Y)
    (fun T t x y => bil c'' (Hom.app h t x) (Hom.app h t y) - n • bil c' x y) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun T T' t t' ψ h x y => ?_) (Nat.mul_pos hN hN) (fun T t u v => ?_) T s x y)
  · simp only [map_sub, map_nsmul, picPullback_bil_eq_bil_res ψ h, Hom.app_res]
  · have h1 := hH T t (Hom.app f' t u) (Hom.app f' t v)
    have h2 := hM T t (Hom.app f' t u) (Hom.app f' t v)
    simp only [Hom.comp_app, app_of_comp hc', map_nsmul, bil_nsmul_left, bil_nsmul_right] at h1 h2
    rw [smul_sub, smul_smul, sub_eq_zero, mul_smul, h1, mul_comm m n, mul_smul, mul_comm N N, mul_smul,
      ← h2, smul_smul, smul_smul, smul_smul]
    congr 1; ring
theorem eq_zero_of_coprime {G : Type*} [AddCommGroup G] {t N : ℕ} (h : Nat.Coprime t N) {z : G}
    (h1 : t • z = 0) (h2 : N • z = 0) : z = 0 := by
  have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
  rw [h.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at this
  exact this
theorem isog_nsmul {N : ℕ} (hN : 0 < N) : IsIsog (N • Hom.id X) :=
  (isogOf_holds R g X X (N • Hom.id X) (Hom.id X) N hN (Hom.ext' (Category.comp_id _))).1
theorem divide {O : Type} [CommRing O] [StarRing O] {i : O →+* End Y} {t N : ℕ} {h : Hom X Y} {h' k' : Hom Y X}
    (hP : IsPol ⟨Y, i⟩ c' t) (hN : 0 < N) (hco : Nat.Coprime t N) (hA : Adj c c' h h') (hk : h' = N • k') :
    ∃ k, h = N • k := by
  refine (factor_holds R g g g X X Y (N • Hom.id X) h (isog_nsmul hN) fun T _ _ x hx => ?_).exists.imp
    fun k e => by rw [← e, Hom.comp_nsmul_id]
  rw [app_nsmul_id] at hx
  refine eq_zero_of_coprime hco (hP.ker T (Hom.app h _ x) fun T' ψ y => ?_) (by rw [← map_nsmul, hx, map_zero])
  rw [← Hom.app_res, hA, hk, Hom.app_nsmul, bil_nsmul_right, ← bil_nsmul_left, ← map_nsmul, hx, map_zero,
    bil_zero_left]
end IwahoriModel.AbelianSchemeProduct
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.IwahoriModel.AbelianSchemeProduct
theorem adjointCalculus_holds : AdjCalc := fun _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ _ hm hM hc => ⟨adj_of hm hM hc, mult_of hm hM hc⟩, fun _ _ _ hn h => mult_div hn h,
    fun _ _ _ _ _ _ _ _ hN _ hc hM hH => mult_cancel hN hc hM hH,
    fun _ _ _ _ _ _ _ _ _ hP hN hco hA hk => divide hP hN hco hA hk⟩
end IwahoriModel
namespace IwahoriModel.AbelianSchemeProduct
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R] {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g}
  {c : Pic X.X.A} {c₁ : Pic Y₁.X.A} {c₂ : Pic Y₂.X.A} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
  {g₁ : Hom Y₁.X X.X} {g₂ : Hom Y₂.X X.X}
omit [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [Fintype W] [IsNoetherianRing R] [StarRing O] in
theorem comp_assoc' {g' g'' g''' g'''' : ℕ} {A : AbS R g'} {B : AbS R g''} {C : AbS R g'''} {D : AbS R g''''}
    (a : Hom C D) (b : Hom B C) (d : Hom A B) : Hom.comp (Hom.comp a b) d = Hom.comp a (Hom.comp b d) :=
  Hom.ext' (Category.assoc _ _ _).symm
variable {L} in
theorem dvdAt_trans (dv : DivisibilityAtPlaceCalculus) {w : W} {f₃ : Hom X.X Y₃.X} (h : L.DividesAtPlace w f₁ f₂) (h' : L.DividesAtPlace w f₂ f₃) : L.DividesAtPlace w f₁ f₃ := by
  obtain ⟨b, ρ, hb, e⟩ := h
  obtain ⟨b', ρ', hb', e'⟩ := h'
  refine ⟨b' * b, Hom.comp ρ' ρ, ((dv O W L g R).1 w).2.2.1 b' b hb' hb, ?_⟩
  have k : End.h (X.i (b' * b)) = Hom.comp (End.h (X.i b')) (End.h (X.i b)) := by rw [map_mul]; rfl
  rw [k, ← comp_assoc', e', comp_assoc', e, comp_assoc']
variable {L} in
theorem dual (dv : DivisibilityAtPlaceCalculus) (ad : AdjCalc) {w : W} {r t : ℕ} (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    (l₁ : IsOrderLinearHom X.i Y₁.i f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (e₁ : Hom.comp g₁ f₁ = L.mul X r)
    (e₂ : Hom.comp g₂ f₂ = L.mul X r) (m₁ : Mult c c₁ f₁ (L.l ^ r)) (m₂ : Mult c c₂ f₂ (L.l ^ r))
    (h : L.DividesAtPlace w f₁ f₂) : L.DividesAtPlace (L.c w) f₂ f₁ := by
  obtain ⟨b, ρ, hb, hρ⟩ := h
  obtain ⟨d1, d2, -, d4, d5, -⟩ := dv O W L g R
  have hN : 0 < L.l ^ r := pow_pos L.prime.pos r
  have hco : Nat.Coprime t (L.l ^ r) :=
    Nat.Coprime.pow_right r (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd L.prime).2 ht))
  have A₁ : Adj c c₁ f₁ g₁ := ((ad R g X.X Y₁.X c c₁).1 f₁ g₁ _ hN m₁ e₁).1
  have A₂ : Adj c c₂ f₂ g₂ := ((ad R g X.X Y₂.X c c₂).1 f₂ g₂ _ hN m₂ e₂).1
  have k₁ : Hom.comp f₁ g₁ = L.l ^ r • Hom.id Y₁.X := (d4 X Y₁ f₁ g₁ _ hN l₁ e₁).2
  have hh : L.l ^ r • ρ = Hom.comp (End.h (Y₂.i b)) (Hom.comp f₂ g₁) := by
    rw [← Hom.comp_nsmul_id ρ, ← k₁, ← comp_assoc', ← hρ, l₂ b, comp_assoc']
  have A : Adj c₂ c₁ (Hom.comp f₁ (Hom.comp g₂ (End.h (Y₂.i (star b))))) (L.l ^ r • ρ) := by
    intro T s y₂ y₁
    rw [hh]
    simp only [Hom.comp_app]
    have h1 := A₁ T s (Hom.app g₂ s (Hom.app (End.h (Y₂.i (star b))) s y₂)) y₁
    have h2 := p₂.ros b T s (Hom.app f₂ s (Hom.app g₁ s y₁)) y₂
    have h3 := A₂ T s (Hom.app g₁ s y₁) (Hom.app (End.h (Y₂.i (star b))) s y₂)
    rw [h1, bil_comm c₂, bil_comm c]
    exact (h2.trans h3).symm
  obtain ⟨ρ', hρ'⟩ := (ad R g Y₂.X Y₁.X c₂ c₁).2.2.2 O Y₁.i t (L.l ^ r) _ _ ρ p₁ hN hco A rfl
  refine ⟨star b, ρ', ((d1 w).2.2.2.1 b).1 hb, ?_⟩
  refine (d5 X X Y₁ (End.h (X.i 1)) _ _ (d2 X 1 one_ne_zero)).2.2.2 _ hN ?_
  rw [← Hom.nsmul_comp _ ρ' f₂, ← hρ', comp_assoc', comp_assoc', ← l₂ (star b), ← comp_assoc' g₂, e₂, Hom.nsmul_id_comp,
    Hom.comp_nsmul]
variable {L} in
theorem first (dv : DivisibilityAtPlaceCalculus) (ad : AdjCalc) {w : W} {r t : ℕ} (ht : ¬ L.l ∣ t) (p₁ : IsPol Y₁ c₁ t) (p₂ : IsPol Y₂ c₂ t)
    (l₁ : IsOrderLinearHom X.i Y₁.i f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (e₁ : Hom.comp g₁ f₁ = L.mul X r)
    (e₂ : Hom.comp g₂ f₂ = L.mul X r) (m₁ : Mult c c₁ f₁ (L.l ^ r)) (m₂ : Mult c c₂ f₂ (L.l ^ r)) :
    (L.DividesAtPlace w f₁ f₂ ↔ L.DividesAtPlace (L.c w) f₂ f₁) ∧ ((∀ u, L.Eqv u f₁ f₂ ∨ L.Eqv (L.c u) f₁ f₂) → IsoBy c₁ c₂ f₁ f₂) := by
  have D₁ : ∀ u, L.DividesAtPlace u f₁ f₂ → L.DividesAtPlace (L.c u) f₂ f₁ := fun u => dual dv ad ht p₁ p₂ l₁ l₂ e₁ e₂ m₁ m₂
  have D₂ : ∀ u, L.DividesAtPlace u f₂ f₁ → L.DividesAtPlace (L.c u) f₁ f₂ := fun u => dual dv ad ht p₂ p₁ l₂ l₁ e₂ e₁ m₂ m₁
  refine ⟨⟨D₁ w, fun h => L.cc w ▸ D₂ _ h⟩, fun h => ?_⟩
  have E : ∀ u, L.Eqv u f₁ f₂ := fun u => (h u).elim id fun k =>
    ⟨L.cc u ▸ D₂ _ k.2, L.cc u ▸ D₁ _ k.1⟩
  obtain ⟨-, -, -, d4, d5, d6⟩ := dv O W L g R
  have hN : 0 < L.l ^ r := pow_pos L.prime.pos r
  have q₁ : IsLinearQuasiInvertible (X := X) (Y := Y₁) f₁ := ⟨l₁, g₁, _, hN, e₁⟩
  have q₂ : IsLinearQuasiInvertible (X := X) (Y := Y₂) f₂ := ⟨l₂, g₂, _, hN, e₂⟩
  obtain ⟨θ, hθ⟩ := (d6 w X Y₁ Y₂ f₁ f₂ q₁ l₂).2.2.2 r g₁ e₁ fun u => (E u).1
  obtain ⟨θ', hθ'⟩ := (d6 w X Y₂ Y₁ f₂ f₁ q₂ l₁).2.2.2 r g₂ e₂ fun u => (E u).2
  have i₁ : Hom.comp θ' θ = Hom.id Y₁.X := (d5 X Y₁ Y₁ f₁ _ _ q₁).1 (by
    rw [comp_assoc', hθ, hθ']; exact Hom.ext' (Category.comp_id _).symm)
  have i₂ : Hom.comp θ θ' = Hom.id Y₂.X := (d5 X Y₂ Y₂ f₂ _ _ q₂).1 (by
    rw [comp_assoc', hθ', hθ]; exact Hom.ext' (Category.comp_id _).symm)
  refine ⟨θ, ⟨Hom.m θ', congrArg Hom.m i₁, congrArg Hom.m i₂⟩, (d5 X Y₁ Y₂ f₁ θ θ q₁).2.1 (hθ ▸ l₂),
    (ad R g X.X Y₁.X c c₁).2.2.1 Y₂.X c₂ f₁ g₁ θ _ 1 _ hN hN e₁ m₁ ?_, hθ⟩
  rw [hθ, mul_one]; exact m₂
end IwahoriModel.AbelianSchemeProduct
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.AbelianSchemeProduct
theorem factorisationAtPlace_of_adjointCalculus (dv : DivisibilityAtPlaceCalculus) (ad : AdjCalc) : IsogenyDeterminedByKernelAt := by
  intro O _ _ _ _ _ W _ L g R _ _ w r t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂
  refine ⟨fun g₁ g₂ l₁ l₂ e₁ e₂ m₁ m₂ => first dv ad ht p₁ p₂ l₁ l₂ e₁ e₂ m₁ m₂, fun a₁ a₂ h => ?_⟩
  obtain ⟨g₁, e₁⟩ := a₁.qi
  obtain ⟨g₂, e₂⟩ := a₂.qi
  refine (first (w := w) dv ad ht p₁ p₂ a₁.lin a₂.lin e₁ e₂ a₁.mult a₂.mult).2 fun u => ?_
  by_cases hw : u = w
  · subst hw; exact h
  by_cases hc : u = L.c w
  · subst hc; rw [L.cc]; exact h.symm
  exact Or.inl ⟨dvdAt_trans dv (a₁.off u hw hc).1 (a₂.off u hw hc).2, dvdAt_trans dv (a₂.off u hw hc).1 (a₁.off u hw hc).2⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel
namespace FrobeniusKernelRepresentation
open _root_.MiddleDegreeVanishing.DerivationCotangentSquare (nil_of_pts pow_fin)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder

variable {κ : Type} [Field κ] {g g' : ℕ} {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A]

def RepBy (S : PointSubfunctor X) (x₀ : X.P A) : Prop := ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
  (S T x ↔ ∃ h : A →ₐ[κ] T, P.map X h x₀ = x) ∧ ∀ h h' : A →ₐ[κ] T, P.map X h x₀ = P.map X h' x₀ → h = h'

theorem app_map {Y : AbS κ g'} (φ : Hom X Y) {T : Type} [CommRing T] [Algebra κ T] (u : A →ₐ[κ] T) (x : X.P A) :
    Hom.app φ _ (P.map X u x) = P.map Y u (Hom.app φ _ x) := Hom.app_res φ _ _ x

theorem ker_ideal {Y : AbS κ g'} (z : Y.P A) : ∃ J : Ideal A, ∀ (T : Type) [CommRing T] [Algebra κ T]
    (u : A →ₐ[κ] T), P.map Y u z = 0 ↔ J ≤ RingHom.ker u := by
  haveI : IsProper Y.f := Y.bundle.proper
  obtain ⟨J, hJ⟩ := UnitaryShimuraModels.Md.IsClosedCondition.eq Y.f z.1 (0 : Y.P A).1 (z.2.trans (0 : Y.P A).2.symm)
  refine ⟨J, fun T _ _ u => ?_⟩
  have e : (P.map Y u z = 0) ↔ spm u.toRingHom ≫ z.1 = spm u.toRingHom ≫ (0 : Y.P A).1 := by
    constructor
    · intro h
      exact congrArg Subtype.val (h.trans (map_zero (P.map Y u)).symm)
    · intro h
      exact (Subtype.ext h).trans (map_zero (P.map Y u))
  exact e.trans (hJ T u.toRingHom)

theorem representedBy_quotient {S S' : PointSubfunctor X} {x₀ : X.P A} (hr : RepBy S x₀) (J : Ideal A)
    (hS : ∀ (T : Type) [CommRing T] [Algebra κ T] (u : A →ₐ[κ] T), S' T (P.map X u x₀) ↔ J ≤ RingHom.ker u)
    (hle : S'.le S) : RepBy S' (P.map X (Ideal.Quotient.mkₐ κ J) x₀) := by
  intro T _ _ x
  refine ⟨⟨fun hx => ?_, ?_⟩, fun h h' e => ?_⟩
  · obtain ⟨u, rfl⟩ := ((hr T x).1).1 (hle T x hx)
    refine ⟨Ideal.Quotient.liftₐ J u fun a ha => (hS T u).1 hx ha, ?_⟩
    rw [pmap_comp]
    congr 1
  · rintro ⟨u, rfl⟩
    rw [pmap_comp]
    refine (hS T _).2 fun a ha => ?_
    have : Ideal.Quotient.mk J a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    show u (Ideal.Quotient.mk J a) = 0
    rw [this, map_zero]
  · rw [pmap_comp, pmap_comp] at e
    have := (hr T x).2 _ _ e
    refine AlgHom.ext fun q => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact DFunLike.congr_fun this a

theorem ord_ker {S : PointSubfunctor X} {n : ℕ} (h : Ord X S n) {Y : AbS κ g'} (φ : Hom X Y) :
    ∃ n', n' ≤ n ∧ Ord X (S.ker φ) n' := by
  obtain ⟨A, _, _, x₀, hf, _, hn, hr⟩ := h
  obtain ⟨J, hJ⟩ := ker_ideal (Hom.app φ _ x₀)
  have hfin : Module.Finite κ (A ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ κ J).toLinearMap (Ideal.Quotient.mkₐ_surjective κ J)
  refine ⟨Module.finrank κ (A ⧸ J), ?_, A ⧸ J, inferInstance, inferInstance, _, hfin, inferInstance, rfl,
    representedBy_quotient (S := S) hr J ?_ fun T _ _ x hx => hx.1⟩
  · have := LinearMap.finrank_range_le (Ideal.Quotient.mkₐ κ J).toLinearMap
    rw [LinearMap.range_eq_top.2 (Ideal.Quotient.mkₐ_surjective κ J), finrank_top, hn] at this
    exact this
  · intro T _ _ u
    constructor
    · rintro ⟨-, h⟩
      rw [app_map] at h
      exact (hJ T u).1 h
    · intro h
      exact ⟨((hr T _).1).2 ⟨u, rfl⟩, by rw [app_map]; exact (hJ T u).2 h⟩

def ptsEquiv {S : PointSubfunctor X} {x₀ : X.P A} (hr : RepBy S x₀) : (A →ₐ[κ] κ) ≃ {x : X.P κ // S κ x} :=
  Equiv.ofBijective (fun f => ⟨P.map X f x₀, ((hr κ _).1).2 ⟨f, rfl⟩⟩)
    ⟨fun f f' e => (hr κ (0 : X.P κ)).2 f f' (congrArg Subtype.val e), fun x => by
      obtain ⟨f, hf⟩ := ((hr κ x.1).1).1 x.2
      exact ⟨f, Subtype.ext hf⟩⟩

theorem frob_eq {Y Y' : AbS κ g'} {gA : Y'.A ⟶ Y.A} {F : Hom Y Y'} {σ₀ : κ →+* κ} {Q : ℕ} (hb : IsBC σ₀ Y Y' gA)
    (hF : IsFrob gA Q F) (T : Type) [CommRing T] [Algebra κ T] (σ : T →+* T) (hσ : ∀ y, σ y = y ^ Q)
    (y y' : Y.P T) (e : spm σ ≫ y.1 = spm σ ≫ y'.1) : Hom.app F _ y = Hom.app F _ y' := by
  apply Subtype.ext
  exact hb.pb.hom_ext (by rw [hF T σ y hσ, hF T σ y' hσ, e]) (by rw [(Hom.app F _ y).2, (Hom.app F _ y').2])

theorem char_alg (T : Type) [CommRing T] [Algebra κ T] {p : ℕ} (h : (p : κ) = 0) : (p : T) = 0 := by
  rw [← map_natCast (algebraMap κ T), h, map_zero]

theorem frob_kills [IsAlgClosed κ] [Module.Finite κ A] {S : PointSubfunctor X} {x₀ : X.P A} (hr : RepBy S x₀)
    {Y Y' : AbS κ g'} {gA : Y'.A ⟶ Y.A} {F : Hom Y Y'} {σ₀ : κ →+* κ} {p f : ℕ} (hp : p.Prime) (hp0 : (p : κ) = 0)
    (hb : IsBC σ₀ Y Y' gA) (hF : IsFrob gA (p ^ f) F) (φ : Hom X Y) (hQ : Module.finrank κ A ≤ p ^ f)
    (hz : ∀ x, S κ x → Hom.app φ _ x = 0) (T : Type) [CommRing T] [Algebra κ T] (x : X.P T) (hx : S T x) :
    Hom.app F _ (Hom.app φ _ x) = 0 := by
  obtain ⟨u, rfl⟩ := ((hr T x).1).1 hx
  obtain ⟨J, hJ⟩ := ker_ideal (Hom.app φ _ x₀)
  have hT : (p : T) = 0 := char_alg T hp0
  let σ := powCharRingHom T p f hp hT
  have hσ : ∀ y, σ y = y ^ p ^ f := fun y => rfl
  have hn : ∀ y ∈ J, y ^ p ^ f = 0 := fun y hy => pow_eq_zero_of_le hQ (pow_fin (κ := κ) y (nil_of_pts y fun t => by
    have : J ≤ RingHom.ker t := (hJ κ t).1 (by rw [← app_map]; exact hz _ (((hr κ _).1).2 ⟨t, rfl⟩))
    exact this hy))
  let ι : A ⧸ J →+* T := Ideal.Quotient.lift J (σ.comp u.toRingHom) fun a ha => by
    show σ (u a) = 0
    rw [hσ, ← map_pow, hn a ha, map_zero]
  have hc : spm σ ≫ spm u.toRingHom = spm ι ≫ spm (Ideal.Quotient.mkₐ κ J).toRingHom := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hm : spm (Ideal.Quotient.mkₐ κ J).toRingHom ≫ (Hom.app φ _ x₀).1 =
      spm (Ideal.Quotient.mkₐ κ J).toRingHom ≫ (0 : Y.P A).1 := by
    have h0 : P.map Y (Ideal.Quotient.mkₐ κ J) (Hom.app φ _ x₀) = 0 := (hJ _ _).2 fun a ha => by
      exact Ideal.Quotient.eq_zero_iff_mem.2 ha
    exact congrArg Subtype.val (h0.trans (map_zero (P.map Y (Ideal.Quotient.mkₐ κ J))).symm)
  rw [app_map, ← map_zero (Hom.app F _)]
  apply frob_eq hb hF T σ hσ
  rw [← map_zero (P.map Y u)]
  show spm σ ≫ spm u.toRingHom ≫ _ = spm σ ≫ spm u.toRingHom ≫ _
  rw [← Category.assoc, ← Category.assoc, hc, Category.assoc, Category.assoc, hm]

theorem hom_eq_of {S : PointSubfunctor X} {x₀ : X.P A} (hr : RepBy S x₀) {T : Type} [CommRing T] (ρ : κ →+* T) (a b : A →+* T)
    (ha : a.comp (algebraMap κ A) = ρ) (hb : b.comp (algebraMap κ A) = ρ) (e : spm a ≫ x₀.1 = spm b ≫ x₀.1) :
    a = b := by
  letI : Algebra κ T := ρ.toAlgebra
  let a' : A →ₐ[κ] T := { a with commutes' := fun r => RingHom.congr_fun ha r }
  let b' : A →ₐ[κ] T := { b with commutes' := fun r => RingHom.congr_fun hb r }
  have := (hr T (P.map X a' x₀)).2 a' b' (Subtype.ext e)
  exact RingHom.ext fun y => DFunLike.congr_fun this y

end FrobeniusKernelRepresentation
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel
namespace DualNumberDerivations
open _root_.MiddleDegreeVanishing.DerivationCotangentSquare (IsDer der_one)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder FrobeniusKernelRepresentation

variable {κ T : Type} [Field κ] [CommRing T] [Algebra κ T]

structure EpsData (I : Ideal T) (e : I) (q : T →ₐ[κ] κ) (sn : T →ₗ[κ] κ) : Prop where
  sq : I * I = ⊥
  dec : ∀ y, y = algebraMap κ T (q y) + sn y • (e : T)
  mapIdealEqZero : ∀ a : I, q a = 0
  se : sn e = 1
  sa : ∀ c, sn (algebraMap κ T c) = 0

variable {I : Ideal T} {e : I} {q : T →ₐ[κ] κ} {sn : T →ₗ[κ] κ}

theorem eps_sq (E : EpsData I e q sn) : (e : T) * e = 0 := by
  have := Ideal.mul_mem_mul e.2 e.2
  rw [E.sq] at this
  exact this

theorem ext_of (E : EpsData I e q sn) {y y' : T} (h : q y = q y') (h' : sn y = sn y') : y = y' := by
  rw [E.dec y, E.dec y', h, h']

theorem epsilonCoeff_mul (E : EpsData I e q sn) (y y' : T) : sn (y * y') = q y * sn y' + q y' * sn y := by
  have h : y * y' = algebraMap κ T (q y * q y') + (q y * sn y' + q y' * sn y) • (e : T) := by
    calc y * y' = (algebraMap κ T (q y) + sn y • (e : T)) * (algebraMap κ T (q y') + sn y' • (e : T)) :=
          congrArg₂ (· * ·) (E.dec y) (E.dec y')
      _ = _ := by
          simp only [Algebra.smul_def, map_add, map_mul]
          linear_combination (algebraMap κ T (sn y) * algebraMap κ T (sn y')) * eps_sq E
  rw [h, map_add, map_smul, E.sa, E.se]
  simp

theorem mem_I (E : EpsData I e q sn) (a : I) : ∃ c : κ, a = c • e := by
  refine ⟨sn a, Subtype.ext ?_⟩
  have := E.dec a
  rw [E.mapIdealEqZero, map_zero, zero_add] at this
  exact this

theorem tens_pure {V : Type} [AddCommGroup V] [Module κ V] (E : EpsData I e q sn) (w : I ⊗[κ] V) :
    ∃ v, w = e ⊗ₜ[κ] v := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a v =>
    obtain ⟨c, rfl⟩ := mem_I E a
    exact ⟨c • v, by rw [TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨v', rfl⟩ := hy
    exact ⟨v + v', by rw [TensorProduct.tmul_add]⟩

theorem tmul_inj {V : Type} [AddCommGroup V] [Module κ V] (E : EpsData I e q sn) (v : V) (h : e ⊗ₜ[κ] v = 0) :
    v = 0 := by
  let s : I →ₗ[κ] κ := { toFun := fun a => sn a, map_add' := fun a b => map_add sn _ _,
                         map_smul' := fun c a => map_smul sn c (a : T) }
  have := congrArg (fun w => TensorProduct.lid κ V (LinearMap.rTensor V s w)) h
  have h1 : s e = 1 := E.se
  simpa [h1] using this

variable {g : ℕ} {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A]

theorem tau_inj (E : EpsData I e q sn) (d : X.Lie) (v : d.V) (h : d.τ T I E.sq (e ⊗ₜ v) = 0) : v = 0 :=
  tmul_inj E v (d.inj _ _ E.sq (h.trans (map_zero _).symm))

theorem q_tau (E : EpsData I e q sn) (d : X.Lie) (v : d.V) : P.map X q (d.τ T I E.sq (e ⊗ₜ v)) = 0 := by
  have := d.nat T κ q I ⊥ E.sq (by simp) e 0 v (by simpa using E.mapIdealEqZero e)
  rw [this, TensorProduct.zero_tmul, map_zero]

theorem exists_tau (E : EpsData I e q sn) (d : X.Lie) (x : X.P T) (h : P.map X q x = 0) :
    ∃ v, x = d.τ T I E.sq (e ⊗ₜ v) := by
  have hq : P.map X (Ideal.Quotient.mkₐ κ I) x = 0 := by
    have e1 : Ideal.Quotient.mkₐ κ I = (Algebra.ofId κ (T ⧸ I)).comp q := by
      refine AlgHom.ext fun y => (Ideal.Quotient.mk_eq_mk_iff_sub_mem y (algebraMap κ T (q y))).2 ?_
      have h1 : y - algebraMap κ T (q y) = sn y • (e : T) := by
        nth_rewrite 1 [E.dec y]
        abel
      rw [h1]
      exact Submodule.smul_of_tower_mem _ _ e.2
    rw [e1, ← pmap_comp, h, map_zero]
  obtain ⟨w, rfl⟩ := (d.range _ _ E.sq x).2 hq
  obtain ⟨v, rfl⟩ := tens_pure E w
  exact ⟨v, rfl⟩

def derMap (E : EpsData I e q sn) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) : A →ₐ[κ] T where
  toFun y := algebraMap κ T (t y) + φ y • (e : T)
  map_one' := by simp [der_one h]
  map_mul' y y' := by
    simp only [map_mul, h y y', Algebra.smul_def, map_add]
    linear_combination (-algebraMap κ T (φ y) * algebraMap κ T (φ y')) * eps_sq E
  map_zero' := by simp
  map_add' y y' := by simp only [map_add, add_smul]; abel
  commutes' r := by
    have : φ (algebraMap κ A r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, der_one h, smul_zero]
    simp [this]

theorem augmentation_comp_derMap (E : EpsData I e q sn) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) : q.comp (derMap E t φ h) = t :=
  AlgHom.ext fun y => by
    have := E.mapIdealEqZero e
    simp [derMap, this]

theorem epsilonCoeff_derMap (E : EpsData I e q sn) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) (y : A) :
    sn (derMap E t φ h y) = φ y := by
  have := E.se
  simp [derMap, E.sa, this]

theorem isDerivation_smul_epsilonCoeff (E : EpsData I e q sn) (c : κ) : IsDer q (c • sn) := fun y y' => by
  simp only [LinearMap.smul_apply, epsilonCoeff_mul E, smul_eq_mul]; ring

def scaleMap (E : EpsData I e q sn) (c : κ) : T →ₐ[κ] T := derMap E q (c • sn) (isDerivation_smul_epsilonCoeff E c)

theorem tau_scale (E : EpsData I e q sn) (d : X.Lie) (c : κ) (v : d.V) : P.map X (scaleMap E c) (d.τ T I E.sq (e ⊗ₜ v)) =
    d.τ T I E.sq (e ⊗ₜ (c • v)) := by
  have h1 : scaleMap E c e = ((c • e : I) : T) := by
    have h2 := E.se
    have h3 := E.mapIdealEqZero e
    simp [scaleMap, derMap, h2, h3]
  rw [d.nat _ _ (scaleMap E c) I I E.sq E.sq e (c • e) v h1, TensorProduct.smul_tmul]

theorem der_smul {t : A →ₐ[κ] κ} {φ : A →ₗ[κ] κ} (h : IsDer t φ) (c : κ) : IsDer t (c • φ) := fun y y' => by
  simp [h y y']; ring

theorem scaleMap_comp_derMap (E : EpsData I e q sn) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) (c : κ) :
    (scaleMap E c).comp (derMap E t φ h) = derMap E t (c • φ) (der_smul h c) :=
  AlgHom.ext fun y => by
    have h1 := DFunLike.congr_fun (augmentation_comp_derMap E t φ h) y
    have h2 := epsilonCoeff_derMap E t φ h y
    simp only [AlgHom.comp_apply] at h1 ⊢
    refine ext_of E ?_ ?_
    · have h3 := DFunLike.congr_fun (augmentation_comp_derMap E q (c • sn) (isDerivation_smul_epsilonCoeff E c)) (derMap E t φ h y)
      have h4 := DFunLike.congr_fun (augmentation_comp_derMap E t (c • φ) (der_smul h c)) y
      simp only [AlgHom.comp_apply] at h3 h4
      rw [scaleMap, h3, h4, h1]
    · rw [scaleMap, epsilonCoeff_derMap, epsilonCoeff_derMap, LinearMap.smul_apply, LinearMap.smul_apply, h2]

end DualNumberDerivations
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel
namespace DerivationTangentRank
open _root_.MiddleDegreeVanishing.DerivationCotangentSquare (IsDer card_of_red card_pts_le der_zero_of_red pts_finite red_of_card)
open _root_.MiddleDegreeVanishing.CotangentRankSurjectivity (ker_span rank_le red_of_der surj_of_epi total)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder FrobeniusKernelRepresentation DualNumberDerivations

variable {κ T : Type} [Field κ] [CommRing T] [Algebra κ T]
variable {I : Ideal T} {e : I} {q : T →ₐ[κ] κ} {sn : T →ₗ[κ] κ}
variable {g : ℕ} {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A] {S : PointSubfunctor X} {x₀ : X.P A}

theorem der_tan (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ)
    (h0 : P.map X t x₀ = 0) :
    ∃ v, P.map X (derMap E t φ h) x₀ = d.τ T I E.sq (e ⊗ₜ v) ∧ S T (d.τ T I E.sq (e ⊗ₜ v)) := by
  have hf : P.map X q (P.map X (derMap E t φ h) x₀) = 0 := by rw [pmap_comp, augmentation_comp_derMap, h0]
  obtain ⟨v, hv⟩ := exists_tau E d _ hf
  refine ⟨v, hv, ?_⟩
  rw [← hv]
  exact ((hr _ _).1).2 ⟨_, rfl⟩

theorem der_eq (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie) (t : A →ₐ[κ] κ) (φ φ' : A →ₗ[κ] κ) (h : IsDer t φ)
    (h' : IsDer t φ') (v v' : d.V) (hv : P.map X (derMap E t φ h) x₀ = d.τ T I E.sq (e ⊗ₜ v))
    (hv' : P.map X (derMap E t φ' h') x₀ = d.τ T I E.sq (e ⊗ₜ v')) (c : κ) (ev : v' = c • v) : φ' = c • φ := by
  have e1 : P.map X (derMap E t (c • φ) (der_smul h c)) x₀ = P.map X (derMap E t φ' h') x₀ := by
    rw [← scaleMap_comp_derMap E t φ h c, ← pmap_comp, hv, tau_scale, hv', ev]
  have e2 := (hr _ (0 : X.P T)).2 _ _ e1
  refine LinearMap.ext fun y => ?_
  rw [← epsilonCoeff_derMap E t φ' h', ← e2, epsilonCoeff_derMap]

theorem der_dep (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie) (t : A →ₐ[κ] κ) (h0 : P.map X t x₀ = 0)
    (hT : ∀ v v', S T (d.τ T I E.sq (e ⊗ₜ v)) → S T (d.τ T I E.sq (e ⊗ₜ v')) → ¬ LinearIndependent κ ![v, v'])
    (φ φ' : A →ₗ[κ] κ) (h : IsDer t φ) (h' : IsDer t φ') :
    ∃ a b : κ, (a ≠ 0 ∨ b ≠ 0) ∧ a • φ + b • φ' = 0 := by
  obtain ⟨v, hv, tv⟩ := der_tan E hr d t φ h h0
  obtain ⟨v', hv', tv'⟩ := der_tan E hr d t φ' h' h0
  have hn := hT v v' tv tv'
  rw [LinearIndependent.pair_iff] at hn
  push Not at hn
  obtain ⟨s, r, es, hne⟩ := hn
  by_cases hr0 : r = 0
  · have hs : s ≠ 0 := fun h => hne h hr0
    subst hr0
    refine ⟨s, 0, Or.inl hs, ?_⟩
    have e1 : v = (0 : κ) • v' := by simpa [hs] using es
    rw [der_eq E hr d t φ' φ h' h v' v hv' hv _ e1]
    simp
  · refine ⟨s, r, Or.inr hr0, ?_⟩
    have e1 : v' = (-s / r) • v := by
      have : r • v' = (-s) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right es
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    rw [der_eq E hr d t φ φ' h h' v v' hv hv' _ e1, smul_smul, mul_div_cancel₀ _ hr0]
    simp

theorem der_zero_tan (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie) (hG : S.IsGrp)
    (hV : ∀ v, S T (d.τ T I E.sq (e ⊗ₜ v)) → v = 0) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) : φ = 0 := by
  have hz : IsDer t (0 : A →ₗ[κ] κ) := fun y y' => by simp
  have s₁ : S T (P.map X (derMap E t φ h) x₀) := ((hr _ _).1).2 ⟨_, rfl⟩
  have s₂ : S T (P.map X (derMap E t 0 hz) x₀) := ((hr _ _).1).2 ⟨_, rfl⟩
  have hs := (hG T).2 _ _ s₁ s₂
  have hf : P.map X q (P.map X (derMap E t φ h) x₀ - P.map X (derMap E t 0 hz) x₀) = 0 := by
    rw [map_sub, pmap_comp, pmap_comp, augmentation_comp_derMap, augmentation_comp_derMap, sub_self]
  obtain ⟨v, hv⟩ := exists_tau E d _ hf
  rw [hv] at hs
  rw [hV v hs, TensorProduct.tmul_zero, map_zero, sub_eq_zero] at hv
  have e2 := (hr _ (0 : X.P T)).2 _ _ hv
  refine LinearMap.ext fun y => ?_
  rw [← epsilonCoeff_derMap E t φ h, e2, epsilonCoeff_derMap]

theorem tan_zero [IsAlgClosed κ] [Module.Finite κ A] (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie)
    (hred : ∀ y : A, IsNilpotent y → y = 0) (v : d.V) (hv : S T (d.τ T I E.sq (e ⊗ₜ v))) : v = 0 := by
  obtain ⟨u, hu⟩ := ((hr _ _).1).1 hv
  have hd : IsDer (q.comp u) (sn ∘ₗ u.toLinearMap) := fun y y' => by
    simp [map_mul, epsilonCoeff_mul E]
  have h0 := der_zero_of_red hred _ _ hd
  have hu0 : u = (Algebra.ofId κ T).comp (q.comp u) := AlgHom.ext fun y => by
    have h1 : sn (u y) = 0 := LinearMap.congr_fun h0 y
    have h2 := E.dec (u y)
    rw [h1, zero_smul, add_zero] at h2
    exact h2
  have ht : P.map X (q.comp u) x₀ = 0 := by
    rw [← pmap_comp, hu]; exact q_tau E d v
  refine tau_inj E d v ?_
  rw [← hu, hu0, ← pmap_comp, ht, map_zero]

theorem eps_dn : EpsData (κ := κ) (T := DualNumber κ) (Ideal.span {(DualNumber.eps : DualNumber κ)})
    ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ (TrivSqZeroExt.fstHom κ κ κ) (TrivSqZeroExt.sndHom κ κ) where
  sq := by rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps]; simp
  dec y := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
  mapIdealEqZero a := by
    obtain ⟨a, ha⟩ := a
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp
  se := by simp
  sa c := by simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem sub_ideal {S₁ : PointSubfunctor X} {n₁ : ℕ} (hr : RepBy S x₀) (o₁ : Ord X S₁ n₁) (hle : S₁.le S) :
    ∃ J : Ideal A, ∀ (T : Type) [CommRing T] [Algebra κ T] (u : A →ₐ[κ] T),
      S₁ T (P.map X u x₀) ↔ J ≤ RingHom.ker u := by
  obtain ⟨B, _, _, x₁, hfB, _, _, hr₁⟩ := o₁
  have hs : S₁ B x₁ := ((hr₁ B x₁).1).2 ⟨AlgHom.id κ B, pmap_id X x₁⟩
  obtain ⟨w, hw⟩ := ((hr B x₁).1).1 (hle B x₁ hs)
  have surj := surj_of_epi w fun T _ _ a b ec => (hr₁ T (P.map X a x₁)).2 a b (by
    rw [← hw, pmap_comp, pmap_comp, ec])
  refine ⟨RingHom.ker w, fun T _ _ u => ⟨fun hS => ?_, fun hk => ?_⟩⟩
  · obtain ⟨a, ha⟩ := ((hr₁ T _).1).1 hS
    have : a.comp w = u := (hr T (P.map X u x₀)).2 _ _ (by rw [← pmap_comp, hw, ha])
    intro y hy
    have hy' : w y = 0 := hy
    show u y = 0
    rw [← this, AlgHom.comp_apply, hy', map_zero]
  · let a : B →ₐ[κ] T := (Ideal.Quotient.liftₐ (RingHom.ker w.toRingHom) u fun y hy => hk hy).comp
      (Ideal.quotientKerAlgEquivOfSurjective surj).symm.toAlgHom
    have hc : a.comp w = u := AlgHom.ext fun y => by
      have h1 : (Ideal.quotientKerAlgEquivOfSurjective surj).symm (w y) = Ideal.Quotient.mk _ y :=
        (AlgEquiv.symm_apply_eq _).2 rfl
      have h2 : a (w y) = Ideal.Quotient.liftₐ (RingHom.ker w.toRingHom) u (fun y hy => hk hy)
          ((Ideal.quotientKerAlgEquivOfSurjective surj).symm (w y)) := rfl
      show a (w y) = u y
      rw [h2, h1]
      rfl
    rw [← hc, ← pmap_comp, hw]
    exact ((hr₁ T _).1).2 ⟨a, rfl⟩

theorem hom_id_apply_point (x : X.P T) : Hom.app (Hom.id X) _ x = x := Subtype.ext (Category.comp_id _)

theorem rank_of_frob [IsAlgClosed κ] [Module.Finite κ A] (hr : RepBy S x₀) (t₀ : A →ₐ[κ] κ) (ht : P.map X t₀ x₀ = 0)
    (π : A) (hπ : RingHom.ker t₀ = Ideal.span {π}) {p f : ℕ} (hp : p.Prime) (hp0 : (p : κ) = 0)
    {X' : AbS κ g} {gA : X'.A ⟶ X.A} {F : Hom X X'} (hF : IsFrob gA (p ^ f) F) (hF0 : Hom.app F _ x₀ = 0) :
    Module.finrank κ A ≤ p ^ f := by
  refine rank_le t₀ π hπ _ ?_
  let σ := powCharRingHom A p f hp (char_alg A hp0)
  have hσ : ∀ y, σ y = y ^ p ^ f := fun y => rfl
  let ct : A →ₐ[κ] A := (Algebra.ofId κ A).comp t₀
  have h0 : P.map X ct x₀ = 0 := by rw [← pmap_comp, ht, map_zero]
  have a1 := hF A σ x₀ hσ
  have a2 := hF A σ 0 hσ
  rw [map_zero] at a2
  rw [hF0] at a1
  have e1 : spm σ ≫ x₀.1 = spm σ ≫ (0 : X.P A).1 := a1.symm.trans a2
  have e2 : spm (σ.comp ct.toRingHom) ≫ x₀.1 = spm σ ≫ (0 : X.P A).1 := by
    have : spm (σ.comp ct.toRingHom) = spm σ ≫ spm ct.toRingHom := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [this, Category.assoc, ← h0]
    rfl
  have e3 := hom_eq_of hr (σ.comp (algebraMap κ A)) σ (σ.comp ct.toRingHom) rfl
    (RingHom.ext fun r => by
      show σ (ct (algebraMap κ A r)) = σ (algebraMap κ A r)
      rw [AlgHom.commutes]) (e1.trans e2.symm)
  have hπk : t₀ π = 0 := by
    have : π ∈ RingHom.ker t₀ := hπ ▸ Ideal.mem_span_singleton_self π
    exact this
  have e4 := RingHom.congr_fun e3 π
  have e5 : ct π = 0 := by
    show algebraMap κ A (t₀ π) = 0
    rw [hπk, map_zero]
  rw [hσ] at e4
  rw [e4]
  show σ (ct π) = 0
  rw [e5, map_zero]

end DerivationTangentRank

open _root_.MiddleDegreeVanishing.DerivationCotangentSquare (IsDer card_of_red card_pts_le der_zero_of_red pts_finite red_of_card) in
open _root_.MiddleDegreeVanishing.CotangentRankSurjectivity (ker_span rank_le red_of_der surj_of_epi total) in
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder FrobeniusKernelRepresentation DualNumberDerivations DerivationTangentRank in
theorem finiteSubgroup_holds : FinSub := by
  intro κ _ _ g X d S n h
  have hord := h
  obtain ⟨A, _, _, x₀, hf, _, hn, hr₀⟩ := h
  have hr : RepBy S x₀ := hr₀
  have E := eps_dn (κ := κ)
  have hfin := pts_finite (κ := κ) (A := A)
  refine ⟨fun g' Y φ => ord_ker hord φ, Finite.of_equiv _ (ptsEquiv hr), ?_, fun hG => ⟨fun hc v hv => ?_, fun hV => ?_⟩,
    fun h0 hu => ?_, fun p f σ g' Y Y' gA F φ hp hp0 _ hb hF hQ hz T _ _ x hx => ⟨hx, ?_⟩⟩
  · rw [← Nat.card_congr (ptsEquiv hr), ← hn]
    exact card_pts_le
  · rw [← Nat.card_congr (ptsEquiv hr), ← hn] at hc
    exact tan_zero E hr d (red_of_card hc) v (hv E.sq)
  · rw [← Nat.card_congr (ptsEquiv hr), ← hn]
    exact card_of_red (red_of_der fun t φ hd => der_zero_tan E hr d hG (fun v hs => hV v fun _ => hs) t φ hd)
  · obtain ⟨t₀, ht₀⟩ := ((hr κ 0).1).1 h0
    have hU : ∀ t' : A →ₐ[κ] κ, t' = t₀ := fun t' =>
      (hr κ 0).2 _ _ (by rw [ht₀]; exact hu _ (((hr κ _).1).2 ⟨t', rfl⟩))
    have hP : (∀ v v', TanIn d S v → TanIn d S v' → ¬ LinearIndependent κ ![v, v']) →
        ∃ π, RingHom.ker t₀ = Ideal.span {π} := fun hT =>
      ker_span t₀ hU (der_dep E hr d t₀ ht₀ fun v v' s s' => hT v v' (fun _ => s) fun _ => s')
    refine ⟨fun hT S₁ S₂ n₁ n₂ o₁ o₂ l₁ l₂ => ?_, fun p f σ X' gA F hp hp0 _ hb hF => ⟨fun hQ T _ _ x hx => ⟨hx, ?_⟩,
      fun hT hle => ?_⟩⟩
    · obtain ⟨J₁, hJ₁⟩ := sub_ideal hr o₁ l₁
      obtain ⟨J₂, hJ₂⟩ := sub_ideal hr o₂ l₂
      obtain ⟨π, hπ⟩ := hP hT
      rcases total t₀ hU π hπ J₁ J₂ with hl | hl
      · right
        intro T _ _ x hx
        obtain ⟨u, rfl⟩ := ((hr T x).1).1 (l₂ T x hx)
        exact (hJ₁ T u).2 (hl.trans ((hJ₂ T u).1 hx))
      · left
        intro T _ _ x hx
        obtain ⟨u, rfl⟩ := ((hr T x).1).1 (l₁ T x hx)
        exact (hJ₂ T u).2 (hl.trans ((hJ₁ T u).1 hx))
    · have := frob_kills hr hp hp0 hb hF (Hom.id X) (hn ▸ hQ) (fun y hy => by rw [hom_id_apply_point]; exact hu y hy) T x hx
      rwa [hom_id_apply_point] at this
    · obtain ⟨π, hπ⟩ := hP hT
      have hx₀ : S A x₀ := ((hr A x₀).1).2 ⟨AlgHom.id κ A, pmap_id X x₀⟩
      rw [← hn]
      exact rank_of_frob hr t₀ ht₀ π hπ hp hp0 hF (hle A x₀ hx₀).2
  · rw [Hom.comp_app]
    exact frob_kills hr hp hp0 hb hF φ (hn ▸ hQ) hz T x hx

end IwahoriModel
end
end
