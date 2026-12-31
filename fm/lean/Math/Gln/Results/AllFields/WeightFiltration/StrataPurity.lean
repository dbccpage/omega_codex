import Gln.Results.AllFields.WeightFiltration.GeometricStatements

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Pure

section

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (T : St_Tow G ℓ) {P : ℤ → OperatorSpace G ℚ_[ℓ] → Prop} (hP : IsClass P) {w : ℤ}
include T hP

theorem of_iso {A B : Tower G ℓ} (e : A.Iso B) (h : B.IsPure P w) : A.IsPure P w :=
  e.elim fun _ hu => T.pure_inj hP hu.1 (fun n => (hu.2 n).1) h

theorem of_pair {A B C : Tower G ℓ} {u v} (hu : A.IsHom B u) (hv : A.IsHom C v) (inj : ∀ n x, u n x = 0 → v n x = 0 → x = 0)
    (hB : B.IsPure P w) (hC : C.IsPure P w) : A.IsPure P w :=
  T.pure_pi hP (ι := Bool) (B := fun b => Bool.rec B C b)
    (u := fun b => Bool.rec (motive := fun b => ∀ n, A.M n →ₗ[ℤ_[ℓ]] (Bool.rec B C b : Tower G ℓ).M n) u v b)
    (fun b => by cases b; exacts [hu, hv]) (fun n x h => inj n x (h false) (h true)) fun b => by cases b; exacts [hB, hC]

attribute [local instance] ExactFunctorData.add ExactFunctorData.lex ExactFunctorData.auxiliaryDatum Act.lin

variable {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C] [Linear ℤ_[ℓ] C] {α : Act ℓ C₀ C G}
  [IsGrothendieckAbelian.{0} C₀] [IsGrothendieckAbelian.{0} C] (E : α.ExtLaws) {i : ℕ}

omit [IsGrothendieckAbelian.{0} C₀] in
theorem zero_left {A : C₀} (B : ℕᵒᵖ ⥤ C₀) (h : IsZero A) : (α.ext A B i).IsPure P w := by
  refine T.pure_zero hP fun n => subsingleton_of_forall_eq 0 fun x : Ext.{0} (α.p.F.obj A) (α.p.F.obj (B.obj (op n))) i => ?_
  refine (Ext.mk₀_id_comp x).symm.trans ?_
  rw [(α.p.F.map_isZero h).eq_of_src (𝟙 _) 0, Ext.mk₀_zero]
  exact Ext.zero_comp _ _ _ _ _

omit [IsGrothendieckAbelian.{0} C₀] in
theorem zero_right (A : C₀) {B : ℕᵒᵖ ⥤ C₀} (h : ∀ n, IsZero (B.obj n)) : (α.ext A B i).IsPure P w := by
  refine T.pure_zero hP fun n => subsingleton_of_forall_eq 0 fun x : Ext.{0} (α.p.F.obj A) (α.p.F.obj (B.obj (op n))) i => ?_
  refine (Ext.comp_mk₀_id x).symm.trans ?_
  rw [(α.p.F.map_isZero (h _)).eq_of_src (𝟙 _) 0, Ext.mk₀_zero]
  exact Ext.comp_zero _ _ _ _ _

include E

theorem add_left {A A₁ A₂ : C₀} (B : ℕᵒᵖ ⥤ C₀) (r₁ : A ⟶ A₁) (a₁ : A₁ ⟶ A) (r₂ : A ⟶ A₂) (a₂ : A₂ ⟶ A) (h : r₁ ≫ a₁ + r₂ ≫ a₂ = 𝟙 A)
    (h₁ : (α.ext A₁ B i).IsPure P w) (h₂ : (α.ext A₂ B i).IsPure P w) : (α.ext A B i).IsPure P w := by
  refine of_pair T hP (E.pre B (Ext.mk₀ a₁) (zero_add i)) (E.pre B (Ext.mk₀ a₂) (zero_add i))
    (fun n (x : Ext.{0} (α.p.F.obj A) (α.p.F.obj (B.obj (op n))) i) e₁ e₂ => ?_) h₁ h₂
  replace e₁ : ((Ext.mk₀ a₁).mapExactFunctor α.p.F).comp x (zero_add i) = 0 := e₁
  replace e₂ : ((Ext.mk₀ a₂).mapExactFunctor α.p.F).comp x (zero_add i) = 0 := e₂
  rw [Ext.mapExactFunctor_mk₀] at e₁ e₂
  refine (Ext.mk₀_id_comp x).symm.trans ?_
  rw [← α.p.F.map_id, ← h, α.p.F.map_add, Ext.mk₀_add, Ext.add_comp, α.p.F.map_comp, α.p.F.map_comp, ← Ext.mk₀_comp_mk₀_assoc,
    ← Ext.mk₀_comp_mk₀_assoc, e₁, e₂, Ext.comp_zero, Ext.comp_zero]
  exact add_zero _

theorem add_right (A : C₀) {B B₁ B₂ : ℕᵒᵖ ⥤ C₀} (r₁ : B ⟶ B₁) (a₁ : B₁ ⟶ B) (r₂ : B ⟶ B₂) (a₂ : B₂ ⟶ B)
    (h : ∀ n, r₁.app n ≫ a₁.app n + r₂.app n ≫ a₂.app n = 𝟙 _)
    (h₁ : (α.ext A B₁ i).IsPure P w) (h₂ : (α.ext A B₂ i).IsPure P w) : (α.ext A B i).IsPure P w := by
  refine of_pair T hP (E.post A (fun n => Ext.mk₀ (r₁.app n)) (add_zero i) fun n m a => ?_) (E.post A (fun n => Ext.mk₀ (r₂.app n)) (add_zero i) fun n m a => ?_)
    (fun n (x : Ext.{0} (α.p.F.obj A) (α.p.F.obj (B.obj (op n))) i) e₁ e₂ => ?_) h₁ h₂
  · rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, r₁.naturality]
  · rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, r₂.naturality]
  replace e₁ : x.comp ((Ext.mk₀ (r₁.app (op n))).mapExactFunctor α.p.F) (add_zero i) = 0 := e₁
  replace e₂ : x.comp ((Ext.mk₀ (r₂.app (op n))).mapExactFunctor α.p.F) (add_zero i) = 0 := e₂
  rw [Ext.mapExactFunctor_mk₀] at e₁ e₂
  refine (Ext.comp_mk₀_id x).symm.trans ?_
  rw [← α.p.F.map_id, ← h, α.p.F.map_add, Ext.mk₀_add, Ext.comp_add, α.p.F.map_comp, α.p.F.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero x _ _ (add_zero i), ← Ext.comp_assoc_of_third_deg_zero x _ _ (add_zero i), e₁, e₂, Ext.zero_comp, Ext.zero_comp]
  exact add_zero _

end

theorem embed (F : St_Filt) {G K : Type} [Field K] {A B H H' : OperatorSpace G K} (χ : G → K) (hχ : ∀ g, χ g ≠ 0) (d e : ℕ) (ε : B.Iso H')
    (β : A.V →ₗ[K] B.V →ₗ[K] K) (inj : Injective β) (hβ : ∀ g x y, χ g ^ d * β (A.act g x) (B.act g y) = β x y)
    (γ : H.V →ₗ[K] H'.V →ₗ[K] K) (bij : Bijective γ) (hγ : ∀ g x y, χ g ^ e * γ (H.act g x) (H'.act g y) = γ x y)
    (sur : ∀ g, Surjective (H'.act g)) :
    A.IsSubquotient (H.twist fun g => (χ g)⁻¹ ^ (d - e : ℤ)) := by
  obtain ⟨ε, hε⟩ := ε
  let φ : A.V →ₗ[K] H.V := (LinearEquiv.ofBijective γ bij).symm.toLinearMap ∘ₗ β.compl₂ ε.symm.toLinearMap
  have hφ (x y) : γ (φ x) (ε y) = β x y := by
    have : γ (φ x) = β.compl₂ ε.symm.toLinearMap x := (LinearEquiv.ofBijective γ bij).apply_symm_apply _
    rw [this]
    simp
  have iφ : Injective φ := fun x x' h => inj (LinearMap.ext fun y => by rw [← hφ, ← hφ, h])
  refine F.inj (B := H.twist fun g => (χ g)⁻¹ ^ (d - e : ℤ)) φ (fun g x => ?_) iφ
  show φ (A.act g x) = (χ g)⁻¹ ^ (d - e : ℤ) • H.act g (φ x)
  refine bij.1 (LinearMap.ext fun y => ?_)
  obtain ⟨y, rfl⟩ := sur g y
  obtain ⟨y, rfl⟩ := ε.surjective y
  have h₁ := hγ g (φ x) (ε y)
  have h₂ := hφ (A.act g x) (B.act g y)
  have h₃ : ε (B.act g y) = H'.act g (ε y) := hε g y
  rw [h₃] at h₂
  rw [hφ, ← hβ g] at h₁
  rw [h₂, map_smul, LinearMap.smul_apply, smul_eq_mul, zpow_sub₀ (inv_ne_zero (hχ g)), zpow_natCast, zpow_natCast, inv_pow, inv_pow]
  have := hχ g
  field_simp
  exact (mul_comm _ _).trans h₁.symm

theorem iso_trans {G K : Type} [Field K] {A B C : OperatorSpace G K} (e : A.Iso B) (e' : B.Iso C) : A.Iso C := by
  obtain ⟨e, h⟩ := e
  obtain ⟨e', h'⟩ := e'
  exact ⟨e.trans e', fun g x => (congrArg e' (h g x)).trans (h' g _)⟩

section

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] (S : St_Sub ℤ_[ℓ]) (F : St_Filt) (T : St_Tow Gal(CharactersWithLocalConditions.Qb/k) ℓ) (D : St_Dual) (E : St_Ext) (R : St_Rel k ℓ)
  (A : St_Adj) (V : St_PairRes) (PD : PoincareDualityWithGaloisAction) (C : St_Class)

include T E R A in
theorem ext_closedImmersion_iso_etaleCohomologyTower {X Z : Scheme.{0}} (f : X ⟶ Spec (.of k)) (b : Z ⟶ X) (h : IsClosedImmersion b) (m : ℕ) :
    ((galAct f ℓ).ext (one _ X) (constantZModSheaves ℓ X ⋙ res _ b) m).Iso (etaleCohomologyTower (b ≫ f) ℓ m) :=
  T.trans ((A k ℓ f b m).1 h (one _ X) (constantZModSheaves ℓ X ⋙ pb _ b))
    (T.trans ((E (galAct (b ≫ f) ℓ)).iso m ((constantSheafPullbackIso _ b).app _) (Functor.isoWhiskerLeft (zmodPowSystem ℓ) (constantSheafPullbackIso _ b))) (R.ext (b ≫ f) ⊤ m).2)

theorem coe_chi (d : ℕ) (g : Gal(CharactersWithLocalConditions.Qb/k)) : (chi ℓ k d g : ℚ_[ℓ]) = cyclotomic k ℓ g ^ d := PadicInt.coe_pow _ _

include F T D R PD C in
theorem dual (Z : Variety k) {M N : Tower Gal(CharactersWithLocalConditions.Qb/k) ℓ} {d m j : ℕ} (hj : m + j = 2 * d) {b} (hb : M.IsPairing N (chi ℓ k d) b) (bij : ∀ n, Bijective (b n))
    (h : N.Iso (etaleCohomologyTower Z.g ℓ j)) : M.IsPure IsMotivic m := by
  obtain ⟨hP, hY⟩ := C k ℓ
  obtain ⟨fin, lifts, van⟩ := R.variety Z j
  have l := (T.iso (T.symm h)).2 lifts
  have ε := iso_trans (T.iso h).1 (R.top Z.g j).2
  obtain ⟨u, -, hu⟩ := h
  rcases lt_or_ge (2 * Z.d) j with hi | hi
  · refine T.pure_zero hP fun n => ⟨fun x y => (bij n).1 (LinearMap.ext fun t => ?_)⟩
    have := van hi n
    have e : t = 0 := (hu n).1 (Subsingleton.elim (u n t) (u n 0))
    rw [e, map_zero, map_zero]
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨f, β, hβ, inj, -⟩ := D _ ℓ _ _ _ _ hb
  refine ⟨f (fun n => have := fin n; Finite.of_injective _ (hu n).1) fun n => (bij n).1, ?_⟩
  obtain ⟨-, -, γ, hγ, eγ⟩ := PD k ℓ Z i j (by omega)
  have w : (m : ℤ) = i + 2 * (d - Z.d : ℤ) := by omega
  rw [w]
  exact hP.sq (embed F (cyclotomic k ℓ) (fun g => PadicInt.coe_ne_zero.2 (Units.ne_zero _)) d Z.d ε β (inj l fun n => (bij n).1)
    (fun g x y => by rw [← coe_chi]; exact hβ g x y) γ hγ eγ fun g => ((PD k ℓ Z j i hi.symm).2.1 g).2) (hY Z i (d - Z.d))

include F T D R V PD C in
theorem support (Y Z : Variety k) {Z' : Scheme.{0}} (c : Z' ⟶ Y.Y) [IsClosedImmersion c]
    (h : ∀ j, ((galAct Y.g ℓ).ext (one _ Y.Y) (constantZModSheaves ℓ Y.Y ⋙ res _ c) j).Iso (etaleCohomologyTower Z.g ℓ j)) (m : ℕ) :
    ((galAct Y.g ℓ).ext ((res _ c).obj (one _ Y.Y)) (constantZModSheaves ℓ Y.Y) m).IsPure IsMotivic m := by
  obtain ⟨p, z⟩ := V k ℓ Y c
  rcases lt_or_ge (2 * Y.d) m with hm | hm
  · exact T.pure_zero (C k ℓ).1 fun n => z m n hm
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hm
  exact (p m j hj.symm).elim fun _ hb => dual F T D R PD C Z hj.symm hb.1 hb.2 (h j)

include S F T D E R A V PD C in
theorem strata {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) (Q) (h : IsSmoothFamily Q g) {J I : Scheme.{0}} (j : J ⟶ Y) (i : I ⟶ Y) (hj : Q J j) (hi : Q I i) (m : ℕ) :
    ((galAct g ℓ).ext ((res _ j).obj (one _ Y)) (constantZModSheaves ℓ Y ⋙ res _ i) m).IsPure IsMotivic m := by
  have := h.1.closed _ _ hj
  have := h.1.closed _ _ hi
  obtain ⟨Z, z, hz, r⟩ := h.1.inter _ _ _ _ hj hi
  have := h.1.closed _ _ hz
  obtain ⟨d, hd⟩ := h.2 _ _ hi
  obtain ⟨e, he⟩ := h.2 _ _ hz
  have rc : Set.range (pullback.snd j i) = i ⁻¹' Set.range j := Scheme.Pullback.range_snd j i
  obtain ⟨a⟩ := S.restrictPullback₂ j (pullback.snd j i) i rc
  obtain ⟨b⟩ := S.res_congr (pullback.snd j i ≫ i) z (by
    rw [r, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, rc, Set.image_preimage_eq_inter_range])
  refine of_iso T (C k ℓ).1 (T.trans ((A k ℓ g i m).1 ‹_› _ (constantZModSheaves ℓ Y ⋙ pb _ i)) ((E (galAct (i ≫ g) ℓ)).iso m
    (a.app _ ≪≫ (res _ (pullback.snd j i)).mapIso ((constantSheafPullbackIso _ i).app _)) (Functor.isoWhiskerLeft (zmodPowSystem ℓ) (constantSheafPullbackIso _ i)))) ?_
  refine support F T D R V PD C ⟨I, i ≫ g, d, hd⟩ ⟨Z, z ≫ g, e, he⟩ (pullback.snd j i) (fun n => ?_) m
  refine T.trans (ext_closedImmersion_iso_etaleCohomologyTower T E R A (i ≫ g) (pullback.snd j i) inferInstance n) ?_
  rw [← Category.assoc]
  exact T.trans (T.symm (ext_closedImmersion_iso_etaleCohomologyTower T E R A g _ inferInstance n))
    (T.trans ((E (galAct g ℓ)).iso n (Iso.refl _) (Functor.isoWhiskerLeft (constantZModSheaves ℓ Y) b)) (ext_closedImmersion_iso_etaleCohomologyTower T E R A g z inferInstance n))

end

end Pure

theorem pure : OpenClosedFunctorLaws → St_Filt → TowerLimitLaws → St_Dual → St_Ext → St_Rels → St_Adj → St_PairRes → PoincareDualityWithGaloisAction → St_Class → St_Pure := by
  intro S F T D E R A V PD C k ℓ _ Y g Q h P P' hP hP' m
  have c := (C k ℓ).1
  have tot (P₁ P₂ : Sh ℤ_[ℓ] Y ⥤ Sh ℤ_[ℓ] Y) (X) : (biprod.fst (X := P₁) (Y := P₂)).app X ≫ (biprod.inl (X := P₁) (Y := P₂)).app X +
      (biprod.snd (X := P₁) (Y := P₂)).app X ≫ (biprod.inr (X := P₁) (Y := P₂)).app X = 𝟙 _ :=
    congrArg (NatTrans.app · X) (biprod.total (X := P₁) (Y := P₂))
  induction hP with
  | zero P z => exact Pure.zero_left (T _ ℓ) c _ (z.obj _)
  | add P₁ P₂ _ _ h₁ h₂ => exact Pure.add_left (T _ ℓ) c (E _) _ _ _ _ _ (tot P₁ P₂ _) h₁ h₂
  | iso P₁ P₂ e _ h₁ => exact Pure.of_iso (T _ ℓ) c ((E _).iso m (e.symm.app _) (Iso.refl _)) h₁
  | res J j hj =>
    induction hP' with
    | zero P z => exact Pure.zero_right (T _ ℓ) c _ fun n => z.obj _
    | add P₁ P₂ _ _ h₁ h₂ =>
      exact Pure.add_right (T _ ℓ) c (E _) _ (Functor.whiskerLeft _ biprod.fst) (Functor.whiskerLeft _ biprod.inl) (Functor.whiskerLeft _ biprod.snd)
        (Functor.whiskerLeft _ biprod.inr) (fun n => tot P₁ P₂ _) h₁ h₂
    | iso P₁ P₂ e _ h₁ => exact Pure.of_iso (T _ ℓ) c ((E _).iso m (Iso.refl _) (Functor.isoWhiskerLeft _ e.symm)) h₁
    | res I i hi => exact Pure.strata (S _) F (T _ ℓ) D E (R k ℓ) A V PD C g Q h j i hj hi m

end MainClauses.ArithmeticGeometry.Mixed
