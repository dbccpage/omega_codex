import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry.Kill

variable {Λ : Type} [CommRing Λ] {W X Y S : Scheme.{0}}

theorem square {q : Y ⟶ S} {A B : D Λ S} {A' B' : D Λ Y} {cA : DerivedArrowOver q 0 A' A} {cB : DerivedArrowOver q 0 B' B} {k n m : ℤ} {α : DerivedArrowOver (𝟙 S) k A B} {α' : DerivedArrowOver (𝟙 Y) k A' B'}
    (e : α'.comp cB q k = cA.comp α q k) (h : k + n = m) (c : EtaleHypercohomology B n) : α'.comp (cB.act c n) (𝟙 Y) m = cA.act (α.comp c (𝟙 S) m) m := by
  rw [← DerivedArrowOver.act_id_map α' _ h, ← DerivedArrowOver.act_id_map α c h, DerivedArrowOver.act_act α' cB c (ef := q) (d := k) (Category.id_comp q) (zero_add n) h (add_zero k),
    DerivedArrowOver.act_act cA α c (ef := q) (d := k) (Category.comp_id q) h (zero_add m) (zero_add k), e]

theorem constant [PreconnectedSpace Y] (q : Y ⟶ S) (M : ModuleCat.{0} Λ) (z : EtaleHypercohomology ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) 0) :
    ∃ c : EtaleHypercohomology ((singleTerm₂ Λ S).obj ((cst Λ S).obj M)) 0, (DerivedArrowOver.cst q M).act c 0 = z := by
  obtain ⟨m, hm⟩ := LocallyConstant.exists_eq_const (lcEquiv Y M z)
  refine ⟨(lcEquiv S M).symm (LocallyConstant.const S m), (lcEquiv Y M).injective (LocallyConstant.ext fun x => ?_)⟩
  rw [lcEquiv_act, LinearEquiv.apply_symm_apply, hm]
  rfl

variable {κ : Type} [Field κ] [IsAlgClosed κ]

theorem lowest [PreconnectedSpace Y] (q : Y ⟶ Sp κ) (L : D Λ (Sp κ)) (n : ℤ) [L.IsGE n] (z : EtaleHypercohomology ((derivedEtalePullback Λ q).obj L) n) : ∃ c : EtaleHypercohomology L n, (DerivedArrowOver.cartesianArrow q L).act c n = z := by
  obtain ⟨L₁, L₃, T, h1, h3, hg, -⟩ := exists_trunc L n
  have := hg n inferInstance
  obtain ⟨TY, hA⟩ := Tri.exists_pull T q _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree q L₁) (DerivedArrowOver.cart_isCartesianOfDegree q L) (DerivedArrowOver.cart_isCartesianOfDegree q L₃)
  obtain ⟨w, rfl⟩ := TY.ex₂ n _ z (DerivedArrowOver.HH_eq_zero_of_isGE _ n n le_rfl _)
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree L₁ n
  have := cst_isEquivalence (Λ := Λ) (Ω := κ)
  obtain ⟨M, b, hb⟩ : ∃ (M : ModuleCat.{0} Λ) (b : DerivedArrowOver (𝟙 (Sp κ)) n L₁ ((singleTerm₂ Λ _).obj ((cst Λ _).obj M))), b.IsCartesianOfDegree :=
    ⟨_, a.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((cst Λ (Sp κ)).objObjPreimageIso F).hom)) (𝟙 _) n, ha.comp ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance) _ _⟩
  obtain ⟨b', e⟩ := DerivedArrowOver.pull_ex q (DerivedArrowOver.cartesianArrow q L₁) (DerivedArrowOver.cst q M) (DerivedArrowOver.cst_isCartesianOfDegree M) b
  have hb' : b'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp q) (add_zero n) (by rw [e]; exact (DerivedArrowOver.cart_isCartesianOfDegree q L₁).comp hb _ _) (DerivedArrowOver.cst_isCartesianOfDegree M)
  obtain ⟨v, rfl⟩ := (hb'.isPush 0 n (add_zero n) (done Λ Y)).2 w
  obtain ⟨c, rfl⟩ := constant q M v
  refine ⟨T.a.comp (b.comp c (𝟙 _) n) (𝟙 _) n, ?_⟩
  rw [← square hA.a (zero_add n), ← square e (add_zero n)]

theorem triangle [PreconnectedSpace X] (p : X ⟶ Sp κ) (s : Sp κ ⟶ X) (hs : s ≫ p = 𝟙 _) : ∃ (K K₃ : D Λ (Sp κ)) (φ : DerivedArrowOver p 0 (done Λ X) K) (T : Tri (done Λ (Sp κ)) K K₃),
    φ.IsPush ∧ φ.comp T.a p 0 = DerivedArrowOver.u p ∧ K₃.IsGE 1 ∧ ∀ (n : ℤ) (x : EtaleHypercohomology K₃ n), ∃ y : EtaleHypercohomology K n, T.b.comp y (𝟙 _) n = x := by
  obtain ⟨K, φ, hK, hφ⟩ := DerivedArrowOver.exists_push p (done Λ X) 0
  obtain ⟨η, hη⟩ := (hφ 0 0 rfl (done Λ (Sp κ))).2 (DerivedArrowOver.u p)
  obtain ⟨K₃, T, rfl⟩ := Tri.exists_cone η
  replace hη : φ.comp T.a p 0 = DerivedArrowOver.u p := hη
  have ha : ∀ (n : ℤ) (r : EtaleHypercohomology (done Λ (Sp κ)) n), φ.act (T.a.comp r (𝟙 _) n) n = puL Λ p n r := fun n r => by
    rw [← DerivedArrowOver.act_id_map T.a r (zero_add n), Loc.aa φ T.a r (Category.comp_id p), hη]
    rfl
  have hb : ∀ (n : ℤ) (x : EtaleHypercohomology K₃ n), ∃ y : EtaleHypercohomology K n, T.b.comp y (𝟙 _) n = x := fun n x => by
    refine T.ex₃ n (1 + n) rfl _ x ?_
    have e := ha (1 + n) (T.c.comp x (𝟙 _) (1 + n))
    rw [← DerivedArrowOver.assoc1 (a := 1) (b := 1 + n) (c := 1 + n) T.a T.c x (zero_add 1) rfl rfl, T.a_c, DerivedArrowOver.zero_comp] at e
    have e' : puL Λ p (1 + n) (T.c.comp x (𝟙 _) (1 + n)) = 0 := e.symm.trans (map_zero (φ.actLinearMap (1 + n) (1 + n)))
    have e'' := congrArg (puL Λ s (1 + n)) e'
    rwa [← puL_comp', hs, puL_id', map_zero] at e''
  have : K₃.IsGE 1 := by
    refine (isGE_iff_hypercohomology K₃ 1).2 fun n hn => subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := hb n x
    by_cases h : n < 0
    · rw [((isGE_iff_hypercohomology K 0).1 hK n h).elim y 0, DerivedArrowOver.comp_zero]
    · obtain rfl : n = 0 := by omega
      obtain ⟨r, hr⟩ := constant p (ModuleCat.of Λ Λ) (φ.act y 0)
      have hr' : puL Λ p 0 r = φ.act y 0 := hr
      rw [← ha] at hr'
      obtain rfl : T.a.comp r (𝟙 _) 0 = y := (hφ.acyc 0 0 rfl).1 hr'
      rw [← DerivedArrowOver.assoc1 (a := 0) (b := 0) (c := 0) T.b T.a r rfl rfl rfl, T.b_a, DerivedArrowOver.zero_comp]
  exact ⟨K, K₃, φ, T, hφ, hη, this, hb⟩

theorem kunneth [IsQuasiCompactSeparated Y] [PreconnectedSpace X] [PreconnectedSpace Y] {p : X ⟶ Sp κ} (hp : UniversalPushforwardBaseChange Λ p) (s : Sp κ ⟶ X) (hs : s ≫ p = 𝟙 _) {q : Y ⟶ Sp κ}
    {p₁ : W ⟶ X} {p₂ : W ⟶ Y} (sq : IsPullback p₁ p₂ p q) (z : EtaleHypercohomology (done Λ W) 1) : ∃ u v, z = puL Λ p₁ 1 u + puL Λ p₂ 1 v := by
  obtain ⟨K, K₃, φ, T, hφ, hη, _, hb⟩ := triangle (Λ := Λ) p s hs
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.u p₁) (DerivedArrowOver.cartesianArrow q K) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := (hp.baseChangeAlong_of_properBaseChange q) φ' φ _ _ hbc (bounded_single₂ _) hφ
  obtain ⟨z, rfl⟩ := (hφ'.acyc 1 1 rfl).2 z
  obtain ⟨TY, hA⟩ := Tri.exists_pull T q _ _ _ (Loc.isCart_unit q) (DerivedArrowOver.cart_isCartesianOfDegree q K) (DerivedArrowOver.cart_isCartesianOfDegree q K₃)
  obtain ⟨c, hc⟩ := lowest q K₃ 1 (TY.b.comp z (𝟙 Y) 1)
  obtain ⟨c, rfl⟩ := hb 1 c
  obtain ⟨v, hv⟩ := TY.ex₂ 1 _ (z - (DerivedArrowOver.cartesianArrow q K).act c 1) (by rw [DerivedArrowOver.comp_sub', square hA.b (zero_add 1), hc, sub_self])
  have e : φ'.comp TY.a p₂ 0 = DerivedArrowOver.u p₂ := by
    apply ((Loc.isCart_unit (Λ := Λ) q).bij p₂ (p₁ ≫ p) sq.w.symm 0 0 rfl _).1
    change (φ'.comp TY.a p₂ 0).comp (DerivedArrowOver.u q) (p₁ ≫ p) 0 sq.w.symm = (DerivedArrowOver.u p₂).comp (DerivedArrowOver.u q) (p₁ ≫ p) 0 sq.w.symm
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) φ' TY.a (DerivedArrowOver.u q) (Category.comp_id p₂) (Category.id_comp q) sq.w.symm rfl rfl rfl, hA.a,
      ← DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) φ' (DerivedArrowOver.cartesianArrow q K) T.a sq.w.symm (Category.comp_id q) (Category.comp_id _) rfl rfl rfl, hbc.w,
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (DerivedArrowOver.u p₁) φ T.a rfl (Category.comp_id p) (Category.comp_id _) rfl rfl rfl, hη,
      Loc.unitArrow_comp p₁ p rfl, Loc.unitArrow_comp p₂ q sq.w.symm]
  have e₁ : φ'.act ((DerivedArrowOver.cartesianArrow q K).act c 1) 1 = puL Λ p₁ 1 (φ.act c 1) := by
    rw [Loc.aa φ' (DerivedArrowOver.cartesianArrow q K) c sq.w.symm, hbc.w, ← Loc.aa (DerivedArrowOver.u p₁) φ c rfl]
    rfl
  have e₂ : φ'.act (TY.a.comp v (𝟙 Y) 1) 1 = puL Λ p₂ 1 v := by
    rw [← DerivedArrowOver.act_id_map TY.a v (zero_add 1), Loc.aa φ' TY.a v (Category.comp_id p₂), e]
    rfl
  refine ⟨φ.act c 1, v, ?_⟩
  rw [← e₁, ← e₂, hv, ← DerivedArrowOver.act_add φ' _ _ (zero_add 1), add_sub_cancel]

end MainClauses.ArithmeticGeometry.AbelGeometry.Kill
