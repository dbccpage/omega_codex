import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StalkStatements
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SecondSideRestriction
variable {Λ : Type} [CommRing Λ]

theorem comp_assoc_of_eq {X₀ X Y Z : SmallScheme₂} {e : X₀ ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {k n m : ℤ} {J : D Λ X₀} {K : D Λ X}
    {L : D Λ Y} {M : D Λ Z} (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {ef : X₀ ⟶ Y} {fg : X ⟶ Z}
    {efg : X₀ ⟶ Z} {a b c : ℤ} (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg)
    (k₁ : k + n = a) (k₂ : n + m = b) (k₃ : a + m = c) (k₄ : k + b = c) :
    (α.comp φ ef a h₁ k₁).comp ψ efg c h₃ k₃ = α.comp (φ.comp ψ fg b h₂ k₂) efg c h₄ k₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ k₁ k₂ k₃

theorem isPullback_id_of_mono {Γ G₂ G : SmallScheme₂} (j₂ : Γ ⟶ G₂) (gG : G₂ ⟶ G) [Mono gG] : IsPullback j₂ (𝟙 Γ) gG (j₂ ≫ gG) := by
  have w : CommSq j₂ (𝟙 Γ) gG (j₂ ≫ gG) := ⟨by simp⟩
  refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk w.w (fun s => s.snd) (fun s => ?_) (fun s => ?_)
    (fun s m h₁ h₂ => ?_))
  · apply (cancel_mono gG).1
    rw [Category.assoc, ← s.condition]
  · simp
  · simpa using h₂


theorem res_side {X V G G₂ Γ : SmallScheme₂} {p : G ⟶ X} {js : V ⟶ X} [IsOpenImmersion js] {gG : G₂ ⟶ G} {p₂ : G₂ ⟶ V}
    (sq : IsPullback gG p₂ p js) [IsOpenImmersion gG] {jΓ : Γ ⟶ G} (j₂ : Γ ⟶ G₂) (hj : j₂ ≫ gG = jΓ)
    {JG : D Λ G} {eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG} (heG : eG.IsExt0) {J P : D Λ X} (es : DerivedArrowOver js 0 (done Λ V) J)
    {φ : DerivedArrowOver p 0 JG P} (hφ : φ.IsPush) (hbJ : Bdd JG) (us : DerivedArrowOver (𝟙 X) 0 J P)
    {QΓ : D Λ Γ} {QG : D Λ G} {eQ : DerivedArrowOver jΓ 0 QΓ QG} (heQ : eQ.IsExt0) (θG : DerivedArrowOver (𝟙 G) 2 JG QG)
    (b : DerivedArrowOver (𝟙 Γ) 2 (done Λ Γ) QΓ) (hθG : b.comp eQ jΓ 2 = eG.comp θG jΓ 2) {PZ : D Λ X} {φZ : DerivedArrowOver p 0 QG PZ}
    (hφZ : φZ.IsPush) (hbQ : Bdd QG) (θ : DerivedArrowOver (𝟙 X) 2 P PZ) (hθ : φ.comp θ p 2 = θG.comp φZ p 2)
    (h0 : us.comp θ (𝟙 X) 2 = 0) :
    ∃ (J₂ : D Λ G₂) (e₂ : DerivedArrowOver j₂ 0 (done Λ Γ) J₂) (ψ : DerivedArrowOver gG 0 J₂ JG) (P₂ : D Λ V) (φ₂ : DerivedArrowOver p₂ 0 J₂ P₂)
      (χ : DerivedArrowOver js 0 P₂ P) (u₂ : DerivedArrowOver (𝟙 V) 0 (done Λ V) P₂) (Q₂ : D Λ G₂) (eQ₂ : DerivedArrowOver j₂ 0 QΓ Q₂)
      (θG₂ : DerivedArrowOver (𝟙 G₂) 2 J₂ Q₂) (Z₂ : D Λ V) (φZ₂ : DerivedArrowOver p₂ 0 Q₂ Z₂) (θ₂ : DerivedArrowOver (𝟙 V) 2 P₂ Z₂),
      e₂.IsExt0 ∧ e₂.comp ψ (j₂ ≫ gG) 0 = (DerivedArrowOver.u (𝟙 Γ)).comp eG (j₂ ≫ gG) 0 (by rw [hj, Category.id_comp]) ∧
      IsBC φ₂ φ ψ χ ∧ φ₂.IsPush ∧ u₂.comp χ js 0 = es.comp us js 0 ∧ eQ₂.IsExt0 ∧
      b.comp eQ₂ j₂ 2 = e₂.comp θG₂ j₂ 2 ∧ φZ₂.IsPush ∧ φ₂.comp θ₂ p₂ 2 = θG₂.comp φZ₂ p₂ 2 ∧
      u₂.comp θ₂ (𝟙 V) 2 = 0 := by
  subst hj
  have sqΓ : IsPullback j₂ (𝟙 Γ) gG (j₂ ≫ gG) := isPullback_id_of_mono j₂ gG
  have cJ := DerivedArrowOver.cart_isCartesianOfDegree gG JG
  obtain ⟨e₂, he₂⟩ := (cJ.bij j₂ (j₂ ≫ gG) rfl 0 0 (by omega) (done Λ Γ)).2
    ((DerivedArrowOver.u (𝟙 Γ)).comp eG (j₂ ≫ gG) 0 (by simp))
  have he₂' : e₂.comp (DerivedArrowOver.cartesianArrow gG JG) (j₂ ≫ gG) 0 = (DerivedArrowOver.u (𝟙 Γ)).comp eG (j₂ ≫ gG) 0 (by simp) := he₂
  have he2x : e₂.IsExt0 := by
    refine ⟨DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [he₂']; exact (DerivedArrowOver.cst_isCartesianOfDegree _).comp heG.1 _ _) cJ, vanOn_derivedEtalePullback sqΓ heG.2⟩
  have cP := DerivedArrowOver.cart_isCartesianOfDegree js P
  obtain ⟨φ₂, hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow gG JG) (DerivedArrowOver.cartesianArrow js P) cJ cP
  have hφ₂ : φ₂.IsPush := baseChangeAlong_etale (Λ := Λ) p js φ₂ φ _ _ hbc hbJ hφ
  obtain ⟨u₂, hu₂⟩ := (cP.bij (𝟙 V) js (Category.id_comp _) 0 0 (by omega) (done Λ V)).2 (es.comp us js 0)
  have hu₂' : u₂.comp (DerivedArrowOver.cartesianArrow js P) js 0 = es.comp us js 0 := hu₂
  have cQ := DerivedArrowOver.cart_isCartesianOfDegree gG QG
  obtain ⟨eQ₂, heQ₂⟩ := (cQ.bij j₂ (j₂ ≫ gG) rfl 0 0 (by omega) QΓ).2 ((DerivedArrowOver.id QΓ).comp eQ (j₂ ≫ gG) 0 (by simp))
  have heQ₂' : eQ₂.comp (DerivedArrowOver.cartesianArrow gG QG) (j₂ ≫ gG) 0 = (DerivedArrowOver.id QΓ).comp eQ (j₂ ≫ gG) 0 (by simp) := heQ₂
  have heQ2x : eQ₂.IsExt0 := by
    refine ⟨DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [heQ₂']; exact (DerivedArrowOver.id_isCartesianOfDegree _).comp heQ.1 _ _) cQ, vanOn_derivedEtalePullback sqΓ heQ.2⟩
  obtain ⟨θG₂, hθG₂⟩ := (cQ.bij (𝟙 G₂) gG (Category.id_comp _) 2 2 (by omega) ((derivedEtalePullback Λ gG).obj JG)).2
    ((DerivedArrowOver.cartesianArrow gG JG).comp θG gG 2)
  have hθG₂' : θG₂.comp (DerivedArrowOver.cartesianArrow gG QG) gG 2 = (DerivedArrowOver.cartesianArrow gG JG).comp θG gG 2 := hθG₂
  have cZ := DerivedArrowOver.cart_isCartesianOfDegree js PZ
  obtain ⟨φZ₂, hbcZ⟩ := exists_isBC sq φZ (DerivedArrowOver.cartesianArrow gG QG) (DerivedArrowOver.cartesianArrow js PZ) cQ cZ
  have hφZ₂ : φZ₂.IsPush := baseChangeAlong_etale (Λ := Λ) p js φZ₂ φZ _ _ hbcZ hbQ hφZ
  obtain ⟨θ₂, hθ₂⟩ := (cZ.bij (𝟙 V) js (Category.id_comp _) 2 2 (by omega) ((derivedEtalePullback Λ js).obj P)).2
    ((DerivedArrowOver.cartesianArrow js P).comp θ js 2)
  have hθ₂' : θ₂.comp (DerivedArrowOver.cartesianArrow js PZ) js 2 = (DerivedArrowOver.cartesianArrow js P).comp θ js 2 := hθ₂
  refine ⟨_, e₂, DerivedArrowOver.cartesianArrow gG JG, _, φ₂, DerivedArrowOver.cartesianArrow js P, u₂, _, eQ₂, θG₂, _, φZ₂, θ₂, he2x, he₂', hbc, hφ₂, hu₂',
    heQ2x, ?_, hφZ₂, ?_, ?_⟩
  · apply (cQ.bij j₂ (j₂ ≫ gG) rfl 2 2 (by omega) (done Λ Γ)).1
    show (b.comp eQ₂ j₂ 2).comp (DerivedArrowOver.cartesianArrow gG QG) (j₂ ≫ gG) 2 = (e₂.comp θG₂ j₂ 2).comp (DerivedArrowOver.cartesianArrow gG QG) (j₂ ≫ gG) 2
    rw [comp_assoc_of_eq (a := 2) (b := 0) (c := 2) b eQ₂ (DerivedArrowOver.cartesianArrow gG QG) (Category.id_comp _) rfl rfl (Category.id_comp _) (by omega) (by omega) (by omega)
        (by omega), heQ₂',
      ← comp_assoc_of_eq (a := 2) (b := 0) (c := 2) b (DerivedArrowOver.id QΓ) eQ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
        (by omega) (by omega) (by omega) (by omega), DerivedArrowOver.comp_id, hθG,
      comp_assoc_of_eq (a := 2) (b := 2) (c := 2) e₂ θG₂ (DerivedArrowOver.cartesianArrow gG QG) (Category.comp_id _) (Category.id_comp _) rfl rfl (by omega) (by omega) (by omega)
        (by omega), hθG₂',
      ← comp_assoc_of_eq (a := 0) (b := 2) (c := 2) e₂ (DerivedArrowOver.cartesianArrow gG JG) θG rfl (Category.comp_id _) (Category.comp_id _) rfl (by omega) (by omega) (by omega)
        (by omega), he₂',
      comp_assoc_of_eq (a := 0) (b := 2) (c := 2) (DerivedArrowOver.u (𝟙 Γ)) eG θG (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)
        (by omega) (by omega) (by omega) (by omega)]
    rw [show DerivedArrowOver.u (𝟙 Γ) = DerivedArrowOver.id (done Λ Γ) from DerivedArrowOver.cst_id _, DerivedArrowOver.id_comp]
  · apply (cZ.bij p₂ (gG ≫ p) sq.w.symm 2 2 (by omega) _).1
    show (φ₂.comp θ₂ p₂ 2).comp (DerivedArrowOver.cartesianArrow js PZ) (gG ≫ p) 2 sq.w.symm =
      (θG₂.comp φZ₂ p₂ 2).comp (DerivedArrowOver.cartesianArrow js PZ) (gG ≫ p) 2 sq.w.symm
    rw [comp_assoc_of_eq (a := 2) (b := 2) (c := 2) φ₂ θ₂ (DerivedArrowOver.cartesianArrow js PZ) (Category.comp_id _) (Category.id_comp _) sq.w.symm sq.w.symm (by omega) (by omega)
        (by omega) (by omega), hθ₂',
      ← comp_assoc_of_eq (a := 0) (b := 2) (c := 2) φ₂ (DerivedArrowOver.cartesianArrow js P) θ sq.w.symm (Category.comp_id _) (Category.comp_id _) sq.w.symm (by omega) (by omega)
        (by omega) (by omega), hbc.w,
      comp_assoc_of_eq (a := 0) (b := 2) (c := 2) (DerivedArrowOver.cartesianArrow gG JG) φ θ rfl (Category.comp_id _) (Category.comp_id _) rfl (by omega) (by omega) (by omega)
        (by omega), hθ,
      ← comp_assoc_of_eq (a := 2) (b := 2) (c := 2) (DerivedArrowOver.cartesianArrow gG JG) θG φZ (Category.comp_id _) (Category.id_comp _) rfl rfl (by omega) (by omega) (by omega)
        (by omega), ← hθG₂',
      comp_assoc_of_eq (a := 2) (b := 0) (c := 2) θG₂ (DerivedArrowOver.cartesianArrow gG QG) φZ (Category.id_comp _) rfl rfl (Category.id_comp _) (by omega) (by omega) (by omega)
        (by omega), ← hbcZ.w,
      ← comp_assoc_of_eq (a := 2) (b := 0) (c := 2) θG₂ φZ₂ (DerivedArrowOver.cartesianArrow js PZ) (Category.id_comp _) sq.w.symm sq.w.symm (by rw [Category.id_comp])
        (by omega) (by omega) (by omega) (by omega)]
  · apply (cZ.bij (𝟙 V) js (Category.id_comp _) 2 2 (by omega) (done Λ V)).1
    show (u₂.comp θ₂ (𝟙 V) 2).comp (DerivedArrowOver.cartesianArrow js PZ) js 2 = (0 : DerivedArrowOver (𝟙 V) 2 (done Λ V) _).comp (DerivedArrowOver.cartesianArrow js PZ) js 2
    rw [DerivedArrowOver.zero_comp, comp_assoc_of_eq (a := 2) (b := 2) (c := 2) u₂ θ₂ (DerivedArrowOver.cartesianArrow js PZ) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) (by omega) (by omega) (by omega) (by omega), hθ₂',
      ← comp_assoc_of_eq (a := 0) (b := 2) (c := 2) u₂ (DerivedArrowOver.cartesianArrow js P) θ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)
        (by omega) (by omega) (by omega) (by omega), hu₂',
      comp_assoc_of_eq (a := 0) (b := 2) (c := 2) es us θ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (by omega)
        (by omega) (by omega) (by omega), h0, DerivedArrowOver.comp_zero]

end SecondSideRestriction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SecondSideSquares
open IntegralModel₂ MiddleDegreeVanishing SpecialFibreFiniteness

theorem sq_q {X G Γo V Xs Vs Gs Γs : SmallScheme₂} {p₂ : G ⟶ X} {jΓ : Γo ⟶ G} {q₂ : Γo ⟶ V} {j : V ⟶ X} (h₂ : jΓ ≫ p₂ = q₂ ≫ j)
    {is : Xs ⟶ X} {js : Vs ⟶ Xs} {jse : Vs ⟶ V} (specialOpenSquare : IsPullback jse js j is) {ig : Gs ⟶ G} {p₂s : Gs ⟶ Xs}
    (sq₂ : IsPullback ig p₂s p₂ is) {jΓs : Γs ⟶ Gs} {iΓ : Γs ⟶ Γo} (sqΓ : IsPullback iΓ jΓs jΓ ig) {q₂s : Γs ⟶ Vs}
    (hq₂ : jΓs ≫ p₂s = q₂s ≫ js) (secondProjection_comm : q₂s ≫ jse = iΓ ≫ q₂) : IsPullback iΓ q₂s q₂ jse := by
  have s := sqΓ.paste_vert sq₂
  rw [hq₂, h₂] at s
  exact IsPullback.of_bot s secondProjection_comm.symm specialOpenSquare

theorem sq_c {Γo V Vs Γs CM AM Cs : SmallScheme₂} {iΓ : Γs ⟶ Γo} {q₂s : Γs ⟶ Vs} {q₂ : Γo ⟶ V} {jse : Vs ⟶ V}
    (t : IsPullback iΓ q₂s q₂ jse) {vι : V ⟶ AM} [Mono vι] {ι : Γo ⟶ CM} {c₂ : CM ⟶ AM} (hq : q₂ ≫ vι = ι ≫ c₂)
    {g : Cs ⟶ CM} {p : Cs ⟶ Vs} (hC : IsPullback g p c₂ (jse ≫ vι)) {jC : Γs ⟶ Cs} (hg : jC ≫ g = iΓ ≫ ι)
    (hp : jC ≫ p = q₂s) : IsPullback iΓ jC ι g := by
  have s := t.paste_vert (SecondSideRestriction.isPullback_id_of_mono jse vι)
  rw [Category.comp_id, ← hp, hq] at s
  exact IsPullback.of_bot s hg.symm hC

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem fin_s2 {Λ : Type} [CommRing Λ] (hL : LiftP O K) {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M)
    (hQ : γ.HasFiniteTargets s.Y s.Y) {V V' : A.M.Opens} (hV : V ≤ s.Y) (hV' : V' ≤ s.Y)
    (L : LocalCompactificationData (Λ := Λ) A γ V V') ⦃Xs Vs Gs Γs : SmallScheme₂⦄ (is : Xs ⟶ L.X) (fs : Xs ⟶ Sp (ResidueField O))
    (sqs : IsPullback is fs L.f (specMapOfRingHom₂ (residue O))) (js : Vs ⟶ Xs) (jse : Vs ⟶ V.toScheme)
    (specialOpenSquare : IsPullback jse js L.j is) (ig : Gs ⟶ L.G) (p₂s : Gs ⟶ Xs) (sq₂ : IsPullback ig p₂s L.p₂ is)
    (jΓs : Γs ⟶ Gs) (iΓ : Γs ⟶ (γ.Γo V' V).toScheme) (sqΓ : IsPullback iΓ jΓs L.jΓ ig) (q₂s : Γs ⟶ Vs)
    (hq₂ : jΓs ≫ p₂s = q₂s ≫ js) (secondProjection_comm : q₂s ≫ jse = iΓ ≫ L.q₂) (x : Sp (ResidueField O) ⟶ Vs)
    (hx : x ≫ js ≫ fs = 𝟙 _) : {a : Sp (ResidueField O) ⟶ Γs | a ≫ q₂s = x}.Finite := by
  have hx' : (x ≫ jse) ≫ V.ι ≫ A.f = specMapOfRingHom₂ (residue O) := by
    rw [← L.hj, Category.assoc, ← Category.assoc jse, specialOpenSquare.w, Category.assoc, sqs.w, ← Category.assoc,
      ← Category.assoc, Category.assoc x, hx, Category.id_comp]
  let X0 : A.SpecialFibrePoints₂ := ⟨(x ≫ jse) ≫ V.ι, by rw [Category.assoc]; exact hx'⟩
  have hX0 : X0.pt ∈ s.Y := hV (mem_pt V (x ≫ jse) _)
  have hF := finite_closedPoints_over hL γ.flip s hQ (V := V') (V' := V) hV' X0 hX0
  refine Set.Finite.of_finite_image (f := fun a => a ≫ iΓ ≫ (γ.Γo V' V).ι) ((hF.image Subtype.val).subset ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : a ≫ q₂s = x := ha
    have e2 : (a ≫ iΓ ≫ (γ.Γo V' V).ι) ≫ γ.c₂ = (x ≫ jse) ≫ V.ι := by
      rw [Category.assoc, Category.assoc, ← L.hq₂, ← Category.assoc iΓ, ← secondProjection_comm, ← Category.assoc, ← Category.assoc,
        ha', Category.assoc]
    have hC : (a ≫ iΓ ≫ (γ.Γo V' V).ι) ≫ γ.C.f = specMapOfRingHom₂ (residue O) := by
      rw [← γ.o₂, ← Category.assoc, e2, Category.assoc]; exact hx'
    have hm : (a ≫ iΓ ≫ (γ.Γo V' V).ι) (closedPoint _) ∈ γ.Γo V' V := by
      have := mem_pt (γ.Γo V' V) (a ≫ iΓ) (closedPoint _)
      simpa only [Category.assoc] using this
    refine ⟨⟨a ≫ iΓ ≫ (γ.Γo V' V).ι, hC⟩, ⟨⟨hm.2, hm.1⟩, ?_⟩, rfl⟩
    apply Subtype.ext
    exact e2
  · intro a₁ h₁ a₂ h₂ h
    have h₁' : a₁ ≫ q₂s = x := h₁
    have h₂' : a₂ ≫ q₂s = x := h₂
    have h' : a₁ ≫ iΓ = a₂ ≫ iΓ := by
      have h0 : (a₁ ≫ iΓ) ≫ (γ.Γo V' V).ι = (a₂ ≫ iΓ) ≫ (γ.Γo V' V).ι := by
        simpa only [Category.assoc] using h
      exact (cancel_mono (γ.Γo V' V).ι).1 h0
    apply sqΓ.hom_ext h'
    apply sq₂.hom_ext
    · rw [Category.assoc, Category.assoc, ← sqΓ.w, ← Category.assoc, ← Category.assoc, h']
    · rw [Category.assoc, Category.assoc, hq₂, ← Category.assoc, ← Category.assoc, h₁', h₂']

end SecondSideSquares
end NearbyCycles
end
end
