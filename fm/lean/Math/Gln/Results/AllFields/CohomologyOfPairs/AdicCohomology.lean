import Gln.Results.AllFields.CohomologyOfPairs.Statement
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTowers
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite Function EtaleCohomologyTheory TensorProduct

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Space

section

variable {G K : Type} [Field K] {A B C A' B' : OperatorSpace G K}

theorem trans (e : A.Iso B) (e' : B.Iso C) : A.Iso C := by
  obtain ⟨e, h⟩ := e
  obtain ⟨e', h'⟩ := e'
  exact ⟨e.trans e', fun g x => (congrArg e' (h g x)).trans (h' g _)⟩

theorem symm (e : A.Iso B) : B.Iso A := by
  obtain ⟨e, h⟩ := e
  refine ⟨e.symm, fun g y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact ((congrArg e.symm (h g x)).symm.trans (e.symm_apply_apply _)).trans (congrArg (A.act g) (e.symm_apply_apply x).symm)

theorem sub_iso (e : A.Iso B) (h : Subsingleton A.V) : Subsingleton B.V := e.elim fun e _ => e.surjective.subsingleton

theorem finite_iso (e : A.Iso B) (h : Module.Finite K A.V) : Module.Finite K B.V := e.elim fun e _ => Module.Finite.equiv e

theorem pairing (a : A'.Iso A) (b : B'.Iso B) (hA : Module.Finite K A'.V) (hB : Module.Finite K B'.V) {χ : G → K} (β : A.V →ₗ[K] B.V →ₗ[K] K)
    (h : ∀ g x y, χ g * β (A.act g x) (B.act g y) = β x y) (i : Injective β) (i' : Injective β.flip) :
    ∃ β' : A'.V →ₗ[K] B'.V →ₗ[K] K, Bijective β' ∧ ∀ g x y, χ g * β' (A'.act g x) (B'.act g y) = β' x y := by
  have := finite_iso a hA
  have := finite_iso b hB
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have l := LinearMap.finrank_le_finrank_of_injective (M' := Module.Dual K B.V) i
  have l' := LinearMap.finrank_le_finrank_of_injective (M' := Module.Dual K A.V) i'
  rw [Subspace.dual_finrank_eq] at l'
  have s : Bijective β := ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V₂ := Module.Dual K B.V)
    (l.antisymm (Subspace.dual_finrank_eq.trans_le l'))).1 i⟩
  refine ⟨b.dualMap.toLinearMap ∘ₗ β ∘ₗ a.toLinearMap, b.dualMap.bijective.comp (s.comp a.bijective), fun g x y => ?_⟩
  exact (congrArg₂ (fun s t => χ g * β s t) (ha g x) (hb g y)).trans (h g _ _)

end

theorem separate {M : Type} [AddCommGroup M] {N : ℕ} (hN : 0 < N) (h : ∀ y : M, N • y = 0) {x : M} (hx : ∀ φ : M →+ ZMod N, φ x = 0) : x = 0 := by
  refine CharacterModule.eq_zero_of_character_apply fun c => ?_
  have : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  have o : addOrderOf (((1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) = N := AddCircle.addOrderOf_period_div hN
  let ι : ZMod N →+ AddCircle (1 : ℚ) := ZMod.lift N ⟨zmultiplesHom _ (((1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)),
    addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [o])⟩
  have inj : Injective ι := (ZMod.lift_injective N).2 fun m hm => (ZMod.intCast_zmod_eq_zero_iff_dvd m N).2 (by
    have := addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
    rwa [o] at this)
  have e (y : M) : ∃ z, ι z = c y := by
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff (u := c y) hN).1 (by rw [← map_nsmul, h, map_zero])
    refine ⟨((m : ℤ) : ZMod N), (ZMod.lift_coe _ _ _).trans (Eq.trans ?_ hm)⟩
    change (m : ℤ) • (((1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) = _
    rw [← AddCircle.coe_zsmul]
    congr 1
    simp [div_eq_mul_inv]
  choose φ hφ using e
  have z : φ x = 0 := hx (AddMonoidHom.mk' φ fun a b => inj (by rw [map_add, hφ, hφ, hφ, map_add]))
  rw [← hφ, z, map_zero]

section

variable {G : Type} {ℓ n : ℕ} [Fact ℓ.Prime] {A : Tower G ℓ}

theorem smul_eq {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] (h : ∀ y : M, ℓ ^ n • y = 0) (r : ℤ_[ℓ]) (y : M) : r • y = r.appr n • y := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n r)
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_eq_zero, ← sub_smul, hs, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, h]

theorem prime_pow_smul_zmod_eq_zero (y : Zn ℓ n) : ℓ ^ n • y = 0 := by
  have (y : ZMod (ℓ ^ n)) : ℓ ^ n • y = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact this y

theorem flip_inj {M N : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup N] [Module ℤ_[ℓ] N] (h : ∀ y : N, ℓ ^ n • y = 0)
    {b : M →ₗ[ℤ_[ℓ]] N →ₗ[ℤ_[ℓ]] Zn ℓ n} (hb : Surjective b) : Injective b.flip := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => separate (pow_pos (Fact.out : ℓ.Prime).pos n) h fun φ : N →+ Zn ℓ n => ?_
  obtain ⟨x, hx⟩ := hb ⟨⟨φ, φ.map_add⟩, fun r y => by
    change φ (r • y) = r • φ y
    rw [smul_eq h, smul_eq prime_pow_smul_zmod_eq_zero, map_nsmul]⟩
  exact (LinearMap.congr_fun hx y).symm.trans (LinearMap.congr_fun hy x)

theorem kill {C : Type 1} [Category.{1} C] [Abelian C] [HasExt.{0} C] (Φ : ModuleCat.{0} ℤ_[ℓ] ⥤ C) [Φ.Additive] {O : C} {i : ℕ}
    (x : Ext.{0} O (Φ.obj (Zn ℓ n)) i) : ℓ ^ n • x = 0 := by
  let ψ : (Zn ℓ n ⟶ Zn ℓ n) →+ Ext.{0} O (Φ.obj (Zn ℓ n)) i := AddMonoidHom.mk' (fun a => x.comp (Ext.mk₀ (Φ.map a)) (add_zero i)) fun a b => by
    rw [Φ.map_add, Ext.mk₀_add, Ext.comp_add]
  have e : ψ (𝟙 _) = x := by
    change x.comp (Ext.mk₀ (Φ.map (𝟙 _))) (add_zero i) = x
    rw [Φ.map_id, Ext.comp_mk₀_id]
  have z : ℓ ^ n • 𝟙 (Zn ℓ n) = 0 := ModuleCat.hom_ext (LinearMap.ext fun y => prime_pow_smul_zmod_eq_zero y)
  rw [← e, ← map_nsmul, z, map_zero]

theorem zero (h : ∀ n, Subsingleton (A.M n)) : Subsingleton A.space.V :=
  inferInstanceAs (Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] A.lim))

theorem act_one (T : St_Tow G ℓ) (hA : A.Lawful) {g} (h : ∀ n x, A.act g n x = x) : A.space.act g = 1 := by
  have e : A.limMap A (A.act g) = LinearMap.id := LinearMap.ext fun x => Subtype.ext (funext fun n => (T.act hA g x n).trans (h n _))
  exact (congrArg (LinearMap.baseChange ℚ_[ℓ]) e).trans LinearMap.baseChange_id

theorem act_mul (T : St_Tow G ℓ) (hA : A.Lawful) {g a b} (h : ∀ n x, A.act g n x = A.act a n (A.act b n x)) : A.space.act g = A.space.act a * A.space.act b := by
  have e : A.limMap A (A.act g) = A.limMap A (A.act a) ∘ₗ A.limMap A (A.act b) := LinearMap.ext fun x => Subtype.ext (funext fun n => by
    rw [LinearMap.comp_apply, T.act hA, T.act hA, T.act hA, h])
  exact (congrArg (LinearMap.baseChange ℚ_[ℓ]) e).trans (LinearMap.baseChange_comp _ _)

theorem kill_ext {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C] [Linear ℤ_[ℓ] C] [HasExt.{0} C] (α : Act ℓ C₀ C G)
    (Φ : ModuleCat.{0} ℤ_[ℓ] ⥤ C₀) [Φ.Additive] (Ψ : C₀ ⥤ C₀) [Ψ.Additive] (O : C₀) (i n : ℕ) (x : (α.ext O ((zmodPowSystem ℓ ⋙ Φ) ⋙ Ψ) i).M n) : ℓ ^ n • x = 0 :=
  have := α.p.add
  kill (Φ ⋙ Ψ ⋙ α.p.F) (O := α.p.F.obj O) (i := i) x

theorem long (T : St_Tow G ℓ) {A B C : ℕ → Tower G ℓ} {a : ∀ m n, (A m).M n →ₗ[ℤ_[ℓ]] (B m).M n} {b : ∀ m n, (B m).M n →ₗ[ℤ_[ℓ]] (C m).M n}
    {δ : ∀ m n, (C m).M n →ₗ[ℤ_[ℓ]] (A (m + 1)).M n} (ha : ∀ m, (A m).IsHom _ (a m)) (hb : ∀ m, (B m).IsHom _ (b m)) (hδ : ∀ m, (C m).IsHom _ (δ m))
    (fA : ∀ m, (A m).IsFinite) (fB : ∀ m, (B m).IsFinite) (fC : ∀ m, (C m).IsFinite) (inj : ∀ n, Injective (a 0 n))
    (ex : ∀ m n, Exact (a m n) (b m n) ∧ Exact (b m n) (δ m n) ∧ Exact (δ m n) (a (m + 1) n)) :
    ∃ (a : ∀ m, (A m).space.V →ₗ[ℚ_[ℓ]] (B m).space.V) (b : ∀ m, (B m).space.V →ₗ[ℚ_[ℓ]] (C m).space.V)
      (δ : ∀ m, (C m).space.V →ₗ[ℚ_[ℓ]] (A (m + 1)).space.V), Injective (a 0) ∧ ∀ m, OperatorSpace.IsMap _ _ (a m) ∧ OperatorSpace.IsMap _ _ (b m) ∧
        OperatorSpace.IsMap _ _ (δ m) ∧ Exact (a m) (b m) ∧ Exact (b m) (δ m) ∧ Exact (δ m) (a (m + 1)) :=
  ⟨fun m => (A m).spaceMap _ (a m), fun m => (B m).spaceMap _ (b m), fun m => (C m).spaceMap _ (δ m), T.inj (ha 0) inj, fun m =>
    ⟨T.map (ha m), T.map (hb m), T.map (hδ m), T.exact (ha m) (hb m) (fA m) fun n => (ex m n).1, T.exact (hb m) (hδ m) (fB m) fun n => (ex m n).2.1,
      T.exact (hδ m) (ha (m + 1)) (fC m) fun n => (ex m n).2.2⟩⟩

theorem perfect (D : St_Dual) {B : Tower G ℓ} {χ b} (hb : A.IsPairing B χ b) (bij : ∀ n, Bijective (b n)) (tors : ∀ n (y : B.M n), ℓ ^ n • y = 0)
    (lA : A.Lifts) (lB : B.Lifts) {A' B' : OperatorSpace G ℚ_[ℓ]} (a : A'.Iso A.space) (a' : B'.Iso B.space) (hA : Module.Finite ℚ_[ℓ] A'.V)
    (hB : Module.Finite ℚ_[ℓ] B'.V) {χ' : G → ℚ_[ℓ]} (e : ∀ g, χ' g = χ g) :
    ∃ β : A'.V →ₗ[ℚ_[ℓ]] B'.V →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Bijective β ∧ ∀ g x y, χ' g * β (A'.act g x) (B'.act g y) = β x y := by
  obtain ⟨-, β, hβ, inj, inj'⟩ := D G ℓ A B χ b hb
  exact pairing a a' hA hB β (fun g x y => (congrArg (· * _) (e g)).trans (hβ g x y)) (inj lB fun n => (bij n).1) (inj' lA fun n => flip_inj (tors n) (bij n).2)

end

theorem pull_bij {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) {X Y : Scheme.{0}} (γ : Y ⟶ X) [IsIso γ] {U : X.Opens} {V : Y.Opens} (hU : U = ⊤) (hV : V = ⊤)
    (M : ModuleCat.{0} Λ) (i : ℕ) : Bijective (RelativeEtaleCohomology₂.pull γ U V M i) := by
  subst hU hV
  exact bijective_iff_has_inverse.2 ⟨RelativeEtaleCohomology₂.pull (inv γ) ⊤ ⊤ M i, fun x => by rw [← H.pull_comp _ _ _ _ _ _ _ _ le_top le_top, IsIso.inv_hom_id, H.pull_id],
    fun x => by rw [← H.pull_comp _ _ _ _ _ _ _ _ le_top le_top, IsIso.hom_inv_id, H.pull_id]⟩

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] {X Z O : Scheme.{0}}

theorem fix (g : Gal(CharactersWithLocalConditions.Qb/k)) : (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp (algebraMap k CharactersWithLocalConditions.Qb) = algebraMap k CharactersWithLocalConditions.Qb := RingHom.ext g.commutes

theorem gal_one (f : X ⟶ Spec (.of k)) : gal f 1 = 𝟙 _ := (ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along (fix 1)).trans (ReciprocityAllWeights.EtaleCohomologyOfVarieties.along_id (fix 1))

theorem gal_mul (f : X ⟶ Spec (.of k)) (g h) : gal f (g * h) = gal f g ≫ gal f h :=
  ((ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along (fix (g * h))).trans (ReciprocityAllWeights.EtaleCohomologyOfVarieties.along_comp (fix h) (fix g) (fix (g * h)))).trans
    (congrArg₂ (· ≫ ·) (ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along (fix g)) (ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along (fix h))).symm

theorem closed {f : X ⟶ Spec (.of k)} (hf : IsSeparatedOfFiniteType f) (i : Z ⟶ X) (_ : IsClosedImmersion i) : IsSeparatedOfFiniteType (i ≫ f) := by
  obtain ⟨_, _, _⟩ := hf
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem opens {f : X ⟶ Spec (.of k)} (hf : IsSeparatedOfFiniteType f) (j : O ⟶ X) [IsOpenImmersion j] : IsSeparatedOfFiniteType (j ≫ f) := by
  obtain ⟨_, _, _⟩ := hf
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem variety (Y : Variety k) : IsSeparatedOfFiniteType Y.g :=
  have := Y.variety.isProper
  ⟨inferInstance, inferInstance, inferInstance⟩

variable (T : St_Tow Gal(CharactersWithLocalConditions.Qb/k) ℓ) (R : St_Rel k ℓ)
include T R

theorem top (f : X ⟶ Spec (.of k)) (i) : (relative f ⊤ ℓ i).Iso (cohomology f ℓ i) := trans (T.iso (R.top f i).1).1 (R.top f i).2

theorem sub_rel (A : St_Adj) (f : X ⟶ Spec (.of k)) (j : O ⟶ X) [IsOpenImmersion j] (i : ℕ) :
    ((galAct f ℓ).ext ((sub _ j.opensRange).obj (one _ X)) (constantZModSheaves ℓ X) i).Iso (relTower (j ≫ f) ⊤ ℓ i) :=
  T.trans ((A k ℓ f j i).2 (constantZModSheaves ℓ X)) (T.trans ((extLaws (galAct (j ≫ f) ℓ)).iso i (Iso.refl _) (Functor.isoWhiskerLeft (zmodPowSystem ℓ) (constantSheafPullbackIso _ j)))
    (T.trans (R.ext (j ≫ f) ⊤ i).2 (T.symm (R.top (j ≫ f) i).1)))

theorem iso (H : RelativeCohomologyLaws ℤ_[ℓ]) (f : X ⟶ Spec (.of k)) (j : O ⟶ X) [IsIso j] (i) : (cohomology (j ≫ f) ℓ i).Iso (cohomology f ℓ i) := by
  have := (R.preimage (f := f) j rfl ⊤).2.1.isIso_snd_of_isIso
  have b (n) : Bijective (relPull f ℓ j rfl ⊤ ⊤ i n) := pull_bij H (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) j (rfl : j ≫ f = j ≫ f)) rfl rfl (Zn ℓ n) i
  have e : (relative f ⊤ ℓ i).Iso (relative (j ≫ f) ⊤ ℓ i) := (T.iso ⟨_, R.pull (f := f) j rfl ⊤ ⊤ i le_top, b⟩).1
  exact trans (symm (trans e (top T R (j ≫ f) i))) (top T R f i)

theorem rep (H : RelativeCohomologyLaws ℤ_[ℓ]) (f : X ⟶ Spec (.of k)) (U i) :
    (relative f U ℓ i).act 1 = 1 ∧ ∀ g h, (relative f U ℓ i).act (g * h) = (relative f U ℓ i).act g * (relative f U ℓ i).act h := by
  have l := (R.forget f U i).left
  have p (g) := ((R.preimage (𝟙 _) (Category.id_comp f) U).2.2 g).1.le
  have o (n) (x : RelativeEtaleCohomology₂ (fibreOpen f U) (Zn ℓ n) i) : RelativeEtaleCohomology₂.pull (gal f 1) (fibreOpen f U) (fibreOpen f U) (Zn ℓ n) i x = x :=
    (congrArg (RelativeEtaleCohomology₂.pull · _ _ (Zn ℓ n) i x) (gal_one f)).trans (H.pull_id _ _ i x)
  have m (g h n) (x : RelativeEtaleCohomology₂ (fibreOpen f U) (Zn ℓ n) i) : RelativeEtaleCohomology₂.pull (gal f (g * h)) (fibreOpen f U) (fibreOpen f U) (Zn ℓ n) i x =
      RelativeEtaleCohomology₂.pull (gal f g) (fibreOpen f U) _ (Zn ℓ n) i (RelativeEtaleCohomology₂.pull (gal f h) _ _ (Zn ℓ n) i x) :=
    (congrArg (RelativeEtaleCohomology₂.pull · _ _ (Zn ℓ n) i x) (gal_mul f g h)).trans (H.pull_comp _ _ _ _ _ _ i x (p h) (p g))
  exact ⟨act_one T l o, fun g h => act_mul T l (m g h)⟩

theorem vanish (A : St_Adj) (P : St_PairSub) (Y : Variety k) (j : O ⟶ Y.Y) [IsOpenImmersion j] (i) (hi : 2 * Y.d < i) :
    Subsingleton (cohomology (j ≫ Y.g) ℓ i).V :=
  sub_iso (trans (T.iso (sub_rel T R A Y.g j i)).1 (top T R (j ≫ Y.g) i))
    (zero (A := (galAct Y.g ℓ).ext ((sub _ j.opensRange).obj (one _ Y.Y)) (constantZModSheaves ℓ Y.Y) i) fun n => (P k ℓ Y j.opensRange).2 i n hi)

theorem adic_long_exact_sequence_of_triple (f : X ⟶ Spec (.of k)) (i : Z ⟶ X) (V' U W) (h : IsTriple i V' U W) (fin : ∀ U m, (relTower f U ℓ m).IsFinite)
    (fin' : ∀ m, (relTower (i ≫ f) W ℓ m).IsFinite) :
    ∃ (a : ∀ m, (relative f V' ℓ m).V →ₗ[ℚ_[ℓ]] (relative f U ℓ m).V) (b : ∀ m, (relative f U ℓ m).V →ₗ[ℚ_[ℓ]] (relative (i ≫ f) W ℓ m).V)
      (δ : ∀ m, (relative (i ≫ f) W ℓ m).V →ₗ[ℚ_[ℓ]] (relative f V' ℓ (m + 1)).V), Function.Injective (a 0) ∧ ∀ m, OperatorSpace.IsMap _ _ (a m) ∧ OperatorSpace.IsMap _ _ (b m) ∧
        OperatorSpace.IsMap _ _ (δ m) ∧ Exact (a m) (b m) ∧ Exact (b m) (δ m) ∧ Exact (δ m) (a (m + 1)) := by
  obtain ⟨δ, inj, hδ⟩ := R.longExactSequence₃ f i V' U W h
  exact long T (fun m => R.pull (𝟙 _) (Category.id_comp f) V' U m fun x hx => (h.2.1.le hx).1) (fun m => R.pull (f := f) i rfl U W m h.2.2.ge)
    (fun m => (hδ m).1) (fin V') (fin U) fin' inj fun m => (hδ m).2

theorem inj (F : St_Filt) (f : X ⟶ Spec (.of k)) (π : Z ⟶ X) (i) (h : ∀ n, Injective (relPull f ℓ π rfl ⊤ (π ⁻¹ᵁ ⊤) i n)) :
    (relative f ⊤ ℓ i).IsSubquotient (cohomology (π ≫ f) ℓ i) := by
  have a := R.pull (f := f) π rfl ⊤ _ i le_rfl
  have s : (relative f ⊤ ℓ i).IsSubquotient (relative (π ≫ f) (π ⁻¹ᵁ ⊤) ℓ i) := F.inj _ (T.map a) (T.inj a h)
  obtain ⟨e, he⟩ := top T R (π ≫ f) i
  exact F.trans s (F.inj _ he e.injective)

theorem dual (D : St_Dual) (A : St_Adj) (P : St_PairSub) (Y : Variety k) (j : O ⟶ Y.Y) [IsOpenImmersion j] (i i' : ℕ) (hi : i + i' = 2 * Y.d)
    (g : (relTower (j ≫ Y.g) ⊤ ℓ i).Lifts ∧ Module.Finite ℚ_[ℓ] (relative (j ≫ Y.g) ⊤ ℓ i).V)
    (g' : (relTower Y.g j.opensRange ℓ i').Lifts ∧ Module.Finite ℚ_[ℓ] (relative Y.g j.opensRange ℓ i').V) :
    ∃ β : (cohomology (j ≫ Y.g) ℓ i).V →ₗ[ℚ_[ℓ]] (relative Y.g j.opensRange ℓ i').V →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Bijective β ∧
      ∀ g x y, cyclotomic k ℓ g ^ Y.d * β (OperatorSpace.act _ g x) (OperatorSpace.act _ g y) = β x y := by
  obtain ⟨b, hb, bij⟩ := (P k ℓ Y j.opensRange).1 i i' hi
  have a := T.iso (T.symm (sub_rel T R A Y.g j i))
  have a' := T.iso (T.symm (R.ext Y.g j.opensRange i').1)
  exact perfect D hb bij (kill_ext (galAct Y.g ℓ) (cst _ Y.Y) (sub _ j.opensRange) (one _ Y.Y) i') (a.2 g.1) (a'.2 g'.1)
    (trans (symm (top T R (j ≫ Y.g) i)) a.1) a'.1 (finite_iso (top T R (j ≫ Y.g) i) g.2) g'.2 fun g => (PadicInt.coe_pow _ _).symm

end Space

open Space in
theorem spaces : St_Filt → TowerLimitLaws → St_Dual → RelativeCohomologyLawsAllRings → St_Rels → St_Adj → St_PairSub → St_All → St_Cont → OverCategoriesStatement → St_Spaces := by
  intro F T D H R A P all C V k _ ℓ _
  replace T := T Gal(CharactersWithLocalConditions.Qb/k) ℓ
  replace R := R k ℓ
  replace H := H ℤ_[ℓ]
  replace V := V k ℓ
  have fin {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (hf : IsSeparatedOfFiniteType f) (U i) : (relTower f U ℓ i).IsFinite := (all k ℓ f U hf i).elim fun _ h => h.1
  have good {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (hf : IsSeparatedOfFiniteType f) (U i) :
      (relTower f U ℓ i).Lifts ∧ Module.Finite ℚ_[ℓ] (relative f U ℓ i).V := by
    obtain ⟨l, r, ρ, ⟨b, -⟩, -⟩ := C k ℓ f U hf (fin hf U) i
    exact ⟨l, .of_basis b⟩
  refine ⟨fun f i => zero (A := relTower f ⊥ ℓ i) fun n => H.bot (fibreOpen f ⊥) (Zn ℓ n) i rfl, top T R, fun f j _ i => Space.iso T R H f j i, Space.rep T R H,
    fun f U i hf => ?_, fun Y O j _ i hi => vanish T R A P Y j i hi, fun f i V' U W hf h => Space.adic_long_exact_sequence_of_triple T R f i V' U W h (fin hf) (fin (closed hf i h.1) W),
    fun f π U i hf h h' => (T.iso ⟨_, R.pull (f := f) π rfl U _ i le_rfl, V.exc f π U hf h h' i⟩).1,
    fun f d π W i hf h h' => Space.inj T R F f π i (V.inj f d π W ⊤ hf h h' i),
    fun Y U j _ i i' hi => Space.dual T R D A P Y j i i' hi (good (opens (variety Y) j) ⊤ i) (good (variety Y) j.opensRange i')⟩
  obtain ⟨b, -, W, hW, -⟩ := all k ℓ f U hf i
  exact ⟨W, hW⟩

end MainClauses.ArithmeticGeometry.Mixed
