import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.Schemes.Modifications.ProjectiveSpaceComparison
import Gln.AlgebraicGeometry.BlowUps.StandardCharts
import Gln.AlgebraicGeometry.BlowUps.ClosedImmersionCharts
import Gln.AlgebraicGeometry.BlowUps.Generators
import Gln.AlgebraicGeometry.BlowUps.RatioCharts
import Gln.AlgebraicGeometry.BlowUps.BoundaryLocus
import Gln.AlgebraicGeometry.Flattening.Comap
import Gln.AlgebraicGeometry.Flattening.CartierDivisor
import Gln.AlgebraicGeometry.Flattening.Chart

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped nonZeroDivisors

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace Elimination

variable {X Y T : Scheme.{0}} {τ : Type}

theorem factor {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (m : A →+* C) (i : B →+* C) (hi : Function.Injective i) (h : ∀ x, m x ∈ i.range) :
    ∃ ψ : A →+* B, i.comp ψ = m := by
  let E : B ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict ⟨fun x y h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  exact ⟨E.symm.toRingHom.comp (m.codRestrict i.range h), RingHom.ext fun x => congrArg Subtype.val (E.apply_symm_apply ⟨m x, h x⟩)⟩

theorem cancel {F : Type} [Field F] {l x y u w v a : F} (e1 : u * w = 1) (e2 : l * x = u * a) (e3 : l * y = v * a) (n : a ≠ 0) : v * w * x = y := by
  refine mul_left_cancel₀ (left_ne_zero_of_mul (e2.trans_ne (mul_ne_zero (left_ne_zero_of_mul_eq_one e1) n))) ?_
  linear_combination (v * w) * e2 - e3 + (v * a) * e1

theorem separated {R : CommRingCat.{0}} (f : X ⟶ Spec R) [IsSeparated f] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

theorem subsingleton (U : X.Opens) (h : ¬ Nonempty U) : Subsingleton Γ(X, U) := by
  obtain rfl : U = ⊥ := eq_bot_iff.2 fun x hx => (h ⟨⟨x, hx⟩⟩).elim
  infer_instance

theorem generator (I : X.IdealSheafData) (t : T ⟶ X) (h : FlatteningTheory.IsCartier (I.comap t)) (V : X.affineOpens) (S : Set Γ(X, V.1)) (hS : Ideal.span S = I.ideal V) (p : T) (hp : t p ∈ V.1) :
    ∃ (U : T.affineOpens) (le : U.1 ≤ t ⁻¹ᵁ V.1), ∃ a ∈ (Γ(T, U.1))⁰, (∀ r ∈ S, ∃ v, v * a = (t.appLE V.1 U.1 le).hom r) ∧
      ∃ r ∈ S, ∃ u, (t.appLE V.1 U.1 le).hom r = u * a ∧ p ∈ T.basicOpen u := by
  obtain ⟨U, hU, le, a, ha, hI⟩ := FlatteningTheory.CartierDivisorLocal.shrink _ h p (t ⁻¹ᵁ V.1) hp
  rw [FlatteningTheory.rowComap X T I t V U le, ← hS] at hI
  have := U.2.self_le_iSup_basicOpen_iff.2 (FlatteningTheory.Chart.span_top _ ha hI) hU
  obtain ⟨⟨u, r, hr, hu⟩, hpu⟩ := Opens.mem_iSup.1 this
  exact ⟨U, le, a, ha, fun r hr => Ideal.mem_span_singleton'.1 (hI.le (Ideal.mem_map_of_mem _ (Ideal.subset_span hr))), r, hr, u, hu, hpu⟩

variable [IsIntegral X] [IsIntegral Y] [IsIntegral T]

theorem quotient {U : T.Opens} [Nonempty U] (u : Γ(T, U)) [Nonempty (T.basicOpen u)] :
    ∃ w, T.germToFunctionField U u * w = 1 ∧ ∀ v, ∃ s, T.germToFunctionField (T.basicOpen u) s = T.germToFunctionField U v * w := by
  have le := T.basicOpen_le u
  have hu : IsUnit (T.presheaf.map (homOfLE le).op u) := T.toRingedSpace.isUnit_res_basicOpen u
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine ⟨T.germToFunctionField (T.basicOpen u) w, ?_, fun v => ⟨T.presheaf.map (homOfLE le).op v * w, ?_⟩⟩
  · rw [← BlowUps.gen_res le u, ← map_mul, hw, map_one]
  · rw [map_mul, BlowUps.gen_res le]

theorem generic_mem (U : X.Opens) [Nonempty U] {r : Γ(X, U)} (h : X.germToFunctionField U r ≠ 0) : genericPoint X ∈ X.basicOpen r :=
  (X.mem_basicOpen r _ _).2 h.isUnit

theorem pull (b : T ⟶ X) [IsDominant b] : ∃ P : X.functionField ⟶ T.functionField, Spec.map P ≫ X.fromSpecStalk _ = T.fromSpecStalk _ ≫ b ∧
    (∀ (V : X.Opens) (U : T.Opens) [Nonempty V] [Nonempty U] (e : U ≤ b ⁻¹ᵁ V) (r : Γ(X, V)), P (X.germToFunctionField V r) = T.germToFunctionField U (b.appLE V U e r)) ∧
    (IsIso (b.stalkMap (genericPoint T)) → IsIso P) := by
  have h : genericPoint X = b (genericPoint T) := (genericPoint_spec X).eq (by
    have := (genericPoint_spec T).image b.continuous
    rwa [Set.image_univ, b.denseRange.closure_range] at this)
  have h' : b (genericPoint T) ⤳ genericPoint X := specializes_of_eq h.symm
  refine ⟨X.presheaf.stalkSpecializes h' ≫ b.stalkMap _, ?_, fun V U _ _ e r => ?_, fun _ => ?_⟩
  · rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  · have : X.germToFunctionField V ≫ X.presheaf.stalkSpecializes h' ≫ b.stalkMap _ = b.appLE V U e ≫ T.germToFunctionField U := by
      rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact congrArg (fun F => F.hom r) this
  · have : IsIso (X.presheaf.stalkSpecializes h') := (X.presheaf.stalkCongr (Inseparable.of_eq h)).isIso_hom
    exact IsIso.comp_isIso

def entries (φ : τ → X.functionField) (V : X.Opens) : Set Γ(X, V) :=
  {r | ∃ (_ : Nonempty V) (l : X.functionField) (c : τ) (α : τ → Γ(X, V)), (∀ e, X.germToFunctionField V (α e) = l * φ e) ∧ α c = r}

def sheaf [Finite τ] (φ : τ → X.functionField) : X.IdealSheafData where
  ideal V := Ideal.span (entries φ V.1)
  map_ideal_basicOpen V f := by
    change _ = Ideal.span (entries φ (X.basicOpen f))
    have le := X.basicOpen_le f
    by_cases ne : Nonempty (X.basicOpen f)
    swap
    · have := subsingleton _ ne
      exact Ideal.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)
    have : Nonempty V.1 := ⟨⟨_, le ne.some.2⟩⟩
    refine le_antisymm ?_ (Ideal.span_le.2 ?_)
    · rw [Ideal.map_span]
      refine Ideal.span_mono ?_
      rintro _ ⟨_, ⟨_, l, c, α, h, rfl⟩, rfl⟩
      exact ⟨ne, l, c, fun e => X.presheaf.map (homOfLE le).op (α e), fun e => (BlowUps.gen_res le _).trans (h e), rfl⟩
    · rintro _ ⟨_, l, c, α, h, rfl⟩
      have := V.2.isLocalization_basicOpen f
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers f) α
      choose β hβ using hb
      replace hβ (e) : X.presheaf.map (homOfLE le).op (β e) = X.presheaf.map (homOfLE le).op b.1 * α e := (hβ e).trans (Algebra.smul_def _ _)
      have u : IsUnit (X.presheaf.map (homOfLE le).op b.1) := IsLocalization.map_units Γ(X, X.basicOpen f) b
      refine (Ideal.unit_mul_mem_iff_mem _ u).1 ?_
      rw [← hβ]
      refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨‹_›, X.germToFunctionField V.1 b.1 * l, c, β, fun e => ?_, rfl⟩)
      rw [← BlowUps.gen_res le, hβ, map_mul, BlowUps.gen_res le, h, mul_assoc]

theorem support_ne [Finite τ] (φ : τ → X.functionField) {c : τ} (hc : φ c ≠ 0) : ((sheaf φ).support : Set X) ≠ Set.univ := by
  intro h
  obtain ⟨_, ⟨V, hV, rfl⟩, mem, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty V := ⟨⟨_, mem⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Γ(X, V))⁰ φ
  choose β hβ using hb
  replace hβ (e) : X.germToFunctionField V (β e) = X.germToFunctionField V b.1 * φ e := (hβ e).trans (Algebra.smul_def _ _)
  have u : IsUnit (X.germToFunctionField V b.1) := IsLocalization.map_units X.functionField b
  refine (X.mem_zeroLocus_iff _ _).1 (Scheme.IdealSheafData.mem_support_iff.1 (h.ge (Set.mem_univ (genericPoint X))) ⟨V, hV⟩) (β c)
    (Ideal.subset_span ⟨‹_›, _, c, β, hβ, rfl⟩) (generic_mem V ?_)
  rw [hβ]
  exact mul_ne_zero u.ne_zero hc

theorem ratio [Finite τ] (φ : τ → X.functionField) (t : T ⟶ X) (Q : X.functionField ⟶ T.functionField)
    (hQ : ∀ (V : X.Opens) (U : T.Opens) [Nonempty V] [Nonempty U] (e : U ≤ t ⁻¹ᵁ V) (r : Γ(X, V)), Q (X.germToFunctionField V r) = T.germToFunctionField U (t.appLE V U e r))
    (h : FlatteningTheory.IsCartier ((sheaf φ).comap t)) (p : T) :
    ∃ (c : τ) (U : T.Opens) (_ : Nonempty U) (s : τ → Γ(T, U)), p ∈ U ∧ IsAffineOpen U ∧ ∀ e, T.germToFunctionField U (s e) * Q (φ c) = Q (φ e) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, mem, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (t p)) isOpen_univ
  obtain ⟨U, le, a, ha, hv, r, hr, u, hu, hpu⟩ := generator _ t h ⟨V, hV⟩ (entries φ V) rfl p mem
  obtain ⟨nV, l, c, α, hα, hc⟩ := hr
  have le' := T.basicOpen_le u
  have : Nonempty U.1 := ⟨⟨p, le' hpu⟩⟩
  have nu : Nonempty (T.basicOpen u) := ⟨⟨p, hpu⟩⟩
  choose v hv using fun e => hv (α e) ⟨nV, l, e, α, hα, rfl⟩
  obtain ⟨w, hw, H⟩ := quotient u
  choose s hs using fun e => H (v e)
  have E (e : τ) (y : Γ(T, U.1)) (hy : (t.appLE V U.1 le).hom (α e) = y * a) : Q l * Q (φ e) = T.germToFunctionField U.1 y * T.germToFunctionField U.1 a := by
    have e1 : Q l * Q (φ e) = Q (X.germToFunctionField V (α e)) := by rw [hα, map_mul]
    have e2 := congrArg (T.germToFunctionField U.1) hy
    rw [map_mul] at e2
    exact e1.trans ((hQ V U.1 le (α e)).trans e2)
  have n : T.germToFunctionField U.1 a ≠ 0 := (map_ne_zero_iff _ (T.germToFunctionField_injective U.1)).2 (nonZeroDivisors.ne_zero ha)
  refine ⟨c, T.basicOpen u, nu, s, hpu, U.2.basicOpen u, fun e => ?_⟩
  rw [hs]
  exact cancel hw (E c u (by rw [hc]; exact hu)) (E e (v e) (hv e).symm) n

theorem extend {K : Type} [Field K] (g : Y ⟶ Spec (.of K)) [IsSeparated g] {x : τ → Y.functionField} {W : τ → Y.affineOpens} {r : ∀ c, τ → Γ(Y, (W c).1)} (S : BlowUps.Strong g x W r)
    (θ : Y.functionField ⟶ T.functionField)
    (hθ : ∀ (V : Y.Opens) (U : T.Opens) [Nonempty V] [Nonempty U] a, ∃ b, T.germToFunctionField U b = θ (Y.germToFunctionField V ((g.appLE ⊤ V le_top).hom a)))
    (h : ∀ p : T, ∃ (c : τ) (U : T.Opens) (_ : Nonempty U) (s : τ → Γ(T, U)), p ∈ U ∧ IsAffineOpen U ∧ ∀ e, T.germToFunctionField U (s e) * θ (x c) = θ (x e)) :
    ∃ s : T ⟶ Y, T.fromSpecStalk _ ≫ s = Spec.map θ ≫ Y.fromSpecStalk _ := by
  have := separated g
  choose c U ne s hp hU hs using h
  obtain ⟨c₀, h₀⟩ := S.cover (genericPoint Y)
  have : Nonempty (W c₀).1 := ⟨⟨_, h₀⟩⟩
  have n (p) : θ (x (c p)) ≠ 0 := right_ne_zero_of_mul ((hs p c₀).trans_ne ((map_ne_zero θ.hom).2 (S.ratio c₀).1))
  have ne' (p) : Nonempty (W (c p)).1 := ⟨⟨_, ((S.inter c₀ (c p)).le (generic_mem _
    (left_ne_zero_of_mul (((S.ratio c₀).2 (c p)).trans_ne ((map_ne_zero θ.hom).1 (n p)))))).2⟩⟩
  have H (p) : ∃ ψ : Γ(Y, (W (c p)).1) ⟶ Γ(T, U p), ψ ≫ T.germToFunctionField (U p) = Y.germToFunctionField (W (c p)).1 ≫ θ := by
    obtain ⟨ψ, hψ⟩ := factor (θ.hom.comp (Y.germToFunctionField (W (c p)).1).hom) (T.germToFunctionField (U p)).hom (T.germToFunctionField_injective _) fun y => by
      refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ ((S.gen (c p)).ge (Subring.mem_top y)))
      rintro _ (⟨a, rfl⟩ | ⟨e, rfl⟩)
      · exact hθ _ _ a
      · refine ⟨s p e, mul_right_cancel₀ (n p) ((hs p e).trans ?_)⟩
        rw [← (S.ratio (c p)).2 e, map_mul]
        rfl
    exact ⟨CommRingCat.ofHom ψ, CommRingCat.hom_ext hψ⟩
  choose ψ hψ using H
  let 𝒰 : T.OpenCover.{0} := Scheme.Cover.mkOfCovers T (fun p => Spec Γ(T, U p)) (fun p => (hU p).fromSpec) fun p => ⟨p, (hU p).range_fromSpec.ge (hp p)⟩
  have : IsDominant (T.fromSpecStalk (genericPoint T)) :=
    ⟨Dense.mono (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩) (dense_iff_closure_eq.2 (genericPoint_closure T))⟩
  have hγ (p) : Spec.map (T.germToFunctionField (U p)) ≫ (hU p).fromSpec = T.fromSpecStalk (genericPoint T) := (hU p).fromSpecStalk_eq_fromSpecStalk _
  have hδ (p) : Spec.map (Y.germToFunctionField (W (c p)).1) ≫ (W (c p)).2.fromSpec = Y.fromSpecStalk (genericPoint Y) := (W (c p)).2.fromSpecStalk_eq_fromSpecStalk _
  have E (p) : Spec.map (T.germToFunctionField (U p)) ≫ Spec.map (ψ p) ≫ (W (c p)).2.fromSpec = Spec.map θ ≫ Y.fromSpecStalk _ := by
    rw [← Spec.map_comp_assoc, hψ, Spec.map_comp_assoc, hδ]
  obtain ⟨q, hq⟩ := BlowUps.ClosedImmersionCharts.glue 𝒰 _ _ hγ (fun p => Spec.map (ψ p) ≫ (W (c p)).2.fromSpec) fun a b => (E a).trans (E b).symm
  refine ⟨q, ?_⟩
  rw [← E (genericPoint T), ← hγ (genericPoint T), Category.assoc]
  exact congrArg _ (hq (genericPoint T))

end Elimination

open Elimination in
theorem ideal : St_Ideal := by
  intro K _ X Y f π _ _ _ proj ⟨O, dO, dO', _⟩
  replace proj := (SchemeModifications.isHProjective_iff _).2 proj
  have : IsProper (π ≫ f) := by
    obtain ⟨n, i, _, hi⟩ := proj
    rw [← hi]
    infer_instance
  obtain ⟨τ, _, x, W, r, S⟩ := BlowUps.out K Y (π ≫ f) proj
  have : IsDominant O.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have : IsDominant ((π ⁻¹ᵁ O).ι ≫ π) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have : IsDominant π := .of_comp (π ⁻¹ᵁ O).ι π
  obtain ⟨P, hP, gP, iso⟩ := pull π
  have := iso (BlowUps.iso_stalk π (V := O) (((genericPoint_spec Y).mem_open_set_iff (π ⁻¹ᵁ O).isOpen).2 (by simpa using dO'.nonempty)))
  obtain ⟨c₀, h₀⟩ := S.cover (genericPoint Y)
  have : Nonempty (W c₀).1 := ⟨⟨_, h₀⟩⟩
  refine ⟨sheaf fun e => inv P (x e), support_ne _ (c := c₀) ((map_ne_zero (inv P).hom).2 (S.ratio c₀).1), fun T t _ _ h => ?_⟩
  obtain ⟨Q, hQ, gQ, -⟩ := pull t
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  obtain ⟨s, hs⟩ := extend (π ≫ f) S (inv P ≫ Q) (fun V U _ _ a => ⟨t.appLE ⊤ U le_top ((f.appLE ⊤ ⊤ le_top).hom a), by
    have e := (gP ⊤ V le_top _).trans (congrArg (Y.germToFunctionField V).hom (BlowUps.RatioCharts.const π f ⊤ V le_top a))
    refine (gQ ⊤ U le_top _).symm.trans (Eq.trans ?_ (congrArg (inv P ≫ Q).hom e))
    exact congrArg (fun F : X.functionField ⟶ T.functionField => F.hom _) (IsIso.hom_inv_id_assoc P Q).symm⟩) (ratio _ t Q gQ h)
  have := separated f
  have : IsDominant (T.fromSpecStalk (genericPoint T)) :=
    ⟨Dense.mono (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩) (dense_iff_closure_eq.2 (genericPoint_closure T))⟩
  refine ⟨s, ext_of_isDominant (T.fromSpecStalk (genericPoint T)) ?_⟩
  rw [← Category.assoc, hs, Category.assoc, ← hP, ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc, hQ]

end MainClauses.ArithmeticGeometry.ProperChow
