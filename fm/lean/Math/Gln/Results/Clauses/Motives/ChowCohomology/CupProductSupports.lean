import Gln.Results.Clauses.Motives.ChowCohomology.CupProductLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SectionsWithSupports
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver)

namespace MainClauses.ArithmeticGeometry.Chow

namespace CupLeaf

variable {X U F T Y : Scheme.{0}} {Λ : Type} [CommRing Λ]

theorem kill {f : U ⟶ X} {K : EtaleCohomologyTheory.D Λ U} {L : EtaleCohomologyTheory.D Λ X} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsPush) {a b c : ℤ} (h : a + b = c)
    (w : EtaleHypercohomology L a) (x : EtaleHypercohomology (done Λ X) b) (hx : puL Λ f b x = 0) : w.comp x (𝟙 X) c = 0 :=
  (hφ.acyc c c (zero_add c)).1 (by
    change φ.act _ c = φ.actLinearMap c c (zero_add c) 0
    rw [map_zero, DerivedArrowOver.wt_act_mul φ w x h (zero_add c) (zero_add a), hx, DerivedArrowOver.comp_zero])

theorem level_vanish (j : U ⟶ X) (i : F ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i] (cov : ∀ x, x ∈ Set.range j ∨ x ∈ Set.range i)
    {a b c : ℤ} (h : a + b = c) (u : EtaleHypercohomology (done Λ X) a) (v : EtaleHypercohomology (done Λ X) b) (hu : puL Λ j a u = 0) (hv : puL Λ i b v = 0) :
    u.comp v (𝟙 X) c = 0 := by
  obtain ⟨S⟩ := EtaleCohomologyTheory.Loc.RS.nonempty (K := done Λ X) i.isClosedEmbedding.isClosed_range (EtaleCohomologyTheory.bounded_single₂ _)
  have sub : Set.range S.j ⊆ Set.range j := fun x hx => (cov x).resolve_right (by rwa [S.rj] at hx)
  have hj : puL Λ S.j a u = 0 := by
    rw [← IsOpenImmersion.lift_fac j S.j sub, EtaleCohomologyTheory.puL_comp', hu, map_zero]
  obtain ⟨θ, rfl⟩ := S.T.ex₂ a _ u (kill S.push (zero_add a) S.T.b u hj)
  rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (zero_add a) h h,
    kill ((DerivedArrowOver.cart_isCartesianOfDegree i S.R).isPush_closed S.van) h θ v hv, DerivedArrowOver.comp_zero]

theorem exists_rat_of_pull {ℓ : ℕ} [Fact ℓ.Prime] (f : U ⟶ X) {a : ℕ} (u : H ℓ X a) (hu : pull f a u = 0) :
    ∃ (c : ℚ_[ℓ]) (x : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X a), u = c • rat x ∧ ∀ n, puL _ f a (level x n) = 0 := by
  obtain ⟨c, x, hc, rfl⟩ := exists_rat u
  rw [map_smul, smul_eq_zero_iff_right hc, rat_pull] at hu
  obtain ⟨m, hm⟩ := rat_tors _ hu
  have h0 : (((ℓ : ℤ_[ℓ]) ^ m : ℤ_[ℓ]) : ℚ_[ℓ]) ≠ 0 :=
    PadicInt.coe_ne_zero.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero))
  exact ⟨c * _⁻¹, (ℓ : ℤ_[ℓ]) ^ m • x, by rw [rat_smul, mul_smul, inv_smul_smul₀ h0], fun n => by
    rw [← level_pull, map_smul, hm, level_zero]⟩

theorem puL_congr [Y.IsSeparated] (f g : T ⟶ Y) (h : ∀ (L : Type) [Field L] (s : Sp L ⟶ T), s ≫ f = s ≫ g) (a : ℤ) :
    puL Λ f a = puL Λ g a := LinearMap.ext fun x => by
  have h' (t : T) : T.fromSpecResidueField t ≫ f = T.fromSpecResidueField t ≫ g := h _ _
  have e := level_vanish (Scheme.emptyTo T) (equalizer.ι f g) (fun t => .inr ⟨equalizer.lift _ (h' t) default, by
      rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]; exact Scheme.fromSpecResidueField_apply _ _⟩) (zero_add a) (DerivedArrowOver.id _)
    (puL Λ f a x - puL Λ g a x) ((EtaleCohomologyTheory.subsingleton_HH_of_isEmpty _ _).elim _ _) (by rw [map_sub, ← EtaleCohomologyTheory.puL_comp', ← EtaleCohomologyTheory.puL_comp', equalizer.condition, sub_self])
  rwa [DerivedArrowOver.id_comp, sub_eq_zero] at e

end CupLeaf

open CupLeaf in
theorem st_vanish (_cup : Cup) : St_vanish := by
  refine ⟨fun X U F j i _ _ cov => ⟨fun Λ _ a b c h => level_vanish j i cov h, fun ℓ _ a b c h u v hu hv => ?_⟩,
    fun T Y _ f g h => ⟨fun Λ _ => puL_congr f g h, fun ℓ _ a => LinearMap.ext fun v => ?_⟩⟩
  · obtain ⟨r, x, rfl, hx⟩ := exists_rat_of_pull j u hu
    obtain ⟨s, y, rfl, hy⟩ := exists_rat_of_pull i v hv
    have e : cupInt c (show b + a = c by omega) y x = 0 := ext _ _ fun n => by
      rw [level_cup, level_zero]; exact level_vanish j i cov (by omega) _ _ (hx n) (hy n)
    simp only [map_smul, LinearMap.smul_apply, rat_cup]
    rw [cupInt_comm h (by omega), e, smul_zero, rat_zero, smul_zero, smul_zero]
  · obtain ⟨r, x, -, rfl⟩ := exists_rat v
    rw [map_smul, map_smul, rat_pull, rat_pull, ext (pullInt f a x) (pullInt g a x) fun n => by
      rw [level_pull, level_pull, puL_congr f g h]]

end MainClauses.ArithmeticGeometry.Chow
