import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.HeckeLevelMaps
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem discriminant_ne_zero₂ (D : Dat k) : D.dis ≠ 0 := by
  rw [Dat.dis]
  refine mul_ne_zero (Int.cast_ne_zero.mpr D.dZ_ne_zero) (Finset.prod_ne_zero_iff.mpr fun j _ =>
    Finset.prod_ne_zero_iff.mpr fun j' hj' => sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj') (D.sep h).symm)

theorem isUnit_map_discriminant (hs₀ : Function.Injective s₀) {Ω : Type} [Field Ω] (s : K →+* Ω) :
    IsUnit ((s.comp s₀) D.dis) := by
  refine isUnit_iff_ne_zero.mpr fun h => discriminant_ne_zero₂ D ?_
  exact (s.injective.comp hs₀) (by simpa using h)

theorem mono_c {i : Lev D} (S : Sh i s₀) : Mono S.c := by
  have := S.cl; infer_instance

theorem ovr {i : Lev D} (S : Sh i s₀) {Ω : Type} [Field Ω] (s : K →+* Ω) (u : NaiveModuliObject i Ω) (x : Sp Ω ⟶ S.X)
    (h : x ≫ S.c = S.pt s u) : x ≫ S.f = spm s := by
  show x ≫ S.c ≫ S.π = _
  rw [← Category.assoc, h, S.pt_over]

theorem pts {i : Lev D} (S : Sh i s₀) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm s) :
    ∃ (u : NaiveModuliObject i Ω) (p : InfiniteLevelPoint D (s.comp s₀)), S.pt s u = x ≫ S.c ∧ IsImageAtLevel i p u := by
  obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have had : u.Adm (s.comp s₀) := (S.adm s u s.injective).1 ⟨x, hu.symm⟩
  obtain ⟨p, hp⟩ := ((lc k D Ω (s.comp s₀) i (isUnit_map_discriminant hs₀ s)).1 u).1 had
  exact ⟨u, p, hu, hp⟩

theorem lift {i : Lev D} (S : Sh i s₀) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) {Ω : Type}
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p : InfiniteLevelPoint D (s.comp s₀)) :
    ∃ (u : NaiveModuliObject i Ω) (x : Sp Ω ⟶ S.X), IsImageAtLevel i p u ∧ x ≫ S.c = S.pt s u := by
  obtain ⟨u, hu⟩ := en k D Ω (s.comp s₀) i p
  have had := ((lc k D Ω (s.comp s₀) i (isUnit_map_discriminant hs₀ s)).1 u).2 ⟨p, hu⟩
  obtain ⟨x, hx⟩ := (S.adm s u s.injective).2 had
  exact ⟨u, x, hu, hx⟩

theorem comp {i j l : Lev D} {S₁ : Sh i s₀} {S₂ : Sh j s₀} {S₃ : Sh l s₀} (hs₀ : Function.Injective s₀)
    (en : Entry) (ac : Act) (rc : RelCalc) {δ δ' : D.G} {a : S₁.X ⟶ S₂.X} {b : S₂.X ⟶ S₃.X}
    (ha : IsHeckeMap S₁ S₂ δ a) (hb : IsHeckeMap S₂ S₃ δ' b) : IsHeckeMap S₁ S₃ (δ * δ') (a ≫ b) := by
  refine ⟨by rw [Category.assoc, hb.1, ha.1], ?_⟩
  intro Ω _ _ _ s p q u w x hr hu hw hx
  obtain ⟨p', hp'⟩ := ac k D Ω (s.comp s₀) p δ (isUnit_map_discriminant hs₀ s)
  obtain ⟨u', hu'⟩ := en k D Ω (s.comp s₀) j p'
  have h1 := ha.2 Ω s p p' u u' x hp' hu hu' hx
  have r := rc k D Ω (s.comp s₀)
  have h2 : Rel δ' p' q := by
    have := r.2.1 _ _ _ _ _ (r.2.2.1 _ _ _ hp') hr
    rwa [inv_mul_cancel_left] at this
  have := hb.2 Ω s p' q u' w (x ≫ a) h2 hu' hw (by rw [Category.assoc]; exact h1)
  simpa only [Category.assoc] using this

theorem uniq {i j : Lev D} {S : Sh i s₀} {S' : Sh j s₀} (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus)
    (en : Entry) (ac : Act) (gl : Glue) (hP : IsProper S.f) (hP' : IsProper S'.f) {δ : D.G}
    {a a' : S.X ⟶ S'.X} (ha : IsHeckeMap S S' δ a) (ha' : IsHeckeMap S S' δ a') : a = a' := by
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  refine (gl K Ω (algebraMap K Ω) S.X S'.X S.f S'.f).1 inferInstance a a' ha.1 ha'.1 fun x hx => ?_
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc (algebraMap K Ω) x hx
  obtain ⟨p', hp'⟩ := ac k D Ω _ p δ (isUnit_map_discriminant hs₀ _)
  obtain ⟨u', hu'⟩ := en k D Ω _ j p'
  have := mono_c S'
  have e1 := ha.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  have e2 := ha'.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  rw [← cancel_mono S'.c]
  simp only [Category.assoc]
  rw [e1, e2]

end SG.HeckeLevelMaps
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS spm)
namespace HeckeLevelMaps
open _root_.UnitaryShimuraModels.HeckeMaps
export _root_.UnitaryShimuraModels.HeckeMaps (Desc)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem ok (hs₀ : Function.Injective s₀) (l : Lev D) : l.Ok s₀ :=
  ⟨isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by have := l.hn; omega)),
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by have := l.ht; omega)),
    isUnit_iff_ne_zero.mpr fun h => discriminant_ne_zero₂ D (hs₀ (by simpa using h))⟩

theorem nonempty_shimuraVarietyModel (se : ShEx) (hs₀ : Function.Injective s₀) (l : Lev D) : Nonempty (Sh l s₀) :=
  (se k D l K s₀ hs₀ (ok hs₀ l)).1

theorem exist (hs₀ : Function.Injective s₀) (hP : ∀ (i : Lev D) (S : Sh i s₀), IsProper S.f)
    (ef : EtFor) (hf : HeckeFull) (rc : RelCalc) (ac : Act) (en : Entry) (lc : LevelStructureCalculus)
    (se : ShEx) (ds : Desc) {i j : Lev D} {δ : D.G} (S : Sh i s₀) (S' : Sh j s₀)
    (hK : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) : ∃ a, IsHeckeMap S S' δ a := by
  obtain ⟨M₀, hM₀, hM⟩ := hf k D i j δ
  obtain ⟨S₁⟩ := nonempty_shimuraVarietyModel se hs₀ (i.full M₀ hM₀)
  obtain ⟨b, hb⟩ := hM M₀ hM₀ dvd_rfl K s₀ S₁ S' hs₀ (hP j S')
  obtain ⟨π, hπ, hfin, het, hsur⟩ := ef k D i M₀ hM₀ K s₀ S₁ S hs₀
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := hP i S; have := hP j S'; have := hP _ S₁; have := S₁.red
  have hc' := mono_c S'; have hc := mono_c S
  have r := rc k D Ω ((algebraMap K Ω).comp s₀)
  obtain ⟨a, ha⟩ := ds K Ω (algebraMap K Ω) S₁.X S.X S'.X S₁.f S.f S'.f π b hπ.1 hb.1 inferInstance
    (fun x₁ x₂ hx₁ h12 => by
      have hx₂ : x₂ ≫ S₁.f = spm (algebraMap K Ω) := by
        rw [← hπ.1, ← Category.assoc, ← h12, Category.assoc, hπ.1, hx₁]
      obtain ⟨u₁, p₁, hu₁, hp₁⟩ := pts S₁ hs₀ lc _ x₁ hx₁
      obtain ⟨u₂, p₂, hu₂, hp₂⟩ := pts S₁ hs₀ lc _ x₂ hx₂
      obtain ⟨v₁, hv₁⟩ := en k D Ω _ i p₁
      obtain ⟨v₂, hv₂⟩ := en k D Ω _ i p₂
      have e₁ := hπ.2 Ω _ p₁ p₁ u₁ v₁ x₁ (r.1 p₁) hp₁ hv₁ hu₁.symm
      have e₂ := hπ.2 Ω _ p₂ p₂ u₂ v₂ x₂ (r.1 p₂) hp₂ hv₂ hu₂.symm
      have e : S.pt (algebraMap K Ω) v₁ = S.pt (algebraMap K Ω) v₂ := by
        rw [← e₁, ← e₂, ← Category.assoc, h12, Category.assoc]
      obtain ⟨c, hc, hr⟩ :=
        ((lc k D Ω _ i (isUnit_map_discriminant hs₀ _)).2.2 p₁ p₂ v₁ v₂ hv₁ hv₂).1 ((S.pt_iff (algebraMap K Ω) v₁ v₂).1 e)
      obtain ⟨q₁, hq₁⟩ := ac k D Ω _ p₁ δ (isUnit_map_discriminant hs₀ _)
      obtain ⟨q₂, hq₂⟩ := ac k D Ω _ p₂ δ (isUnit_map_discriminant hs₀ _)
      obtain ⟨w₁, hw₁⟩ := en k D Ω _ j q₁
      obtain ⟨w₂, hw₂⟩ := en k D Ω _ j q₂
      have hr' : Rel (δ⁻¹ * c * δ) q₁ q₂ :=
        r.2.1 _ _ _ _ _ (r.2.1 _ _ _ _ _ (r.2.2.1 _ _ _ hq₁) hr) hq₂
      have hw := (S'.pt_iff (algebraMap K Ω) w₁ w₂).2
        (((lc k D Ω _ j (isUnit_map_discriminant hs₀ _)).2.2 q₁ q₂ w₁ w₂ hw₁ hw₂).2 ⟨_, hK c hc, hr'⟩)
      have f₁ := hb.2 Ω _ p₁ q₁ u₁ w₁ x₁ hq₁ hp₁ hw₁ hu₁.symm
      have f₂ := hb.2 Ω _ p₂ q₂ u₂ w₂ x₂ hq₂ hp₂ hw₂ hu₂.symm
      rw [← cancel_mono S'.c, Category.assoc, Category.assoc, f₁, f₂, hw])
  have : Epi π := Flat.epi_of_flat_of_surjective π
  refine ⟨a, ?_, ?_⟩
  · rw [← cancel_epi π, ← Category.assoc, ha, hb.1, hπ.1]
  · intro Ω' _ _ _ s p p' u u' x hr hu hu' hx
    obtain ⟨u₁, x₁, hu₁, hx₁⟩ := lift S₁ hs₀ lc en s p
    have r' := rc k D Ω' (s.comp s₀)
    have e := hπ.2 Ω' s p p u₁ u x₁ (r'.1 p) hu₁ hu hx₁
    have ex : x₁ ≫ π = x := by rw [← cancel_mono S.c, Category.assoc, e, hx]
    rw [← ex, Category.assoc, ← Category.assoc π, ha]
    have := hb.2 Ω' s p p' u₁ u' x₁ hr hu₁ hu' hx₁
    simpa only [Category.assoc] using this

end HeckeLevelMaps
end SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (EtTrick Glue)

theorem HeckeLevelMaps.HeckeMap_of (ef : EtFor) (hf : HeckeFull) (et : EtTrick) (gl : Glue) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (se : ShEx) (ds : HeckeMaps.Desc) : HeckeMap := by
  intro k _ _ D K _ _ s₀ hs₀ hP i j δ S S' hK
  obtain ⟨a, ha⟩ := HeckeLevelMaps.exist hs₀ hP ef hf rc ac en lc se ds S S' hK
  have hu : ∀ {l l' : Lev D} {T : Sh l s₀} {T' : Sh l' s₀} {ε : D.G} {x y : T.X ⟶ T'.X},
      IsHeckeMap T T' ε x → IsHeckeMap T T' ε y → x = y :=
    fun hx hy => HeckeLevelMaps.uniq hs₀ lc en ac gl (hP _ _) (hP _ _) hx hy
  obtain ⟨M₂, hM₂, h₂⟩ := hf k D j i δ⁻¹
  obtain ⟨S₂⟩ := HeckeLevelMaps.nonempty_shimuraVarietyModel se hs₀ (j.full M₂ hM₂)
  obtain ⟨β, hβ⟩ := h₂ M₂ hM₂ dvd_rfl K s₀ S₂ S hs₀ (hP i S)
  obtain ⟨f₂, hf₂, -, hf₂e, hf₂s⟩ := ef k D j M₂ hM₂ K s₀ S₂ S' hs₀
  have e₂ : β ≫ a = f₂ :=
    hu (by have := HeckeLevelMaps.comp hs₀ en ac rc hβ ha; rwa [inv_mul_cancel] at this) hf₂
  obtain ⟨M₃, hM₃, h₃⟩ := hf k D i (j.full M₂ hM₂) δ
  obtain ⟨S₃⟩ := HeckeLevelMaps.nonempty_shimuraVarietyModel se hs₀ (i.full M₃ hM₃)
  obtain ⟨α, hα⟩ := h₃ M₃ hM₃ dvd_rfl K s₀ S₃ S₂ hs₀ (hP _ S₂)
  obtain ⟨f₃, hf₃, -, hf₃e, hf₃s⟩ := ef k D i M₃ hM₃ K s₀ S₃ S hs₀
  have e₃ : α ≫ β = f₃ :=
    hu (by have := HeckeLevelMaps.comp hs₀ en ac rc hα hβ; rwa [mul_inv_cancel] at this) hf₃
  obtain ⟨M₄, hM₄, h₄⟩ := hf k D (j.full M₂ hM₂) (i.full M₃ hM₃) δ⁻¹
  obtain ⟨S₄⟩ := HeckeLevelMaps.nonempty_shimuraVarietyModel se hs₀ ((j.full M₂ hM₂).full M₄ hM₄)
  obtain ⟨α', hα'⟩ := h₄ M₄ hM₄ dvd_rfl K s₀ S₄ S₃ hs₀ (hP _ S₃)
  obtain ⟨f₄, hf₄, -, -, hf₄s⟩ := ef k D (j.full M₂ hM₂) M₄ hM₄ K s₀ S₄ S₂ hs₀
  have e₄ : α' ≫ α = f₄ :=
    hu (by have := HeckeLevelMaps.comp hs₀ en ac rc hα' hα; rwa [inv_mul_cancel] at this) hf₄
  have sa : Surjective a := by
    have : Surjective (β ≫ a) := by rw [e₂]; exact hf₂s
    exact Surjective.of_comp β a
  have sb : Surjective β := by
    have : Surjective (α ≫ β) := by rw [e₃]; exact hf₃s
    exact Surjective.of_comp α β
  have sα : Surjective α := by
    have : Surjective (α' ≫ α) := by rw [e₄]; exact hf₄s
    exact Surjective.of_comp α' α
  have := hP i S; have := hP j S'; have := hP _ S₂; have := hP _ S₃
  have : LocallyOfFiniteType α := HeckeMaps.locallyOfFiniteType_of_comp_eq α hα.1
  have : LocallyOfFiniteType β := HeckeMaps.locallyOfFiniteType_of_comp_eq β hβ.1
  have : LocallyOfFiniteType a := HeckeMaps.locallyOfFiniteType_of_comp_eq a ha.1
  have : IsLocallyNoetherian S'.X := HeckeMaps.noeth S'.f
  have hea : Etale a := et S₃.X S₂.X S.X S'.X α β a sα sb (by rw [e₃]; exact hf₃e) (by rw [e₂]; exact hf₂e)
  have : IsProper a := HeckeMaps.isProper_of_comp_eq₂ a ha.1
  have : LocallyQuasiFinite a := HeckeMaps.locallyQuasiFinite_of_etale₄ a
  exact ⟨a, ha, IsFinite.of_isProper_of_locallyQuasiFinite a, hea, sa, fun a' ha' => hu ha' ha⟩
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (EtTrick Glue)

theorem heckeMap_of_levelStructureCalculus (ef : EtFor) (hf : HeckeFull) (et : EtTrick) (gl : Glue) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (se : ShEx) : HeckeMap :=
  HeckeLevelMaps.HeckeMap_of ef hf et gl rc ac en lc se (HeckeMaps.desc_of_glue gl)
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.HeckeLevelMaps
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
export _root_.UnitaryShimuraModels.HeckeMaps (locallyOfFiniteType_and_isSeparated_of_qProj)
variable {K : Type} [Field K]

theorem shimuraModel_locallyOfFiniteType_and_isSeparated {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* K} {i : Lev D}
    (S : Sh i s₀) : LocallyOfFiniteType S.f ∧ IsSeparated S.f := by
  obtain ⟨h1, h2⟩ := locallyOfFiniteType_and_isSeparated_of_qProj S.qp
  have := S.cl
  exact ⟨inferInstance, inferInstance⟩
end SG.HeckeLevelMaps

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
def HeckeLevelMaps.ForgetEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∃ a, IsHeckeMap S S' 1 a
def HeckeLevelMaps.ForgetFE : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∀ a, IsHeckeMap S S' 1 a → IsFinite a ∧ Etale a
namespace HeckeLevelMaps
open _root_.UnitaryShimuraModels.HeckeMaps
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

end HeckeLevelMaps

theorem etaleForget_of_exists_of_finiteEtale (fx : HeckeLevelMaps.ForgetEx) (fe : HeckeLevelMaps.ForgetFE) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    EtFor := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀
  obtain ⟨a, ha⟩ := fx k D i M hM K s₀ S S' hs₀
  obtain ⟨hfin, het⟩ := fe k D i M hM K s₀ S S' hs₀ a ha
  refine ⟨a, ha, hfin, het, ?_⟩
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨h2, -⟩ := HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S'
  have := HeckeLevelMaps.mono_c S'
  refine HeckeMaps.surj_of_pts a S'.f a.isClosedMap fun z hz => ?_
  obtain ⟨u', p, hu', hp⟩ := HeckeLevelMaps.pts S' hs₀ lc (algebraMap K Ω) z hz
  obtain ⟨u, x, hu, hx⟩ := HeckeLevelMaps.lift S hs₀ lc en (algebraMap K Ω) p
  have e := ha.2 Ω _ p p u u' x ((rc k D Ω _).1 p) hu hp hx
  refine ⟨x, ?_⟩
  rw [← cancel_mono S'.c, Category.assoc, e, hu']
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.HeckeLevelMaps
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

def forget {i : Lev D} {M : ℕ} {hM : 0 < M} {T : Type} [CommRing T] (u : NaiveModuliObject (i.full M hM) T)
    (h : ∀ s, i.m • u.Q (Fin.castAdd (2 * D.g) s) = 0) : NaiveModuliObject i T where
  u := u.u
  theta := u.theta
  ι := u.ι
  nrm := u.nrm
  ros := u.ros
  Q s := u.Q (Fin.castAdd (2 * D.g) s)
  Q_tors := h

theorem iso_forget {i : Lev D} {M : ℕ} {hM : 0 < M} {T : Type} [CommRing T] {u u' : NaiveModuliObject (i.full M hM) T}
    (h h') (e : u.Iso u') : (forget u h).Iso (forget u' h') := by
  obtain ⟨θ, a, b, c, d, f⟩ := e
  exact ⟨θ, a, b, c, d, fun s => f _⟩

theorem levelImage_forget {i : Lev D} {M : ℕ} {hM : 0 < M} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint D s}
    {u : NaiveModuliObject (i.full M hM) Ω} (h) (e : IsImageAtLevel (i.full M hM) p u) : IsImageAtLevel i p (forget u h) := by
  obtain ⟨θ, a, b, c, d, f⟩ := e
  refine ⟨θ, a, b, c, d, fun r => ?_⟩
  have := f (Fin.castAdd _ r)
  simp only [Lev.full, Fin.append_left] at this
  exact this

theorem torsion_smul_levelPoint_eq_zero_of_levelImage {i : Lev D} {M : ℕ} {hM : 0 < M} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint D s}
    {u : NaiveModuliObject (i.full M hM) Ω} (e : IsImageAtLevel (i.full M hM) p u) (r : Fin i.r) :
    i.m • u.Q (Fin.castAdd (2 * D.g) r) = 0 := by
  obtain ⟨θ, -, -, -, -, f⟩ := e
  have hf := f (Fin.castAdd _ r)
  simp only [Lev.full, Fin.append_left] at hf
  have hs : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by rw [Algebra.algebraMap_self]; simp
  have h0 : 𝟙 (Sp Ω) ≫ spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by rw [hs, Category.id_comp]
  have hq : u.Q (Fin.castAdd _ r) = Pt.res u.X (𝟙 _) h0 (Hom.app θ _ (p.μ.η (i.x r))) := by
    apply Subtype.ext
    simp only [Pt.res_val, Hom.app_val, Category.id_comp]
    erw [hf, hs, Category.id_comp]
  rw [hq, ← map_nsmul, ← map_nsmul, ← map_nsmul, (p.μ.ker _).2 (i.hx r), map_zero, map_zero]
end SG.HeckeLevelMaps

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Glue Sp spm)
def HeckeLevelMaps.ForgetLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∀ (T : Type) [CommRing T] (w : Sp T ⟶ S.X), IsOpenImmersion w →
  ∃ g : Sp T ⟶ S'.X, g ≫ S'.f = w ≫ S.f ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (s : K →+* Ω) (φ : Sp Ω ⟶ Sp T) (p p' : InfiniteLevelPoint D (s.comp s₀)) (u : NaiveModuliObject (i.full M hM) Ω) (u' : NaiveModuliObject i Ω),
    Rel 1 p p' → IsImageAtLevel (i.full M hM) p u → IsImageAtLevel i p' u' → φ ≫ w ≫ S.c = S.pt s u → φ ≫ g ≫ S'.c = S'.pt s u'
namespace HeckeLevelMaps
open _root_.UnitaryShimuraModels.HeckeMaps
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

def R {i : Lev D} {M : ℕ} {hM : 0 < M} (S : Sh (i.full M hM) s₀) (S' : Sh i s₀) {Ω : Type} [Field Ω]
    (s : K →+* Ω) (x : Sp Ω ⟶ S.X) (y : Sp Ω ⟶ S'.X) : Prop :=
  ∀ (p p' : InfiniteLevelPoint D (s.comp s₀)) (u : NaiveModuliObject (i.full M hM) Ω) (u' : NaiveModuliObject i Ω),
    Rel 1 p p' → IsImageAtLevel (i.full M hM) p u → IsImageAtLevel i p' u' → x ≫ S.c = S.pt s u → y ≫ S'.c = S'.pt s u'

theorem R_uniq {i : Lev D} {M : ℕ} {hM : 0 < M} {S : Sh (i.full M hM) s₀} {S' : Sh i s₀}
    (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) {x : Sp Ω ⟶ S.X} {y y' : Sp Ω ⟶ S'.X}
    (hx : x ≫ S.f = spm s) (h : R S S' s x y) (h' : R S S' s x y') : y = y' := by
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc s x hx
  obtain ⟨u', hu'⟩ := en k D Ω (s.comp s₀) i p
  have := mono_c S'
  have r1 := (rc k D Ω (s.comp s₀)).1 p
  rw [← cancel_mono S'.c, h p p u u' r1 hp hu' hu.symm, h' p p u u' r1 hp hu' hu.symm]

end HeckeLevelMaps
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Glue Sp)

theorem HeckeLevelMaps.forgetExists_of_local (fl : HeckeLevelMaps.ForgetLoc) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    HeckeLevelMaps.ForgetEx := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let σ := algebraMap K Ω
  have key : ∀ (x : Sp Ω ⟶ S.X), ∃ y : Sp Ω ⟶ S'.X, ∀ s : K →+* Ω, HeckeLevelMaps.R S S' s x y := by
    intro x
    obtain ⟨T, _, w, hw, x', hx'⟩ := HeckeMaps.aff x
    obtain ⟨g, -, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
    refine ⟨x' ≫ g, fun s p p' u u' h1 h2 h3 h4 => ?_⟩
    have := hgp Ω s x' p p' u u' h1 h2 h3 (by rw [← Category.assoc, hx']; exact h4)
    simpa only [Category.assoc] using this
  let F := fun x => (key x).choose
  obtain ⟨h1, -⟩ := HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S
  obtain ⟨h2, h3⟩ := HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S'
  have := S.red
  obtain ⟨a, ha1, ha2⟩ := (gl K Ω σ S.X S'.X S.f S'.f).2.1 h3 F (fun z => by
    obtain ⟨T, _, w, hw, hz, -⟩ := Hf.ex_aff z ⊤ trivial
    obtain ⟨g, hg, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
    refine ⟨w.opensRange, w.isoOpensRange.inv ≫ g, hz, ?_, fun q hq => ?_⟩
    · rw [Category.assoc, hg, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    · have hR : HeckeLevelMaps.R S S' σ (q ≫ w.opensRange.ι) (q ≫ w.isoOpensRange.inv ≫ g) := by
        intro p p' u u' h1 h2 h3 h4
        have := hgp Ω σ (q ≫ w.isoOpensRange.inv) p p' u u' h1 h2 h3
          (by simpa only [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp_assoc] using h4)
        simpa only [Category.assoc] using this
      exact HeckeLevelMaps.R_uniq hs₀ lc en rc σ (by simpa only [Category.assoc] using hq) hR
        ((key (q ≫ w.opensRange.ι)).choose_spec σ))
  refine ⟨a, ha1, fun Ω' _ _ _ s p p' u u' x e1 e2 e3 e4 => ?_⟩
  obtain ⟨T, _, w, hw, x', hx'⟩ := HeckeMaps.aff x
  obtain ⟨g, hg, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
  have hwa : w ≫ a = g := by
    have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
    refine (gl K Ω σ (Sp T) S'.X (w ≫ S.f) S'.f).1 h3 _ _ (by rw [Category.assoc, ha1]) hg
      fun q hq => ?_
    have f1 : q ≫ w ≫ a = F (q ≫ w) := by
      rw [← Category.assoc]; exact ha2 _ (by simpa only [Category.assoc] using hq)
    rw [f1]
    symm
    refine HeckeLevelMaps.R_uniq hs₀ lc en rc σ (x := q ≫ w) (by simpa only [Category.assoc] using hq) ?_
      ((key (q ≫ w)).choose_spec σ)
    intro p p' u u' h1 h2 h3 h4
    have := hgp Ω σ q p p' u u' h1 h2 h3 (by simpa only [Category.assoc] using h4)
    simpa only [Category.assoc] using this
  rw [← hx', Category.assoc, ← Category.assoc w a, hwa]
  exact hgp Ω' s x' p p' u u' e1 e2 e3 (by rw [← Category.assoc, hx']; exact e4)

theorem etaleForget_of_local (fl : HeckeLevelMaps.ForgetLoc) (fe : HeckeLevelMaps.ForgetFE) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry)
    (rc : RelCalc) : EtFor :=
  etaleForget_of_exists_of_finiteEtale (HeckeLevelMaps.forgetExists_of_local fl gl lc en rc) fe lc en rc
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Sp spm)
def HeckeLevelMaps.TorsLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀),
  Function.Injective s₀ → ∀ (T : Type) [CommRing T] (w : Sp T ⟶ S.X), IsOpenImmersion w →
  ∀ (s : K →+* T) (u : NaiveModuliObject (i.full M hM) T), S.pt s u = w ≫ S.c → ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0
namespace HeckeLevelMaps
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem tors_iso {i : Lev D} {T : Type} [CommRing T] {u u' : NaiveModuliObject i T} (e : u.Iso u') {m : ℕ} (q : Fin i.r)
    (h : m • u'.Q q = 0) : m • u.Q q = 0 := by
  obtain ⟨θ, hi, -, -, -, hq⟩ := e
  have e1 : Hom.app θ (𝟙 _) (u.Q q) = u'.Q q := Subtype.ext (by rw [Hom.app_val]; exact hq q)
  have inj : Function.Injective (Hom.app θ (𝟙 (Sp T))) := fun a b hab => by
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simp only [Hom.app_val] at this
    exact (cancel_mono _).1 this
  apply inj
  rw [map_nsmul, e1, h, map_zero]

theorem baseChange_forget₂ {i : Lev D} {M : ℕ} {hM : 0 < M} {T T' : Type} [CommRing T] [CommRing T'] {φ : T →+* T'}
    {u : NaiveModuliObject (i.full M hM) T} {u' : NaiveModuliObject (i.full M hM) T'} {gA : u'.X.A ⟶ u.X.A} (h h')
    (b : u.IsNaiveObjectBaseChange φ u' gA) : (forget u h).IsNaiveObjectBaseChange φ (forget u' h') gA :=
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, fun s => b.2.2.2.2 _⟩
end HeckeLevelMaps

theorem HeckeLevelMaps.ForgetLoc_of (ob : ObjectBaseChange₂) (tl : HeckeLevelMaps.TorsLoc) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    HeckeLevelMaps.ForgetLoc := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀ T _ w hw
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S.f)
  obtain ⟨u, hu⟩ := S.pt_surj s (w ≫ S.c) (by rw [Category.assoc]; exact hs.symm)
  have ht := tl k D i M hM K s₀ S hs₀ T w hw s u hu
  let v := HeckeLevelMaps.forget u ht
  have hsc : ∀ {Ω' : Type} [Field Ω'] (ψ : T →+* Ω'), spm ψ ≫ w ≫ S.f = spm (ψ.comp s) := fun ψ => by
    rw [← hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have bcl : ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (ψ : T →+* Ω'),
      ∃ (u₁ : NaiveModuliObject (i.full M hM) Ω') (p : InfiniteLevelPoint D ((ψ.comp s).comp s₀))
        (h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0), IsImageAtLevel (i.full M hM) p u₁ ∧
        S.pt (ψ.comp s) u₁ = spm ψ ≫ w ≫ S.c ∧ S'.pt (ψ.comp s) (HeckeLevelMaps.forget u₁ h₁) = spm ψ ≫ S'.pt s v := by
    intro Ω' _ _ _ ψ
    obtain ⟨uψ, gA, hb⟩ := (ob k D T Ω' ψ).1 (i.full M hM) u
    have e1 : S.pt (ψ.comp s) uψ = spm ψ ≫ w ≫ S.c := by rw [S.pt_bc s ψ u uψ gA hb, hu]
    obtain ⟨u₁, p, hu₁, hp⟩ := HeckeLevelMaps.pts S hs₀ lc (ψ.comp s) (spm ψ ≫ w) (by rw [Category.assoc]; exact hsc ψ)
    have iso : uψ.Iso u₁ := (S.pt_iff _ uψ u₁).1 (by rw [e1, hu₁, Category.assoc])
    have iso' : u₁.Iso uψ := (S.pt_iff _ u₁ uψ).1 (by rw [e1, hu₁, Category.assoc])
    have hψ : ∀ r, i.m • uψ.Q (Fin.castAdd _ r) = 0 := fun r => HeckeLevelMaps.tors_iso iso _ (HeckeLevelMaps.torsion_smul_levelPoint_eq_zero_of_levelImage hp r)
    refine ⟨u₁, p, HeckeLevelMaps.torsion_smul_levelPoint_eq_zero_of_levelImage hp, hp, by rw [hu₁, Category.assoc], ?_⟩
    rw [(S'.pt_iff _ _ _).2 (HeckeLevelMaps.iso_forget _ hψ iso')]
    exact S'.pt_bc s ψ v _ gA (HeckeLevelMaps.baseChange_forget₂ ht hψ hb)
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  have := S'.cl
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have := S.flat
  obtain ⟨h1, -⟩ := HeckeLevelMaps.shimuraModel_locallyOfFiniteType_and_isSeparated S
  have : Flat (w ≫ S.f) := inferInstance
  obtain ⟨g, hg, -⟩ := IsClosedImmersion.existsUnique_comp_eq_of_forall_geometricPoint_exists_comp_eq_of_flat
    (algebraMap K Ω) (algebraMap K Ω).injective (w ≫ S.f) (i := S'.c) (S'.pt s v) (by
      intro x _
      obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq x
      obtain ⟨u₁, p, h₁, hp, -, he⟩ := bcl Ω ψ
      have had := ((lc k D Ω _ i (HeckeLevelMaps.isUnit_map_discriminant hs₀ (ψ.comp s))).1 _).2 ⟨p, HeckeLevelMaps.levelImage_forget h₁ hp⟩
      obtain ⟨z, hz⟩ := (S'.adm (ψ.comp s) _ (ψ.comp s).injective).2 had
      exact ⟨z, by rw [hz, he]⟩)
  refine ⟨g, ?_, fun Ω' _ _ _ s' φ p p' u₁' u' hr hl hl' hx => ?_⟩
  · show g ≫ S'.c ≫ S'.π = _
    rw [← Category.assoc, hg, S'.pt_over, hs]
  · obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq φ
    have hs' : ψ.comp s = s' := by
      have e := HeckeLevelMaps.ovr S s' u₁' _ (by rw [Category.assoc]; exact hx)
      rw [Category.assoc, hsc ψ] at e
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
    subst hs'
    obtain ⟨u₁, p₁, h₁, hp₁, hu₁, he⟩ := bcl Ω' ψ
    rw [hg, ← he]
    have iso : u₁.Iso u₁' := (S.pt_iff _ u₁ u₁').1 (by rw [hu₁, hx])
    rw [(S'.pt_iff _ _ _).2 (HeckeLevelMaps.iso_forget h₁ (HeckeLevelMaps.torsion_smul_levelPoint_eq_zero_of_levelImage hl) iso)]
    refine (S'.pt_iff _ _ _).2 (((lc k D Ω' _ i (HeckeLevelMaps.isUnit_map_discriminant hs₀ _)).2.2 p p' _ u'
      (HeckeLevelMaps.levelImage_forget _ hl) hl').2 ⟨1, one_mem _, hr⟩)
end SG

end
end
end IwahoriModel
end
end
