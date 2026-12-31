import Gln.Results.AllFields.DeRham.PeriodSheafDefs

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology Function ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

namespace Weights

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def sigma (Q : ι → Pts p) : Pts p where
  h :=
    { obj c := Σ t, (Q t).h.obj c
      map u := TypeCat.ofHom fun z => ⟨z.1, (Q z.1).h.map u z.2⟩
      map_id c := ConcreteCategory.hom_ext _ _ fun z => congrArg (Sigma.mk z.1) ((Q z.1).h.map_id_apply c z.2)
      map_comp u v := ConcreteCategory.hom_ext _ _ fun z => congrArg (Sigma.mk z.1) ((Q z.1).h.map_comp_apply u v z.2) }
  t g c z := ⟨z.1, (Q z.1).t g c z.2⟩
  nat g := fun u z => congrArg (Sigma.mk z.1) ((Q z.1).nat g u z.2)

variable {P Y : Pts p} (v : Y.Hom P) (S : ι → Part P) (U : Part P) (hU : ∀ c x, U.S c x ↔ ∃ t, (S t).S c x)

def cover : (sigma fun t => ((S t).comap v).pts).Hom U.pts where
  f :=
    { app c := TypeCat.ofHom fun z => ⟨v.f.app c z.2.1, (hU c _).2 ⟨z.1, z.2.2⟩⟩
      naturality _ _ u := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (NatTrans.naturality_apply v.f u z.2.1) }
  t g c z := Subtype.ext (v.t g c z.2.1)

theorem cover_onto (onto : ∀ c, Surjective (v.f.app c)) (c : PerfectTestObject p) : Surjective ((cover v S U hU).f.app c) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := onto c x
  obtain ⟨t, ht⟩ := (hU c _).1 hx
  exact ⟨⟨t, y, ht⟩, rfl⟩

variable {a : ℕ} (I : (Fin (a + 1) → ι) → Part P) (hI : ∀ τ c x, (I τ).S c x ↔ ∀ i, (S (τ i)).S c x)

def piece (τ : Fin (a + 1) → ι) : ((I τ).comap (Cech.pr v a)).pts.Hom ((cover v S U hU).pow a) where
  f :=
    { app c := TypeCat.ofHom fun z => ⟨(⟨z.1.1.1, (hU c _).2 ⟨τ 0, (hI τ c _).1 z.2 0⟩⟩,
        fun i => ⟨τ i, z.1.1.2 i, (congrArg ((S (τ i)).S c) (z.1.2 i)).mpr ((hI τ c _).1 z.2 i)⟩), fun i => Subtype.ext (z.1.2 i)⟩
      naturality _ _ _ := rfl }
  t _ _ _ := rfl

theorem piece_bij (c : PerfectTestObject p) : Bijective fun z : Σ τ, ((I τ).comap (Cech.pr v a)).pts.h.obj c =>
    ((piece v S U hU I hI z.1).f.app c z.2 : ((cover v S U hU).pow a).h.obj c) :=
  bijective_iff_has_inverse.2 ⟨fun z => ⟨fun i => (z.1.2 i).1, ⟨(z.1.1.1, fun i => (z.1.2 i).2.1), fun i => congrArg Subtype.val (z.2 i)⟩,
    (hI _ c _).2 fun i => (congrArg ((S (z.1.2 i).1).S c) (congrArg Subtype.val (z.2 i))).mp (z.1.2 i).2.2⟩, fun _ => rfl, fun _ => rfl⟩

end Weights

theorem weights (p : ℕ) [Fact p.Prime] (sum : St_Sum p) (points : St_Points p) (descent : St_Descent p) (cover : St_Cover p) :
    St_Weights p := by
  intro X E f _ 𝒯 e h𝒯 he k i
  obtain ⟨Y, v, onto, hR⟩ := cover f 𝒯 h𝒯
  obtain ⟨w, hw⟩ := points f _ e he
  have : Finite 𝒯 := h𝒯.1
  have hU (c x) : (inSome f 𝒯).S c x ↔ ∃ T : 𝒯, (inside f T.1).S c x :=
    ⟨fun ⟨T, hT, h⟩ => ⟨⟨T, hT⟩, h⟩, fun ⟨T, h⟩ => ⟨T.1, T.2, h⟩⟩
  have hI (a : ℕ) (τ : Fin (a + 1) → 𝒯) (c x) : (inside f (⋂ l, (τ l).1)).S c x ↔ ∀ l, (inside f (τ l).1).S c x :=
    ⟨fun h l q hq => Set.mem_iInter.1 (h q hq) l, fun h q hq => Set.mem_iInter.2 fun l => h l q hq⟩
  have h₁ : HasWeights (Finset.Ico (-i : ℤ) k) fun n => ((cA p k n).on (inSome f 𝒯).pts).H i := by
    refine hasWeights_of_cover axTate _ (Weights.cover_onto v _ _ hU onto) (fun a q => ?_) k i
    refine sum _ _ (Weights.piece v _ _ hU _ (hI a)) (Weights.piece_bij v _ _ hU _ (hI a)) (cO p) _ q fun τ => ?_
    obtain ⟨d, R, _, _, u, fr, bij⟩ := hR a (⋂ l, (τ l).1) (h𝒯.2.1.iInf_mem_of_nonempty fun l => (τ l).2)
    exact u.hasTwist bij (fr.hasTwist q)
  have h₂ := h₁.comap (fun n => ((toUnion f 𝒯).res (cA p k n)).H i)
    ⟨0, fun n => (isoUp_of_bijective (descent f 𝒯 h𝒯.1 (fun T hT => (h𝒯.2.2 T hT).choose_spec.1) k n i)).1⟩
  exact h₂.comap (fun n => (w.res (cA p k n)).H i) ⟨0, fun n => (isoUp_of_bijective (w.bijective hw _ i)).1⟩

end MainClauses.ArithmeticGeometry.Mixed.Dr
