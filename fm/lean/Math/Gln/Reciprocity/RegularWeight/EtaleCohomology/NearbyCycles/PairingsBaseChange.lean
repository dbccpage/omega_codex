import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.HenselianLifting
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyCyclePairingExistence
variable {Λ : Type} [Field Λ]
theorem isCartesian_of_inverse {X : SmallScheme₂} {K L : D Λ X} (d : DerivedArrowOver (𝟙 X) 0 K L) (d' : DerivedArrowOver (𝟙 X) 0 L K)
    (h1 : d.comp d' (𝟙 X) 0 = DerivedArrowOver.id K) (h2 : d'.comp d (𝟙 X) 0 = DerivedArrowOver.id L) : d.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_bij d fun m k hk J => ?_
  have hk' : k = m := by omega
  subst hk'
  refine Function.bijective_iff_has_inverse.2 ⟨fun β => β.comp d' (𝟙 X) k, fun α => ?_, fun β => ?_⟩
  · simp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := k) (b := 0) (c := k) α d d' (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), h1, DerivedArrowOver.comp_id]
  · simp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := k) (b := 0) (c := k) β d' d (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), h2, DerivedArrowOver.comp_id]
theorem push_uniq {G W : SmallScheme₂} {g : G ⟶ W} {K : D Λ G} {L₁ L₂ : D Λ W} (φ₁ : DerivedArrowOver g 0 K L₁) (φ₂ : DerivedArrowOver g 0 K L₂)
    (h₁ : φ₁.IsPush) (h₂ : φ₂.IsPush) : ∃ d : DerivedArrowOver (𝟙 W) 0 L₁ L₂, d.IsCartesianOfDegree ∧ φ₁.comp d g 0 = φ₂ := by
  obtain ⟨d, hd⟩ := (h₁ 0 0 (by omega) L₂).2 φ₂
  obtain ⟨d', hd'⟩ := (h₂ 0 0 (by omega) L₁).2 φ₁
  simp only at hd hd'
  refine ⟨d, isCartesian_of_inverse d d' ?_ ?_, hd⟩
  · apply (h₁ 0 0 (by omega) L₁).1
    simp only
    rw [← DerivedArrowOver.comp_assoc (ef := g) (fg := 𝟙 W) (efg := g) (a := 0) (b := 0) (c := 0) φ₁ d d' (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hd, hd', DerivedArrowOver.comp_id]
  · apply (h₂ 0 0 (by omega) L₂).1
    simp only
    rw [← DerivedArrowOver.comp_assoc (ef := g) (fg := 𝟙 W) (efg := g) (a := 0) (b := 0) (c := 0) φ₂ d' d (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hd', hd, DerivedArrowOver.comp_id]
theorem nearbyCycles_restrict_etale {G' G W' W S' S : SmallScheme₂} {jG : G' ⟶ G} {g' : G' ⟶ W'} {g : G ⟶ W} {j : W' ⟶ W} [Etale j]
    (sq : IsPullback jG g' g j) {s' : S' ⟶ W'} {s : S ⟶ W} {jS : S' ⟶ S} (hS : jS ≫ s = s' ≫ j)
    {K' : D Λ G'} {K : D Λ G} (k : DerivedArrowOver jG 0 K' K) (hk : k.IsCartesianOfDegree) (hK : Bdd K) (y' : NearbyCyclesData g' s' K') (y : NearbyCyclesData g s K) :
    ∃ (c₁ : DerivedArrowOver j 0 y'.B₁ y.B₁) (c₀ : DerivedArrowOver jS 0 y'.B₀ y.B₀), c₁.IsCartesianOfDegree ∧ c₀.IsCartesianOfDegree ∧
      y'.φ.comp c₁ (jG ≫ g) 0 sq.w.symm = k.comp y.φ (jG ≫ g) 0 ∧
      c₀.comp y.χ (jS ≫ s) 0 = y'.χ.comp c₁ (jS ≫ s) 0 hS.symm := by
  obtain ⟨φ'', hBC⟩ := exists_isBC sq y.φ k (DerivedArrowOver.cartesianArrow j y.B₁) hk (DerivedArrowOver.cart_isCartesianOfDegree j y.B₁)
  have hp : φ''.IsPush := baseChangeAlong_etale (Λ := Λ) g j φ'' y.φ k _ hBC hK y.hφ
  obtain ⟨d, hd, hdφ⟩ := push_uniq y'.φ φ'' y'.hφ hp
  refine ⟨d.comp (DerivedArrowOver.cartesianArrow j y.B₁) j 0, ?_⟩
  have hc₁ : (d.comp (DerivedArrowOver.cartesianArrow j y.B₁) j 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp hd (DerivedArrowOver.cart_isCartesianOfDegree j y.B₁) _ _
  obtain ⟨c₀, hc₀⟩ := (y.hχ.bij jS (jS ≫ s) rfl 0 0 (by omega) y'.B₀).2
    (y'.χ.comp (d.comp (DerivedArrowOver.cartesianArrow j y.B₁) j 0) (jS ≫ s) 0 hS.symm)
  simp only at hc₀
  refine ⟨c₀, hc₁, ?_, ?_, hc₀⟩
  · refine DerivedArrowOver.IsCartesianOfDegree.of_comp (rfl : jS ≫ s = jS ≫ s) (by omega : (0 : ℤ) + 0 = 0) ?_ y.hχ
    rw [hc₀]
    exact DerivedArrowOver.IsCartesianOfDegree.comp y'.hχ hc₁ _ _
  · rw [← DerivedArrowOver.comp_assoc (ef := g') (fg := j) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) y'.φ d (DerivedArrowOver.cartesianArrow j y.B₁)
      (by simp) rfl sq.w.symm (by omega) (by omega) (by omega), hdφ]
    exact hBC.w
theorem nearbyPairing_restrict_etale (T : DerivedTensorData Λ) {G' G W' W S' S : SmallScheme₂} {jG : G' ⟶ G} {g' : G' ⟶ W'} {g : G ⟶ W} {j : W' ⟶ W} [Etale j]
    (sq : IsPullback jG g' g j) {s' : S' ⟶ W'} {s : S ⟶ W} {jS : S' ⟶ S} (hS : jS ≫ s = s' ≫ j)
    {ω' E' B' : D Λ G'} {ω E B : D Λ G} {π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B')} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)}
    (w : DerivedArrowOver jG 0 ω' ω) (e : DerivedArrowOver jG 0 E' E) (b : DerivedArrowOver jG 0 B' B) (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree)
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) (hov : T.PairingLiesOver π' π w e b) (x' : NP T g' s' π') (x : NP T g s π) :
    ∃ (w₀ : DerivedArrowOver jS 0 x'.o.B₀ x.o.B₀) (e₀ : DerivedArrowOver jS 0 x'.e.B₀ x.e.B₀) (b₀ : DerivedArrowOver jS 0 x'.b.B₀ x.b.B₀),
      w₀.IsCartesianOfDegree ∧ e₀.IsCartesianOfDegree ∧ b₀.IsCartesianOfDegree ∧ T.PairingLiesOver x'.π₀ x.π₀ w₀ e₀ b₀ := by
  have q : g' ≫ j = jG ≫ g := sq.w.symm
  have q' : s' ≫ j = jS ≫ s := hS.symm
  obtain ⟨w₁, w₀, -, hw₀, hw1, hw0⟩ := nearbyCycles_restrict_etale sq hS w hw hω x'.o x.o
  obtain ⟨e₁, e₀, -, he₀, he1, he0⟩ := nearbyCycles_restrict_etale sq hS e he hE x'.e x.e
  obtain ⟨b₁, b₀, -, hb₀, hb1, hb0⟩ := nearbyCycles_restrict_etale sq hS b hb hB x'.b x.b
  have o1 : π'.comp (T.tn x'.e.φ x'.b.φ) g' 0 = x'.o.φ.comp x'.π₁ g' 0 := x'.ov₁
  have o1' : π.comp (T.tn x.e.φ x.b.φ) g 0 = x.o.φ.comp x.π₁ g 0 := x.ov₁
  have o0 : x'.π₀.comp (T.tn x'.e.χ x'.b.χ) s' 0 = x'.o.χ.comp x'.π₁ s' 0 := x'.ov₀
  have o0' : x.π₀.comp (T.tn x.e.χ x.b.χ) s 0 = x.o.χ.comp x.π₁ s 0 := x.ov₀
  have hov' : π'.comp (T.tn e b) jG 0 = w.comp π jG 0 := hov
  have L1 : x'.π₁.comp (T.tn e₁ b₁) j 0 = w₁.comp x.π₁ j 0 := by
    apply (DerivedArrowOver.IsPush.bij x'.o.hφ j (jG ≫ g) q 0 0 (by omega) _).1
    simp only
    calc x'.o.φ.comp (x'.π₁.comp (T.tn e₁ b₁) j 0) (jG ≫ g) 0 q
        = (x'.o.φ.comp x'.π₁ g' 0).comp (T.tn e₁ b₁) (jG ≫ g) 0 q :=
          (DerivedArrowOver.comp_assoc (ef := g') (fg := j) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            (by simp) (by simp) q (by omega) (by omega) (by omega)).symm
      _ = (π'.comp (T.tn x'.e.φ x'.b.φ) g' 0).comp (T.tn e₁ b₁) (jG ≫ g) 0 q := by rw [o1]
      _ = π'.comp ((T.tn x'.e.φ x'.b.φ).comp (T.tn e₁ b₁) (jG ≫ g) 0 q) (jG ≫ g) 0 (by simp) :=
          DerivedArrowOver.comp_assoc (ef := g') (fg := jG ≫ g) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            (by simp) q q (by omega) (by omega) (by omega)
      _ = π'.comp (T.tn (x'.e.φ.comp e₁ (jG ≫ g) 0 q) (x'.b.φ.comp b₁ (jG ≫ g) 0 q)) (jG ≫ g) 0 (by simp) := by
          rw [T.tensorArrow_comp q (by omega : (0 : ℤ) + 0 = 0)]
      _ = π'.comp (T.tn (e.comp x.e.φ (jG ≫ g) 0) (b.comp x.b.φ (jG ≫ g) 0)) (jG ≫ g) 0 (by simp) := by
          rw [he1, hb1]
      _ = π'.comp ((T.tn e b).comp (T.tn x.e.φ x.b.φ) (jG ≫ g) 0) (jG ≫ g) 0 (by simp) := by
          rw [T.tensorArrow_comp rfl (by omega : (0 : ℤ) + 0 = 0)]
      _ = (π'.comp (T.tn e b) jG 0).comp (T.tn x.e.φ x.b.φ) (jG ≫ g) 0 :=
          (DerivedArrowOver.comp_assoc (ef := jG) (fg := jG ≫ g) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            (by simp) rfl rfl (by omega) (by omega) (by omega)).symm
      _ = (w.comp π jG 0).comp (T.tn x.e.φ x.b.φ) (jG ≫ g) 0 := by rw [hov']
      _ = w.comp (π.comp (T.tn x.e.φ x.b.φ) g 0) (jG ≫ g) 0 :=
          DerivedArrowOver.comp_assoc (ef := jG) (fg := g) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            (by simp) (by simp) rfl (by omega) (by omega) (by omega)
      _ = w.comp (x.o.φ.comp x.π₁ g 0) (jG ≫ g) 0 := by rw [o1']
      _ = (w.comp x.o.φ (jG ≫ g) 0).comp x.π₁ (jG ≫ g) 0 :=
          (DerivedArrowOver.comp_assoc (ef := jG ≫ g) (fg := g) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            rfl (by simp) (by simp) (by omega) (by omega) (by omega)).symm
      _ = (x'.o.φ.comp w₁ (jG ≫ g) 0 q).comp x.π₁ (jG ≫ g) 0 := by rw [hw1]
      _ = x'.o.φ.comp (w₁.comp x.π₁ j 0) (jG ≫ g) 0 q :=
          DerivedArrowOver.comp_assoc (ef := jG ≫ g) (fg := j) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            q (by simp) (by simp) (by omega) (by omega) (by omega)
  refine ⟨w₀, e₀, b₀, hw₀, he₀, hb₀, ?_⟩
  show x'.π₀.comp (T.tn e₀ b₀) jS 0 = w₀.comp x.π₀ jS 0
  apply (DerivedArrowOver.IsCartesianOfDegree.bij (T.tensor_isCartesian _ _ x.e.hχ x.b.hχ) jS (jS ≫ s) rfl 0 0 (by omega) _).1
  simp only
  calc (x'.π₀.comp (T.tn e₀ b₀) jS 0).comp (T.tn x.e.χ x.b.χ) (jS ≫ s) 0
      = x'.π₀.comp ((T.tn e₀ b₀).comp (T.tn x.e.χ x.b.χ) (jS ≫ s) 0) (jS ≫ s) 0 (by simp) :=
        DerivedArrowOver.comp_assoc (ef := jS) (fg := jS ≫ s) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          (by simp) rfl rfl (by omega) (by omega) (by omega)
    _ = x'.π₀.comp (T.tn (e₀.comp x.e.χ (jS ≫ s) 0) (b₀.comp x.b.χ (jS ≫ s) 0)) (jS ≫ s) 0 (by simp) := by
        rw [T.tensorArrow_comp rfl (by omega : (0 : ℤ) + 0 = 0)]
    _ = x'.π₀.comp (T.tn (x'.e.χ.comp e₁ (jS ≫ s) 0 q') (x'.b.χ.comp b₁ (jS ≫ s) 0 q')) (jS ≫ s) 0 (by simp) := by
        rw [he0, hb0]
    _ = x'.π₀.comp ((T.tn x'.e.χ x'.b.χ).comp (T.tn e₁ b₁) (jS ≫ s) 0 q') (jS ≫ s) 0 (by simp) := by
        rw [T.tensorArrow_comp q' (by omega : (0 : ℤ) + 0 = 0)]
    _ = (x'.π₀.comp (T.tn x'.e.χ x'.b.χ) s' 0).comp (T.tn e₁ b₁) (jS ≫ s) 0 q' :=
        (DerivedArrowOver.comp_assoc (ef := s') (fg := jS ≫ s) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          (by simp) q' q' (by omega) (by omega) (by omega)).symm
    _ = (x'.o.χ.comp x'.π₁ s' 0).comp (T.tn e₁ b₁) (jS ≫ s) 0 q' := by rw [o0]
    _ = x'.o.χ.comp (x'.π₁.comp (T.tn e₁ b₁) j 0) (jS ≫ s) 0 q' :=
        DerivedArrowOver.comp_assoc (ef := s') (fg := j) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          (by simp) (by simp) q' (by omega) (by omega) (by omega)
    _ = x'.o.χ.comp (w₁.comp x.π₁ j 0) (jS ≫ s) 0 q' := by rw [L1]
    _ = (x'.o.χ.comp w₁ (jS ≫ s) 0 q').comp x.π₁ (jS ≫ s) 0 :=
        (DerivedArrowOver.comp_assoc (ef := jS ≫ s) (fg := j) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          q' (by simp) (by simp) (by omega) (by omega) (by omega)).symm
    _ = (w₀.comp x.o.χ (jS ≫ s) 0).comp x.π₁ (jS ≫ s) 0 := by rw [hw0]
    _ = w₀.comp (x.o.χ.comp x.π₁ s 0) (jS ≫ s) 0 :=
        DerivedArrowOver.comp_assoc (ef := jS ≫ s) (fg := s) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          rfl (by simp) (by simp) (by omega) (by omega) (by omega)
    _ = w₀.comp (x.π₀.comp (T.tn x.e.χ x.b.χ) s 0) (jS ≫ s) 0 := by rw [o0']
    _ = (w₀.comp x.π₀ jS 0).comp (T.tn x.e.χ x.b.χ) (jS ≫ s) 0 :=
        (DerivedArrowOver.comp_assoc (ef := jS) (fg := s) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          (by simp) (by simp) rfl (by omega) (by omega) (by omega)).symm
theorem nearbyCyclesData_nonempty {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) {B : D Λ G} (hB : Bdd B) : Nonempty (NearbyCyclesData g s B) := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push g B a
  exact ⟨⟨L, φ, hφ, _, DerivedArrowOver.cartesianArrow s L, DerivedArrowOver.cart_isCartesianOfDegree s L⟩⟩
theorem nearbyPairing_ex (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) {ω E B : D Λ G}
    (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) : Nonempty (NP T g s π) := by
  obtain ⟨o⟩ := nearbyCyclesData_nonempty g s hω
  obtain ⟨e⟩ := nearbyCyclesData_nonempty g s hE
  obtain ⟨b⟩ := nearbyCyclesData_nonempty g s hB
  obtain ⟨π₁, h₁⟩ := (o.hφ 0 0 (by omega) (T.ten e.B₁ b.B₁)).2 (π.comp (T.tn e.φ b.φ) g 0)
  obtain ⟨π₀, h₀, -⟩ := h1.overExists π₁ o.χ e.χ b.χ e.hχ b.hχ
  exact ⟨⟨o, e, b, π₁, h₁.symm, π₀, h₀⟩⟩
end NearbyCyclePairingExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyCycleEtaleRestriction
variable {Λ : Type} [Field Λ]
open NearbyCyclePairingExistence
theorem nearbyCycles_restrict_of_baseChange {G' G W' W S' S : SmallScheme₂} {jG : G' ⟶ G} {g' : G' ⟶ W'} {g : G ⟶ W} {j : W' ⟶ W} (hj : BCAlong Λ g j)
    (sq : IsPullback jG g' g j) {s' : S' ⟶ W'} {s : S ⟶ W} {jS : S' ⟶ S} (hS : jS ≫ s = s' ≫ j)
    {K' : D Λ G'} {K : D Λ G} (k : DerivedArrowOver jG 0 K' K) (hk : k.IsCartesianOfDegree) (hK : Bdd K) (y' : NearbyCyclesData g' s' K') (y : NearbyCyclesData g s K) :
    ∃ (c₁ : DerivedArrowOver j 0 y'.B₁ y.B₁) (c₀ : DerivedArrowOver jS 0 y'.B₀ y.B₀), c₁.IsCartesianOfDegree ∧ c₀.IsCartesianOfDegree ∧
      y'.φ.comp c₁ (jG ≫ g) 0 sq.w.symm = k.comp y.φ (jG ≫ g) 0 ∧
      c₀.comp y.χ (jS ≫ s) 0 = y'.χ.comp c₁ (jS ≫ s) 0 hS.symm := by
  obtain ⟨φ'', hBC⟩ := exists_isBC sq y.φ k (DerivedArrowOver.cartesianArrow j y.B₁) hk (DerivedArrowOver.cart_isCartesianOfDegree j y.B₁)
  have hp : φ''.IsPush := hj φ'' y.φ k _ hBC hK y.hφ
  obtain ⟨d, hd, hdφ⟩ := push_uniq y'.φ φ'' y'.hφ hp
  refine ⟨d.comp (DerivedArrowOver.cartesianArrow j y.B₁) j 0, ?_⟩
  have hc₁ : (d.comp (DerivedArrowOver.cartesianArrow j y.B₁) j 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp hd (DerivedArrowOver.cart_isCartesianOfDegree j y.B₁) _ _
  obtain ⟨c₀, hc₀⟩ := (y.hχ.bij jS (jS ≫ s) rfl 0 0 (by omega) y'.B₀).2
    (y'.χ.comp (d.comp (DerivedArrowOver.cartesianArrow j y.B₁) j 0) (jS ≫ s) 0 hS.symm)
  simp only at hc₀
  refine ⟨c₀, hc₁, ?_, ?_, hc₀⟩
  · refine DerivedArrowOver.IsCartesianOfDegree.of_comp (rfl : jS ≫ s = jS ≫ s) (by omega : (0 : ℤ) + 0 = 0) ?_ y.hχ
    rw [hc₀]
    exact DerivedArrowOver.IsCartesianOfDegree.comp y'.hχ hc₁ _ _
  · rw [← DerivedArrowOver.comp_assoc (ef := g') (fg := j) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) y'.φ d (DerivedArrowOver.cartesianArrow j y.B₁)
      (by simp) rfl sq.w.symm (by omega) (by omega) (by omega), hdφ]
    exact hBC.w
theorem nearbyPairing_restrict_of_baseChange (T : DerivedTensorData Λ) {G' G W' W S' S : SmallScheme₂} {jG : G' ⟶ G} {g' : G' ⟶ W'} {g : G ⟶ W} {j : W' ⟶ W} (hj : BCAlong Λ g j)
    (sq : IsPullback jG g' g j) {s' : S' ⟶ W'} {s : S ⟶ W} {jS : S' ⟶ S} (hS : jS ≫ s = s' ≫ j)
    {ω' E' B' : D Λ G'} {ω E B : D Λ G} {π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B')} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)}
    (w : DerivedArrowOver jG 0 ω' ω) (e : DerivedArrowOver jG 0 E' E) (b : DerivedArrowOver jG 0 B' B) (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree)
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) (hov : T.PairingLiesOver π' π w e b) (x' : NP T g' s' π') (x : NP T g s π) :
    ∃ (w₀ : DerivedArrowOver jS 0 x'.o.B₀ x.o.B₀) (e₀ : DerivedArrowOver jS 0 x'.e.B₀ x.e.B₀) (b₀ : DerivedArrowOver jS 0 x'.b.B₀ x.b.B₀),
      w₀.IsCartesianOfDegree ∧ e₀.IsCartesianOfDegree ∧ b₀.IsCartesianOfDegree ∧ T.PairingLiesOver x'.π₀ x.π₀ w₀ e₀ b₀ := by
  have q : g' ≫ j = jG ≫ g := sq.w.symm
  have q' : s' ≫ j = jS ≫ s := hS.symm
  obtain ⟨w₁, w₀, -, hw₀, hw1, hw0⟩ := nearbyCycles_restrict_of_baseChange hj sq hS w hw hω x'.o x.o
  obtain ⟨e₁, e₀, -, he₀, he1, he0⟩ := nearbyCycles_restrict_of_baseChange hj sq hS e he hE x'.e x.e
  obtain ⟨b₁, b₀, -, hb₀, hb1, hb0⟩ := nearbyCycles_restrict_of_baseChange hj sq hS b hb hB x'.b x.b
  have o1 : π'.comp (T.tn x'.e.φ x'.b.φ) g' 0 = x'.o.φ.comp x'.π₁ g' 0 := x'.ov₁
  have o1' : π.comp (T.tn x.e.φ x.b.φ) g 0 = x.o.φ.comp x.π₁ g 0 := x.ov₁
  have o0 : x'.π₀.comp (T.tn x'.e.χ x'.b.χ) s' 0 = x'.o.χ.comp x'.π₁ s' 0 := x'.ov₀
  have o0' : x.π₀.comp (T.tn x.e.χ x.b.χ) s 0 = x.o.χ.comp x.π₁ s 0 := x.ov₀
  have hov' : π'.comp (T.tn e b) jG 0 = w.comp π jG 0 := hov
  have L1 : x'.π₁.comp (T.tn e₁ b₁) j 0 = w₁.comp x.π₁ j 0 := by
    apply (DerivedArrowOver.IsPush.bij x'.o.hφ j (jG ≫ g) q 0 0 (by omega) _).1
    simp only
    calc x'.o.φ.comp (x'.π₁.comp (T.tn e₁ b₁) j 0) (jG ≫ g) 0 q
        = (x'.o.φ.comp x'.π₁ g' 0).comp (T.tn e₁ b₁) (jG ≫ g) 0 q :=
          (DerivedArrowOver.comp_assoc (ef := g') (fg := j) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            (by simp) (by simp) q (by omega) (by omega) (by omega)).symm
      _ = (π'.comp (T.tn x'.e.φ x'.b.φ) g' 0).comp (T.tn e₁ b₁) (jG ≫ g) 0 q := by rw [o1]
      _ = π'.comp ((T.tn x'.e.φ x'.b.φ).comp (T.tn e₁ b₁) (jG ≫ g) 0 q) (jG ≫ g) 0 (by simp) :=
          DerivedArrowOver.comp_assoc (ef := g') (fg := jG ≫ g) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            (by simp) q q (by omega) (by omega) (by omega)
      _ = π'.comp (T.tn (x'.e.φ.comp e₁ (jG ≫ g) 0 q) (x'.b.φ.comp b₁ (jG ≫ g) 0 q)) (jG ≫ g) 0 (by simp) := by
          rw [T.tensorArrow_comp q (by omega : (0 : ℤ) + 0 = 0)]
      _ = π'.comp (T.tn (e.comp x.e.φ (jG ≫ g) 0) (b.comp x.b.φ (jG ≫ g) 0)) (jG ≫ g) 0 (by simp) := by
          rw [he1, hb1]
      _ = π'.comp ((T.tn e b).comp (T.tn x.e.φ x.b.φ) (jG ≫ g) 0) (jG ≫ g) 0 (by simp) := by
          rw [T.tensorArrow_comp rfl (by omega : (0 : ℤ) + 0 = 0)]
      _ = (π'.comp (T.tn e b) jG 0).comp (T.tn x.e.φ x.b.φ) (jG ≫ g) 0 :=
          (DerivedArrowOver.comp_assoc (ef := jG) (fg := jG ≫ g) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            (by simp) rfl rfl (by omega) (by omega) (by omega)).symm
      _ = (w.comp π jG 0).comp (T.tn x.e.φ x.b.φ) (jG ≫ g) 0 := by rw [hov']
      _ = w.comp (π.comp (T.tn x.e.φ x.b.φ) g 0) (jG ≫ g) 0 :=
          DerivedArrowOver.comp_assoc (ef := jG) (fg := g) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            (by simp) (by simp) rfl (by omega) (by omega) (by omega)
      _ = w.comp (x.o.φ.comp x.π₁ g 0) (jG ≫ g) 0 := by rw [o1']
      _ = (w.comp x.o.φ (jG ≫ g) 0).comp x.π₁ (jG ≫ g) 0 :=
          (DerivedArrowOver.comp_assoc (ef := jG ≫ g) (fg := g) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            rfl (by simp) (by simp) (by omega) (by omega) (by omega)).symm
      _ = (x'.o.φ.comp w₁ (jG ≫ g) 0 q).comp x.π₁ (jG ≫ g) 0 := by rw [hw1]
      _ = x'.o.φ.comp (w₁.comp x.π₁ j 0) (jG ≫ g) 0 q :=
          DerivedArrowOver.comp_assoc (ef := jG ≫ g) (fg := j) (efg := jG ≫ g) (a := 0) (b := 0) (c := 0) _ _ _
            q (by simp) (by simp) (by omega) (by omega) (by omega)
  refine ⟨w₀, e₀, b₀, hw₀, he₀, hb₀, ?_⟩
  show x'.π₀.comp (T.tn e₀ b₀) jS 0 = w₀.comp x.π₀ jS 0
  apply (DerivedArrowOver.IsCartesianOfDegree.bij (T.tensor_isCartesian _ _ x.e.hχ x.b.hχ) jS (jS ≫ s) rfl 0 0 (by omega) _).1
  simp only
  calc (x'.π₀.comp (T.tn e₀ b₀) jS 0).comp (T.tn x.e.χ x.b.χ) (jS ≫ s) 0
      = x'.π₀.comp ((T.tn e₀ b₀).comp (T.tn x.e.χ x.b.χ) (jS ≫ s) 0) (jS ≫ s) 0 (by simp) :=
        DerivedArrowOver.comp_assoc (ef := jS) (fg := jS ≫ s) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          (by simp) rfl rfl (by omega) (by omega) (by omega)
    _ = x'.π₀.comp (T.tn (e₀.comp x.e.χ (jS ≫ s) 0) (b₀.comp x.b.χ (jS ≫ s) 0)) (jS ≫ s) 0 (by simp) := by
        rw [T.tensorArrow_comp rfl (by omega : (0 : ℤ) + 0 = 0)]
    _ = x'.π₀.comp (T.tn (x'.e.χ.comp e₁ (jS ≫ s) 0 q') (x'.b.χ.comp b₁ (jS ≫ s) 0 q')) (jS ≫ s) 0 (by simp) := by
        rw [he0, hb0]
    _ = x'.π₀.comp ((T.tn x'.e.χ x'.b.χ).comp (T.tn e₁ b₁) (jS ≫ s) 0 q') (jS ≫ s) 0 (by simp) := by
        rw [T.tensorArrow_comp q' (by omega : (0 : ℤ) + 0 = 0)]
    _ = (x'.π₀.comp (T.tn x'.e.χ x'.b.χ) s' 0).comp (T.tn e₁ b₁) (jS ≫ s) 0 q' :=
        (DerivedArrowOver.comp_assoc (ef := s') (fg := jS ≫ s) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          (by simp) q' q' (by omega) (by omega) (by omega)).symm
    _ = (x'.o.χ.comp x'.π₁ s' 0).comp (T.tn e₁ b₁) (jS ≫ s) 0 q' := by rw [o0]
    _ = x'.o.χ.comp (x'.π₁.comp (T.tn e₁ b₁) j 0) (jS ≫ s) 0 q' :=
        DerivedArrowOver.comp_assoc (ef := s') (fg := j) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          (by simp) (by simp) q' (by omega) (by omega) (by omega)
    _ = x'.o.χ.comp (w₁.comp x.π₁ j 0) (jS ≫ s) 0 q' := by rw [L1]
    _ = (x'.o.χ.comp w₁ (jS ≫ s) 0 q').comp x.π₁ (jS ≫ s) 0 :=
        (DerivedArrowOver.comp_assoc (ef := jS ≫ s) (fg := j) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          q' (by simp) (by simp) (by omega) (by omega) (by omega)).symm
    _ = (w₀.comp x.o.χ (jS ≫ s) 0).comp x.π₁ (jS ≫ s) 0 := by rw [hw0]
    _ = w₀.comp (x.o.χ.comp x.π₁ s 0) (jS ≫ s) 0 :=
        DerivedArrowOver.comp_assoc (ef := jS ≫ s) (fg := s) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          rfl (by simp) (by simp) (by omega) (by omega) (by omega)
    _ = w₀.comp (x.π₀.comp (T.tn x.e.χ x.b.χ) s 0) (jS ≫ s) 0 := by rw [o0']
    _ = (w₀.comp x.π₀ jS 0).comp (T.tn x.e.χ x.b.χ) (jS ≫ s) 0 :=
        (DerivedArrowOver.comp_assoc (ef := jS) (fg := s) (efg := jS ≫ s) (a := 0) (b := 0) (c := 0) _ _ _
          (by simp) (by simp) rfl (by omega) (by omega) (by omega)).symm
end NearbyCycleEtaleRestriction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyCyclePairingPush
variable {Λ : Type} [Field Λ]
def nearbyCyclesPush {G' A W S : SmallScheme₂} {g₁ : G' ⟶ A} {s₁ : S ⟶ A} {ν : A ⟶ W} {g₂ : G' ⟶ W} (hg : g₁ ≫ ν = g₂) {B : D Λ G'}
    (y : NearbyCyclesData g₁ s₁ B) (L : D Λ W) (φν : DerivedArrowOver ν 0 y.B₁ L) (hp : φν.IsPush) (hc : (y.χ.comp φν (s₁ ≫ ν) 0).IsCartesianOfDegree) :
    NearbyCyclesData g₂ (s₁ ≫ ν) B :=
  ⟨L, y.φ.comp φν g₂ 0 hg, y.hφ.comp hp _ _, y.B₀, y.χ.comp φν (s₁ ≫ ν) 0, hc⟩
theorem push_ex (hI : IntegralMapPullbackInvariance Λ) {G' A W S : SmallScheme₂} {g₁ : G' ⟶ A} {s₁ : S ⟶ A} (ν : A ⟶ W) [IsIntegralHom ν]
    (uni : ∀ (y : GPt S) (z : Sp y.Ω ⟶ A), z ≫ ν = y.x ≫ s₁ ≫ ν → z = y.x ≫ s₁) {B : D Λ G'} (hB : Bdd B)
    (y : NearbyCyclesData g₁ s₁ B) : ∃ (L : D Λ W) (φν : DerivedArrowOver ν 0 y.B₁ L), φν.IsPush ∧ (y.χ.comp φν (s₁ ≫ ν) 0).IsCartesianOfDegree := by
  obtain ⟨a, ha⟩ := y.hφ.bdd hB
  obtain ⟨L, φν, -, hp⟩ := DerivedArrowOver.exists_push ν y.B₁ a
  refine ⟨L, φν, hp, ?_⟩
  have hint := hI ν s₁ uni φν ⟨a, ha⟩ hp
  obtain ⟨d, hd⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s₁ y.B₁).bij (𝟙 S) s₁ (by simp) 0 0 (by omega) y.B₀).2 y.χ
  simp only at hd
  have hdc : d.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp : 𝟙 S ≫ s₁ = s₁) (by omega : (0 : ℤ) + 0 = 0)
    (by rw [hd]; exact y.hχ) (DerivedArrowOver.cart_isCartesianOfDegree s₁ y.B₁)
  rw [← hd, DerivedArrowOver.comp_assoc (ef := s₁) (fg := s₁ ≫ ν) (efg := s₁ ≫ ν) (a := 0) (b := 0) (c := 0) d _ φν
    (by simp) rfl (by simp) (by omega) (by omega) (by omega)]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hdc hint _ _
def nearbyPairingPush (T : DerivedTensorData Λ) (h1 : DualityFormalProperties T) {G' A W S : SmallScheme₂} {g₁ : G' ⟶ A} {s₁ : S ⟶ A} {ν : A ⟶ W} {g₂ : G' ⟶ W}
    (hg : g₁ ≫ ν = g₂) {ω E B : D Λ G'} {π : DerivedArrowOver (𝟙 G') 0 ω (T.ten E B)} (y : NP T g₁ s₁ π)
    (Lo Le Lb : D Λ W) (φo : DerivedArrowOver ν 0 y.o.B₁ Lo) (φe : DerivedArrowOver ν 0 y.e.B₁ Le) (φb : DerivedArrowOver ν 0 y.b.B₁ Lb)
    (ho : φo.IsPush) (he : φe.IsPush) (hb : φb.IsPush) (co : (y.o.χ.comp φo (s₁ ≫ ν) 0).IsCartesianOfDegree)
    (ce : (y.e.χ.comp φe (s₁ ≫ ν) 0).IsCartesianOfDegree) (cb : (y.b.χ.comp φb (s₁ ≫ ν) 0).IsCartesianOfDegree)
    (π₁ : DerivedArrowOver (𝟙 W) 0 Lo (T.ten Le Lb)) (hov : T.PairingLiesOver y.π₁ π₁ φo φe φb) : NP T g₂ (s₁ ≫ ν) π where
  o := nearbyCyclesPush hg y.o Lo φo ho co
  e := nearbyCyclesPush hg y.e Le φe he ce
  b := nearbyCyclesPush hg y.b Lb φb hb cb
  π₁ := π₁
  ov₁ := h1.overComp₂ hg π y.π₁ π₁ y.o.φ y.e.φ y.b.φ φo φe φb y.ov₁ hov
  π₀ := y.π₀
  ov₀ := h1.overComp₂ rfl y.π₀ y.π₁ π₁ y.o.χ y.e.χ y.b.χ φo φe φb y.ov₀ hov
theorem nearbyCycles_canonicalArrow_isCartesian {G' G A W S : SmallScheme₂} {νG : G' ⟶ G} {g : G ⟶ W} {g₁ : G' ⟶ A} {ν : A ⟶ W} {s₁ : S ⟶ A}
    (hw : g₁ ≫ ν = νG ≫ g) (xo : NearbyCyclesData g (s₁ ≫ ν) (done Λ G)) (yo : NearbyCyclesData g₁ s₁ (done Λ G')) (Lo : D Λ W)
    (φo : DerivedArrowOver ν 0 yo.B₁ Lo) (ho : φo.IsPush) (co : (yo.χ.comp φo (s₁ ≫ ν) 0).IsCartesianOfDegree)
    (hpg : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ G) (done Λ W)).IsPush) (hpg₁ : (DerivedArrowOver.u g₁ : DerivedArrowOver g₁ 0 (done Λ G') (done Λ A)).IsPush)
    (κ : DerivedArrowOver (𝟙 S) 0 yo.B₀ xo.B₀) (hκ : NearbyCyclesData.Can Λ (nearbyCyclesPush hw yo Lo φo ho co) xo (DerivedArrowOver.u νG) κ) : κ.IsCartesianOfDegree := by
  obtain ⟨κ₀, h1, h2⟩ := hκ
  let κ₁ : DerivedArrowOver (𝟙 W) 0 Lo xo.B₁ := κ₀
  obtain ⟨d, hd, hdφ⟩ := NearbyCyclePairingExistence.push_uniq xo.φ _ xo.hφ hpg
  obtain ⟨Dy, hDy, hDyφ⟩ := NearbyCyclePairingExistence.push_uniq yo.φ _ yo.hφ hpg₁
  have h1' : (yo.φ.comp φo (νG ≫ g) 0 hw).comp κ₁ (νG ≫ g) 0 = (DerivedArrowOver.u νG).comp xo.φ (νG ≫ g) 0 := h1
  have key : φo.comp (κ₁.comp d (𝟙 W) 0) ν 0 = Dy.comp (DerivedArrowOver.u ν) ν 0 := by
    apply (DerivedArrowOver.IsPush.bij yo.hφ ν (νG ≫ g) hw 0 0 (by omega) (done Λ W)).1
    simp only
    rw [← DerivedArrowOver.comp_assoc (ef := νG ≫ g) (fg := ν) (efg := νG ≫ g) (a := 0) (b := 0) (c := 0) yo.φ φo _ hw (by simp)
      (by simp) (by omega) (by omega) (by omega),
      ← DerivedArrowOver.comp_assoc (ef := νG ≫ g) (fg := 𝟙 W) (efg := νG ≫ g) (a := 0) (b := 0) (c := 0) _ κ₁ d (by simp) (by simp)
      (by simp) (by omega) (by omega) (by omega), h1',
      DerivedArrowOver.comp_assoc (ef := νG ≫ g) (fg := g) (efg := νG ≫ g) (a := 0) (b := 0) (c := 0) _ xo.φ d rfl (by simp)
      (by simp) (by omega) (by omega) (by omega), hdφ,
      ← DerivedArrowOver.comp_assoc (ef := g₁) (fg := ν) (efg := νG ≫ g) (a := 0) (b := 0) (c := 0) yo.φ Dy _ (by simp) (by simp)
      hw (by omega) (by omega) (by omega), hDyφ, DerivedArrowOver.cst_comp _ rfl, DerivedArrowOver.cst_comp _ hw]
  have hc : ((yo.χ.comp φo (s₁ ≫ ν) 0).comp (κ₁.comp d (𝟙 W) 0) (s₁ ≫ ν) 0).IsCartesianOfDegree := by
    rw [DerivedArrowOver.comp_assoc (ef := s₁ ≫ ν) (fg := ν) (efg := s₁ ≫ ν) (a := 0) (b := 0) (c := 0) yo.χ φo _ rfl (by simp)
      (by simp) (by omega) (by omega) (by omega), key,
      ← DerivedArrowOver.comp_assoc (ef := s₁) (fg := ν) (efg := s₁ ≫ ν) (a := 0) (b := 0) (c := 0) yo.χ Dy _ (by simp) (by simp)
      rfl (by omega) (by omega) (by omega)]
    exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.IsCartesianOfDegree.comp yo.hχ hDy _ _) (DerivedArrowOver.cst_isCartesianOfDegree _) _ _
  have h2' : κ.comp xo.χ (s₁ ≫ ν) 0 = (yo.χ.comp φo (s₁ ≫ ν) 0).comp κ₁ (s₁ ≫ ν) 0 := h2
  refine DerivedArrowOver.IsCartesianOfDegree.of_comp (rfl : 𝟙 S ≫ (s₁ ≫ ν) = _) (by omega : (0 : ℤ) + 0 = 0) ?_ (DerivedArrowOver.IsCartesianOfDegree.comp xo.hχ hd _ _)
    (fg := 𝟙 S ≫ s₁ ≫ ν) (ψ := xo.χ.comp d (s₁ ≫ ν) 0)
  rw [← DerivedArrowOver.comp_assoc (ef := s₁ ≫ ν) (fg := s₁ ≫ ν) (efg := 𝟙 S ≫ s₁ ≫ ν) (a := 0) (b := 0) (c := 0) κ xo.χ d
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)]
  have e3 : (κ.comp xo.χ (s₁ ≫ ν) 0).comp d (𝟙 S ≫ s₁ ≫ ν) 0 (by simp) =
      ((yo.χ.comp φo (s₁ ≫ ν) 0).comp κ₁ (s₁ ≫ ν) 0).comp d (𝟙 S ≫ s₁ ≫ ν) 0 (by simp) := by rw [h2']
  rw [e3, DerivedArrowOver.comp_assoc (ef := s₁ ≫ ν) (fg := 𝟙 W) (efg := 𝟙 S ≫ s₁ ≫ ν) (a := 0) (b := 0) (c := 0) _ κ₁ d
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)]
  have e4 : (𝟙 S ≫ s₁ ≫ ν) = s₁ ≫ ν := by simp
  convert hc using 2
end NearbyCyclePairingPush
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [Field Λ]
namespace NearbyPushforwardPairingOver
theorem comp_assoc_degree_zero₂ {A B C E : SmallScheme₂} {e : A ⟶ B} {f : B ⟶ C} {g : C ⟶ E} {J : D Λ A} {K : D Λ B} {L : D Λ C} {M : D Λ E}
    (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L) (ψ : DerivedArrowOver g 0 L M) (ef : A ⟶ C) (fg : B ⟶ E) (efg : A ⟶ E) (h₁ : e ≫ f = ef)
    (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 (by rw [← h₂, ← h₃, ← h₁]; simp) :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by norm_num) (by norm_num) (by norm_num)
end NearbyPushforwardPairingOver
namespace NearbyPushforwardPairingOver
theorem push_ex {X Y : SmallScheme₂} (f : X ⟶ Y) {K : D Λ X} (hK : Bdd K) : ∃ (L : D Λ Y) (φ : DerivedArrowOver f 0 K L), φ.IsPush := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push f K a
  exact ⟨L, φ, hφ⟩
end NearbyPushforwardPairingOver
theorem NearbyCyclesData.nonempty {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) {B : D Λ G} (hB : Bdd B) : Nonempty (NearbyCyclesData g s B) := by
  obtain ⟨L, φ, hφ⟩ := NearbyPushforwardPairingOver.push_ex g hB
  exact ⟨⟨L, φ, hφ, _, DerivedArrowOver.cartesianArrow s L, DerivedArrowOver.cart_isCartesianOfDegree s L⟩⟩
def NearbyCyclesData.IsCanonicalArrow {G' G W S : SmallScheme₂} {g' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G} (x' : NearbyCyclesData g' s B')
    (x : NearbyCyclesData g s B) (ν : G' ⟶ G) (hν : ν ≫ g = g') (a : DerivedArrowOver ν 0 B' B) (κ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀) : Prop :=
  ∃ κ₁ : DerivedArrowOver (𝟙 W) 0 x'.B₁ x.B₁, x'.φ.comp κ₁ g' 0 = a.comp x.φ g' 0 hν ∧ κ.comp x.χ s 0 = x'.χ.comp κ₁ s 0
theorem NearbyCyclesData.can_iff {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G}
    (x' : NearbyCyclesData (ν ≫ g) s B') (x : NearbyCyclesData g s B) (a : DerivedArrowOver ν 0 B' B) (κ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀) :
    NearbyCyclesData.Can Λ x' x a κ ↔ NearbyCyclesData.IsCanonicalArrow x' x ν rfl a κ := Iff.rfl
theorem NearbyCyclesData.existsUnique_isCanonicalArrow {G' G W S : SmallScheme₂} {g' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G}
    (x' : NearbyCyclesData g' s B') (x : NearbyCyclesData g s B) (ν : G' ⟶ G) (hν : ν ≫ g = g') (a : DerivedArrowOver ν 0 B' B) :
    ∃! κ, NearbyCyclesData.IsCanonicalArrow x' x ν hν a κ := by
  have b₁ := x'.hφ 0 0 (by norm_num) x.B₁
  have b₂ := x.hχ.bij (𝟙 S) s (by simp) 0 0 (by norm_num) x'.B₀
  obtain ⟨κ₁, h₁⟩ := b₁.2 (a.comp x.φ g' 0 hν)
  obtain ⟨κ, hκ⟩ := b₂.2 (x'.χ.comp κ₁ s 0)
  refine ⟨κ, ⟨κ₁, h₁, hκ⟩, ?_⟩
  rintro κ' ⟨κ₁', h₁', hκ'⟩
  have e₁ : κ₁' = κ₁ := b₁.1 (h₁'.trans h₁.symm)
  subst e₁
  exact b₂.1 (hκ'.trans hκ.symm)
theorem NearbyCyclesData.can_existsUnique {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G}
    (x' : NearbyCyclesData (ν ≫ g) s B') (x : NearbyCyclesData g s B) (a : DerivedArrowOver ν 0 B' B) : ∃! κ, NearbyCyclesData.Can Λ x' x a κ :=
  NearbyCyclesData.existsUnique_isCanonicalArrow x' x ν rfl a
theorem NearbyCyclesData.isCanonicalArrow_comp {G'' G' G W S : SmallScheme₂} {g'' : G'' ⟶ W} {g' : G' ⟶ W} {g : G ⟶ W} {s : S ⟶ W}
    {B'' : D Λ G''} {B' : D Λ G'} {B : D Λ G} {x'' : NearbyCyclesData g'' s B''} {x' : NearbyCyclesData g' s B'} {x : NearbyCyclesData g s B}
    {ν' : G'' ⟶ G'} {ν : G' ⟶ G} (h' : ν' ≫ g' = g'') (h : ν ≫ g = g') {a' : DerivedArrowOver ν' 0 B'' B'} {a : DerivedArrowOver ν 0 B' B}
    {κ' κ} (c' : NearbyCyclesData.IsCanonicalArrow x'' x' ν' h' a' κ') (c : NearbyCyclesData.IsCanonicalArrow x' x ν h a κ) :
    NearbyCyclesData.IsCanonicalArrow x'' x (ν' ≫ ν) (by rw [Category.assoc, h, h']) (a'.comp a (ν' ≫ ν) 0) (κ'.comp κ (𝟙 S) 0) := by
  obtain ⟨κ₁', e₁', f₁'⟩ := c'
  obtain ⟨κ₁, e₁, f₁⟩ := c
  refine ⟨κ₁'.comp κ₁ (𝟙 W) 0, ?_, ?_⟩
  · rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ x''.φ κ₁' κ₁ g'' (𝟙 W) g'' (by simp) (by simp) (by simp), e₁',
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ a' x'.φ κ₁ g'' g' g'' h' (by simp) (by simp), e₁,
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ a' a x.φ (ν' ≫ ν) g' g'' rfl h (by rw [Category.assoc, h, h'])]
  · rw [NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ κ' κ x.χ (𝟙 S) s s (by simp) (by simp) (by simp), f₁,
      ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ κ' x'.χ κ₁ s s s (by simp) (by simp) (by simp), f₁',
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ x''.χ κ₁' κ₁ s (𝟙 W) s (by simp) (by simp) (by simp)]
theorem NearbyCyclesData.can_comp {G'' G' G W S : SmallScheme₂} {ν' : G'' ⟶ G'} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W}
    {B'' : D Λ G''} {B' : D Λ G'} {B : D Λ G} {x'' : NearbyCyclesData (ν' ≫ ν ≫ g) s B''} {x' : NearbyCyclesData (ν ≫ g) s B'} {x : NearbyCyclesData g s B}
    {a' : DerivedArrowOver ν' 0 B'' B'} {a : DerivedArrowOver ν 0 B' B} {κ' κ} (c' : NearbyCyclesData.Can Λ x'' x' a' κ') (c : NearbyCyclesData.Can Λ x' x a κ) :
    NearbyCyclesData.IsCanonicalArrow x'' x (ν' ≫ ν) (Category.assoc _ _ _) (a'.comp a (ν' ≫ ν) 0) (κ'.comp κ (𝟙 S) 0) :=
  NearbyCyclesData.isCanonicalArrow_comp rfl rfl c' c
theorem NearbyCyclesData.canV_isCartesianOfDegree_id {G W S : SmallScheme₂} {g' g : G ⟶ W} {s : S ⟶ W} {B' B : D Λ G} {x' : NearbyCyclesData g' s B'} {x : NearbyCyclesData g s B}
    (hν : 𝟙 G ≫ g = g') {a : DerivedArrowOver (𝟙 G) 0 B' B} {κ} (c : NearbyCyclesData.IsCanonicalArrow x' x (𝟙 G) hν a κ) (ha : a.IsCartesianOfDegree) : κ.IsCartesianOfDegree := by
  obtain ⟨κ₁, e₁, f₁⟩ := c
  have p₁ : (a.comp x.φ g' 0 hν).IsPush := DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha) x.hφ hν (by norm_num)
  rw [← e₁] at p₁
  have p₂ : κ₁.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree κ₁).1 (DerivedArrowOver.IsPush.of_comp (by simp) (by norm_num) p₁ x'.hφ)
  have p₃ : (x'.χ.comp κ₁ s 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp x'.hχ p₂ (by simp) (by norm_num)
  rw [← f₁] at p₃
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp (by simp) (by norm_num) p₃ x.hχ
theorem NearbyCyclesData.can_isCartesianOfDegree_id {G W S : SmallScheme₂} {g : G ⟶ W} {s : S ⟶ W} {B' B : D Λ G} {x' : NearbyCyclesData (𝟙 G ≫ g) s B'}
    {x : NearbyCyclesData g s B} {a : DerivedArrowOver (𝟙 G) 0 B' B} {κ} (c : NearbyCyclesData.Can Λ x' x a κ) (ha : a.IsCartesianOfDegree) : κ.IsCartesianOfDegree :=
  NearbyCyclesData.canV_isCartesianOfDegree_id rfl c ha
theorem NP.nonempty (T : DerivedTensorData Λ) {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) {ω E B : D Λ G} (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B))
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) : Nonempty (NP T g s π) := by
  obtain ⟨o⟩ := NearbyCyclesData.nonempty g s hω
  obtain ⟨e⟩ := NearbyCyclesData.nonempty g s hE
  obtain ⟨b⟩ := NearbyCyclesData.nonempty g s hB
  obtain ⟨π₁, h₁⟩ := (o.hφ 0 0 (by norm_num) (T.ten e.B₁ b.B₁)).2 (π.comp (T.tn e.φ b.φ) g 0)
  obtain ⟨π₀, h₀⟩ := ((T.tensor_isCartesian e.χ b.χ e.hχ b.hχ).bij (𝟙 S) s (by simp) 0 0 (by norm_num) o.B₀).2 (o.χ.comp π₁ s 0)
  exact ⟨⟨o, e, b, π₁, h₁.symm, π₀, h₀⟩⟩
section bc
variable {G G' W W' S : SmallScheme₂} {g : G ⟶ W} {g' : G' ⟶ W'} {h' : G' ⟶ G} {h : W' ⟶ W}
  (sq : IsPullback h' g' g h) (hbc : BCAlong Λ g h) {s' : S ⟶ W'} {s : S ⟶ W} (hs : s' ≫ h = s)
def NearbyCyclesData.pb {B : D Λ G} (hB : Bdd B) {B' : D Λ G'} (ψ : DerivedArrowOver h' 0 B' B) (hψ : ψ.IsCartesianOfDegree) (x : NearbyCyclesData g s B) : NearbyCyclesData g' s' B' where
  B₁ := (derivedEtalePullback Λ h).obj x.B₁
  φ := (exists_isBC sq x.φ ψ (DerivedArrowOver.cartesianArrow h x.B₁) hψ (DerivedArrowOver.cart_isCartesianOfDegree h x.B₁)).choose
  hφ := hbc _ _ _ _ (exists_isBC sq x.φ ψ (DerivedArrowOver.cartesianArrow h x.B₁) hψ (DerivedArrowOver.cart_isCartesianOfDegree h x.B₁)).choose_spec hB x.hφ
  B₀ := x.B₀
  χ := (((DerivedArrowOver.cart_isCartesianOfDegree h x.B₁).bij s' s hs 0 0 (by norm_num) x.B₀).2 x.χ).choose
  hχ := DerivedArrowOver.IsCartesianOfDegree.of_comp hs (by norm_num)
    ((((DerivedArrowOver.cart_isCartesianOfDegree h x.B₁).bij s' s hs 0 0 (by norm_num) x.B₀).2 x.χ).choose_spec ▸ x.hχ) (DerivedArrowOver.cart_isCartesianOfDegree h x.B₁)
theorem NearbyCyclesData.pb_B_zero_eq {B : D Λ G} (hB : Bdd B) {B' : D Λ G'} (ψ : DerivedArrowOver h' 0 B' B) (hψ : ψ.IsCartesianOfDegree) (x : NearbyCyclesData g s B) :
    (NearbyCyclesData.pb sq hbc hs hB ψ hψ x).B₀ = x.B₀ := rfl
theorem NearbyCyclesData.isBC_pb_phi {B : D Λ G} (hB : Bdd B) {B' : D Λ G'} (ψ : DerivedArrowOver h' 0 B' B) (hψ : ψ.IsCartesianOfDegree) (x : NearbyCyclesData g s B) :
    IsBC (NearbyCyclesData.pb sq hbc hs hB ψ hψ x).φ x.φ ψ (DerivedArrowOver.cartesianArrow h x.B₁) :=
  (exists_isBC sq x.φ ψ (DerivedArrowOver.cartesianArrow h x.B₁) hψ (DerivedArrowOver.cart_isCartesianOfDegree h x.B₁)).choose_spec
theorem NearbyCyclesData.pb_chi_comp_cart {B : D Λ G} (hB : Bdd B) {B' : D Λ G'} (ψ : DerivedArrowOver h' 0 B' B) (hψ : ψ.IsCartesianOfDegree) (x : NearbyCyclesData g s B) :
    (NearbyCyclesData.pb sq hbc hs hB ψ hψ x).χ.comp (DerivedArrowOver.cartesianArrow h x.B₁) s 0 hs = x.χ :=
  (((DerivedArrowOver.cart_isCartesianOfDegree h x.B₁).bij s' s hs 0 0 (by norm_num) x.B₀).2 x.χ).choose_spec
include sq hbc hs in
theorem NearbyCyclesData.exists_nearbyCycles_baseChange {B : D Λ G} (hB : Bdd B) {B' : D Λ G'} (ψ : DerivedArrowOver h' 0 B' B) (hψ : ψ.IsCartesianOfDegree) (x : NearbyCyclesData g s B) :
    ∃ y : NearbyCyclesData g' s' B', y.B₀ = x.B₀ := ⟨NearbyCyclesData.pb sq hbc hs hB ψ hψ x, rfl⟩
end bc
namespace NearbyPushforwardPairingOver
variable {G G' W W' S : SmallScheme₂} {g : G ⟶ W} {g' : G' ⟶ W'} {h' : G' ⟶ G} {h : W' ⟶ W} (T : DerivedTensorData Λ)
theorem key (sq : IsPullback h' g' g h) {ω E B : D Λ G} {ω' E' B' : D Λ G'} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)}
    {π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B')} {w : DerivedArrowOver h' 0 ω' ω} {e : DerivedArrowOver h' 0 E' E} {b : DerivedArrowOver h' 0 B' B}
    (hov : T.PairingLiesOver π' π w e b) {oB eB bB : D Λ W} {oφ : DerivedArrowOver g 0 ω oB} {eφ : DerivedArrowOver g 0 E eB} {bφ : DerivedArrowOver g 0 B bB}
    {π₁ : DerivedArrowOver (𝟙 W) 0 oB (T.ten eB bB)} (ov₁ : T.PairingLiesOver π π₁ oφ eφ bφ)
    {oB' eB' bB' : D Λ W'} {oφ' : DerivedArrowOver g' 0 ω' oB'} (hoφ' : oφ'.IsPush) {eφ' : DerivedArrowOver g' 0 E' eB'} {bφ' : DerivedArrowOver g' 0 B' bB'}
    {co : DerivedArrowOver h 0 oB' oB} {ce : DerivedArrowOver h 0 eB' eB} {cb : DerivedArrowOver h 0 bB' bB}
    (wo : oφ'.comp co (h' ≫ g) 0 sq.w.symm = w.comp oφ (h' ≫ g) 0)
    (we : eφ'.comp ce (h' ≫ g) 0 sq.w.symm = e.comp eφ (h' ≫ g) 0)
    (wb : bφ'.comp cb (h' ≫ g) 0 sq.w.symm = b.comp bφ (h' ≫ g) 0)
    {π₁' : DerivedArrowOver (𝟙 W') 0 oB' (T.ten eB' bB')} (ov₁' : T.PairingLiesOver π' π₁' oφ' eφ' bφ') :
    π₁'.comp (T.tn ce cb) h 0 = co.comp π₁ h 0 := by
  have hov : π'.comp (T.tn e b) h' 0 = w.comp π h' 0 := hov
  have ov₁ : π.comp (T.tn eφ bφ) g 0 = oφ.comp π₁ g 0 := ov₁
  have ov₁' : π'.comp (T.tn eφ' bφ') g' 0 = oφ'.comp π₁' g' 0 := ov₁'
  apply (hoφ'.bij h (h' ≫ g) sq.w.symm 0 0 (by norm_num) _).1
  show oφ'.comp (π₁'.comp (T.tn ce cb) h 0) (h' ≫ g) 0 sq.w.symm = oφ'.comp (co.comp π₁ h 0) (h' ≫ g) 0 sq.w.symm
  rw [← comp_assoc_degree_zero₂ oφ' π₁' (T.tn ce cb) g' h (h' ≫ g) (by simp) (by simp) sq.w.symm, ← ov₁',
    comp_assoc_degree_zero₂ π' (T.tn eφ' bφ') (T.tn ce cb) g' (h' ≫ g) (h' ≫ g) (by simp) sq.w.symm sq.w.symm,
    ← T.tensorArrow_comp sq.w.symm (by norm_num), we, wb, T.tensorArrow_comp rfl (by norm_num),
    ← comp_assoc_degree_zero₂ π' (T.tn e b) (T.tn eφ bφ) h' (h' ≫ g) (h' ≫ g) (by simp) rfl (by simp), hov,
    comp_assoc_degree_zero₂ w π (T.tn eφ bφ) h' g (h' ≫ g) (by simp) (by simp) (by simp), ov₁,
    ← comp_assoc_degree_zero₂ w oφ π₁ (h' ≫ g) g (h' ≫ g) rfl (by simp) (by simp), ← wo,
    comp_assoc_degree_zero₂ oφ' co π₁ (h' ≫ g) h (h' ≫ g) sq.w.symm (by simp) (by simp)]
theorem ov0 {s' : S ⟶ W'} {s : S ⟶ W} (hs : s' ≫ h = s) {oB₀ eB₀ bB₀ : D Λ S} {π₀ : DerivedArrowOver (𝟙 S) 0 oB₀ (T.ten eB₀ bB₀)}
    {oB eB bB : D Λ W} {oχ : DerivedArrowOver s 0 oB₀ oB} {eχ : DerivedArrowOver s 0 eB₀ eB} {bχ : DerivedArrowOver s 0 bB₀ bB} {π₁ : DerivedArrowOver (𝟙 W) 0 oB (T.ten eB bB)}
    (ov₀ : T.PairingLiesOver π₀ π₁ oχ eχ bχ) {oB' eB' bB' : D Λ W'} {oχ' : DerivedArrowOver s' 0 oB₀ oB'} {eχ' : DerivedArrowOver s' 0 eB₀ eB'}
    {bχ' : DerivedArrowOver s' 0 bB₀ bB'} {co : DerivedArrowOver h 0 oB' oB} {ce : DerivedArrowOver h 0 eB' eB} {cb : DerivedArrowOver h 0 bB' bB} (hce : ce.IsCartesianOfDegree)
    (hcb : cb.IsCartesianOfDegree) (wo : oχ'.comp co s 0 hs = oχ) (we : eχ'.comp ce s 0 hs = eχ) (wb : bχ'.comp cb s 0 hs = bχ)
    {π₁' : DerivedArrowOver (𝟙 W') 0 oB' (T.ten eB' bB')} (k : π₁'.comp (T.tn ce cb) h 0 = co.comp π₁ h 0) :
    T.PairingLiesOver π₀ π₁' oχ' eχ' bχ' := by
  have ov₀ : π₀.comp (T.tn eχ bχ) s 0 = oχ.comp π₁ s 0 := ov₀
  show π₀.comp (T.tn eχ' bχ') s' 0 = oχ'.comp π₁' s' 0
  apply ((T.tensor_isCartesian ce cb hce hcb).bij s' s hs 0 0 (by norm_num) _).1
  show (π₀.comp (T.tn eχ' bχ') s' 0).comp (T.tn ce cb) s 0 hs = (oχ'.comp π₁' s' 0).comp (T.tn ce cb) s 0 hs
  rw [comp_assoc_degree_zero₂ π₀ (T.tn eχ' bχ') (T.tn ce cb) s' s s (by simp) hs hs, ← T.tensorArrow_comp hs (by norm_num), we, wb, ov₀,
    comp_assoc_degree_zero₂ oχ' π₁' (T.tn ce cb) s' h s (by simp) (by simp) hs, k,
    ← comp_assoc_degree_zero₂ oχ' co π₁ s h s hs (by simp) (by simp), wo]
end NearbyPushforwardPairingOver
section npb
variable {G G' W W' S : SmallScheme₂} {g : G ⟶ W} {g' : G' ⟶ W'} {h' : G' ⟶ G} {h : W' ⟶ W}
def NP.baseChangePairingLevelOne (sq : IsPullback h' g' g h) (hbc : BCAlong Λ g h) {s' : S ⟶ W'} {s : S ⟶ W} (hs : s' ≫ h = s)
    (T : DerivedTensorData Λ) {ω E B : D Λ G} {ω' E' B' : D Λ G'} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)} (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) {w : DerivedArrowOver h' 0 ω' ω} {e : DerivedArrowOver h' 0 E' E} {b : DerivedArrowOver h' 0 B' B}
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (x : NP T g s π) :
    DerivedArrowOver (𝟙 W') 0 (NearbyCyclesData.pb sq hbc hs hω w hw x.o).B₁ (T.ten (NearbyCyclesData.pb sq hbc hs hE e he x.e).B₁ (NearbyCyclesData.pb sq hbc hs hB b hb x.b).B₁) :=
  ((NearbyCyclesData.pb sq hbc hs hω w hw x.o).hφ 0 0 (by norm_num) _ |>.2
    (π'.comp (T.tn (NearbyCyclesData.pb sq hbc hs hE e he x.e).φ (NearbyCyclesData.pb sq hbc hs hB b hb x.b).φ) g' 0)).choose
theorem NP.ov_pb_pi_one (sq : IsPullback h' g' g h) (hbc : BCAlong Λ g h) {s' : S ⟶ W'} {s : S ⟶ W} (hs : s' ≫ h = s)
    (T : DerivedTensorData Λ) {ω E B : D Λ G} {ω' E' B' : D Λ G'} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)} (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) {w : DerivedArrowOver h' 0 ω' ω} {e : DerivedArrowOver h' 0 E' E} {b : DerivedArrowOver h' 0 B' B}
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (x : NP T g s π) :
    T.PairingLiesOver π' (NP.baseChangePairingLevelOne sq hbc hs T π' hω hE hB hw he hb x) (NearbyCyclesData.pb sq hbc hs hω w hw x.o).φ
      (NearbyCyclesData.pb sq hbc hs hE e he x.e).φ (NearbyCyclesData.pb sq hbc hs hB b hb x.b).φ :=
  ((NearbyCyclesData.pb sq hbc hs hω w hw x.o).hφ 0 0 (by norm_num) _ |>.2
    (π'.comp (T.tn (NearbyCyclesData.pb sq hbc hs hE e he x.e).φ (NearbyCyclesData.pb sq hbc hs hB b hb x.b).φ) g' 0)).choose_spec.symm
def NP.pb (sq : IsPullback h' g' g h) (hbc : BCAlong Λ g h) {s' : S ⟶ W'} {s : S ⟶ W} (hs : s' ≫ h = s)
    (T : DerivedTensorData Λ) {ω E B : D Λ G} {ω' E' B' : D Λ G'} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)} (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) {w : DerivedArrowOver h' 0 ω' ω} {e : DerivedArrowOver h' 0 E' E} {b : DerivedArrowOver h' 0 B' B}
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hov : T.PairingLiesOver π' π w e b) (x : NP T g s π) : NP T g' s' π' where
  o := NearbyCyclesData.pb sq hbc hs hω w hw x.o
  e := NearbyCyclesData.pb sq hbc hs hE e he x.e
  b := NearbyCyclesData.pb sq hbc hs hB b hb x.b
  π₁ := NP.baseChangePairingLevelOne sq hbc hs T π' hω hE hB hw he hb x
  ov₁ := NP.ov_pb_pi_one sq hbc hs T π' hω hE hB hw he hb x
  π₀ := x.π₀
  ov₀ := NearbyPushforwardPairingOver.ov0 T hs x.ov₀ (DerivedArrowOver.cart_isCartesianOfDegree h x.e.B₁) (DerivedArrowOver.cart_isCartesianOfDegree h x.b.B₁) (NearbyCyclesData.pb_chi_comp_cart sq hbc hs hω w hw x.o)
    (NearbyCyclesData.pb_chi_comp_cart sq hbc hs hE e he x.e) (NearbyCyclesData.pb_chi_comp_cart sq hbc hs hB b hb x.b)
    (NearbyPushforwardPairingOver.key T sq hov x.ov₁ (NearbyCyclesData.pb sq hbc hs hω w hw x.o).hφ (NearbyCyclesData.isBC_pb_phi sq hbc hs hω w hw x.o).w
      (NearbyCyclesData.isBC_pb_phi sq hbc hs hE e he x.e).w (NearbyCyclesData.isBC_pb_phi sq hbc hs hB b hb x.b).w (NP.ov_pb_pi_one sq hbc hs T π' hω hE hB hw he hb x))
theorem NP.pb_pi_zero_eq (sq : IsPullback h' g' g h) (hbc : BCAlong Λ g h) {s' : S ⟶ W'} {s : S ⟶ W} (hs : s' ≫ h = s)
    (T : DerivedTensorData Λ) {ω E B : D Λ G} {ω' E' B' : D Λ G'} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)} (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) {w : DerivedArrowOver h' 0 ω' ω} {e : DerivedArrowOver h' 0 E' E} {b : DerivedArrowOver h' 0 B' B}
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hov : T.PairingLiesOver π' π w e b) (x : NP T g s π) :
    (NP.pb sq hbc hs T π' hω hE hB hw he hb hov x).π₀ = x.π₀ := rfl
theorem NP.exists_nearbyPairing_baseChange (sq : IsPullback h' g' g h) (hbc : BCAlong Λ g h) {s' : S ⟶ W'} {s : S ⟶ W} (hs : s' ≫ h = s)
    (T : DerivedTensorData Λ) {ω E B : D Λ G} {ω' E' B' : D Λ G'} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)} (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (hω : Bdd ω) (hE : Bdd E) (hB : Bdd B) {w : DerivedArrowOver h' 0 ω' ω} {e : DerivedArrowOver h' 0 E' E} {b : DerivedArrowOver h' 0 B' B}
    (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hov : T.PairingLiesOver π' π w e b) (x : NP T g s π) :
    ∃ (y : NP T g' s' π') (_ : y.o.B₀ = x.o.B₀) (_ : y.e.B₀ = x.e.B₀) (_ : y.b.B₀ = x.b.B₀),
      HEq y.π₀ x.π₀ := ⟨NP.pb sq hbc hs T π' hω hE hB hw he hb hov x, rfl, rfl, rfl, HEq.rfl⟩
end npb
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace AffineClosedFibres

theorem noeth_of_isAff {κ : Type} [Field κ] {B : SmallScheme₂} {b : B ⟶ Sp κ} {N : ℕ} {s : Fin N → Γ(B, ⊤)}
    (h : IsAff b s) : IsNoetherian B ∧ IsQuasiCompactSeparated B := by
  obtain ⟨φ, hφ⟩ := IsAff.iso (isAff_spec κ (Fin N)) h
  have : IsAffine B := IsAffine.of_isIso φ
  exact ⟨{ toIsLocallyNoetherian := isLocallyNoetherian_of_isOpenImmersion φ }, IsQuasiCompactSeparated.of_isAffine⟩

variable {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]

def fibOf {A : SmallScheme₂} (fA : A ⟶ Sp O) : Fib O K fA where
  G := pullback fA (specMapOfRingHom₂ (algebraMap O K))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sqG := IsPullback.of_hasPullback _ _
  S := pullback fA (specMapOfRingHom₂ (IsLocalRing.residue O))
  i := pullback.fst _ _
  fS := pullback.snd _ _
  sqS := IsPullback.of_hasPullback _ _

variable {X A : SmallScheme₂} {f : X ⟶ Sp O} {fA : A ⟶ Sp O} (Φ : Fib O K f) (ν : X ⟶ A) (h : ν ≫ fA = f)

def nuK : Φ.G ⟶ (fibOf (K := K) fA).G := pullback.lift (Φ.g ≫ ν) Φ.fG (by rw [Category.assoc, h, Φ.sqG.w])
def nuS : Φ.S ⟶ (fibOf (K := K) fA).S := pullback.lift (Φ.i ≫ ν) Φ.fS (by rw [Category.assoc, h, Φ.sqS.w])

theorem sqK : IsPullback Φ.g (nuK Φ ν h) ν (fibOf (K := K) fA).g := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (fibOf (K := K) fA).sqG
  have e1 : nuK Φ ν h ≫ (fibOf (K := K) fA).fG = Φ.fG := pullback.lift_snd _ _ _
  rw [e1, h]
  exact Φ.sqG

theorem sqS : IsPullback Φ.i (nuS Φ ν h) ν (fibOf (K := K) fA).i := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (fibOf (K := K) fA).sqS
  have e1 : nuS Φ ν h ≫ (fibOf (K := K) fA).fS = Φ.fS := pullback.lift_snd _ _ _
  rw [e1, h]
  exact Φ.sqS

theorem wK : nuK Φ ν h ≫ (fibOf (K := K) fA).g = Φ.g ≫ ν := pullback.lift_fst _ _ _
theorem wS : nuS Φ ν h ≫ (fibOf (K := K) fA).i = Φ.i ≫ ν := pullback.lift_fst _ _ _

theorem closedK [IsClosedImmersion ν] : IsClosedImmersion (nuK Φ ν h) :=
  MorphismProperty.of_isPullback (sqK Φ ν h) ‹_›
theorem closedS [IsClosedImmersion ν] : IsClosedImmersion (nuS Φ ν h) :=
  MorphismProperty.of_isPullback (sqS Φ ν h) ‹_›

end AffineClosedFibres
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyConstantConstructible
open EmbeddingExistence₂ AffineClosedFibres

variable {Λ : Type} [Field Λ] {l : ℕ}

theorem constructible_nearbyCycles_of_isAffine (hC : NearbyCyclesConstructible Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hv : PreValuationRing O) (hnf : ¬ IsField O) {X : SmallScheme₂} [IsAffine X] (f : X ⟶ Sp O)
    [LocallyOfFiniteType f] (Φ : Fib O K f) {B : D Λ Φ.G} (x : NearbyCyclesData Φ.g Φ.i B) (hB : IsConstructibleComplex B) : IsConstructibleComplex x.B₀ := by
  obtain ⟨N, ν, hν, hνf⟩ := exists_emb f
  have hAff := isAff_spec O (Fin N)
  let ΦA : Fib O K (specMapOfRingHom₂ (algebraMap O (MvPolynomial (Fin N) O))) := fibOf _
  have := closedK Φ ν hνf
  have := closedS Φ ν hνf
  obtain ⟨hnG, hqG⟩ := noeth_of_isAff (hAff.bc ΦA.sqG)
  obtain ⟨hnS, hqS⟩ := noeth_of_isAff (hAff.bc ΦA.sqS)
  obtain ⟨P, φK, hφK, -, -⟩ := exists_push_integral (nuK Φ ν hνf) B
  have hP : IsConstructibleComplex P := ((pushFin Λ _).2 φK hφK).1 hB
  obtain ⟨Q, ψ, hψ, -, -⟩ := exists_push_integral ν x.B₁
  obtain ⟨φA, hφA⟩ := (hφK.bij ΦA.g (Φ.g ≫ ν) (wK Φ ν hνf) 0 0 (by simp) Q).2 (x.φ.comp ψ (Φ.g ≫ ν) 0)
  have hφA' : φA.IsPush := by
    refine DerivedArrowOver.IsPush.of_comp (wK Φ ν hνf) (add_zero (0:ℤ)) ?_ hφK
    change (φK.comp φA (Φ.g ≫ ν) 0 (wK Φ ν hνf) (add_zero (0:ℤ))).IsPush
    have e : φK.comp φA (Φ.g ≫ ν) 0 (wK Φ ν hνf) (add_zero (0:ℤ)) = x.φ.comp ψ (Φ.g ≫ ν) 0 := hφA
    rw [e]
    exact x.hφ.comp hψ _ _
  let xA : NearbyCyclesData ΦA.g ΦA.i P := ⟨Q, φA, hφA', (derivedEtalePullback Λ ΦA.i).obj Q, DerivedArrowOver.cartesianArrow ΦA.i Q, DerivedArrowOver.cart_isCartesianOfDegree _ _⟩
  have hQ : IsConstructibleComplex ((derivedEtalePullback Λ ΦA.i).obj Q) := hC N O K hl hv hnf _ _ hAff ΦA P xA hP
  obtain ⟨φ', hbc⟩ := exists_isBC (sqS Φ ν hνf) ψ x.χ (DerivedArrowOver.cartesianArrow ΦA.i Q) x.hχ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hBd : Bdd B := by obtain ⟨⟨a, -, ha, -⟩, -⟩ := hB; exact ⟨a, ha⟩
  have hφ' : φ'.IsPush := baseChangeAlong_integral ν ΦA.i φ' ψ x.χ (DerivedArrowOver.cartesianArrow ΦA.i Q) hbc (x.hφ.bdd hBd) hψ
  exact ((pushFin Λ _).2 φ' hφ').2 hQ

theorem affine_G {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {X : SmallScheme₂} [IsAffine X]
    {f : X ⟶ Sp O} (Φ : Fib O K f) : IsAffine Φ.G := by
  have : IsAffineHom Φ.g := MorphismProperty.of_isPullback Φ.sqG.flip inferInstance
  exact isAffine_of_isAffineHom Φ.g

theorem cons_done {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {X : SmallScheme₂} [IsAffine X]
    {f : X ⟶ Sp O} (Φ : Fib O K f) : IsConstructibleComplex (done Λ Φ.G) := by
  have := affine_G Φ
  exact (cd Λ).done Φ.G

theorem cons_two (hC : NearbyCyclesConstructible Λ l) (T : DerivedTensorData Λ) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) (hv : PreValuationRing O) (hnf : ¬ IsField O) {X : SmallScheme₂} [IsAffine X]
    (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f) (x : NP T Φ.g Φ.i (T.un (done Λ Φ.G))) :
    IsConstructibleComplex x.b.B₀ ∧ IsConstructibleComplex x.e.B₀ :=
  ⟨constructible_nearbyCycles_of_isAffine hC hl hv hnf f Φ x.b (cons_done Φ), constructible_nearbyCycles_of_isAffine hC hl hv hnf f Φ x.e (cons_done Φ)⟩

end NearbyConstantConstructible
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyCyclePushforward

variable {Λ : Type} [Field Λ] {G GA W WA S SA : SmallScheme₂} {νK : G ⟶ GA} {ν : W ⟶ WA} {νs : S ⟶ SA} {g : G ⟶ W}
  {gA : GA ⟶ WA} {i : S ⟶ W} {iA : SA ⟶ WA}

theorem exists_nearbyCycles_pushforward (wK : νK ≫ gA = g ≫ ν) (sqS : IsPullback i νs ν iA) [IsIntegralHom ν] {K : D Λ G} (x : NearbyCyclesData g i K)
    {P : D Λ GA} (φ : DerivedArrowOver νK 0 K P) (hφ : φ.IsPush) (hK : Bdd K) :
    ∃ (y : NearbyCyclesData gA iA P) (ψ : DerivedArrowOver ν 0 x.B₁ y.B₁) (ρ : DerivedArrowOver νs 0 x.B₀ y.B₀), ψ.IsPush ∧ ρ.IsPush ∧
      φ.comp y.φ (g ≫ ν) 0 wK = x.φ.comp ψ (g ≫ ν) 0 ∧ IsBC ρ ψ x.χ y.χ := by
  obtain ⟨Q, ψ, hψ, -, -⟩ := exists_push_integral ν x.B₁
  obtain ⟨φA, hφA⟩ := (hφ.bij gA (g ≫ ν) wK 0 0 (by simp) Q).2 (x.φ.comp ψ (g ≫ ν) 0)
  have e : φ.comp φA (g ≫ ν) 0 wK (add_zero (0:ℤ)) = x.φ.comp ψ (g ≫ ν) 0 := hφA
  have hφA' : φA.IsPush := by
    refine DerivedArrowOver.IsPush.of_comp wK (add_zero (0:ℤ)) ?_ hφ
    rw [e]
    exact x.hφ.comp hψ _ _
  obtain ⟨ρ, hbc⟩ := exists_isBC sqS ψ x.χ (DerivedArrowOver.cartesianArrow iA Q) x.hχ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hρ : ρ.IsPush := baseChangeAlong_integral ν iA ρ ψ x.χ (DerivedArrowOver.cartesianArrow iA Q) hbc (x.hφ.bdd hK) hψ
  exact ⟨⟨Q, φA, hφA', (derivedEtalePullback Λ iA).obj Q, DerivedArrowOver.cartesianArrow iA Q, DerivedArrowOver.cart_isCartesianOfDegree _ _⟩, ψ, ρ, hψ, hρ, e, hbc⟩

end NearbyCyclePushforward
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyPairingCompatibility
open NearbyCyclePushforward NearbyPushforwardPairingOver

variable {Λ : Type} [Field Λ] {G GA W WA S SA : SmallScheme₂} {νK : G ⟶ GA} {ν : W ⟶ WA} {νs : S ⟶ SA} {g : G ⟶ W}
  {gA : GA ⟶ WA} {i : S ⟶ W} {iA : SA ⟶ WA}

theorem key₁ (T : DerivedTensorData Λ) (wK : νK ≫ gA = g ≫ ν) {ω' E' B' : D Λ G} {π' : DerivedArrowOver (𝟙 G) 0 ω' (T.ten E' B')}
    {oB eB bB : D Λ W} {oφ : DerivedArrowOver g 0 ω' oB} {eφ : DerivedArrowOver g 0 E' eB} {bφ : DerivedArrowOver g 0 B' bB}
    {π₁ : DerivedArrowOver (𝟙 W) 0 oB (T.ten eB bB)} (ov₁ : T.PairingLiesOver π' π₁ oφ eφ bφ)
    {Po Pe Pb : D Λ GA} {φo : DerivedArrowOver νK 0 ω' Po} (hφo : φo.IsPush) {φe : DerivedArrowOver νK 0 E' Pe} {φb : DerivedArrowOver νK 0 B' Pb}
    {Qo Qe Qb : D Λ WA} {ψo : DerivedArrowOver ν 0 oB Qo} {ψe : DerivedArrowOver ν 0 eB Qe} {ψb : DerivedArrowOver ν 0 bB Qb}
    {φAo : DerivedArrowOver gA 0 Po Qo} {φAe : DerivedArrowOver gA 0 Pe Qe} {φAb : DerivedArrowOver gA 0 Pb Qb}
    (eo : φo.comp φAo (g ≫ ν) 0 wK = oφ.comp ψo (g ≫ ν) 0) (ee : φe.comp φAe (g ≫ ν) 0 wK = eφ.comp ψe (g ≫ ν) 0)
    (eb : φb.comp φAb (g ≫ ν) 0 wK = bφ.comp ψb (g ≫ ν) 0)
    {πQ : DerivedArrowOver (𝟙 WA) 0 Qo (T.ten Qe Qb)} (hπQ : ψo.comp πQ ν 0 = π₁.comp (T.tn ψe ψb) ν 0)
    {u : DerivedArrowOver (𝟙 GA) 0 Po (T.ten Pe Pb)} (hu : φo.comp u νK 0 = π'.comp (T.tn φe φb) νK 0) :
    u.comp (T.tn φAe φAb) gA 0 = φAo.comp πQ gA 0 := by
  apply (hφo.bij gA (g ≫ ν) wK 0 0 (by simp) _).1
  beta_reduce
  rw [← comp_assoc_degree_zero₂ φo u (T.tn φAe φAb) νK gA (g ≫ ν) (by simp) (by simp) wK, hu,
    comp_assoc_degree_zero₂ π' (T.tn φe φb) (T.tn φAe φAb) νK (g ≫ ν) (g ≫ ν) (by simp) wK wK,
    ← T.tensorArrow_comp wK (add_zero 0), ee, eb, T.tensorArrow_comp rfl (add_zero 0),
    ← comp_assoc_degree_zero₂ π' (T.tn eφ bφ) (T.tn ψe ψb) g (g ≫ ν) (g ≫ ν) (by simp) rfl (by simp), ov₁,
    comp_assoc_degree_zero₂ oφ π₁ (T.tn ψe ψb) g ν (g ≫ ν) (by simp) (by simp) rfl, ← hπQ,
    ← comp_assoc_degree_zero₂ oφ ψo πQ (g ≫ ν) ν (g ≫ ν) rfl (by simp) (by simp), ← eo,
    comp_assoc_degree_zero₂ φo φAo πQ (g ≫ ν) gA (g ≫ ν) wK (by simp) (by simp)]

theorem key₂ (T : DerivedTensorData Λ) (sqS : IsPullback i νs ν iA) {oB eB bB : D Λ W} {π₁ : DerivedArrowOver (𝟙 W) 0 oB (T.ten eB bB)}
    {oB₀ eB₀ bB₀ : D Λ S} {oχ : DerivedArrowOver i 0 oB₀ oB} {eχ : DerivedArrowOver i 0 eB₀ eB} {bχ : DerivedArrowOver i 0 bB₀ bB}
    {π₀ : DerivedArrowOver (𝟙 S) 0 oB₀ (T.ten eB₀ bB₀)} (ov₀ : T.PairingLiesOver π₀ π₁ oχ eχ bχ)
    {Qo Qe Qb : D Λ WA} {ψo : DerivedArrowOver ν 0 oB Qo} {ψe : DerivedArrowOver ν 0 eB Qe} {ψb : DerivedArrowOver ν 0 bB Qb}
    {πQ : DerivedArrowOver (𝟙 WA) 0 Qo (T.ten Qe Qb)} (hπQ : ψo.comp πQ ν 0 = π₁.comp (T.tn ψe ψb) ν 0)
    {Ro Re Rb : D Λ SA} {co : DerivedArrowOver iA 0 Ro Qo} {ce : DerivedArrowOver iA 0 Re Qe} {cb : DerivedArrowOver iA 0 Rb Qb}
    {ρo : DerivedArrowOver νs 0 oB₀ Ro} {ρe : DerivedArrowOver νs 0 eB₀ Re} {ρb : DerivedArrowOver νs 0 bB₀ Rb}
    (bco : IsBC ρo ψo oχ co) (bce : IsBC ρe ψe eχ ce) (bcb : IsBC ρb ψb bχ cb)
    {u₀ : DerivedArrowOver (𝟙 SA) 0 Ro (T.ten Re Rb)} (hu₀ : u₀.comp (T.tn ce cb) iA 0 = co.comp πQ iA 0) :
    ρo.comp u₀ νs 0 = π₀.comp (T.tn ρe ρb) νs 0 := by
  apply ((T.tensor_isCartesian ce cb bce.c₂ bcb.c₂).bij νs (i ≫ ν) sqS.w.symm 0 0 (by simp) _).1
  beta_reduce
  have we := bce.w
  have wb := bcb.w
  rw [comp_assoc_degree_zero₂ ρo u₀ (T.tn ce cb) νs iA (i ≫ ν) (by simp) (by simp) sqS.w.symm, hu₀,
    ← comp_assoc_degree_zero₂ ρo co πQ (i ≫ ν) iA (i ≫ ν) sqS.w.symm (by simp) (by simp)]
  rw [bco.w, comp_assoc_degree_zero₂ oχ ψo πQ (i ≫ ν) ν (i ≫ ν) rfl (by simp) (by simp), hπQ,
    ← comp_assoc_degree_zero₂ oχ π₁ (T.tn ψe ψb) i ν (i ≫ ν) (by simp) (by simp) rfl, ← ov₀,
    comp_assoc_degree_zero₂ π₀ (T.tn eχ bχ) (T.tn ψe ψb) i (i ≫ ν) (i ≫ ν) (by simp) rfl (by simp),
    ← T.tensorArrow_comp rfl (add_zero 0), ← we, ← wb, T.tensorArrow_comp sqS.w.symm (add_zero 0),
    ← comp_assoc_degree_zero₂ π₀ (T.tn ρe ρb) (T.tn ce cb) νs (i ≫ ν) (i ≫ ν) (by simp) sqS.w.symm sqS.w.symm]

end NearbyPairingCompatibility
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyPairingDirectImage
open NearbyCyclePushforward NearbyPairingCompatibility NearbyPushforwardPairingOver

variable {Λ : Type} [Field Λ] {G GA W WA S SA : SmallScheme₂} {νK : G ⟶ GA} {ν : W ⟶ WA} {νs : S ⟶ SA} {g : G ⟶ W}
  {gA : GA ⟶ WA} {i : S ⟶ W} {iA : SA ⟶ WA}

theorem exists_nearbyPairing_pushforward (T : DerivedTensorData Λ) (wK : νK ≫ gA = g ≫ ν) (sqS : IsPullback i νs ν iA) [IsIntegralHom ν]
    {ω' E' B' : D Λ G} {π' : DerivedArrowOver (𝟙 G) 0 ω' (T.ten E' B')} (x' : NP T g i π') (hω' : Bdd ω') (hE' : Bdd E')
    (hB' : Bdd B') {Po Pe Pb : D Λ GA} {φo : DerivedArrowOver νK 0 ω' Po} {φe : DerivedArrowOver νK 0 E' Pe} {φb : DerivedArrowOver νK 0 B' Pb}
    (hφo : φo.IsPush) (hφe : φe.IsPush) (hφb : φb.IsPush) {ωA : D Λ GA} (hωA : Bdd ωA) {τ : DerivedArrowOver (𝟙 GA) 0 ωA Po}
    {π : DerivedArrowOver (𝟙 GA) 0 ωA (T.ten Pe Pb)} (hDn : T.IsDirectImagePairing φo τ π' π φe φb) :
    ∃ (y : NP T gA iA π) (R : D Λ SA) (ρo : DerivedArrowOver νs 0 x'.o.B₀ R) (τ₀ : DerivedArrowOver (𝟙 SA) 0 y.o.B₀ R)
      (ρe : DerivedArrowOver νs 0 x'.e.B₀ y.e.B₀) (ρb : DerivedArrowOver νs 0 x'.b.B₀ y.b.B₀),
      ρo.IsPush ∧ ρe.IsPush ∧ ρb.IsPush ∧ T.IsDirectImagePairing ρo τ₀ x'.π₀ y.π₀ ρe ρb := by
  obtain ⟨yo', ψo, ρo, hψo, hρo, eo, bco⟩ := exists_nearbyCycles_pushforward wK sqS x'.o φo hφo hω'
  obtain ⟨ye, ψe, ρe, hψe, hρe, ee, bce⟩ := exists_nearbyCycles_pushforward wK sqS x'.e φe hφe hE'
  obtain ⟨yb, ψb, ρb, hψb, hρb, eb, bcb⟩ := exists_nearbyCycles_pushforward wK sqS x'.b φb hφb hB'
  obtain ⟨yo⟩ := NearbyCyclesData.nonempty gA iA hωA
  obtain ⟨πQ, hπQ⟩ := (hψo.bij (𝟙 WA) ν (by simp) 0 0 (by simp) (T.ten ye.B₁ yb.B₁)).2
    (x'.π₁.comp (T.tn ψe ψb) ν 0)
  have hπQ' : ψo.comp πQ ν 0 = x'.π₁.comp (T.tn ψe ψb) ν 0 := hπQ
  obtain ⟨τ₁, hτ₁⟩ := (yo.hφ.bij (𝟙 WA) gA (by simp) 0 0 (by simp) yo'.B₁).2 (τ.comp yo'.φ gA 0)
  have hτ₁' : yo.φ.comp τ₁ gA 0 = τ.comp yo'.φ gA 0 := hτ₁
  obtain ⟨u, hu1, hu2⟩ := hDn
  have k1 := key₁ T wK x'.ov₁ hφo eo ee eb hπQ' hu1
  have ov₁ : T.PairingLiesOver π (τ₁.comp πQ (𝟙 WA) 0) yo.φ ye.φ yb.φ := by
    show π.comp (T.tn ye.φ yb.φ) gA 0 = yo.φ.comp (τ₁.comp πQ (𝟙 WA) 0) gA 0
    rw [hu2, comp_assoc_degree_zero₂ τ u (T.tn ye.φ yb.φ) (𝟙 GA) gA gA (by simp) (by simp) (by simp), k1,
      ← comp_assoc_degree_zero₂ τ yo'.φ πQ gA gA gA (by simp) (by simp) (by simp), ← hτ₁',
      comp_assoc_degree_zero₂ yo.φ τ₁ πQ gA (𝟙 WA) gA (by simp) (by simp) (by simp)]
  have hc := T.tensor_isCartesian ye.χ yb.χ ye.hχ yb.hχ
  obtain ⟨π₀, h₀⟩ := (hc.bij (𝟙 SA) iA (by simp) 0 0 (by simp) yo.B₀).2 (yo.χ.comp (τ₁.comp πQ (𝟙 WA) 0) iA 0)
  have h₀' : π₀.comp (T.tn ye.χ yb.χ) iA 0 = yo.χ.comp (τ₁.comp πQ (𝟙 WA) 0) iA 0 := h₀
  obtain ⟨τ₀, hτ₀⟩ := (yo'.hχ.bij (𝟙 SA) iA (by simp) 0 0 (by simp) yo.B₀).2 (yo.χ.comp τ₁ iA 0)
  have hτ₀' : τ₀.comp yo'.χ iA 0 = yo.χ.comp τ₁ iA 0 := hτ₀
  obtain ⟨u₀, hu₀⟩ := (hc.bij (𝟙 SA) iA (by simp) 0 0 (by simp) yo'.B₀).2 (yo'.χ.comp πQ iA 0)
  have hu₀' : u₀.comp (T.tn ye.χ yb.χ) iA 0 = yo'.χ.comp πQ iA 0 := hu₀
  refine ⟨⟨yo, ye, yb, τ₁.comp πQ (𝟙 WA) 0, ov₁, π₀, h₀'⟩, yo'.B₀, ρo, τ₀, ρe, ρb, hρo, hρe, hρb, u₀,
    key₂ T sqS x'.ov₀ hπQ' bco bce bcb hu₀', ?_⟩
  apply (hc.bij (𝟙 SA) iA (by simp) 0 0 (by simp) yo.B₀).1
  beta_reduce
  show π₀.comp (T.tn ye.χ yb.χ) iA 0 = (τ₀.comp u₀ (𝟙 SA) 0).comp (T.tn ye.χ yb.χ) iA 0
  rw [h₀', comp_assoc_degree_zero₂ τ₀ u₀ (T.tn ye.χ yb.χ) (𝟙 SA) iA iA (by simp) (by simp) (by simp), hu₀',
    ← comp_assoc_degree_zero₂ τ₀ yo'.χ πQ iA iA iA (by simp) (by simp) (by simp), hτ₀',
    comp_assoc_degree_zero₂ yo.χ τ₁ πQ iA (𝟙 WA) iA (by simp) (by simp) (by simp)]

end NearbyPairingDirectImage
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyCycleArrowCartesian

variable {Λ : Type} [Field Λ]

theorem isCartesian_of_two_sided_inverse {X : SmallScheme₂} {k : ℤ} {K' K : D Λ X} {a : DerivedArrowOver (𝟙 X) k K' K} {d : DerivedArrowOver (𝟙 X) (-k) K K'}
    (h₁ : a.comp d (𝟙 X) 0 (by simp) (by simp) = DerivedArrowOver.id K') (h₂ : d.comp a (𝟙 X) 0 (by simp) (by simp) = DerivedArrowOver.id K) :
    a.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_bij a fun m n hn J => ⟨fun u v huv => ?_, fun v => ⟨v.comp d (𝟙 X) m (by simp) (by omega), ?_⟩⟩
  · have huv' : u.comp a (𝟙 X) n (by simp) hn = v.comp a (𝟙 X) n (by simp) hn := huv
    have e : ∀ w : DerivedArrowOver (𝟙 X) m J K', (w.comp a (𝟙 X) n (by simp) hn).comp d (𝟙 X) m (by simp) (by omega) = w := by
      intro w
      rw [DerivedArrowOver.comp_assoc w a d (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := n) (b := 0) (c := m) (by simp) (by simp)
        (by simp) hn (by simp) (by omega), h₁, DerivedArrowOver.comp_id]
    rw [← e u, ← e v, huv']
  · show (v.comp d (𝟙 X) m (by simp) (by omega)).comp a (𝟙 X) n (by simp) hn = v
    rw [DerivedArrowOver.comp_assoc v d a (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := m) (b := 0) (c := n) (by simp) (by simp)
      (by simp) (by omega) (by simp) (by omega), h₂, DerivedArrowOver.comp_id]

variable {G W S : SmallScheme₂} {g : G ⟶ W} {s : S ⟶ W}

theorem exists_nearbyCycles_induced_arrows {K' K : D Λ G} (x' : NearbyCyclesData g s K') (x : NearbyCyclesData g s K) {k : ℤ} (a : DerivedArrowOver (𝟙 G) k K' K) :
    ∃ (a₁ : DerivedArrowOver (𝟙 W) k x'.B₁ x.B₁) (a₀ : DerivedArrowOver (𝟙 S) k x'.B₀ x.B₀),
      x'.φ.comp a₁ g k (by simp) (by simp) = a.comp x.φ g k (by simp) (by simp) ∧
      a₀.comp x.χ s k (by simp) (by simp) = x'.χ.comp a₁ s k (by simp) (by simp) := by
  obtain ⟨a₁, h₁⟩ := (x'.hφ k k (zero_add k) x.B₁).2 (a.comp x.φ g k (by simp) (by simp))
  obtain ⟨a₀, h₀⟩ := (x.hχ.bij (𝟙 S) s (by simp) k k (add_zero k) x'.B₀).2 (x'.χ.comp a₁ s k (by simp) (by simp))
  exact ⟨a₁, a₀, h₁, h₀⟩

theorem nearbyCycles_induced_isCartesian {K' K : D Λ G} (x' : NearbyCyclesData g s K') (x : NearbyCyclesData g s K) {k : ℤ} {a : DerivedArrowOver (𝟙 G) k K' K} (ha : a.IsCartesianOfDegree)
    {a₁ : DerivedArrowOver (𝟙 W) k x'.B₁ x.B₁} {a₀ : DerivedArrowOver (𝟙 S) k x'.B₀ x.B₀}
    (h₁ : x'.φ.comp a₁ g k (by simp) (by simp) = a.comp x.φ g k (by simp) (by simp))
    (h₀ : a₀.comp x.χ s k (by simp) (by simp) = x'.χ.comp a₁ s k (by simp) (by simp)) : a₁.IsCartesianOfDegree ∧ a₀.IsCartesianOfDegree := by
  obtain ⟨d, -, had, hda⟩ := ha.exists_inv (-k) (by ring)
  obtain ⟨d₁, d₀, hd₁, -⟩ := exists_nearbyCycles_induced_arrows x x' d
  have e1 : a₁.comp d₁ (𝟙 W) 0 (by simp) (by simp) = DerivedArrowOver.id x'.B₁ := by
    apply (x'.hφ 0 0 (by simp) x'.B₁).1
    beta_reduce
    rw [DerivedArrowOver.comp_id, ← DerivedArrowOver.comp_assoc x'.φ a₁ d₁ (ef := g) (fg := 𝟙 W) (efg := g) (a := k) (b := 0) (c := 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h₁,
      DerivedArrowOver.comp_assoc a x.φ d₁ (ef := g) (fg := g) (efg := g) (a := k) (b := -k) (c := 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hd₁,
      ← DerivedArrowOver.comp_assoc a d x'.φ (ef := 𝟙 G) (fg := g) (efg := g) (a := 0) (b := -k) (c := 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), had, DerivedArrowOver.id_comp]
  have e2 : d₁.comp a₁ (𝟙 W) 0 (by simp) (by simp) = DerivedArrowOver.id x.B₁ := by
    apply (x.hφ 0 0 (by simp) x.B₁).1
    beta_reduce
    rw [DerivedArrowOver.comp_id, ← DerivedArrowOver.comp_assoc x.φ d₁ a₁ (ef := g) (fg := 𝟙 W) (efg := g) (a := -k) (b := 0) (c := 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hd₁,
      DerivedArrowOver.comp_assoc d x'.φ a₁ (ef := g) (fg := g) (efg := g) (a := -k) (b := k) (c := 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h₁,
      ← DerivedArrowOver.comp_assoc d a x.φ (ef := 𝟙 G) (fg := g) (efg := g) (a := 0) (b := k) (c := 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hda, DerivedArrowOver.id_comp]
  have c₁ : a₁.IsCartesianOfDegree := isCartesian_of_two_sided_inverse e1 e2
  refine ⟨c₁, DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := s) (k := k) (by simp) (by simp) ?_ x.hχ⟩
  rw [h₀]
  exact x'.hχ.comp c₁ _ _

end NearbyCycleArrowCartesian
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace NearbyCycleShift

variable {Λ : Type} [Field Λ] {G W S : SmallScheme₂} {g : G ⟶ W} {s : S ⟶ W}

theorem shift_w (T : DerivedTensorData Λ) {ω ω₁ E E₁ B : D Λ G} {π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)} {π₁ : DerivedArrowOver (𝟙 G) 0 ω₁ (T.ten E₁ B)}
    {k : ℤ} {c : DerivedArrowOver (𝟙 G) k ω₁ ω} {e : DerivedArrowOver (𝟙 G) k E₁ E}
    (hrel : π₁.comp (T.tn e (DerivedArrowOver.id B)) (𝟙 G) k (by simp) (by simp) = c.comp π (𝟙 G) k (by simp) (by simp))
    {o : NearbyCyclesData g s ω} {o₁ : NearbyCyclesData g s ω₁} {eN : NearbyCyclesData g s E} {e₁N : NearbyCyclesData g s E₁} {bN : NearbyCyclesData g s B}
    {p : DerivedArrowOver (𝟙 W) 0 o.B₁ (T.ten eN.B₁ bN.B₁)} {p₁ : DerivedArrowOver (𝟙 W) 0 o₁.B₁ (T.ten e₁N.B₁ bN.B₁)}
    (ov : T.PairingLiesOver π p o.φ eN.φ bN.φ) (ov₁ : T.PairingLiesOver π₁ p₁ o₁.φ e₁N.φ bN.φ)
    {c₁ : DerivedArrowOver (𝟙 W) k o₁.B₁ o.B₁} {e₁ : DerivedArrowOver (𝟙 W) k e₁N.B₁ eN.B₁}
    (hc₁ : o₁.φ.comp c₁ g k (by simp) (by simp) = c.comp o.φ g k (by simp) (by simp))
    (he₁ : e₁N.φ.comp e₁ g k (by simp) (by simp) = e.comp eN.φ g k (by simp) (by simp)) :
    p₁.comp (T.tn e₁ (DerivedArrowOver.id bN.B₁)) (𝟙 W) k (by simp) (by simp) = c₁.comp p (𝟙 W) k (by simp) (by simp) := by
  apply (o₁.hφ k k (zero_add k) _).1
  beta_reduce
  have t1 := T.tensorArrow_comp (Category.comp_id g) (zero_add k) e₁N.φ bN.φ e₁ (DerivedArrowOver.id bN.B₁)
  have t2 := T.tensorArrow_comp (Category.id_comp g) (add_zero k) e (DerivedArrowOver.id B) eN.φ bN.φ
  rw [DerivedArrowOver.comp_id] at t1
  rw [DerivedArrowOver.id_comp] at t2
  have ov' : π.comp (T.tn eN.φ bN.φ) g 0 = o.φ.comp p g 0 := ov
  have ov₁' : π₁.comp (T.tn e₁N.φ bN.φ) g 0 = o₁.φ.comp p₁ g 0 := ov₁
  rw [← DerivedArrowOver.comp_assoc o₁.φ p₁ (T.tn e₁ (DerivedArrowOver.id bN.B₁)) (ef := g) (fg := 𝟙 W) (efg := g) (a := 0) (b := k) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ← ov₁',
    DerivedArrowOver.comp_assoc π₁ (T.tn e₁N.φ bN.φ) (T.tn e₁ (DerivedArrowOver.id bN.B₁)) (ef := g) (fg := g) (efg := g) (a := 0) (b := k) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ← t1, he₁, t2,
    ← DerivedArrowOver.comp_assoc π₁ (T.tn e (DerivedArrowOver.id B)) (T.tn eN.φ bN.φ) (ef := 𝟙 G) (fg := g) (efg := g) (a := k) (b := k) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hrel,
    DerivedArrowOver.comp_assoc c π (T.tn eN.φ bN.φ) (ef := 𝟙 G) (fg := g) (efg := g) (a := k) (b := 0) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ov',
    ← DerivedArrowOver.comp_assoc c o.φ p (ef := g) (fg := g) (efg := g) (a := k) (b := 0) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ← hc₁,
    DerivedArrowOver.comp_assoc o₁.φ c₁ p (ef := g) (fg := 𝟙 W) (efg := g) (a := k) (b := k) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]

theorem shift_s (T : DerivedTensorData Λ) {ω ω₁ E E₁ B : D Λ G} {k : ℤ}
    {o : NearbyCyclesData g s ω} {o₁ : NearbyCyclesData g s ω₁} {eN : NearbyCyclesData g s E} {e₁N : NearbyCyclesData g s E₁} {bN : NearbyCyclesData g s B}
    {p : DerivedArrowOver (𝟙 W) 0 o.B₁ (T.ten eN.B₁ bN.B₁)} {p₁ : DerivedArrowOver (𝟙 W) 0 o₁.B₁ (T.ten e₁N.B₁ bN.B₁)}
    {c₁ : DerivedArrowOver (𝟙 W) k o₁.B₁ o.B₁} {e₁ : DerivedArrowOver (𝟙 W) k e₁N.B₁ eN.B₁}
    (hW : p₁.comp (T.tn e₁ (DerivedArrowOver.id bN.B₁)) (𝟙 W) k (by simp) (by simp) = c₁.comp p (𝟙 W) k (by simp) (by simp))
    {q : DerivedArrowOver (𝟙 S) 0 o.B₀ (T.ten eN.B₀ bN.B₀)} {q₁ : DerivedArrowOver (𝟙 S) 0 o₁.B₀ (T.ten e₁N.B₀ bN.B₀)}
    (ov0 : T.PairingLiesOver q p o.χ eN.χ bN.χ) (ov0₁ : T.PairingLiesOver q₁ p₁ o₁.χ e₁N.χ bN.χ)
    {c₀ : DerivedArrowOver (𝟙 S) k o₁.B₀ o.B₀} {e₀ : DerivedArrowOver (𝟙 S) k e₁N.B₀ eN.B₀}
    (hc₀ : c₀.comp o.χ s k (by simp) (by simp) = o₁.χ.comp c₁ s k (by simp) (by simp))
    (he₀ : e₀.comp eN.χ s k (by simp) (by simp) = e₁N.χ.comp e₁ s k (by simp) (by simp)) :
    q₁.comp (T.tn e₀ (DerivedArrowOver.id bN.B₀)) (𝟙 S) k (by simp) (by simp) = c₀.comp q (𝟙 S) k (by simp) (by simp) := by
  apply ((T.tensor_isCartesian eN.χ bN.χ eN.hχ bN.hχ).bij (𝟙 S) s (by simp) k k (add_zero k) _).1
  beta_reduce
  have t3 := T.tensorArrow_comp (Category.id_comp s) (add_zero k) e₀ (DerivedArrowOver.id bN.B₀) eN.χ bN.χ
  have t4 := T.tensorArrow_comp (Category.comp_id s) (zero_add k) e₁N.χ bN.χ e₁ (DerivedArrowOver.id bN.B₁)
  rw [DerivedArrowOver.id_comp] at t3
  rw [DerivedArrowOver.comp_id] at t4
  have ov0' : q.comp (T.tn eN.χ bN.χ) s 0 = o.χ.comp p s 0 := ov0
  have ov0₁' : q₁.comp (T.tn e₁N.χ bN.χ) s 0 = o₁.χ.comp p₁ s 0 := ov0₁
  rw [DerivedArrowOver.comp_assoc q₁ (T.tn e₀ (DerivedArrowOver.id bN.B₀)) (T.tn eN.χ bN.χ) (ef := 𝟙 S) (fg := s) (efg := s) (a := k) (b := k)
      (c := k) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ← t3, he₀, t4,
    ← DerivedArrowOver.comp_assoc q₁ (T.tn e₁N.χ bN.χ) (T.tn e₁ (DerivedArrowOver.id bN.B₁)) (ef := s) (fg := s) (efg := s) (a := 0) (b := k)
      (c := k) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ov0₁',
    DerivedArrowOver.comp_assoc o₁.χ p₁ (T.tn e₁ (DerivedArrowOver.id bN.B₁)) (ef := s) (fg := 𝟙 W) (efg := s) (a := 0) (b := k) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hW,
    ← DerivedArrowOver.comp_assoc o₁.χ c₁ p (ef := s) (fg := 𝟙 W) (efg := s) (a := k) (b := k) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ← hc₀,
    DerivedArrowOver.comp_assoc c₀ o.χ p (ef := s) (fg := s) (efg := s) (a := k) (b := 0) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ← ov0',
    ← DerivedArrowOver.comp_assoc c₀ q (T.tn eN.χ bN.χ) (ef := 𝟙 S) (fg := s) (efg := s) (a := k) (b := 0) (c := k)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]

end NearbyCycleShift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace ShiftInvariance
open NearbyCycleArrowCartesian

variable {Λ : Type} [Field Λ] {X Y : SmallScheme₂} {ν : X ⟶ Y}

theorem up_inv {ω₁' ω₂' : D Λ X} {P₁ P₂ ω₁ ω₂ : D Λ Y} {φ₁ : DerivedArrowOver ν 0 ω₁' P₁} {τ₁ : DerivedArrowOver (𝟙 Y) 0 ω₁ P₁}
    {φ₂ : DerivedArrowOver ν 0 ω₂' P₂} {τ₂ : DerivedArrowOver (𝟙 Y) 0 ω₂ P₂} (hU₁ : IsUp φ₁ τ₁) {k k' : ℤ} (hk : k + k' = 0) {c : DerivedArrowOver (𝟙 Y) k ω₁ ω₂}
    {d : DerivedArrowOver (𝟙 Y) k' ω₂ ω₁} (hcd : c.comp d (𝟙 Y) 0 (by simp) (by omega) = DerivedArrowOver.id ω₁)
    {v : DerivedArrowOver (𝟙 X) k ω₁' ω₂'} {u : DerivedArrowOver (𝟙 Y) k P₁ P₂}
    (hv1 : φ₁.comp u ν k (by simp) (by omega) = v.comp φ₂ ν k (by simp) (by omega))
    (hv2 : c.comp τ₂ (𝟙 Y) k (by simp) (by omega) = τ₁.comp u (𝟙 Y) k (by simp) (by omega))
    {v' : DerivedArrowOver (𝟙 X) k' ω₂' ω₁'} {u' : DerivedArrowOver (𝟙 Y) k' P₂ P₁}
    (hv1' : φ₂.comp u' ν k' (by simp) (by omega) = v'.comp φ₁ ν k' (by simp) (by omega))
    (hv2' : d.comp τ₁ (𝟙 Y) k' (by simp) (by omega) = τ₂.comp u' (𝟙 Y) k' (by simp) (by omega)) :
    v.comp v' (𝟙 X) 0 (by simp) (by omega) = DerivedArrowOver.id ω₁' := by
  obtain ⟨w, -, hw⟩ := hU₁.2 φ₁ hU₁.1 0 τ₁
  have a1 := hw (DerivedArrowOver.id ω₁') ⟨DerivedArrowOver.id P₁, by rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp], by rw [DerivedArrowOver.comp_id]⟩
  refine (hw _ ⟨u.comp u' (𝟙 Y) 0 (by simp) (by omega), ?_, ?_⟩).trans a1.symm
  · rw [← DerivedArrowOver.comp_assoc φ₁ u u' (ef := ν) (fg := 𝟙 Y) (efg := ν) (a := k) (b := 0) (c := 0)
        (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hv1,
      DerivedArrowOver.comp_assoc v φ₂ u' (ef := ν) (fg := ν) (efg := ν) (a := k) (b := k') (c := 0)
        (by simp) (by simp) (by simp) (by omega) (by omega) hk, hv1',
      ← DerivedArrowOver.comp_assoc v v' φ₁ (ef := 𝟙 X) (fg := ν) (efg := ν) (a := 0) (b := k') (c := 0)
        (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)]
  · rw [← DerivedArrowOver.comp_assoc τ₁ u u' (ef := 𝟙 Y) (fg := 𝟙 Y) (efg := 𝟙 Y) (a := k) (b := 0) (c := 0)
        (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), ← hv2,
      DerivedArrowOver.comp_assoc c τ₂ u' (ef := 𝟙 Y) (fg := 𝟙 Y) (efg := 𝟙 Y) (a := k) (b := k') (c := 0)
        (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), ← hv2',
      ← DerivedArrowOver.comp_assoc c d τ₁ (ef := 𝟙 Y) (fg := 𝟙 Y) (efg := 𝟙 Y) (a := 0) (b := k') (c := 0)
        (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hcd, DerivedArrowOver.id_comp]

theorem up_shift {ω₁' ω₂' : D Λ X} {P₁ P₂ ω₁ ω₂ : D Λ Y} {φ₁ : DerivedArrowOver ν 0 ω₁' P₁} {τ₁ : DerivedArrowOver (𝟙 Y) 0 ω₁ P₁}
    {φ₂ : DerivedArrowOver ν 0 ω₂' P₂} {τ₂ : DerivedArrowOver (𝟙 Y) 0 ω₂ P₂} (hU₁ : IsUp φ₁ τ₁) (hU₂ : IsUp φ₂ τ₂) {k : ℤ}
    {c : DerivedArrowOver (𝟙 Y) k ω₁ ω₂} (hc : c.IsCartesianOfDegree) : ∃ v : DerivedArrowOver (𝟙 X) k ω₁' ω₂', v.IsCartesianOfDegree := by
  obtain ⟨d, -, hcd, hdc⟩ := hc.exists_inv (-k) (by ring)
  obtain ⟨v, ⟨u, hv1, hv2⟩, -⟩ := hU₁.2 φ₂ hU₂.1 k (c.comp τ₂ (𝟙 Y) k)
  obtain ⟨v', ⟨u', hv1', hv2'⟩, -⟩ := hU₂.2 φ₁ hU₁.1 (-k) (d.comp τ₁ (𝟙 Y) (-k))
  exact ⟨v, isCartesian_of_two_sided_inverse (up_inv hU₁ (by ring) hcd hv1 hv2 hv1' hv2')
    (up_inv hU₂ (by ring) hdc hv1' hv2' hv1 hv2)⟩

end ShiftInvariance
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace SmoothNearbyCyclesShift

variable {Λ : Type} [Field Λ] {l : ℕ}

theorem sft_nearbyCycles_of_smooth (hL : SmoothLocalAcyclicity Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hv : PreValuationRing O) (hnf : ¬ IsField O) {A : SmallScheme₂} [IsQuasiCompactSeparated A] (fA : A ⟶ Sp O) [Smooth fA]
    (Φ : Fib O K fA) (y : NearbyCyclesData Φ.g Φ.i (done Λ Φ.G)) : Sft y.B₀ := by
  have hp := hL O K hl hv hnf fA Φ
  obtain ⟨e, he, -⟩ := push_unique y.hφ hp
  have hc : (y.χ.comp e Φ.i 0).IsCartesianOfDegree := y.hχ.comp he _ _
  obtain ⟨α, hα⟩ := (hc.bij (𝟙 Φ.S) Φ.i (by simp) 0 0 (by simp) (done Λ Φ.S)).2 (DerivedArrowOver.u Φ.i)
  have hα' : α.comp (y.χ.comp e Φ.i 0) Φ.i 0 = DerivedArrowOver.u Φ.i := hα
  refine ⟨0, α, DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := Φ.i) (k := 0) (by simp) (by simp) ?_ hc⟩
  rw [hα']
  exact DerivedArrowOver.cst_isCartesianOfDegree _

end SmoothNearbyCyclesShift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace UnitFibreVanishing
variable {Λ : Type} [Field Λ]
theorem bdd_of_cons {S : SmallScheme₂} {K : D Λ S} (h : IsConstructibleComplex K) : Bdd K := by
  obtain ⟨a, -, ha, -⟩ := h.1
  exact ⟨a, ha⟩
theorem unit_ex {S V : SmallScheme₂} (k : V ⟶ S) {Ψ R : D Λ S} {φ : DerivedArrowOver k 0 ((derivedEtalePullback Λ k).obj Ψ) R} (hφ : φ.IsPush) :
    ∃ b : DerivedArrowOver (𝟙 S) 0 R Ψ, φ.comp b k 0 = DerivedArrowOver.cartesianArrow k Ψ :=
  (hφ.bij (𝟙 S) k (Category.comp_id k) 0 0 (add_zero 0) Ψ).2 (DerivedArrowOver.cartesianArrow k Ψ)
theorem fib_van {S V : SmallScheme₂} (k : V ⟶ S) [IsOpenImmersion k] {Ψ R E : D Λ S} (hΨ : Bdd Ψ)
    {φ : DerivedArrowOver k 0 ((derivedEtalePullback Λ k).obj Ψ) R} (hφ : φ.IsPush) (R₀ : Tri E Ψ R) (hb : φ.comp R₀.b k 0 = DerivedArrowOver.cartesianArrow k Ψ) :
    VanOn E (Set.range k) := by
  intro x hx
  obtain ⟨x', hx'⟩ := res_factor_open k x hx
  refine (res_tri_b R₀ x.x).1 ?_
  have hk : Bdd ((derivedEtalePullback Λ k).obj Ψ) := (DerivedArrowOver.cart_isCartesianOfDegree k Ψ).bdd hΨ
  have hα : ((DerivedArrowOver.cartesianArrow x' ((derivedEtalePullback Λ k).obj Ψ)).comp φ x.x 0 hx').IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (hφ.isCartesianOfDegree_open hk) hx' (by norm_num)
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x R).bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x' ((derivedEtalePullback Λ k).obj Ψ)).comp φ x.x 0 hx')
  simp only at hβ
  have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ hα) (DerivedArrowOver.cart_isCartesianOfDegree x.x R)
  have h2 : (((DerivedArrowOver.cartesianArrow x' ((derivedEtalePullback Λ k).obj Ψ)).comp φ x.x 0 hx').comp R₀.b x.x 0).IsCartesianOfDegree := by
    rw [NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow x' ((derivedEtalePullback Λ k).obj Ψ)) φ R₀.b x.x k x.x hx' (Category.comp_id k) (Category.comp_id _), hb]
    exact DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) hx' (by norm_num)
  rw [← hβ, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ β (DerivedArrowOver.cartesianArrow x.x R) R₀.b x.x x.x x.x (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)] at h2
  exact res_of_comp_left hβc h2
theorem res_zero {S V : SmallScheme₂} (k : V ⟶ S) {Ψ E : D Λ S} (hE : VanOn E (Set.range k)) (a : DerivedArrowOver (𝟙 S) 0 Ψ E) :
    (DerivedArrowOver.cartesianArrow k Ψ).comp a k 0 = 0 :=
  res_eq_zero _ (hE.res_isZero k fun w => ⟨w, rfl⟩)
end UnitFibreVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace LocalLiftFirstReduction
variable {Λ : Type} [Field Λ]
theorem stepOne (T : DerivedTensorData Λ) (hCD : ConstructibleComplexCalculus Λ) {S V : SmallScheme₂} [IsQuasiCompactSeparated S] [IsNoetherian S] (k : V ⟶ S) [IsOpenImmersion k]
    [QuasiCompact k] (hF : ∀ ⦃K : D Λ V⦄ ⦃L : D Λ S⦄ (φ : DerivedArrowOver k 0 K L), φ.IsPush → IsConstructibleComplex K → IsConstructibleComplex L)
    {ω o e Ψ : D Λ S} (tr : DerivedArrowOver (𝟙 S) 0 ω o) (π₀ : DerivedArrowOver (𝟙 S) 0 o (T.ten e Ψ)) (hω : Bdd ω) (hB : T.Bid ω)
    (hd : T.IsDual (tr.comp π₀ (𝟙 S) 0)) (hΨ : IsConstructibleComplex Ψ) :
    ∃ (E : D Λ S) (a : DerivedArrowOver (𝟙 S) 0 Ψ E) (P : D Λ S) (ρ : DerivedArrowOver (𝟙 S) 0 P e) (μ : DerivedArrowOver (𝟙 S) 0 ω (T.ten P E)),
      IsConstructibleComplex E ∧ VanOn E (Set.range k) ∧ IsRes (Set.range k)ᶜ ρ ∧ T.IsDual μ ∧
      μ.comp (T.tn ρ (DerivedArrowOver.id E)) (𝟙 S) 0 = (tr.comp π₀ (𝟙 S) 0).comp (T.tn (DerivedArrowOver.id e) a) (𝟙 S) 0 := by
  have h2 : DualityFunctoriality T := fm2 T (fm1 T)
  have hBd : T.IsDual (T.flip (tr.comp π₀ (𝟙 S) 0)) ∧ IsConstructibleComplex e := ⟨(hB _ hd hΨ).2, (hB _ hd hΨ).1⟩
  have hΨb : Bdd Ψ := UnitFibreVanishing.bdd_of_cons hΨ
  obtain ⟨R, φ, hφ⟩ := NearbyPushforwardPairingOver.push_ex k ((DerivedArrowOver.cart_isCartesianOfDegree k Ψ).bdd hΨb)
  obtain ⟨b, hb⟩ := UnitFibreVanishing.unit_ex k hφ
  obtain ⟨E, R₀, hR₀⟩ := Tri.exists_fiber b
  have hRc : IsConstructibleComplex R := hF φ hφ (hCD.cart k (DerivedArrowOver.cartesianArrow k Ψ) (DerivedArrowOver.cart_isCartesianOfDegree k Ψ) hΨ)
  have hEc : IsConstructibleComplex E := (hCD.tri R₀).1 hΨ hRc
  have hEv : VanOn E (Set.range k) := UnitFibreVanishing.fib_van k hΨb hφ R₀ (hR₀ ▸ hb)
  obtain ⟨Es, π₁, h₁⟩ := T.ex ω E hω
  obtain ⟨π', hπ'⟩ := ((T.tensor_isCartesian (DerivedArrowOver.cartesianArrow k Ψ) (DerivedArrowOver.cartesianArrow k e) (DerivedArrowOver.cart_isCartesianOfDegree k Ψ) (DerivedArrowOver.cart_isCartesianOfDegree k e)).bij (𝟙 V) k
    (Category.id_comp k) 0 0 (add_zero 0) ((derivedEtalePullback Λ k).obj ω)).2 ((DerivedArrowOver.cartesianArrow k ω).comp (T.flip (tr.comp π₀ (𝟙 S) 0)) k 0)
  simp only at hπ'
  have hd' : T.IsDual π' := T.et k π' _ (DerivedArrowOver.cartesianArrow k ω) (DerivedArrowOver.cartesianArrow k Ψ) (DerivedArrowOver.cartesianArrow k e) (DerivedArrowOver.cart_isCartesianOfDegree k ω)
    (DerivedArrowOver.cart_isCartesianOfDegree k Ψ) (DerivedArrowOver.cart_isCartesianOfDegree k e) hπ' hBd.1
  obtain ⟨Jx, β, hβ, -, -⟩ := exists_isExt0 k ((derivedEtalePullback Λ k).obj e)
  obtain ⟨π₃, -, hd₃⟩ := h2.ext0 k π' (DerivedArrowOver.cartesianArrow k ω) φ β (DerivedArrowOver.cart_isCartesianOfDegree k ω) hφ hβ hd'
  have hJc : IsConstructibleComplex Jx := hCD.ext0 k β hβ (hCD.cart k (DerivedArrowOver.cartesianArrow k e) (DerivedArrowOver.cart_isCartesianOfDegree k e) hBd.2)
  have hd₃' : T.IsDual (T.flip π₃) := (hB π₃ hd₃ hJc).2
  obtain ⟨R', -, hadj⟩ := T.tri R₀ π₁ (tr.comp π₀ (𝟙 S) 0) (T.flip π₃) hω h₁ hd hd₃'
  refine ⟨E, R₀.a, Es, R'.b, π₁, hEc, hEv, ⟨?_, fun x hx => (res_tri_b R' x.x).2 (hβ.2 x hx)⟩, h₁, hadj⟩
  rw [compl_compl]
  exact h2.van π₁ (Set.range k) k.isOpenEmbedding.isOpen_range h₁ hEv
end LocalLiftFirstReduction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace LocalLiftSecondReduction
variable {Λ : Type} [Field Λ]
theorem stepTwo (T : DerivedTensorData Λ) {Bs S Us : SmallScheme₂} (p : Bs ⟶ S) (j : Us ⟶ Bs) [IsOpenImmersion j]
    {Po Pe Pb J' : D Λ Bs} (π' : DerivedArrowOver (𝟙 Bs) 0 Po (T.ten Pe Pb)) (ι' : DerivedArrowOver (𝟙 Bs) 0 Pe J') (hJ' : VanOn J' (Set.range j)ᶜ)
    {o e Ψ E J : D Λ S} (π₀ : DerivedArrowOver (𝟙 S) 0 o (T.ten e Ψ)) (a : DerivedArrowOver (𝟙 S) 0 Ψ E)
    (ψo : DerivedArrowOver p 0 Po o) (hψo : ψo.IsPush) (ψe : DerivedArrowOver p 0 Pe e) (ψb : DerivedArrowOver p 0 Pb Ψ) (ψJ : DerivedArrowOver p 0 J' J)
    (hov : π'.comp (T.tn ψe ψb) p 0 = ψo.comp π₀ p 0) (aJ : DerivedArrowOver (𝟙 S) 0 e J) (haJ : ψe.comp aJ p 0 = ι'.comp ψJ p 0)
    (hloc : ((DerivedArrowOver.cartesianArrow j Pb).comp ψb (j ≫ p) 0).comp a (j ≫ p) 0 = 0) :
    π₀.comp (T.tn aJ a) (𝟙 S) 0 = 0 := by
  have h2 : DualityFunctoriality T := fm2 T (fm1 T)
  apply (hψo.bij (𝟙 S) p (Category.comp_id p) 0 0 (add_zero 0) _).1
  show ψo.comp (π₀.comp (T.tn aJ a) (𝟙 S) 0) p 0 = ψo.comp 0 p 0
  rw [DerivedArrowOver.comp_zero]
  obtain ⟨a', ha'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree p E).bij (𝟙 Bs) p (Category.id_comp p) 0 0 (add_zero 0) Pb).2 (ψb.comp a p 0)
  simp only at ha'
  have hz : (DerivedArrowOver.cartesianArrow j Pb).comp a' j 0 = 0 := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree p E).bij j (j ≫ p) rfl 0 0 (add_zero 0) _).1
    show ((DerivedArrowOver.cartesianArrow j Pb).comp a' j 0).comp (DerivedArrowOver.cartesianArrow p E) (j ≫ p) 0 = (0 : DerivedArrowOver j 0 _ _).comp (DerivedArrowOver.cartesianArrow p E) (j ≫ p) 0
    rw [DerivedArrowOver.zero_comp, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow j Pb) a' (DerivedArrowOver.cartesianArrow p E) j p (j ≫ p) (Category.comp_id j)
      (Category.id_comp p) rfl, ha', ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow j Pb) ψb a (j ≫ p) p (j ≫ p) rfl
      (Category.comp_id p) (Category.comp_id _)]
    exact hloc
  rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ψo π₀ (T.tn aJ a) p (𝟙 S) p (Category.comp_id p) (Category.id_comp _) (Category.comp_id p), ← hov,
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ π' (T.tn ψe ψb) (T.tn aJ a) p p p (Category.id_comp p) (Category.comp_id p) (Category.comp_id p),
    ← T.tensorArrow_comp (Category.comp_id p) (add_zero 0), haJ, ← ha',
    T.tensorArrow_comp (Category.id_comp p) (add_zero 0),
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ π' (T.tn ι' a') (T.tn ψJ (DerivedArrowOver.cartesianArrow p E)) (𝟙 Bs) p p (Category.id_comp _) (Category.id_comp p)
      (Category.id_comp p)]
  suffices hZ : π'.comp (T.tn ι' a') (𝟙 Bs) 0 = 0 by rw [hZ, DerivedArrowOver.zero_comp]
  have hv : VanOn (T.ten J' ((derivedEtalePullback Λ p).obj E)) (Set.range j)ᶜ := h2.tensor_vanishesOn _ _ _ (Or.inl hJ')
  apply (key_bij_3g j _ hv (DerivedArrowOver.cartesianArrow j Po) (DerivedArrowOver.cart_isCartesianOfDegree j Po) 0).1
  show (DerivedArrowOver.cartesianArrow j Po).comp (π'.comp (T.tn ι' a') (𝟙 Bs) 0) j 0 = (DerivedArrowOver.cartesianArrow j Po).comp 0 j 0
  rw [DerivedArrowOver.comp_zero]
  obtain ⟨πU, hπU⟩ := ((T.tensor_isCartesian (DerivedArrowOver.cartesianArrow j Pe) (DerivedArrowOver.cartesianArrow j Pb) (DerivedArrowOver.cart_isCartesianOfDegree j Pe) (DerivedArrowOver.cart_isCartesianOfDegree j Pb)).bij (𝟙 Us) j
    (Category.id_comp j) 0 0 (add_zero 0) ((derivedEtalePullback Λ j).obj Po)).2 ((DerivedArrowOver.cartesianArrow j Po).comp π' j 0)
  simp only at hπU
  rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow j Po) π' (T.tn ι' a') j (𝟙 Bs) j (Category.comp_id j) (Category.id_comp _)
    (Category.comp_id j), ← hπU,
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ πU (T.tn (DerivedArrowOver.cartesianArrow j Pe) (DerivedArrowOver.cartesianArrow j Pb)) (T.tn ι' a') j j j (Category.id_comp j) (Category.comp_id j)
      (Category.comp_id j),
    ← T.tensorArrow_comp (Category.comp_id j) (add_zero 0), hz, map_zero, DerivedArrowOver.comp_zero]
end LocalLiftSecondReduction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [Field Λ]
namespace CanonicalArrowPair
def IsCanonicalPair {G X S U Us : SmallScheme₂} {g : G ⟶ X} {s : S ⟶ X} {gU : G ⟶ U} {iU : Us ⟶ U} {B : D Λ G} (x : NearbyCyclesData g s B)
    (y : NearbyCyclesData gU iU B) (u : U ⟶ X) (us : Us ⟶ S) (hg : gU ≫ u = g) (hs : us ≫ s = iU ≫ u)
    (κ₁ : DerivedArrowOver u 0 y.B₁ x.B₁) (κ : DerivedArrowOver us 0 y.B₀ x.B₀) : Prop :=
  y.φ.comp κ₁ g 0 hg = x.φ ∧ κ.comp x.χ (iU ≫ u) 0 hs = y.χ.comp κ₁ (iU ≫ u) 0
theorem exists_isCanonicalPair {G X S U Us : SmallScheme₂} {g : G ⟶ X} {s : S ⟶ X} {gU : G ⟶ U} {iU : Us ⟶ U} {B : D Λ G} (x : NearbyCyclesData g s B)
    (y : NearbyCyclesData gU iU B) (u : U ⟶ X) (us : Us ⟶ S) (hg : gU ≫ u = g) (hs : us ≫ s = iU ≫ u) :
    ∃ κ₁ κ, IsCanonicalPair x y u us hg hs κ₁ κ := by
  obtain ⟨κ₁, h₁⟩ := (y.hφ.bij u g hg 0 0 (by simp) x.B₁).2 x.φ
  obtain ⟨κ, h⟩ := (x.hχ.bij us (iU ≫ u) hs 0 0 (by simp) y.B₀).2 (y.χ.comp κ₁ (iU ≫ u) 0)
  exact ⟨κ₁, κ, h₁, h⟩
theorem isCanonicalPair_unique {G X S U Us : SmallScheme₂} {g : G ⟶ X} {s : S ⟶ X} {gU : G ⟶ U} {iU : Us ⟶ U} {B : D Λ G} {x : NearbyCyclesData g s B}
    {y : NearbyCyclesData gU iU B} {u : U ⟶ X} {us : Us ⟶ S} {hg : gU ≫ u = g} {hs : us ≫ s = iU ≫ u}
    {κ₁ κ₁' κ κ'} (h : IsCanonicalPair x y u us hg hs κ₁ κ) (h' : IsCanonicalPair x y u us hg hs κ₁' κ') : κ₁ = κ₁' ∧ κ = κ' := by
  have e₁ : κ₁ = κ₁' := (y.hφ.bij u g hg 0 0 (by simp) x.B₁).1 (h.1.trans h'.1.symm)
  subst e₁
  exact ⟨rfl, (x.hχ.bij us (iU ≫ u) hs 0 0 (by simp) y.B₀).1 (h.2.trans h'.2.symm)⟩
theorem isCanonicalPair_comp {G X S U Us U' Us' : SmallScheme₂} {g : G ⟶ X} {s : S ⟶ X} {gU : G ⟶ U} {iU : Us ⟶ U} {gU' : G ⟶ U'}
    {iU' : Us' ⟶ U'} {B : D Λ G} {x : NearbyCyclesData g s B} {y : NearbyCyclesData gU iU B} {z : NearbyCyclesData gU' iU' B} {u : U ⟶ X} {us : Us ⟶ S}
    {u' : U' ⟶ U} {us' : Us' ⟶ Us} {hg : gU ≫ u = g} {hs : us ≫ s = iU ≫ u} {hg' : gU' ≫ u' = gU}
    {hs' : us' ≫ iU = iU' ≫ u'} {κ₁ κ κ₁' κ'} (h : IsCanonicalPair x y u us hg hs κ₁ κ) (h' : IsCanonicalPair y z u' us' hg' hs' κ₁' κ')
    (u'' : U' ⟶ X) (hu : u' ≫ u = u'') (us'' : Us' ⟶ S) (hus : us' ≫ us = us'') :
    IsCanonicalPair x z u'' us'' (by rw [← hu, ← Category.assoc, hg', hg])
      (by rw [← hus, ← hu, Category.assoc, hs, ← Category.assoc, hs', Category.assoc])
      (κ₁'.comp κ₁ u'' 0 hu) (κ'.comp κ us'' 0 hus) := by
  subst hu hus
  constructor
  · rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ z.φ κ₁' κ₁ gU (u' ≫ u) g hg' rfl hg, h'.1, h.1]
  · rw [NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ κ' κ x.χ (us' ≫ us) (iU ≫ u) (iU' ≫ u' ≫ u) rfl hs (by rw [Category.assoc, hs, ← Category.assoc, hs', Category.assoc]), h.2,
      ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ κ' y.χ κ₁ (iU' ≫ u') (iU ≫ u) (iU' ≫ u' ≫ u) hs' rfl (by simp), h'.2,
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ z.χ κ₁' κ₁ (iU' ≫ u') (u' ≫ u) (iU' ≫ u' ≫ u) rfl rfl (by simp)]
end CanonicalArrowPair
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [Field Λ]
namespace ChartSystemTransitions
structure SchemeTowerUnder {G X : SmallScheme₂} (g : G ⟶ X) where
  Xm : ℕ → SmallScheme₂
  ρ : ∀ m, Xm m ⟶ X
  tr : ∀ m m', m ≤ m' → (Xm m' ⟶ Xm m)
  tr_ρ : ∀ m m' h, tr m m' h ≫ ρ m = ρ m'
  tr_tr : ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), tr m' m'' h' ≫ tr m m' h = tr m m'' (h.trans h')
  gm : ∀ m, G ⟶ Xm m
  gm_ρ : ∀ m, gm m ≫ ρ m = g
  gm_tr : ∀ m m' h, gm m' ≫ tr m m' h = gm m
variable {G X S : SmallScheme₂} {g : G ⟶ X} (C : SchemeTowerUnder g) (s : S ⟶ X)
abbrev Sm (m : ℕ) : SmallScheme₂ := pullback (C.ρ m) s
abbrev im (m : ℕ) : Sm C s m ⟶ C.Xm m := pullback.fst _ _
abbrev pm (m : ℕ) : Sm C s m ⟶ S := pullback.snd _ _
theorem levelPullback_condition (m : ℕ) : pm C s m ≫ s = im C s m ≫ C.ρ m := pullback.condition.symm
def trS (m m' : ℕ) (h : m ≤ m') : Sm C s m' ⟶ Sm C s m :=
  pullback.lift (im C s m' ≫ C.tr m m' h) (pm C s m') (by rw [Category.assoc, C.tr_ρ, levelPullback_condition])
@[simp] theorem pulledBackTransition_comp_proj (m m' : ℕ) (h : m ≤ m') : trS C s m m' h ≫ pm C s m = pm C s m' := pullback.lift_snd _ _ _
@[simp] theorem pulledBackTransition_comp_levelMap (m m' : ℕ) (h : m ≤ m') : trS C s m m' h ≫ im C s m = im C s m' ≫ C.tr m m' h :=
  pullback.lift_fst _ _ _
theorem pulledBackTransition_comp (m m' m'' : ℕ) (h : m ≤ m') (h' : m' ≤ m'') :
    trS C s m' m'' h' ≫ trS C s m m' h = trS C s m m'' (h.trans h') := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pulledBackTransition_comp_levelMap]; rw [← Category.assoc, pulledBackTransition_comp_levelMap, Category.assoc, C.tr_tr]
  · simp
end ChartSystemTransitions
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [Field Λ]
namespace ChartTowerTransitionMaps
structure ChartTower {G X : SmallScheme₂} (g : G ⟶ X) where
  Y : ℕ → SmallScheme₂
  p : ∀ m, Y m ⟶ X
  tr : ∀ m m', m ≤ m' → (Y m' ⟶ Y m)
  htr : ∀ m m' h, tr m m' h ≫ p m = p m'
  htt : ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), tr m' m'' h' ≫ tr m m' h = tr m m'' (h.trans h')
  D : SmallScheme₂
  k : D ⟶ X
  lam : ∀ m, D ⟶ Y m
  chartCompProj : ∀ m, lam m ≫ p m = k
  hlt : ∀ m m' h, lam m' ≫ tr m m' h = lam m
  gm : ∀ m, G ⟶ Y m
  hgm : ∀ m, gm m ≫ p m = g
  g₀ : G ⟶ D
  hg₀ : g₀ ≫ k = g
  hgl : ∀ m, g₀ ≫ lam m = gm m
variable {G X : SmallScheme₂} {g : G ⟶ X} (C : ChartTower g) {J : D Λ X} (V : ℕ → D Λ X) (φ : ∀ m, DerivedArrowOver (C.p m) 0 ((derivedEtalePullback Λ (C.p m)).obj J) (V m))
  (hφ : ∀ m, (φ m).IsPush) (V₀ : D Λ X) (φ₀ : DerivedArrowOver C.k 0 ((derivedEtalePullback Λ C.k).obj J) V₀) (hφ₀ : φ₀.IsPush)
def ρ (m m' : ℕ) (h : m ≤ m') : DerivedArrowOver (𝟙 X) 0 (V m') (V m) :=
  Classical.choose (((hφ m').bij (𝟙 X) (C.p m') (by simp) 0 0 (by simp) (V m)).2
    ((DerivedArrowOver.tr J (C.tr m m' h) (C.p m) (C.p m') (C.htr m m' h)).comp (φ m) (C.p m') 0 (C.htr m m' h)))
theorem ρ_spec (m m' : ℕ) (h : m ≤ m') : (φ m').comp (ρ C V φ hφ m m' h) (C.p m') 0 =
    (DerivedArrowOver.tr J (C.tr m m' h) (C.p m) (C.p m') (C.htr m m' h)).comp (φ m) (C.p m') 0 (C.htr m m' h) :=
  Classical.choose_spec (((hφ m').bij (𝟙 X) (C.p m') (by simp) 0 0 (by simp) (V m)).2 _)
def β (m : ℕ) : DerivedArrowOver (𝟙 X) 0 V₀ (V m) :=
  Classical.choose ((hφ₀.bij (𝟙 X) C.k (by simp) 0 0 (by simp) (V m)).2
    ((DerivedArrowOver.tr J (C.lam m) (C.p m) C.k (C.chartCompProj m)).comp (φ m) C.k 0 (C.chartCompProj m)))
theorem β_spec (m : ℕ) : φ₀.comp (β C V φ V₀ φ₀ hφ₀ m) C.k 0 =
    (DerivedArrowOver.tr J (C.lam m) (C.p m) C.k (C.chartCompProj m)).comp (φ m) C.k 0 (C.chartCompProj m) :=
  Classical.choose_spec ((hφ₀.bij (𝟙 X) C.k (by simp) 0 0 (by simp) (V m)).2 _)
theorem βρ (m m' : ℕ) (h : m ≤ m') :
    (β C V φ V₀ φ₀ hφ₀ m').comp (ρ C V φ hφ m m' h) (𝟙 X) 0 = β C V φ V₀ φ₀ hφ₀ m := by
  apply (hφ₀.bij (𝟙 X) C.k (by simp) 0 0 (by simp) (V m)).1
  show φ₀.comp _ C.k 0 = φ₀.comp _ C.k 0
  rw [β_spec, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φ₀ (β C V φ V₀ φ₀ hφ₀ m') (ρ C V φ hφ m m' h) C.k (𝟙 X) C.k (by simp) (by simp) (by simp),
    β_spec, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ (φ m') (ρ C V φ hφ m m' h) C.k (C.p m') C.k (C.chartCompProj m') (by simp) (by simp), ρ_spec,
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ _ (φ m) (C.lam m) (C.p m') C.k (C.hlt m m' h) (C.htr m m' h) (C.chartCompProj m), tr_tr]
theorem ρρ (m m' m'' : ℕ) (h : m ≤ m') (h' : m' ≤ m'') :
    (ρ C V φ hφ m' m'' h').comp (ρ C V φ hφ m m' h) (𝟙 X) 0 = ρ C V φ hφ m m'' (h.trans h') := by
  apply ((hφ m'').bij (𝟙 X) (C.p m'') (by simp) 0 0 (by simp) (V m)).1
  show (φ m'').comp _ (C.p m'') 0 = (φ m'').comp _ (C.p m'') 0
  rw [ρ_spec, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (φ m'') (ρ C V φ hφ m' m'' h') (ρ C V φ hφ m m' h) (C.p m'') (𝟙 X) (C.p m'') (by simp)
      (by simp) (by simp), ρ_spec,
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ (φ m') (ρ C V φ hφ m m' h) (C.p m'') (C.p m') (C.p m'') (C.htr m' m'' h') (by simp) (by simp), ρ_spec,
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ _ (φ m) (C.tr m m'' (h.trans h')) (C.p m') (C.p m'') (C.htt m m' m'' h h') (C.htr m m' h)
      (C.htr m m'' (h.trans h')), tr_tr]
end ChartTowerTransitionMaps
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [Field Λ]
namespace ChartTowerComparisonArrow
open ChartTowerTransitionMaps
variable {G X : SmallScheme₂} {g : G ⟶ X} (C : ChartTowerTransitionMaps.ChartTower g) {J B₁ : D Λ X} (ιJ : DerivedArrowOver (𝟙 X) 0 B₁ J) (xφ : DerivedArrowOver g 0 (done Λ G) B₁)
  (hxφ : xφ.IsPush) (V : ℕ → D Λ X) (φ : ∀ m, DerivedArrowOver (C.p m) 0 ((derivedEtalePullback Λ (C.p m)).obj J) (V m))
  (hφ : ∀ m, (φ m).IsPush) (V₀ : D Λ X) (φ₀ : DerivedArrowOver C.k 0 ((derivedEtalePullback Λ C.k).obj J) V₀) (hφ₀ : φ₀.IsPush)
def e (m : ℕ) : DerivedArrowOver (C.gm m) 0 (done Λ G) ((derivedEtalePullback Λ (C.p m)).obj J) :=
  Classical.choose (((DerivedArrowOver.cart_isCartesianOfDegree (C.p m) J).bij (C.gm m) g (C.hgm m) 0 0 (by simp) (done Λ G)).2 (xφ.comp ιJ g 0))
theorem e_spec (m : ℕ) : (e C ιJ xφ m).comp (DerivedArrowOver.cartesianArrow (C.p m) J) g 0 (C.hgm m) = xφ.comp ιJ g 0 :=
  Classical.choose_spec (((DerivedArrowOver.cart_isCartesianOfDegree (C.p m) J).bij (C.gm m) g (C.hgm m) 0 0 (by simp) (done Λ G)).2 _)
def e₀ : DerivedArrowOver C.g₀ 0 (done Λ G) ((derivedEtalePullback Λ C.k).obj J) :=
  Classical.choose (((DerivedArrowOver.cart_isCartesianOfDegree C.k J).bij C.g₀ g C.hg₀ 0 0 (by simp) (done Λ G)).2 (xφ.comp ιJ g 0))
theorem e₀_spec : (e₀ C ιJ xφ).comp (DerivedArrowOver.cartesianArrow C.k J) g 0 C.hg₀ = xφ.comp ιJ g 0 :=
  Classical.choose_spec (((DerivedArrowOver.cart_isCartesianOfDegree C.k J).bij C.g₀ g C.hg₀ 0 0 (by simp) (done Λ G)).2 _)
def ι (m : ℕ) : DerivedArrowOver (𝟙 X) 0 B₁ (V m) :=
  Classical.choose ((hxφ.bij (𝟙 X) g (by simp) 0 0 (by simp) (V m)).2 ((e C ιJ xφ m).comp (φ m) g 0 (C.hgm m)))
theorem ι_spec (m : ℕ) : xφ.comp (ι C ιJ xφ hxφ V φ m) g 0 = (e C ιJ xφ m).comp (φ m) g 0 (C.hgm m) :=
  Classical.choose_spec ((hxφ.bij (𝟙 X) g (by simp) 0 0 (by simp) (V m)).2 _)
def ι₀ : DerivedArrowOver (𝟙 X) 0 B₁ V₀ :=
  Classical.choose ((hxφ.bij (𝟙 X) g (by simp) 0 0 (by simp) V₀).2 ((e₀ C ιJ xφ).comp φ₀ g 0 C.hg₀))
theorem ι₀_spec : xφ.comp (ι₀ C ιJ xφ hxφ V₀ φ₀) g 0 = (e₀ C ιJ xφ).comp φ₀ g 0 C.hg₀ :=
  Classical.choose_spec ((hxφ.bij (𝟙 X) g (by simp) 0 0 (by simp) V₀).2 _)
theorem base_arrow_comp_transition (m : ℕ) : (e₀ C ιJ xφ).comp (DerivedArrowOver.tr J (C.lam m) (C.p m) C.k (C.chartCompProj m)) (C.gm m) 0 (C.hgl m) = e C ιJ xφ m := by
  apply ((DerivedArrowOver.cart_isCartesianOfDegree (C.p m) J).bij (C.gm m) g (C.hgm m) 0 0 (by simp) (done Λ G)).1
  show DerivedArrowOver.comp _ _ g 0 (C.hgm m) = DerivedArrowOver.comp _ _ g 0 (C.hgm m)
  rw [e_spec, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (e₀ C ιJ xφ) _ (DerivedArrowOver.cartesianArrow (C.p m) J) (C.gm m) C.k g (C.hgl m) (C.chartCompProj m) (C.hgm m),
    DerivedArrowOver.tr_comp_cart_eq_cart, e₀_spec]
theorem ι₀β (m : ℕ) : (ι₀ C ιJ xφ hxφ V₀ φ₀).comp (β C V φ V₀ φ₀ hφ₀ m) (𝟙 X) 0 = ι C ιJ xφ hxφ V φ m := by
  apply (hxφ.bij (𝟙 X) g (by simp) 0 0 (by simp) (V m)).1
  show xφ.comp _ g 0 = xφ.comp _ g 0
  rw [ι_spec, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ xφ (ι₀ C ιJ xφ hxφ V₀ φ₀) (β C V φ V₀ φ₀ hφ₀ m) g (𝟙 X) g (by simp) (by simp) (by simp),
    ι₀_spec, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (e₀ C ιJ xφ) φ₀ (β C V φ V₀ φ₀ hφ₀ m) g C.k g C.hg₀ (by simp) (by simp), β_spec,
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (e₀ C ιJ xφ) _ (φ m) (C.gm m) C.k g (C.hgl m) (C.chartCompProj m) (C.hgm m), base_arrow_comp_transition]
end ChartTowerComparisonArrow
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [Field Λ]
namespace ChartTowerVanishing
open ChartTowerTransitionMaps ChartTowerComparisonArrow CanonicalArrowPair
variable {G X S : SmallScheme₂} {g : G ⟶ X} {i : S ⟶ X} (C : ChartTowerTransitionMaps.ChartTower g) {J : D Λ X} (x : NearbyCyclesData g i (done Λ G))
  (ιJ : DerivedArrowOver (𝟙 X) 0 x.B₁ J) (V : ℕ → D Λ X)
  (φ : ∀ m, DerivedArrowOver (C.p m) 0 ((derivedEtalePullback Λ (C.p m)).obj J) (V m))
theorem van (hJ : VanOn J (Set.range i)) (m : ℕ) (ξ : DerivedArrowOver (𝟙 S) 0 x.B₀ ((derivedEtalePullback Λ i).obj (V m)))
    (hξ : ξ.comp (DerivedArrowOver.cartesianArrow i (V m)) i 0 = x.χ.comp (ι C ιJ x.φ x.hφ V φ m) i 0)
    {U Us : SmallScheme₂} (u : U ⟶ X) (gU : G ⟶ U) (hg : gU ≫ u = g) (iU : Us ⟶ U) (us : Us ⟶ S)
    (hs : us ≫ i = iU ≫ u) (q : U ⟶ C.Y m) (hq : q ≫ C.p m = u) (hgq : gU ≫ q = C.gm m) (y : NearbyCyclesData gU iU (done Λ G))
    (κ₁ : DerivedArrowOver u 0 y.B₁ x.B₁) (κ : DerivedArrowOver us 0 y.B₀ x.B₀) (hc : IsCanonicalPair x y u us hg hs κ₁ κ) : κ.comp ξ us 0 = 0 := by
  obtain ⟨e', he'⟩ := (y.hφ.bij q (C.gm m) hgq 0 0 (by simp) _).2 (e C ιJ x.φ m)
  have h1 : κ₁.comp (ι C ιJ x.φ x.hφ V φ m) u 0 = e'.comp (φ m) u 0 hq := by
    apply (y.hφ.bij u g hg 0 0 (by simp) (V m)).1
    show y.φ.comp _ g 0 hg = y.φ.comp _ g 0 hg
    rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ y.φ κ₁ _ g u g hg (by simp) (by simp), hc.1, ι_spec,
      ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ y.φ e' (φ m) (C.gm m) u g hgq hq (C.hgm m)]
    exact congrArg (fun z => DerivedArrowOver.comp z (φ m) g 0 (C.hgm m)) he'.symm
  have h0 : y.χ.comp e' (iU ≫ q) 0 = 0 := by
    refine DerivedArrowOver.eq_zero_of_van _ isClosed_univ (fun z hz => absurd (Set.mem_univ _) hz)
      (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (C.p m) J) hJ) fun z _ => ?_
    show (C.p m) (q (iU z)) ∈ Set.range i
    refine ⟨us z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hs, Scheme.Hom.comp_apply, ← hq, Scheme.Hom.comp_apply]
  apply ((DerivedArrowOver.cart_isCartesianOfDegree i (V m)).bij us (us ≫ i) rfl 0 0 (by simp) y.B₀).1
  show DerivedArrowOver.comp _ _ (us ≫ i) 0 = DerivedArrowOver.comp _ _ (us ≫ i) 0
  rw [DerivedArrowOver.zero_comp, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ κ ξ (DerivedArrowOver.cartesianArrow i (V m)) us i (us ≫ i) (by simp) (by simp) rfl, hξ,
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ κ x.χ _ (iU ≫ u) i (us ≫ i) hs (by simp) (by rw [Category.comp_id, hs]), hc.2,
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ y.χ κ₁ _ (iU ≫ u) u (us ≫ i) rfl (by simp) (by rw [Category.comp_id, hs]), h1,
    ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ y.χ e' (φ m) (iU ≫ q) u (us ≫ i) rfl hq (by rw [Category.assoc, hq, hs]), h0, DerivedArrowOver.zero_comp]
end ChartTowerVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace LiftOfLocalLift
variable {Λ : Type} [Field Λ]
theorem isPush_cartesianArrow_of_isPush {U Y : SmallScheme₂} (j : U ⟶ Y) [IsOpenImmersion j] {K : D Λ U} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L}
    (hφ : φ.IsPush) (hK : Bdd K) : (DerivedArrowOver.cartesianArrow j L).IsPush := by
  obtain ⟨c, hc⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j L).bij (𝟙 U) j (Category.id_comp j) 0 0 (add_zero 0) K).2 φ
  simp only at hc
  have hcc : c.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hc ▸ hφ.isCartesianOfDegree_open hK) (DerivedArrowOver.cart_isCartesianOfDegree j L)
  have hcp : c.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree c).2 hcc
  intro m k hk M
  have h1 := hcp.bij j j (Category.id_comp j) k k (zero_add k) M
  have h2 := hφ m k hk M
  refine (Function.Bijective.of_comp_iff' h1 _).1 ?_
  convert h2 using 1
  funext ψ
  simp only [Function.comp_apply]
  rw [← hc, DerivedArrowOver.comp_assoc c (DerivedArrowOver.cartesianArrow j L) ψ (Category.id_comp j) (Category.comp_id j) (Category.comp_id j) (add_zero 0)
    hk hk]
theorem push_cancel {N' S X : SmallScheme₂} (k : N' ⟶ S) (i : S ⟶ X) [IsClosedImmersion i] {N : D Λ N'} {A : D Λ S}
    {C : D Λ X} (α : DerivedArrowOver k 0 N A) (χ : DerivedArrowOver i 0 A C) (hχ : χ.IsPush) (h : (α.comp χ (k ≫ i) 0).IsPush) : α.IsPush := by
  intro m k' hk M
  obtain ⟨M', μ, hμ, -, -⟩ := exists_push_integral i M
  have hμc : μ.IsCartesianOfDegree := hμ.isCartesianOfDegree_closed
  have F1 := hμc.bij (𝟙 S) i (Category.id_comp i) m m (add_zero m) A
  have F2 := hχ m m (zero_add m) M'
  have F3 := hμc.bij k (k ≫ i) rfl k' k' (add_zero k') N
  have H := h m k' hk M'
  have K2 : Function.Bijective fun ψ : DerivedArrowOver i m A M' => α.comp ψ (k ≫ i) k' rfl hk := by
    refine (Function.Bijective.of_comp_iff _ F2).1 ?_
    convert H using 1
    funext ψ
    simp only [Function.comp_apply]
    rw [DerivedArrowOver.comp_assoc α χ ψ rfl (Category.comp_id i) (Category.comp_id _) (add_zero 0) (zero_add m) hk]
  refine (Function.Bijective.of_comp_iff' F3 _).1 ?_
  convert K2.comp F1 using 1
  funext ψ
  simp only [Function.comp_apply]
  rw [DerivedArrowOver.comp_assoc α ψ μ (Category.comp_id k) (Category.id_comp i) rfl hk (add_zero m) (add_zero k')]
theorem lift_of_local {U S X : SmallScheme₂} (i : S ⟶ X) (kS : U ⟶ S) {V₀ B₁ C : D Λ X} (RC : Tri V₀ B₁ C) {Ψ E : D Λ S}
    (χ : DerivedArrowOver i 0 Ψ B₁) (hχ : χ.IsCartesianOfDegree) (ξ₀ : DerivedArrowOver (𝟙 S) 0 Ψ ((derivedEtalePullback Λ i).obj V₀))
    (hξ : ξ₀.comp (DerivedArrowOver.cartesianArrow i V₀) i 0 = χ.comp RC.a i 0) {N : D Λ U} (θ : DerivedArrowOver kS 0 N ((derivedEtalePullback Λ i).obj C))
    (hθ : θ.IsPush) (a : DerivedArrowOver (𝟙 S) 0 Ψ E) (ha : (DerivedArrowOver.cartesianArrow kS Ψ).comp a kS 0 = 0) :
    ∃ a₀ : DerivedArrowOver (𝟙 S) 0 ((derivedEtalePullback Λ i).obj V₀) E, ξ₀.comp a₀ (𝟙 S) 0 = a := by
  obtain ⟨T, hA⟩ := Tri.exists_pull (T' := RC) i (DerivedArrowOver.cartesianArrow i V₀) χ (DerivedArrowOver.cartesianArrow i C) (DerivedArrowOver.cart_isCartesianOfDegree i V₀) hχ
    (DerivedArrowOver.cart_isCartesianOfDegree i C)
  have hTa : T.a = ξ₀ := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree i V₀).bij (𝟙 S) i (Category.id_comp i) 0 0 (add_zero 0) Ψ).1
    show T.a.comp (DerivedArrowOver.cartesianArrow i V₀) i 0 = ξ₀.comp (DerivedArrowOver.cartesianArrow i V₀) i 0
    rw [hA.a, hξ]
  have hb : T.b.comp a (𝟙 S) 0 = 0 := by
    apply (hθ 0 0 (add_zero 0) E).1
    show θ.comp (T.b.comp a (𝟙 S) 0) kS 0 = θ.comp 0 kS 0
    obtain ⟨n', hn'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree kS Ψ).bij (𝟙 U) kS (Category.id_comp kS) 0 0 (add_zero 0) N).2
      (θ.comp T.b kS 0)
    simp only at hn'
    rw [DerivedArrowOver.comp_zero, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ θ T.b a kS (𝟙 S) kS (Category.comp_id _) (Category.comp_id _) (Category.comp_id _),
      ← hn', NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ n' (DerivedArrowOver.cartesianArrow kS Ψ) a kS kS kS (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), ha,
      DerivedArrowOver.comp_zero]
  obtain ⟨a₀, ha₀⟩ := T.ex₂ 0 E a hb
  exact ⟨a₀, hTa ▸ ha₀⟩
end LiftOfLocalLift
end NearbyCycles
end
end
