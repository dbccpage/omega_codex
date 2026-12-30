import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.SchemeTheoreticImages
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.NullstellensatzPoint
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
section
namespace GeometricPointStalkColimit
variable {Λ : Type} [CommRing Λ]
theorem isCohomologyColimitAt_of_subsingleton {X T : SmallScheme₂} (W : ℕ → D Λ X) (W₀ : D Λ X) (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 X) 0 (W m') (W m))
    (β : ∀ m, DerivedArrowOver (𝟙 X) 0 W₀ (W m)) (a : T ⟶ X) (h₀ : ∀ n, Subsingleton (PullbackHypercohomologyAlong W₀ a n))
    (h : ∀ m n, Subsingleton (PullbackHypercohomologyAlong (W m) a n)) : IsCohomologyColimitAt Λ W W₀ ρ β a := by
  intro n
  refine ⟨fun z => ⟨0, 0, Subsingleton.elim _ _⟩, fun m y _ => ⟨m, le_rfl, Subsingleton.elim _ _⟩⟩
theorem sub_HP {X : SmallScheme₂} {K : D Λ X} {T : Set X} (h : VanOn K T) (x : GPt X) (hx : x.pt ∈ T) (n : ℤ) :
    Subsingleton (PullbackHypercohomologyAlong K x.x n) := subsingleton_HH_of_isZero (h x hx) n
theorem isCohomologyColimitAt_of_mem_F (hP : PieceCalculus Λ) {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {A : IntegralModel₂ O K}
    {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A} (s s₀ : TruncationPiece μ.B.M) (hF : s₀.F = s.F)
    (tw : ModificationTower ν Δ S d μ) (hΨ : ∀ m, ((tw.μs m).B.Ψ Λ).IsGE 0) (x : GPt μ.B.M) (hx : x.pt ∈ s.F) :
    IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) x.x := by
  refine isCohomologyColimitAt_of_subsingleton _ _ _ _ _ (fun n => sub_HP (hP.out s₀ _).1 x (by rw [hF]; exact hx) n)
    (fun m n => sub_HP ?_ x hx n)
  have hB : Bdd ((tw.P s m).ob ((tw.μs m).B.Ψ Λ)) := ⟨0, (hP.bdd _ 0 (hΨ m)).1⟩
  exact vanOn_of_isPush_of_vanOn_preimage (tw.os m).pbc (derivedPushArrow_push _ hB) hB (hP.out _ _).1
end GeometricPointStalkColimit
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def StalkColimitOnOpen : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ (tw : ModificationTower ν Δ S d μ) (x : GPt μ.B.M),
  x.pt ∈ s.Y → IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) x.x
def StalkColimitOutside : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ (tw : ModificationTower ν Δ S d μ) (x : GPt μ.B.M),
  x.pt ∉ s.Y → x.pt ∉ s.F → IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) x.x
variable {Λ l}
theorem stalkColimitOfSystem_of_parts (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hY : StalkColimitOnOpen Λ l) (hO : StalkColimitOutside Λ l) : StalkColimitOfSystem Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x
  by_cases h₁ : x.pt ∈ s.Y
  · exact hY O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x h₁
  by_cases h₂ : x.pt ∈ s.F
  · exact GeometricPointStalkColimit.isCohomologyColimitAt_of_mem_F hP s s₀ hF tw (fun m => ((hM O K hl hL).1 (tw.μs m).B).2.2.1) x h₂
  · exact hO O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x h₁ h₂
end
section
namespace GeometricPointStalkColimit
variable {Λ : Type} [CommRing Λ] {X T T' : SmallScheme₂}
theorem apb_comp_cart {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (a : T ⟶ X) :
    (auxTermNine Λ α a).comp (DerivedArrowOver.cartesianArrow a L) a 0 = (DerivedArrowOver.cartesianArrow a K).comp α a 0 := by
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a L).bij (𝟙 T) a (by simp) 0 0 (by simp) ((derivedEtalePullback Λ a).obj K)).2
    ((DerivedArrowOver.cartesianArrow a K).comp α a 0)
  exact Classical.epsilon_spec (p := fun β => β.comp (DerivedArrowOver.cartesianArrow a L) a 0 = (DerivedArrowOver.cartesianArrow a K).comp α a 0) ⟨β, hβ⟩
theorem apb_comp_restriction {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (a : T ⟶ X) (b : T' ⟶ T) :
    (auxTermNine Λ α (b ≫ a)).comp (DerivedArrowOver.tr L b a (b ≫ a)) b 0 = (DerivedArrowOver.tr K b a (b ≫ a)).comp (auxTermNine Λ α a) b 0 := by
  apply ((DerivedArrowOver.cart_isCartesianOfDegree a L).bij b (b ≫ a) rfl 0 0 (by simp) ((derivedEtalePullback Λ (b ≫ a)).obj K)).1
  simp only
  rw [DerivedArrowOver.comp_assoc _ _ _ (fg := b ≫ a) (a := 0) (b := 0) (c := 0) (by simp) rfl rfl (by simp) (by simp) (by simp),
    DerivedArrowOver.tr_comp_cart_eq_cart, apb_comp_cart,
    DerivedArrowOver.comp_assoc _ _ _ (ef := b) (fg := a) (a := 0) (b := 0) (c := 0) (by simp) (by simp) rfl (by simp) (by simp)
      (by simp),
    apb_comp_cart,
    ← DerivedArrowOver.comp_assoc _ _ _ (ef := b ≫ a) (a := 0) (b := 0) (c := 0) rfl (by simp) (by simp) (by simp) (by simp)
      (by simp), DerivedArrowOver.tr_comp_cart_eq_cart]
theorem act_res {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) (a : T ⟶ X) (b : T' ⟶ T) (n : ℤ) (c : PullbackHypercohomologyAlong L a n) :
    (auxTermNine Λ α (b ≫ a)).act (c.res b (b ≫ a)) n = PullbackHypercohomologyAlong.res (K := K) (a := a) ((auxTermNine Λ α a).act c n) b (b ≫ a) := by
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act _ _ c (ef := b) (d := 0) (by simp) (by simp) (by simp) (by simp),
    DerivedArrowOver.act_act _ _ c (ef := b) (d := 0) (by simp) (by simp) (by simp) (by simp), apb_comp_restriction]
theorem act_zero' {Y Z : SmallScheme₂} {f : Y ⟶ Z} {K : D Λ Y} {L : D Λ Z} (φ : DerivedArrowOver f 0 K L) (n : ℤ) :
    φ.act (0 : EtaleHypercohomology L n) n = 0 := (DerivedArrowOver.actLinearMap φ n n (by simp)).map_zero
theorem res_zero {K : D Λ X} (a : T ⟶ X) (b : T' ⟶ T) (n : ℤ) : (0 : PullbackHypercohomologyAlong K a n).res b (b ≫ a) = 0 :=
  act_zero' _ n
theorem isCohomologyColimitAt_comp (W : ℕ → D Λ X) (W₀ : D Λ X) (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 X) 0 (W m') (W m))
    (β : ∀ m, DerivedArrowOver (𝟙 X) 0 W₀ (W m)) (a : T ⟶ X) (b : T' ⟶ T)
    (h₀ : ∀ n, Function.Bijective fun c : PullbackHypercohomologyAlong W₀ a n => c.res b (b ≫ a))
    (h : ∀ m n, Function.Bijective fun c : PullbackHypercohomologyAlong (W m) a n => c.res b (b ≫ a)) (hC : IsCohomologyColimitAt Λ W W₀ ρ β a) :
    IsCohomologyColimitAt Λ W W₀ ρ β (b ≫ a) := by
  intro n
  obtain ⟨hs, hi⟩ := hC n
  refine ⟨fun z' => ?_, fun m y' hy' => ?_⟩
  · obtain ⟨z, rfl⟩ := (h₀ n).2 z'
    obtain ⟨m, y, hy⟩ := hs z
    exact ⟨m, y.res b (b ≫ a), by rw [act_res, hy]⟩
  · obtain ⟨y, rfl⟩ := (h m n).2 y'
    have hz : (auxTermNine Λ (β m) a).act y n = 0 := by
      apply (h₀ n).1
      simp only
      rw [← act_res, hy', res_zero]
    obtain ⟨m', hm, hm'⟩ := hi m y hz
    exact ⟨m', hm, by rw [act_res, hm', res_zero]⟩
theorem res_bij {K : D Λ X} (hK : Bdd K) (a : T ⟶ X) (b : T' ⟶ T) (hb : AcycMap Λ b) (n : ℤ) :
    Function.Bijective fun c : PullbackHypercohomologyAlong K a n => c.res b (b ≫ a) :=
  (hb.acyc (DerivedArrowOver.tr_isCartesianOfDegree K b a (b ≫ a) rfl) ((DerivedArrowOver.cart_isCartesianOfDegree a K).bdd hK)) n n (by simp)
end GeometricPointStalkColimit
end
section
namespace GeometricPointStalkColimit
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem isCohomologyColimitAt_geometricPoint (W : ℕ → D Λ X) (W₀ : D Λ X) (ρ : ∀ m m', m ≤ m' → DerivedArrowOver (𝟙 X) 0 (W m') (W m))
    (β : ∀ m, DerivedArrowOver (𝟙 X) 0 W₀ (W m)) (hB : ∀ m, Bdd (W m)) (hB₀ : Bdd W₀) (x : GPt X) (A : Type) [CommRing A]
    [SH A] (g : Sp A ⟶ X) (r : ResidueField A →+* x.Ω) (hx : specMapOfRingHom₂ (r.comp (residue A)) ≫ g = x.x)
    (hC : IsCohomologyColimitAt Λ W W₀ ρ β g) : IsCohomologyColimitAt Λ W W₀ ρ β x.x := by
  have h := GeometricPointStalkColimit.isCohomologyColimitAt_comp W W₀ ρ β g (specMapOfRingHom₂ (r.comp (residue A)))
    (fun n => GeometricPointStalkColimit.res_bij hB₀ g _ (acycMap_sh A r) n) (fun m n => GeometricPointStalkColimit.res_bij (hB m) g _ (acycMap_sh A r) n) hC
  rwa [hx] at h
end GeometricPointStalkColimit
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def StrictStalkColimitOnOpen : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ (tw : ModificationTower ν Δ S d μ) (x : GPt μ.B.M),
  x.pt ∈ s.Y → ∀ (R : Type) [CommRing R] [SH R] (g : Sp R ⟶ μ.B.M) (r : ResidueField R →+* x.Ω), IsProEt g →
  specMapOfRingHom₂ (r.comp (residue R)) ≫ g = x.x → (x.Small → r.IsIntegral) → IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) g
def StrictStalkColimitOutside : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ (tw : ModificationTower ν Δ S d μ) (x : GPt μ.B.M),
  x.pt ∉ s.Y → x.pt ∉ s.F → ∀ (R : Type) [CommRing R] [SH R] (g : Sp R ⟶ μ.B.M) (r : ResidueField R →+* x.Ω),
  IsProEt g → specMapOfRingHom₂ (r.comp (residue R)) ≫ g = x.x → (x.Small → r.IsIntegral) →
  IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) g
variable {Λ l}
namespace GeometricPointStalkColimit
theorem bdd_tower_and_bdd_nearbyCycles (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
    [Trait O K] (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J}
    {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A} (tw : ModificationTower ν Δ S d μ) (s s₀ : TruncationPiece μ.B.M) :
    (∀ m, Bdd (tw.W s m)) ∧ Bdd (s₀.ob (μ.B.Ψ Λ)) := by
  have hg : ∀ B : IntegralModel₂ O K, (B.Ψ Λ).IsGE 0 := fun B => ((hM O K hl hL).1 B).2.2.1
  refine ⟨fun m => ?_, ⟨0, (hP.bdd _ 0 (hg _)).1⟩⟩
  have hb : Bdd ((tw.P s m).ob ((tw.μs m).B.Ψ Λ)) := ⟨0, (hP.bdd _ 0 (hg _)).1⟩
  exact (derivedPushArrow_push _ hb).bdd hb
end GeometricPointStalkColimit
theorem stalkColimitOnOpen_of_strict (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (h : StrictStalkColimitOnOpen Λ l) : StalkColimitOnOpen Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx
  obtain ⟨R, _, _, g, r, hg, hgx, hsm⟩ := exists_strLoc x
  obtain ⟨hB, hB₀⟩ := GeometricPointStalkColimit.bdd_tower_and_bdd_nearbyCycles hP hM hl hL tw s s₀
  exact GeometricPointStalkColimit.isCohomologyColimitAt_geometricPoint _ _ _ _ hB hB₀ x R g r hgx
    (h O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx R g r hg hgx hsm)
theorem stalkColimitOutside_of_strict (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (h : StrictStalkColimitOutside Λ l) : StalkColimitOutside Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx hx'
  obtain ⟨R, _, _, g, r, hg, hgx, hsm⟩ := exists_strLoc x
  obtain ⟨hB, hB₀⟩ := GeometricPointStalkColimit.bdd_tower_and_bdd_nearbyCycles hP hM hl hL tw s s₀
  exact GeometricPointStalkColimit.isCohomologyColimitAt_geometricPoint _ _ _ _ hB hB₀ x R g r hgx
    (h O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx hx' R g r hg hgx hsm)
end
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
section
namespace NearbyCycleTower
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
structure NearbyCycleProperties (Λ : Type) [CommRing Λ] (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] : Prop where
  push : ∀ A : IntegralModel₂ O K, (A.φΨ Λ).IsPush
  eq : ∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a),
    (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w
theorem nearbyCycleProperties_of_modelProperties {l : ℕ} (hM : ModelProperties Λ l) [CharZero K] (hl : IsUnit (l : O)) (hL : LiftP O K) : NearbyCycleProperties Λ O K :=
  ⟨fun A => ((hM O K hl hL).1 A).2.2.2.1, fun A' A a d w => ((hM O K hl hL).2.2.2.1 A' A a d w).1⟩
theorem psi_comp (hA : NearbyCycleProperties Λ O K) {A₁ A₂ A₃ : IntegralModel₂ O K} (a₁ : A₁.M ⟶ A₂.M) (d₁ : A₁.G ⟶ A₂.G)
    (w₁ : d₁ ≫ A₂.g = A₁.g ≫ a₁) (a₂ : A₂.M ⟶ A₃.M) (d₂ : A₂.G ⟶ A₃.G) (w₂ : d₂ ≫ A₃.g = A₂.g ≫ a₂)
    (a : A₁.M ⟶ A₃.M) (ha : a₁ ≫ a₂ = a) (w : (d₁ ≫ d₂) ≫ A₃.g = A₁.g ≫ a) :
    (psi Λ a₁ d₁ w₁).comp (psi Λ a₂ d₂ w₂) a 0 ha = psi Λ a (d₁ ≫ d₂) w := by
  apply ((hA.push A₁).bij a (A₁.g ≫ a) rfl 0 0 (by simp) (A₃.Ψ Λ)).injective
  simp only
  rw [hA.eq A₁ A₃ a (d₁ ≫ d₂) w,
    ← DerivedArrowOver.comp_assoc (A₁.φΨ Λ) (psi Λ a₁ d₁ w₁) (psi Λ a₂ d₂ w₂) (ef := A₁.g ≫ a₁) (a := 0) (b := 0) (c := 0) rfl ha
      (by rw [Category.assoc, ha]) (by simp) (by simp) (by simp),
    hA.eq A₁ A₂ a₁ d₁ w₁,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u d₁) (A₂.φΨ Λ) (psi Λ a₂ d₂ w₂) (fg := A₂.g ≫ a₂) (a := 0) (b := 0) (c := 0) w₁ rfl
      (by rw [Category.assoc, ha]) (by simp) (by simp) (by simp),
    hA.eq A₂ A₃ a₂ d₂ w₂,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u d₁) (DerivedArrowOver.u d₂) (A₃.φΨ Λ) (ef := d₁ ≫ d₂) (a := 0) (b := 0) (c := 0) rfl w₂ w (by simp) (by simp) (by simp)]
  rw [DerivedArrowOver.cst_comp]
theorem psi_push (hA : NearbyCycleProperties Λ O K) {A' A : IntegralModel₂ O K} (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) [IsIso d]
    (w : d ≫ A.g = A'.g ≫ a) : (psi Λ a d w).IsPush := by
  have hu : (DerivedArrowOver.u (Λ := Λ) d).IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree _)
  have h := hu.comp (hA.push A) (fg := A'.g ≫ a) (k := 0) w (by simp)
  rw [← hA.eq A' A a d w] at h
  exact DerivedArrowOver.IsPush.of_comp _ _ h (hA.push A')
end NearbyCycleTower
end
section
namespace NearbyCycleTower
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem subset_closed_of_reductions_mem {B : IntegralModel₂ O K}
    (hB : ∀ (T : Set B.M), IsLocallyClosed T → T ⊆ B.sp → T.Nonempty → ∃ y : B.Pt, y.red.pt ∈ T)
    {L C : Set B.M} (hL : IsLocallyClosed L) (hLs : L ⊆ B.sp) (hC : IsClosed C)
    (h : ∀ y : B.Pt, y.red.pt ∈ L → y.red.pt ∈ C) : L ⊆ C := by
  intro x hx
  by_contra hxC
  obtain ⟨y, hy⟩ := hB (L ∩ Cᶜ) (hL.inter hC.isOpen_compl.isLocallyClosed)
    (fun z hz => hLs hz.1) ⟨x, hx, hxC⟩
  exact hy.2 (h y hy.1)
theorem red_map {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) :
    (y.map a h).red.pt = a y.red.pt := by
  rfl
theorem map_map {A B C : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) (b : B.M ⟶ C.M)
    (h' : b ≫ C.f = B.f) (c : A.M ⟶ C.M) (hc : a ≫ b = c) (h'' : c ≫ C.f = A.f) :
    (y.map a h).map b h' = y.map c h'' := by
  apply Subtype.ext; simp [Pt.map, ← hc]
theorem le_pre {X Y : SmallScheme₂} (g : Y ⟶ X) (s : TruncationPiece X) : (s.pre g).TruncationPieceLeOver g s :=
  fun _ => ⟨id, fun h _ => ⟨h, id, id⟩⟩
theorem le_pre_pre {X Y Z : SmallScheme₂} (g : Y ⟶ X) (g' : Z ⟶ Y) (g'' : Z ⟶ X) (hg : ∀ z, g (g' z) = g'' z) (s : TruncationPiece X) :
    (s.pre g'').TruncationPieceLeOver g' (s.pre g) := by
  intro z
  refine ⟨fun h => ?_, fun h _ => ⟨?_, fun h' => ?_, fun h' => ?_⟩⟩
  · simpa [TruncationPiece.pre, hg] using h
  · simpa [TruncationPiece.pre, hg] using h
  · simpa [TruncationPiece.pre, ClosedPair.pre, hg] using h'
  · simpa [TruncationPiece.pre, ClosedPair.pre, hg] using h'
section tw
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
theorem over_r_comp_f {μ' : ModelModification Λ A} (o : μ'.Over μ) : o.r ≫ μ.B.f = μ'.B.f := by
  rw [← μ.ov, ← Category.assoc, o.w, μ'.ov]
theorem st_pt (tw : ModificationTower ν Δ S d μ) {m m' : ℕ} (h : m ≤ m') (z : (tw.μs m').B.M) :
    (tw.os m).r ((tw.st m m' h).r z) = (tw.os m').r z := by
  rw [← tw.st_r m m' h]; rfl
theorem le_s0 (tw : ModificationTower ν Δ S d μ) (m : ℕ) (s s₀ : TruncationPiece μ.B.M)
    (hpc : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T)
    (hsp : (tw.os m).r ⁻¹' μ.B.sp = (tw.μs m).B.sp) (hF : s₀.F = s.F) (hYY : s₀.Y ≤ s.Y) (ht : s₀.t = spP μ.B)
    (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) :
    (s₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (tw.P s m) := by
  have key : ((tw.os m).r ⁻¹ᵁ s₀.Y : Set (tw.μs m).B.M) ∩ (tw.μs m).B.sp ⊆ tw.Ts m := by
    refine NearbyCycleTower.subset_closed_of_reductions_mem hpc (((tw.os m).r ⁻¹ᵁ s₀.Y).isOpen.isLocallyClosed.inter
      (tw.μs m).B.isClosed_sp₂.isLocallyClosed) (fun _ h => h.2) (tw.rep m).1 fun y hy => ?_
    have hz := NearbyCycleTower.red_map y (tw.os m).r (over_r_comp_f (tw.os m))
    have h1 : (y.map (tw.os m).r (over_r_comp_f (tw.os m))).red.pt ∈ s₀.Y := by rw [hz]; exact hy.1
    have h2 := ((hpt _ (hYY h1)).2).1 h1
    rw [NearbyCycleTower.map_map y (tw.os m).r (over_r_comp_f (tw.os m)) μ.a μ.ov (tw.μs m).a (tw.os m).w (tw.μs m).ov] at h2
    refine ((tw.rep m).2.2 y).2 fun j hj => ?_
    rw [h2 j hj]
    have := tw.pos m
    have : (0 : ℝ) < (tw.cs m : ℝ) := by exact_mod_cast this
    linarith
  intro y
  refine ⟨fun h => ?_, fun h _ => ⟨hYY h, fun h' => ?_, fun h' => ?_⟩⟩
  · show y ∈ (tw.os m).r ⁻¹' s.F
    rw [← hF]; exact h
  · show y ∈ tw.Ts m
    refine key ⟨h, ?_⟩
    rw [← hsp]
    have : y ∈ (tw.os m).r ⁻¹' s₀.t.T := h'
    rw [ht] at this; exact this
  · have : y ∈ (tw.os m).r ⁻¹' s₀.t.T' := h'
    rw [ht] at this; exact absurd this (by simp [spP, ClosedPair.cl])
theorem le_P (tw : ModificationTower ν Δ S d μ) {m m' : ℕ} (h : m ≤ m') (s : TruncationPiece μ.B.M)
    (hpc : ∀ (T : Set (tw.μs m').B.M), IsLocallyClosed T → T ⊆ (tw.μs m').B.sp → T.Nonempty →
      ∃ y : (tw.μs m').B.Pt, y.red.pt ∈ T)
    (hrep : ∀ (T : Set (tw.μs m).B.M) (S' : Set A.Pt), (tw.μs m).Rep T S' →
      (tw.μs m').Rep ((tw.st m m' h).r ⁻¹' T) S') :
    (tw.P s m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m) := by
  have key : tw.Ts m' ⊆ (tw.st m m' h).r ⁻¹' tw.Ts m := by
    refine NearbyCycleTower.subset_closed_of_reductions_mem hpc (tw.rep m').1.isLocallyClosed (tw.rep m').2.1
      ((tw.rep m).1.preimage (tw.st m m' h).r.base.hom.continuous) fun y hy => ?_
    have h1 := ((tw.rep m').2.2 y).1 hy
    refine ((hrep _ _ (tw.rep m)).2.2 y).2 fun j hj => ?_
    have h3 : (tw.cs m' : ℝ) ≤ tw.cs m := by exact_mod_cast tw.anti h
    exact lt_of_le_of_lt (sub_le_sub_left h3 _) (h1 j hj)
  intro y
  refine ⟨fun h1 => ?_, fun h1 _ => ⟨?_, fun h2 => key h2, fun h2 => absurd (show y ∈ (∅ : Set _) from h2) (by simp)⟩⟩
  · show (tw.os m).r ((tw.st m m' h).r y) ∈ s.F
    rw [st_pt]; exact h1
  · show (tw.os m).r ((tw.st m m' h).r y) ∈ s.Y
    rw [st_pt]; exact h1
end tw
end NearbyCycleTower
end
section
namespace NearbyCycleTower
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem psi_congr {A' A : IntegralModel₂ O K} (a : A'.M ⟶ A.M) {d d' : A'.G ⟶ A.G} (h : d = d') (w : d ≫ A.g = A'.g ≫ a)
    (w' : d' ≫ A.g = A'.g ≫ a) : psi Λ a d w = psi Λ a d' w' := by
  subst h; rfl
theorem g_mono (A : IntegralModel₂ O K) : Mono A.g := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion A.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance
  infer_instance
section tw
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
theorem d_comp (tw : ModificationTower ν Δ S d μ) {m m' : ℕ} (h : m ≤ m') : (tw.st m m' h).d ≫ (tw.os m).d = (tw.os m').d := by
  have := g_mono μ.B
  rw [← cancel_mono μ.B.g, Category.assoc, (tw.os m).wd, ← Category.assoc, (tw.st m m' h).wd, Category.assoc,
    tw.st_r m m' h, (tw.os m').wd]
structure TwHyp (Λ : Type) [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
    (A : IntegralModel₂ O K) : Prop where
  pc : PieceCalculus Λ
  ps : NearbyCycleTower.NearbyCycleProperties Λ O K
  ge : ∀ B : IntegralModel₂ O K, (B.Ψ Λ).IsGE 0
  iso : ∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ), IsIso o.d
theorem bdd_piece_nearbyCycles (H : TwHyp Λ A) (B : IntegralModel₂ O K) (p : TruncationPiece B.M) : Bdd (p.ob (B.Ψ Λ)) := ⟨0, (H.pc.bdd p 0 (H.ge B)).1⟩
theorem bddPsi (H : TwHyp Λ A) (B : IntegralModel₂ O K) : Bdd (B.Ψ Λ) := ⟨0, H.ge B⟩
theorem psi_over_isPush (H : TwHyp Λ A) {μ' μ'' : ModelModification Λ A} (o : μ'.Over μ'') : (psi Λ o.r o.d o.wd).IsPush := by
  have := H.iso μ' μ'' o
  exact NearbyCycleTower.psi_push H.ps o.r o.d o.wd
variable (tw : ModificationTower ν Δ S d μ) (s s₀ : TruncationPiece μ.B.M)
theorem phi_push (H : TwHyp Λ A) (m : ℕ) : (tw.φ s m).IsPush := derivedPushArrow_push _ (bdd_piece_nearbyCycles H _ _)
theorem rho_spec (H : TwHyp Λ A) (m m' : ℕ) (h : m ≤ m') :
    (tw.φ s m').comp (tw.ρ s m m' h) (tw.os m').r 0 =
      (TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (tw.φ s m)
        (tw.os m').r 0 (tw.st_r m m' h) := by
  obtain ⟨ρ, hρ⟩ := (phi_push tw s H m' 0 0 (by simp) (tw.W s m)).2
    ((TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (tw.φ s m)
        (tw.os m').r 0 (tw.st_r m m' h))
  exact Classical.epsilon_spec (p := fun ρ => (tw.φ s m').comp ρ (tw.os m').r 0 =
      (TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (tw.φ s m)
        (tw.os m').r 0 (tw.st_r m m' h)) ⟨ρ, hρ⟩
theorem lo_pre_psi_isPush (H : TwHyp Λ A) (m : ℕ) :
    (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).IsPush :=
  H.pc.push s₀ _ (tw.os m).pbc (bddPsi H _) (psi_over_isPush H (tw.os m))
theorem beta_spec (H : TwHyp Λ A) (m : ℕ) :
    (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp (tw.β s s₀ m) (tw.os m).r 0 =
      (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)).comp (tw.φ s m) (tw.os m).r 0 := by
  obtain ⟨β, hβ⟩ := (lo_pre_psi_isPush tw s₀ H m 0 0 (by simp) (tw.W s m)).2
    ((TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)).comp (tw.φ s m) (tw.os m).r 0)
  exact Classical.epsilon_spec (p := fun β =>
    (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp β (tw.os m).r 0 =
      (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)).comp (tw.φ s m) (tw.os m).r 0) ⟨β, hβ⟩
end tw
end NearbyCycleTower
end
section
namespace NearbyCycleTower
open NearbyCycleTower
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
variable (tw : ModificationTower ν Δ S d μ) (s s₀ : TruncationPiece μ.B.M)
theorem psi_step (H : TwHyp Λ A) {m m' : ℕ} (h : m ≤ m') :
    psi Λ (tw.os m').r (tw.os m').d (tw.os m').wd =
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd).comp (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)
        (tw.os m').r 0 (tw.st_r m m' h) := by
  rw [NearbyCycleTower.psi_comp H.ps _ _ _ _ _ _ _ (tw.st_r m m' h)
    (by rw [d_comp tw h]; exact (tw.os m').wd)]
  exact psi_congr _ (d_comp tw h).symm _ _
theorem beta_rho (H : TwHyp Λ A) (hle0 : ∀ m, (s₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (tw.P s m))
    (hleP : ∀ m m' (h : m ≤ m'), (tw.P s m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m)) (m m' : ℕ) (h : m ≤ m') :
    (tw.β s s₀ m').comp (tw.ρ s m m' h) (𝟙 _) 0 = tw.β s s₀ m := by
  have hst := tw.st_r m m' h
  have hpp : (s₀.pre (tw.os m').r).TruncationPieceLeOver (tw.st m m' h).r (s₀.pre (tw.os m).r) :=
    NearbyCycleTower.le_pre_pre _ _ _ (NearbyCycleTower.st_pt tw h) s₀
  apply (lo_pre_psi_isPush tw s₀ H m' 0 0 (by simp) (tw.W s m)).1
  simp only
  rw [← DerivedArrowOver.comp_assoc _ (tw.β s s₀ m') (tw.ρ s m m' h) (ef := (tw.os m').r) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    beta_spec tw s s₀ H m',
    DerivedArrowOver.comp_assoc _ (tw.φ s m') (tw.ρ s m m' h) (fg := (tw.os m').r) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    rho_spec tw s H m m' h,
    ← DerivedArrowOver.comp_assoc _ _ (tw.φ s m) (ef := (tw.st m m' h).r) (a := 0) (b := 0) (c := 0)
      (by simp) hst hst (by simp) (by simp) (by simp),
    H.pc.comp (tw.st m m' h).r (by simp) (by simp) (DerivedArrowOver.id _) _ (hle0 m') (hleP m m' h)
      (bddPsi H _) (bddPsi H _) (bddPsi H _),
    DerivedArrowOver.id_comp, psi_step tw H h,
    ← H.pc.comp (tw.os m').r hst (by simp) _ _ hpp (NearbyCycleTower.le_pre _ s₀) (bddPsi H _) (bddPsi H _) (bddPsi H _),
    DerivedArrowOver.comp_assoc _ _ (tw.β s s₀ m) (fg := (tw.os m).r) (a := 0) (b := 0) (c := 0)
      hst (by simp) (by simp) (by simp) (by simp) (by simp),
    beta_spec tw s s₀ H m,
    ← DerivedArrowOver.comp_assoc _ _ (tw.φ s m) (ef := (tw.st m m' h).r) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) hst (by simp) (by simp) (by simp),
    H.pc.comp (tw.st m m' h).r (by simp) (by simp) _ (DerivedArrowOver.id _) hpp (hle0 m)
      (bddPsi H _) (bddPsi H _) (bddPsi H _),
    DerivedArrowOver.comp_id]
theorem divD_of_modification_cut {μ' : ModelModification Λ A} {j : J} {r : ℚ} (h : μ'.Cut Δ j r) : DegreeFunctionLocallyComparable ν Δ μ'.a j r := by
  intro x
  obtain ⟨V, a, hV, t, hx, ht, hv, hd⟩ := h x
  refine ⟨V, a, hV, t, hx, ht, hv, ?_⟩
  have e : μ'.B.cst V t = μ'.B.M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (globalConstant (μ'.a ≫ A.f) t) := by
    rw [μ'.ov]; rfl
  rw [← e]; exact hd
theorem d_step {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') :
    (tw.st m' m'' h').d ≫ (tw.st m m' h).d = (tw.st m m'' (h.trans h')).d := by
  have := g_mono (tw.μs m).B
  rw [← cancel_mono (tw.μs m).B.g, Category.assoc, (tw.st m m' h).wd, ← Category.assoc, (tw.st m' m'' h').wd,
    Category.assoc, tw.st_comp m m' m'' h h', (tw.st m m'' _).wd]
theorem rho_rho (H : TwHyp Λ A)
    (hleP : ∀ m m' (h : m ≤ m'), (tw.P s m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m)) (m m' m'' : ℕ) (h : m ≤ m')
    (h' : m' ≤ m'') : (tw.ρ s m' m'' h').comp (tw.ρ s m m' h) (𝟙 _) 0 = tw.ρ s m m'' (h.trans h') := by
  have h1 := tw.st_r m m' h
  have h2 := tw.st_r m' m'' h'
  have h3 := tw.st_r m m'' (h.trans h')
  have h4 := tw.st_comp m m' m'' h h'
  apply (phi_push tw s H m'' 0 0 (by simp) (tw.W s m)).1
  simp only
  rw [← DerivedArrowOver.comp_assoc _ (tw.ρ s m' m'' h') (tw.ρ s m m' h) (ef := (tw.os m'').r) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    rho_spec tw s H m' m'' h',
    DerivedArrowOver.comp_assoc _ (tw.φ s m') (tw.ρ s m m' h) (fg := (tw.os m').r) (a := 0) (b := 0) (c := 0)
      h2 (by simp) (by simp) (by simp) (by simp) (by simp),
    rho_spec tw s H m m' h,
    ← DerivedArrowOver.comp_assoc _ _ (tw.φ s m) (ef := (tw.st m m'' (h.trans h')).r) (a := 0) (b := 0) (c := 0)
      h4 h1 h3 (by simp) (by simp) (by simp),
    H.pc.comp (tw.st m m'' (h.trans h')).r h4 (by simp) _ _ (hleP m' m'' h') (hleP m m' h)
      (bddPsi H _) (bddPsi H _) (bddPsi H _),
    NearbyCycleTower.psi_comp H.ps _ _ _ _ _ _ _ h4 (by rw [d_step tw h h']; exact (tw.st m m'' _).wd),
    psi_congr _ (d_step tw h h') _ (tw.st m m'' (h.trans h')).wd, rho_spec tw s H m m'' (h.trans h')]
end NearbyCycleTower
end
section
namespace NearbyCycleTower
open NearbyCycleTower NearbyCycleTower
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
theorem twHyp_of_properties (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    (Δ : DegreeFunctions ν A J) : TwHyp Λ A :=
  ⟨hP, NearbyCycleTower.nearbyCycleProperties_of_modelProperties hM hl hL, fun B => ((hM O K hl hL).1 B).2.2.1,
    fun μ' μ o => ((hO O K hl hL ν A J Δ).1 μ' μ o).2.1⟩
theorem pre_le_tower_piece (hM : ModelProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (tw : ModificationTower ν Δ S d μ) (s s₀ : TruncationPiece μ.B.M)
    (hF : s₀.F = s.F) (hYY : s₀.Y ≤ s.Y) (ht : s₀.t = spP μ.B)
    (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) (m : ℕ) :
    (s₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (tw.P s m) :=
  NearbyCycleTower.le_s0 tw m s s₀ ((hM O K hl hL).1 _).2.2.2.2.2.2.2.2
    (((hM O K hl hL).2.2.2.1 _ _ (tw.os m).r (tw.os m).d (tw.os m).wd).2 (NearbyCycleTower.over_r_comp_f _)).2 hF hYY ht hpt
theorem tower_piece_le (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (tw : ModificationTower ν Δ S d μ)
    (s : TruncationPiece μ.B.M) (m m' : ℕ) (h : m ≤ m') : (tw.P s m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m) :=
  NearbyCycleTower.le_P tw h s ((hM O K hl hL).1 _).2.2.2.2.2.2.2.2
    (fun T S' hR => ((hO O K hl hL ν A J Δ).1 _ _ (tw.st m m' h)).2.2.2.1 T S' hR)
theorem tower_arrows_compatible (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
    (tw : ModificationTower ν Δ S d μ) (s s₀ : TruncationPiece μ.B.M) (hF : s₀.F = s.F) (hYY : s₀.Y ≤ s.Y) (ht : s₀.t = spP μ.B)
    (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) :
    (∀ m m' (h : m ≤ m'), (tw.β s s₀ m').comp (tw.ρ s m m' h) (𝟙 _) 0 = tw.β s s₀ m) ∧
    ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''),
      (tw.ρ s m' m'' h').comp (tw.ρ s m m' h) (𝟙 _) 0 = tw.ρ s m m'' (h.trans h') :=
  ⟨beta_rho tw s s₀ (twHyp_of_properties hP hM hO hl hL Δ) (pre_le_tower_piece hM hl hL tw s s₀ hF hYY ht hpt) (tower_piece_le hM hO hl hL tw s),
    rho_rho tw s (twHyp_of_properties hP hM hO hl hL Δ) (tower_piece_le hM hO hl hL tw s)⟩
end NearbyCycleTower
end
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing AbelianDirectSystem
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem strictStalkColimitOutside_main (hS : StalkwiseColimitIsGlobal Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) (hY : StalkColimitOnOpen Λ l) : StrictStalkColimitOutside Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx hx' R _ _ g r hg hgx hsm
  obtain ⟨hB, hB₀⟩ := GeometricPointStalkColimit.bdd_tower_and_bdd_nearbyCycles hP hM hl hL tw s s₀
  have hc' := NearbyCycleTower.tower_arrows_compatible hP hM hO hl hL tw s s₀ hF hYY ht hpt
  let Sy : DerivedDirectSystem Λ μ.B.M := ⟨tw.W s, s₀.ob (μ.B.Ψ Λ), tw.ρ s, tw.β s s₀, hc'.1, hc'.2⟩
  have hg0 : ∀ B : IntegralModel₂ O K, (B.Ψ Λ).IsGE 0 := fun B => ((hM O K hl hL).1 B).2.2.1
  have hN : ∀ B : IntegralModel₂ O K, TopologicalSpace.NoetherianSpace B.M := fun B => ((hM O K hl hL).1 B).1
  have hW : ∀ m, (tw.W s m).IsGE 0 := fun m =>
    StalkColimitPushforward.push_isGE (derivedPushArrow_push _ ⟨0, (hP.bdd _ 0 (hg0 _)).1⟩) 0 (hP.bdd _ 0 (hg0 _)).1
  have h0 : (s₀.ob (μ.B.Ψ Λ)).IsGE 0 := (hP.bdd _ 0 (hg0 _)).1
  have hsF : ∀ p, g p ∉ s.F := fun p hp => hx' (by
    have e : x.pt = g (specMapOfRingHom₂ (r.comp (residue R)) (closedPoint x.Ω)) := by
      show x.x (closedPoint x.Ω) = _
      rw [← hgx]; rfl
    rw [e]; exact ((StalkColimitPushforward.spec_pt r p).map g.base.hom.continuous).mem_closed s.cF hp)
  have : IsQuasiCompactSeparated (Sp R) := ⟨inferInstance, inferInstance⟩
  have := hN μ.B
  have : IsQuasiCompactSeparated s.Y := StalkColimitPushforward.quasiSeparated_open s.Y
  have : IsQuasiCompactSeparated s₀.Y := StalkColimitPushforward.quasiSeparated_open s₀.Y
  have : IsQuasiCompactSeparated (g ⁻¹ᵁ s.Y : SmallScheme₂) := StalkColimitPushforward.qs_preimage_of_isProEt hg s.Y
  have bW : ∀ m n, Function.Bijective fun y : PullbackHypercohomologyAlong (tw.W s m) g n =>
      y.res (g ⁻¹ᵁ s.Y).ι ((g ⁻¹ᵁ s.Y).ι ≫ g) rfl := by
    intro m n
    have := hN (tw.μs m).B
    have : IsQuasiCompactSeparated (tw.P s m).Y := StalkColimitPushforward.quasiSeparated_open _
    exact PieceRestrictionBijection.res_bij_push (tw.os m).pbc ⟨0, (hP.bdd _ 0 (hg0 _)).1⟩ (tw.φ s m) (derivedPushArrow_push _ ⟨0, (hP.bdd _ 0 (hg0 _)).1⟩)
      hg (IsPullback.of_hasPullback (tw.os m).r g) s.Y (tw.P s m).Y rfl (fun p t e hp => hsF t (by rw [← e]; exact hp))
      (PieceRestrictionBijection.rkOff_piece hP (tw.P s m) ⟨0, hg0 _⟩) n
  have hZ0 : g ⁻¹ᵁ s₀.Y ≤ g ⁻¹ᵁ s.Y := fun p hp => hYY hp
  have ee : ∀ n (y : PullbackHypercohomologyAlong (s₀.ob (μ.B.Ψ Λ)) g n), y.res (g ⁻¹ᵁ s₀.Y).ι ((g ⁻¹ᵁ s₀.Y).ι ≫ g) rfl =
      (y.res (g ⁻¹ᵁ s.Y).ι ((g ⁻¹ᵁ s.Y).ι ≫ g) rfl).res ((Sp R).homOfLE hZ0) ((g ⁻¹ᵁ s₀.Y).ι ≫ g)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) := fun n y => by
    rw [PullbackHypercohomologyAlong.res_res]; congr 1; exact (Scheme.homOfLE_ι _ _).symm
  have b0 : ∀ n, Function.Injective fun y : PullbackHypercohomologyAlong (s₀.ob (μ.B.Ψ Λ)) g n =>
      y.res (g ⁻¹ᵁ s.Y).ι ((g ⁻¹ᵁ s.Y).ι ≫ g) rfl := by
    intro n y₁ y₂ h
    apply (StalkColimitRestriction.res_bij_open hg s₀.Y (F := s₀.F) (by rw [hF]; exact hsF) hB₀ (PieceRestrictionBijection.rkOff_piece hP s₀ ⟨0, hg0 _⟩) n).1
    simp only at h ⊢
    rw [ee, ee, h]
  have hZ : IsCohomologyColimitAt Λ Sy.W Sy.W₀ Sy.ρ Sy.β ((g ⁻¹ᵁ s.Y).ι ≫ g) :=
    (isCohomologyColimitAt_iff Sy _).2 fun n => IteratedPullbackColimit.ci_on hS Sy 0 hW h0 _ (fun y => hY O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht
      hpt tw _ (by
        have hm : (g ⁻¹ᵁ s.Y).ι y.pt ∈ (g ⁻¹ᵁ s.Y : Set (Sp R)) := by
          rw [← Scheme.Opens.range_ι (g ⁻¹ᵁ s.Y)]; exact Set.mem_range_self _
        exact hm)) n
  exact StalkColimitPushforward.isCohomologyColimitAt_of_comp Sy (g ⁻¹ᵁ s.Y).ι rfl bW b0 hZ
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
section
namespace ValuationDegreeEvaluation
variable {O : Type} [CommRing O]
theorem v_one [Nontrivial O] (ν : TraitValuation O) : ν.v 1 = 0 := by
  have := ν.mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at this; linarith
theorem v_pos [Nontrivial O] (ν : TraitValuation O) {a : O} (ha : a ≠ 0) (hu : ¬ IsUnit a) : 0 < ν.v a := by
  by_contra h
  exact hu (isUnit_of_dvd_one ((ν.dvd a 1 ha one_ne_zero).2 (by rw [v_one]; exact not_lt.1 h)))
theorem red_basicOpen [IsLocalRing O] {X : SmallScheme₂} (y : Sp O ⟶ X) {V : X.Opens} (h : ⊤ ≤ y ⁻¹ᵁ V) (c : Γ(X, V)) :
    y (closedPoint O) ∈ X.basicOpen c ↔ IsUnit ((Scheme.ΓSpecIso (.of O)).hom (y.appLE V ⊤ h c)) := by
  have key : closedPoint O ∈ (Sp O).basicOpen (y.appLE V ⊤ h c) ↔ y (closedPoint O) ∈ X.basicOpen c := by
    rw [Scheme.basicOpen_appLE]
    exact ⟨fun h' => h'.2, fun h' => ⟨trivial, h'⟩⟩
  rw [← key, basicOpen_eq_of_affine']
  show _ ∉ (closedPoint O).asIdeal ↔ _
  show _ ∉ maximalIdeal O ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
section mdl
variable {K : Type} [Field K] [Algebra O K] [Trait O K]
theorem red_pt {A : IntegralModel₂ O K} (y : A.Pt) : y.red.pt = y.1 (closedPoint O) := by
  show y.1 ((specMapOfRingHom₂ (residue O)) (closedPoint _)) = _
  congr 1
  exact IsLocalRing.comap_closedPoint (residue O)
theorem ev_id (φ : Sp O ⟶ Sp O) (hφ : φ = 𝟙 _) (e) (t : O) :
    (Scheme.ΓSpecIso (.of O)).hom (φ.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of O)).inv t)) = t := by
  subst hφ
  have h1 : Scheme.Hom.appLE (𝟙 (Sp O)) ⊤ ⊤ e = 𝟙 _ := by
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    erw [Category.id_comp]
    exact (Sp O).presheaf.map_id _
  rw [h1]; simp
theorem ev_cst {B : IntegralModel₂ O K} (y : B.Pt) {V : B.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ V) (t : O) : y.ev h (B.cst V t) = t := by
  show (Scheme.ΓSpecIso (.of O)).hom (y.1.appLE V ⊤ h (B.f.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of O)).inv t))) = t
  have e1 : y.1.appLE V ⊤ h (B.f.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of O)).inv t)) =
      (y.1 ≫ B.f).appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of O)).inv t) := by
    rw [← Scheme.Hom.appLE_comp_appLE]; rfl
  rw [e1]; exact ev_id _ y.2 _ t
theorem gen_basicOpen (B : IntegralModel₂ O K) (V : B.M.Opens) {t₀ : O} (h0 : t₀ ≠ 0) {x : B.M} (hV : x ∈ V)
    (hx : x ∈ Set.range B.g) : x ∈ B.M.basicOpen (B.cst V t₀) := by
  have hb := Scheme.basicOpen_appLE B.f V ⊤ le_top ((Scheme.ΓSpecIso (.of O)).inv t₀)
  have hm : x ∈ V ⊓ B.f ⁻¹ᵁ (Sp O).basicOpen ((Scheme.ΓSpecIso (.of O)).inv t₀) := ⟨hV, ?_⟩
  · rw [← hb] at hm; exact hm
  show B.f x ∈ (Sp O).basicOpen ((Scheme.ΓSpecIso (.of O)).inv t₀)
  rw [basicOpen_eq_of_affine]
  obtain ⟨w, rfl⟩ := hx
  have e : B.f (B.g w) = (specMapOfRingHom₂ (algebraMap O K)) (B.fG w) := by
    show (B.g ≫ B.f) w = (B.fG ≫ specMapOfRingHom₂ (algebraMap O K)) w
    rw [B.sq.w]
  rw [e]
  show t₀ ∉ Ideal.comap (algebraMap O K) (B.fG w).asIdeal
  have := (B.fG w).isPrime
  have hb : (B.fG w).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rw [hb, ← RingHom.ker_eq_comap_bot, RingHom.mem_ker]
  have := (inferInstance : Trait O K).fr
  exact fun h => h0 ((IsFractionRing.injective O K) (by rw [h, map_zero]))
end mdl
end ValuationDegreeEvaluation
end
section
namespace ValuationDegreeEvaluation
open ValuationDegreeEvaluation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem res_appLE {X Z : SmallScheme₂} (f : X ⟶ Z) {U : Z.Opens} {V V' : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (hV : V' ≤ V)
    (s : Γ(Z, U)) : rsF hV (f.appLE U V e s) = f.appLE U V' (hV.trans e) s := by
  rw [rsF, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
theorem appLE_congr {X Z : SmallScheme₂} {f g : X ⟶ Z} (h : f = g) (U : Z.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by subst h; rfl
theorem appLE_cst {A B : IntegralModel₂ O K} (q : B.M ⟶ A.M) (hq : q ≫ A.f = B.f) {U : A.M.Opens} {V : B.M.Opens}
    (h : V ≤ q ⁻¹ᵁ U) (t : O) : q.appLE U V h (A.cst U t) = B.cst V t := by
  have key : ∀ (e₁ : U ≤ A.f ⁻¹ᵁ ⊤) (e₂ : V ≤ B.f ⁻¹ᵁ ⊤) (s : Γ(Sp O, ⊤)),
      q.appLE U V h (A.f.appLE ⊤ U e₁ s) = B.f.appLE ⊤ V e₂ s := by
    intro e₁ e₂ s
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, appLE_congr hq]
  exact key _ _ _
theorem appLE_apply_comp {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (U V W e₁ e₂) (s : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ s) = (f ≫ g).appLE U W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {μ : ModelModification Λ A}
theorem div_near (hpc : ∀ (T : Set μ.B.M), IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T)
    (hmA : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (hmB : ∀ (U : μ.B.M.Opens) (y : μ.B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (Y : μ.B.M.Opens) (j : J) (r : ℚ) (hc : μ.Cut Δ j r)
    (hdeg : ∀ y : μ.B.Pt, y.red.pt ∈ Y → Δ.deg j (y.map μ.a μ.ov) ≤ r) (x : μ.B.M) (hx : x ∈ Y) :
    ∃ (V : μ.B.M.Opens) (a : Δ.I) (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O), x ∈ V ∧ V ≤ Y ∧ t ≠ 0 ∧ ν.v t = r ∧
      μ.a.appLE (Δ.U a) V h (Δ.δ a j) ∣ μ.B.cst V t := by
  obtain ⟨V₀, a, h₀, t, hx₀, ht, hv, hd⟩ := hc x
  rcases hd with hd | hd
  · obtain ⟨c, hcd⟩ := hd
    obtain ⟨t₀, ht₀, hdv⟩ := Δ.dv a j
    have hdv' : μ.a.appLE (Δ.U a) V₀ h₀ (Δ.δ a j) ∣ μ.B.cst V₀ t₀ := by
      have := map_dvd (μ.a.appLE (Δ.U a) V₀ h₀).hom hdv
      rwa [appLE_cst μ.a μ.ov] at this
    have hcx : x ∈ μ.B.M.basicOpen c := by
      by_contra hxc
      by_cases hxs : x ∈ μ.B.sp
      · have hT : IsLocallyClosed (((V₀ ⊓ Y : μ.B.M.Opens) : Set μ.B.M) ∩ (μ.B.M.basicOpen c : Set μ.B.M)ᶜ ∩ μ.B.sp) :=
          ((V₀ ⊓ Y).isOpen.isLocallyClosed.inter (μ.B.M.basicOpen c).isOpen.isClosed_compl.isLocallyClosed).inter
            μ.B.isClosed_sp₂.isLocallyClosed
        obtain ⟨y, hy⟩ := hpc _ hT (fun _ h => h.2) ⟨x, ⟨⟨hx₀, hx⟩, hxc⟩, hxs⟩
        have hyV : y.red.pt ∈ V₀ := hy.1.1.1
        have hyY : y.red.pt ∈ Y := hy.1.1.2
        have hyc : y.red.pt ∉ μ.B.M.basicOpen c := hy.1.2
        have hle := hdeg y hyY
        have hV₀ : ⊤ ≤ y.1 ⁻¹ᵁ V₀ := (hmB V₀ y).1 hyV
        have hU : ⊤ ≤ (y.map μ.a μ.ov).1 ⁻¹ᵁ Δ.U a :=
          (hmA _ _).1 (by rw [NearbyCycleTower.red_map]; exact h₀ hyV)
        rw [Δ.deg_eq a j _ hU] at hle
        have e1 : (y.map μ.a μ.ov).ev hU (Δ.δ a j) = y.ev hV₀ (μ.a.appLE (Δ.U a) V₀ h₀ (Δ.δ a j)) := by
          simp only [Pt.ev]
          rw [appLE_apply_comp]; rfl
        have hct := ev_cst y hV₀ t
        have hct₀ := ev_cst y hV₀ t₀
        simp only [Pt.ev] at hct hct₀
        have hev : y.ev hV₀ (μ.B.cst V₀ t * c) = t * y.ev hV₀ c := by
          simp only [Pt.ev, map_mul]; rw [hct]
        rw [e1, hcd] at hle
        rw [hev] at hle
        have hnu : ¬ IsUnit (y.ev hV₀ c) := by
          intro hu; apply hyc; rw [red_pt]; exact (red_basicOpen y.1 hV₀ c).2 hu
        have hne : y.ev hV₀ c ≠ 0 := by
          intro h0
          obtain ⟨e, he⟩ := hdv'
          have h5 := congrArg (fun s => (Scheme.ΓSpecIso (.of O)).hom (y.1.appLE V₀ ⊤ hV₀ s)) he
          simp only [hct₀, hcd, map_mul] at h5
          simp only [Pt.ev] at h0
          rw [h0, mul_zero, zero_mul] at h5
          exact ht₀ h5
        have := (inferInstance : Trait O K).dom
        have hpos := v_pos ν hne hnu
        rw [ν.mul t _ ht hne] at hle
        linarith
      · have hxg : x ∈ Set.range μ.B.g := by
          by_contra h'; exact hxs h'
        have h1 := gen_basicOpen μ.B V₀ ht₀ hx₀ hxg
        obtain ⟨e, he⟩ := hdv'
        rw [he, hcd, Scheme.basicOpen_mul, Scheme.basicOpen_mul] at h1
        exact hxc h1.1.2
    have hV : Y ⊓ μ.B.M.basicOpen c ≤ V₀ := inf_le_right.trans (Scheme.basicOpen_le _ _)
    refine ⟨Y ⊓ μ.B.M.basicOpen c, a, hV.trans h₀, t, ⟨hx, hcx⟩, inf_le_left, ht, hv, ?_⟩
    rw [← res_appLE μ.a h₀ hV, hcd]
    have hm : rsF hV (μ.B.cst V₀ t * c) = rsF hV (μ.B.cst V₀ t) * rsF hV c := by simp only [rsF, map_mul]
    have hcst : rsF hV (μ.B.cst V₀ t) = μ.B.cst _ t := res_appLE μ.B.f _ hV _
    rw [hm, hcst]
    have hu : IsUnit (rsF hV c) := by
      have h2 := μ.B.M.toRingedSpace.isUnit_res_basicOpen c
      have h3 : rsF hV c = rsF (inf_le_right : Y ⊓ μ.B.M.basicOpen c ≤ μ.B.M.basicOpen c)
          (rsF (Scheme.basicOpen_le _ _) c) := by
        simp only [rsF, ← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
      rw [h3]; exact h2.map _
    exact hu.mul_right_dvd.2 dvd_rfl
  · refine ⟨V₀ ⊓ Y, a, inf_le_left.trans h₀, t, ⟨hx₀, hx⟩, inf_le_right, ht, hv, ?_⟩
    have hcst : rsF (inf_le_left : V₀ ⊓ Y ≤ V₀) (μ.B.cst V₀ t) = μ.B.cst (V₀ ⊓ Y) t := res_appLE μ.B.f _ inf_le_left _
    rw [← res_appLE μ.a h₀ inf_le_left, ← hcst]
    exact map_dvd _ hd
theorem div_mono {V V' : μ.B.M.Opens} (hV : V' ≤ V) {a : Δ.I} (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (j : J) {t : O}
    (hd : μ.a.appLE (Δ.U a) V h (Δ.δ a j) ∣ μ.B.cst V t) :
    μ.a.appLE (Δ.U a) V' (hV.trans h) (Δ.δ a j) ∣ μ.B.cst V' t := by
  have hcst : rsF hV (μ.B.cst V t) = μ.B.cst V' t := res_appLE μ.B.f _ hV _
  rw [← res_appLE μ.a h hV, ← hcst]; exact map_dvd _ hd
theorem div_near_fin (hpc : ∀ (T : Set μ.B.M), IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty →
      ∃ y : μ.B.Pt, y.red.pt ∈ T)
    (hmA : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (hmB : ∀ (U : μ.B.M.Opens) (y : μ.B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (Y : μ.B.M.Opens) (S : Finset J) (d : J → ℚ) (hc : ∀ j ∈ S, μ.Cut Δ j (d j))
    (hdeg : ∀ y : μ.B.Pt, y.red.pt ∈ Y → ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) (x : μ.B.M) (hx : x ∈ Y) :
    ∃ V : μ.B.M.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ Y ∧ ∀ j ∈ S, ∃ (a : Δ.I) (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O),
      t ≠ 0 ∧ ν.v t = d j ∧ μ.a.appLE (Δ.U a) V h (Δ.δ a j) ∣ μ.B.cst V t := by
  classical
  have key : ∀ S' : Finset J, S' ⊆ S → ∃ V : μ.B.M.Opens, x ∈ V ∧ V ≤ Y ∧ ∀ j ∈ S', ∃ (a : Δ.I)
      (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O), t ≠ 0 ∧ ν.v t = d j ∧ μ.a.appLE (Δ.U a) V h (Δ.δ a j) ∣ μ.B.cst V t := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => exact fun _ => ⟨Y, hx, le_rfl, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j S' hj ih =>
      intro hS
      obtain ⟨V, hxV, hVY, hV⟩ := ih ((Finset.subset_insert j S').trans hS)
      obtain ⟨V', a', h', t', hxV', hV'Y, ht', hv', hd'⟩ := div_near hpc hmA hmB Y j (d j) (hc j (hS (Finset.mem_insert_self j S')))
        (fun y hy => hdeg y hy j (hS (Finset.mem_insert_self j S'))) x hx
      refine ⟨V ⊓ V', ⟨hxV, hxV'⟩, inf_le_left.trans hVY, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨a', inf_le_right.trans h', t', ht', hv', div_mono inf_le_right h' i hd'⟩
      · obtain ⟨a, h, t, ht, hv, hd⟩ := hV i hi
        exact ⟨a, inf_le_left.trans h, t, ht, hv, div_mono inf_le_left h i hd⟩
  obtain ⟨V, hxV, hVY, hV⟩ := key S subset_rfl
  obtain ⟨U', hU', hxU', hU'V⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 μ.B.M.isBasis_affineOpens hxV
  refine ⟨U', hU', hxU', hU'V.trans hVY, fun j hj => ?_⟩
  obtain ⟨a, h, t, ht, hv, hd⟩ := hV j hj
  exact ⟨a, hU'V.trans h, t, ht, hv, div_mono hU'V h j hd⟩
end ValuationDegreeEvaluation
end
section y0
namespace ValuationDegreeEvaluation
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem v_unit [Nontrivial O] (ν : TraitValuation O) {u : O} (hu : IsUnit u) : ν.v u = 0 := by
  have h1 := (ν.dvd u 1 hu.ne_zero one_ne_zero).1 hu.dvd
  have h2 := (ν.dvd 1 u one_ne_zero hu.ne_zero).1 (one_dvd u)
  rw [v_one] at h1 h2; linarith
theorem unit_of_v [Nontrivial O] (ν : TraitValuation O) {a : O} (ha : a ≠ 0) (h : ν.v a = 0) : IsUnit a :=
  isUnit_of_dvd_one ((ν.dvd a 1 ha one_ne_zero).2 (by rw [v_one, h]))
theorem mem_basicOpen_prod {X : SmallScheme₂} {U : X.Opens} {J : Type} (S : Finset J) (σ : J → Γ(X, U)) {z : X} (hz : z ∈ U) :
    z ∈ X.basicOpen (∏ j ∈ S, σ j) ↔ ∀ j ∈ S, z ∈ X.basicOpen (σ j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_imp_iff, imp_true_iff, iff_true]
    rw [X.basicOpen_of_isUnit isUnit_one]; exact hz
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Scheme.basicOpen_mul]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h1
      · exact ih.1 h2 i hi
    · intro h
      exact ⟨h j (Finset.mem_insert_self j S), ih.2 fun i hi => h i (Finset.mem_insert_of_mem hi)⟩
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {μ : ModelModification Λ A}
theorem deg_ev (hmA : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) {W : μ.B.M.Opens} {a : Δ.I}
    (h : W ≤ μ.a ⁻¹ᵁ Δ.U a) (j : J) (y : μ.B.Pt) (hW : ⊤ ≤ y.1 ⁻¹ᵁ W) (hyW : y.red.pt ∈ W) :
    Δ.deg j (y.map μ.a μ.ov) = ν.v (y.ev hW (μ.a.appLE (Δ.U a) W h (Δ.δ a j))) := by
  have hU : ⊤ ≤ (y.map μ.a μ.ov).1 ⁻¹ᵁ Δ.U a := (hmA _ _).1 (by rw [NearbyCycleTower.red_map]; exact h hyW)
  rw [Δ.deg_eq a j _ hU]
  congr 1
  simp only [Pt.ev]
  rw [appLE_apply_comp]; rfl
theorem y0_eq (hpc : ∀ (T : Set μ.B.M), IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T)
    (hmA : ∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (hmB : ∀ (U : μ.B.M.Opens) (y : μ.B.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U)
    (S : Finset J) (d : J → ℚ) (s s₀ : TruncationPiece μ.B.M) (hsp : μ.B.spᶜ ⊆ s₀.Y)
    (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j))
    (W : μ.B.M.Opens) (hWY : W ≤ s.Y) (a : J → Δ.I) (hW : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j)) (t : J → O)
    (ht : ∀ j ∈ S, t j ≠ 0) (hv : ∀ j ∈ S, ν.v (t j) = d j) (σ : J → Γ(μ.B.M, W))
    (hσ : ∀ j (hj : j ∈ S), μ.a.appLE (Δ.U (a j)) W (hW j hj) (Δ.δ (a j) j) * σ j = μ.B.cst W (t j)) :
    ∀ z ∈ W, (z ∈ s₀.Y ↔ z ∈ μ.B.M.basicOpen (∏ j ∈ S, σ j)) := by
  have := (inferInstance : Trait O K).dom
  have hgen : ∀ z ∈ W, z ∉ μ.B.sp → z ∈ μ.B.M.basicOpen (∏ j ∈ S, σ j) := by
    intro z hz hzs
    rw [mem_basicOpen_prod S σ hz]
    intro j hj
    have hzg : z ∈ Set.range μ.B.g := by by_contra h'; exact hzs h'
    have h1 := gen_basicOpen μ.B W (ht j hj) hz hzg
    rw [← hσ j hj, Scheme.basicOpen_mul] at h1
    exact h1.2
  have hfact : ∀ y : μ.B.Pt, y.red.pt ∈ W → ∀ j ∈ S,
      (Δ.deg j (y.map μ.a μ.ov) = d j ↔ y.red.pt ∈ μ.B.M.basicOpen (σ j)) := by
    intro y hy j hj
    have hW' := (hmB W y).1 hy
    rw [deg_ev hmA (hW j hj) j y hW' hy, red_pt, red_basicOpen y.1 hW' (σ j)]
    have hct := ev_cst y hW' (t j)
    have hprod : y.ev hW' (μ.a.appLE (Δ.U (a j)) W (hW j hj) (Δ.δ (a j) j)) * y.ev hW' (σ j) = t j := by
      rw [← hct, ← hσ j hj]; simp only [Pt.ev, map_mul]
    have hne1 : y.ev hW' (μ.a.appLE (Δ.U (a j)) W (hW j hj) (Δ.δ (a j) j)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact ht j hj hprod.symm
    have hne2 : y.ev hW' (σ j) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod; exact ht j hj hprod.symm
    have hvv := ν.mul _ _ hne1 hne2
    rw [hprod] at hvv
    constructor
    · intro h
      have h0 : ν.v (y.ev hW' (σ j)) = 0 := by linarith [hv j hj]
      exact unit_of_v ν hne2 h0
    · intro hu
      have := v_unit ν (show IsUnit (y.ev hW' (σ j)) from hu)
      linarith [hv j hj]
  intro z hz
  constructor
  · intro hz0
    by_contra hzb
    by_cases hzs : z ∈ μ.B.sp
    · have hT : IsLocallyClosed (((W ⊓ s₀.Y : μ.B.M.Opens) : Set μ.B.M) ∩
          (μ.B.M.basicOpen (∏ j ∈ S, σ j) : Set μ.B.M)ᶜ ∩ μ.B.sp) :=
        ((W ⊓ s₀.Y).isOpen.isLocallyClosed.inter
          (μ.B.M.basicOpen (∏ j ∈ S, σ j)).isOpen.isClosed_compl.isLocallyClosed).inter μ.B.isClosed_sp₂.isLocallyClosed
      obtain ⟨y, hy⟩ := hpc _ hT (fun _ h => h.2) ⟨z, ⟨⟨hz, hz0⟩, hzb⟩, hzs⟩
      apply hy.1.2
      refine (mem_basicOpen_prod S σ hy.1.1.1).2 fun j hj => ?_
      exact (hfact y hy.1.1.1 j hj).1 (((hpt y (hWY hy.1.1.1)).2.1 hy.1.1.2) j hj)
    · exact hzb (hgen z hz hzs)
  · intro hzb
    by_contra hz0
    by_cases hzs : z ∈ μ.B.sp
    · have hT : IsLocallyClosed (((W ⊓ μ.B.M.basicOpen (∏ j ∈ S, σ j) : μ.B.M.Opens) : Set μ.B.M) ∩
          (s₀.Y : Set μ.B.M)ᶜ ∩ μ.B.sp) :=
        ((W ⊓ μ.B.M.basicOpen (∏ j ∈ S, σ j)).isOpen.isLocallyClosed.inter
          s₀.Y.isOpen.isClosed_compl.isLocallyClosed).inter μ.B.isClosed_sp₂.isLocallyClosed
      obtain ⟨y, hy⟩ := hpc _ hT (fun _ h => h.2) ⟨z, ⟨⟨hz, hzb⟩, hz0⟩, hzs⟩
      apply hy.1.2
      apply ((hpt y (hWY hy.1.1.1)).2).2
      intro j hj
      exact (hfact y hy.1.1.1 j hj).2 ((mem_basicOpen_prod S σ hy.1.1.1).1 hy.1.1.2 j hj)
    · exact hz0 (hsp hzs)
end ValuationDegreeEvaluation
end y0
section
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def StrictStalkColimitOnAffine : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ (tw : ModificationTower ν Δ S d μ) (x : GPt μ.B.M),
  x.pt ∈ s.Y → ∀ (W : μ.B.M.Opens), IsAffineOpen W → x.pt ∈ W → W ≤ s.Y → ∀ (a : J → Δ.I)
  (hW : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j)) (t : J → O) (σ : J → Γ(μ.B.M, W)), (∀ j ∈ S, t j ≠ 0) →
  (∀ j ∈ S, ν.v (t j) = d j) →
  (∀ j (hj : j ∈ S), μ.a.appLE (Δ.U (a j)) W (hW j hj) (Δ.δ (a j) j) * σ j = μ.B.cst W (t j)) →
  (∀ z ∈ W, (z ∈ s₀.Y ↔ z ∈ μ.B.M.basicOpen (∏ j ∈ S, σ j))) →
  ∀ (R : Type) [CommRing R] [SH R] (g : Sp R ⟶ μ.B.M) (r : ResidueField R →+* x.Ω), IsProEt g →
  specMapOfRingHom₂ (r.comp (residue R)) ≫ g = x.x → (x.Small → r.IsIntegral) → IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) g
variable {Λ l}
theorem strictStalkColimitOnOpen_of_loc (hM : ModelProperties Λ l) (h : StrictStalkColimitOnAffine Λ l) : StrictStalkColimitOnOpen Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx
  have hA := (hM O K hl hL).1
  have hpc := (hA μ.B).2.2.2.2.2.2.2.2
  have hmA := (hA A).2.2.2.2.2.2.2.1
  have hmB := (hA μ.B).2.2.2.2.2.2.2.1
  obtain ⟨W, hWa, hxW, hWY, hfin⟩ := ValuationDegreeEvaluation.div_near_fin hpc hmA hmB s.Y S d hc
    (fun y hy => (hpt y hy).1) x.pt hx
  obtain ⟨a₀, -⟩ := Δ.cov (μ.a x.pt)
  have hex : ∀ j, ∃ (a : Δ.I) (t : O), ∀ hj : j ∈ S, ∃ h : W ≤ μ.a ⁻¹ᵁ Δ.U a,
      t ≠ 0 ∧ ν.v t = d j ∧ μ.a.appLE (Δ.U a) W h (Δ.δ a j) ∣ μ.B.cst W t := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨a, h, t, h1, h2, h3⟩ := hfin j hj
      exact ⟨a, t, fun _ => ⟨h, h1, h2, h3⟩⟩
    · exact ⟨a₀, 1, fun hj' => absurd hj' hj⟩
  choose a t hat using hex
  have hW : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j) := fun j hj => (hat j hj).1
  have hσex : ∀ j, ∃ σ : Γ(μ.B.M, W), ∀ hj : j ∈ S,
      μ.a.appLE (Δ.U (a j)) W (hW j hj) (Δ.δ (a j) j) * σ = μ.B.cst W (t j) := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨σ, hσ⟩ := (hat j hj).2.2.2
      exact ⟨σ, fun _ => hσ.symm⟩
    · exact ⟨1, fun hj' => absurd hj' hj⟩
  choose σ hσ using hσex
  have ht' : ∀ j ∈ S, t j ≠ 0 := fun j hj => (hat j hj).2.1
  have hv' : ∀ j ∈ S, ν.v (t j) = d j := fun j hj => (hat j hj).2.2.1
  exact h O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx W hWa hxW hWY a hW t σ ht' hv' hσ
    (ValuationDegreeEvaluation.y0_eq hpc hmA hmB S d s s₀ hsp hpt W hWY a hW t ht' hv' σ hσ)
end
section
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem stalkColimitOfSystem_of_onOpen (hS : StalkwiseColimitIsGlobal Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) (hY : StalkColimitOnOpen Λ l) : StalkColimitOfSystem Λ l :=
  stalkColimitOfSystem_of_parts hP hM hY (stalkColimitOutside_of_strict hP hM (strictStalkColimitOutside_main hS hP hM hO hY))
theorem stalkColimitOfSystem_of_loc (hS : StalkwiseColimitIsGlobal Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) (hY : StrictStalkColimitOnAffine Λ l) : StalkColimitOfSystem Λ l :=
  stalkColimitOfSystem_of_onOpen hS hP hM hO (stalkColimitOnOpen_of_strict hP hM (strictStalkColimitOnOpen_of_loc hM hY))
end
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace TorsionFreeQuotientAlgebra
abbrev TFq (O B : Type) [CommRing O] [CommRing B] [Algebra O B] : Type :=
  B ⧸ Ideal.span (Submodule.torsion O B : Set B)
abbrev modelOpenAlgebra {O K : Type} [CommRing O] [Field K] [Algebra O K] (B : IntegralModel₂ O K) (W : B.M.Opens) : Algebra O Γ(B.M, W) :=
  ((B.f.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
def ChartAt (tw : ModificationTower ν Δ S d μ) (m : ℕ) (W : μ.B.M.Opens) (hW : IsAffineOpen W) (σ : J → Γ(μ.B.M, W)) (t' : O)
    (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ d j ≠ 0}) : Prop :=
  letI := modelOpenAlgebra μ.B W
  ∃ (Vm : (tw.μs m).B.M.Opens) (ch : (Vm : SmallScheme₂) ⟶ Sp (TFq O (NaiveChartFamily Γ(μ.B.M, W) (fun i => σ (ι i).1) t'))),
    IsIso ch ∧ Vm ≤ (tw.os m).r ⁻¹ᵁ W ∧
    ch ≫ specMapOfRingHom₂ (algebraMap Γ(μ.B.M, W) (TFq O (NaiveChartFamily Γ(μ.B.M, W) (fun i => σ (ι i).1) t'))) ≫ hW.isoSpec.inv ≫ W.ι =
      Vm.ι ≫ (tw.os m).r ∧
    (∀ y : (tw.μs m).B.Pt, y.red.pt ∈ (tw.os m).r ⁻¹ᵁ W →
      (y.red.pt ∈ Vm ↔ ∀ j ∈ S, (d j : ℝ) - tw.cs m ≤ Δ.deg j (y.map (tw.μs m).a (tw.μs m).ov))) ∧
    ((tw.os m).r ⁻¹ᵁ W : Set (tw.μs m).B.M) \ (tw.μs m).B.sp ⊆ Vm
end
end TorsionFreeQuotientAlgebra
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ChartV : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A), (∀ j ∈ S, μ.Cut Δ j (d j)) → ∀ (tw : ModificationTower ν Δ S d μ) (m : ℕ) (W : μ.B.M.Opens)
  (hW : IsAffineOpen W) (a : J → Δ.I) (hWa : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j)) (t : J → O) (σ : J → Γ(μ.B.M, W)),
  (∀ j ∈ S, t j ≠ 0) → (∀ j ∈ S, ν.v (t j) = d j) →
  (∀ j (hj : j ∈ S), μ.a.appLE (Δ.U (a j)) W (hWa j hj) (Δ.δ (a j) j) * σ j = μ.B.cst W (t j)) →
  ∀ t' : O, t' ≠ 0 → ν.v t' = tw.cs m → (∀ j ∈ S, d j = 0 ∨ tw.cs m ≤ d j) →
  ∀ (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ d j ≠ 0}), TorsionFreeQuotientAlgebra.ChartAt tw m W hW σ t' k ι
def StrictStalkColimitOfCharts : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ (tw : ModificationTower ν Δ S d μ) (x : GPt μ.B.M),
  x.pt ∈ s.Y → ∀ (W : μ.B.M.Opens) (hW : IsAffineOpen W), x.pt ∈ W → W ≤ s.Y → ∀ (a : J → Δ.I)
  (hWa : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j)) (t : J → O) (σ : J → Γ(μ.B.M, W)), (∀ j ∈ S, t j ≠ 0) →
  (∀ j ∈ S, ν.v (t j) = d j) →
  (∀ j (hj : j ∈ S), μ.a.appLE (Δ.U (a j)) W (hWa j hj) (Δ.δ (a j) j) * σ j = μ.B.cst W (t j)) →
  (∀ z ∈ W, (z ∈ s₀.Y ↔ z ∈ μ.B.M.basicOpen (∏ j ∈ S, σ j))) →
  (∀ (m : ℕ) (t' : O), t' ≠ 0 → ν.v t' = tw.cs m → (∀ j ∈ S, d j = 0 ∨ tw.cs m ≤ d j) →
    ∀ (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ d j ≠ 0}), TorsionFreeQuotientAlgebra.ChartAt tw m W hW σ t' k ι) →
  ∀ (R : Type) [CommRing R] [SH R] (g : Sp R ⟶ μ.B.M) (r : ResidueField R →+* x.Ω), IsProEt g →
  specMapOfRingHom₂ (r.comp (residue R)) ≫ g = x.x → (x.Small → r.IsIntegral) → IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) g
variable {Λ l}
theorem strictStalkColimitOnAffine_of_parts (hC : ChartV Λ l) (h : StrictStalkColimitOfCharts Λ l) : StrictStalkColimitOnAffine Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx W hW hxW hWY a hWa t σ ht' hv' hσ hy0
  exact h O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x hx W hW hxW hWY a hWa t σ ht' hv' hσ hy0
    (fun m t' h1 h2 h3 k ι => hC O K hl hL ν A J Δ S d μ hc tw m W hW a hWa t σ ht' hv' hσ t' h1 h2 h3 k ι)
theorem stalkColimitOfSystem_of_charts (hS : StalkwiseColimitIsGlobal Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) (hC : ChartV Λ l)
    (h : StrictStalkColimitOfCharts Λ l) : StalkColimitOfSystem Λ l :=
  stalkColimitOfSystem_of_loc hS hP hM hO (strictStalkColimitOnAffine_of_parts hC h)
end NearbyCycles
end
end
