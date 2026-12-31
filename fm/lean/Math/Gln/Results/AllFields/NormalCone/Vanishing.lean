import Gln.Results.Clauses.EtaleCohomology.Mixed.ModificationInjective
import Gln.Results.Clauses.EtaleCohomology.Mixed.Excision
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Restrict

open ModificationInjective (as₀)

variable {Λ : Type} [CommRing Λ] {O W F Z : Scheme.{0}}

def PushVan (p : W ⟶ O) (K : D Λ W) (T : Set O) : Prop := ∀ (M : D Λ O) (ψ : DerivedArrowOver p 0 K M), ψ.IsPush → VanOn M T

variable (Λ) in
def Van (p : W ⟶ O) (S : Set W) (T : Set O) : Prop := ∀ (J : D Λ W) (ι : DerivedArrowOver (𝟙 W) 0 (done Λ W) J), IsSub S ι → PushVan p J T

variable {p : W ⟶ O} {T : Set O}

theorem of_one {K : D Λ W} {M : D Λ O} {ψ : DerivedArrowOver p 0 K M} (h : ψ.IsPush) (v : VanOn M T) : PushVan p K T := fun M' ψ' h' => by
  obtain ⟨c, hc⟩ := (h' 0 0 rfl M).2 ψ
  replace hc : ψ'.comp c p 0 = ψ := hc
  exact VanOn.pull ((DerivedArrowOver.isPush_iff_isCartesianOfDegree c).1 (DerivedArrowOver.IsPush.of_comp _ _ (hc.symm ▸ h) h')) v

theorem of_push {e : F ⟶ W} {K' : D Λ F} {K : D Λ W} {c : DerivedArrowOver e 0 K' K} (hc : c.IsPush) {q : F ⟶ O} (w : e ≫ p = q) (h : PushVan q K' T) : PushVan p K T :=
  fun M _ hψ => h M _ (hc.comp hψ w (add_zero 0))

theorem van_tri {A B C : D Λ O} (R : Tri A B C) (hB : VanOn B T) (hC : VanOn C T) : VanOn A T :=
  fun x hx => (res_tri_b R x.x).1 (res_isCartesianOfDegree_of_isZero _ (hC x hx) (hB x hx))

theorem of_tri {A B C : D Λ W} (R : Tri A B C) (bA : Bdd A) (bB : Bdd B) (hB : PushVan p B T) (hC : PushVan p C T) : PushVan p A T := by
  obtain ⟨_, _, _, R', _, _, _, -, p₁, p₂, p₃⟩ := R.exists_push p bA bB
  exact of_one p₁ (van_tri R' (hB _ _ p₂) (hC _ _ p₃))

theorem van_lift {i : Z ⟶ O} {N : D Λ Z} {M : D Λ O} {χ : DerivedArrowOver i 0 N M} (c : χ.IsCartesianOfDegree) (v : VanOn N (i ⁻¹' T)) (x : GPt O) (hx : x.pt ∈ T)
    (y : Sp x.Ω ⟶ Z) (hy : y ≫ i = x.x) : IsZero ((derivedEtalePullback Λ x.x).obj M) :=
  res_isZero_tgt ((DerivedArrowOver.cart_isCartesianOfDegree y N).comp c hy (add_zero 0)) (v ⟨x.Ω, y⟩ (show (y ≫ i) (IsLocalRing.closedPoint x.Ω) ∈ T from hy ▸ hx))

theorem of_closed {p' : F ⟶ Z} (i : Z ⟶ O) [IsClosedImmersion i] {K : D Λ F} (b : Bdd K) (h : PushVan p' K (i ⁻¹' T)) : PushVan (p' ≫ i) K T := by
  obtain ⟨a, _⟩ := b
  obtain ⟨N, ψ, _, hψ⟩ := DerivedArrowOver.exists_push p' K a
  obtain ⟨M, χ, -, hχ⟩ := DerivedArrowOver.exists_push i N a
  refine of_one (hψ.comp hχ rfl (add_zero 0)) fun x hx => ?_
  by_cases r : x.pt ∈ Set.range i
  · obtain ⟨y, hy⟩ := res_factor_closed i x r
    exact van_lift hχ.isCartesianOfDegree_closed (h N ψ hψ) x hx y hy
  · exact hχ.vanOn_closed x r

theorem of_open {j : Z ⟶ O} [IsOpenImmersion j] {j' : F ⟶ W} {p' : F ⟶ Z} (sq : IsPullback j' p' p j) {K' : D Λ F} {K : D Λ W} {χ : DerivedArrowOver j' 0 K' K}
    (c : χ.IsCartesianOfDegree) (b : Bdd K) (h : PushVan p' K' (j ⁻¹' T)) : PushVan p K (T ∩ Set.range j) := fun M ψ hψ x hx => by
  obtain ⟨ψ', bc⟩ := exists_isBC sq ψ χ (DerivedArrowOver.cartesianArrow j M) c (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨y, hy⟩ := res_factor_open j x hx.2
  exact van_lift bc.c₂ (h _ ψ' (baseChangeAlong_etale p j _ _ _ _ bc b hψ)) x hx.1 y hy

theorem sub_bdd {S : Set W} {J : D Λ W} {ι : DerivedArrowOver (𝟙 W) 0 (done Λ W) J} (h : IsSub S ι) : Bdd J := ⟨0, h.isGE 0⟩

theorem sub_pull (g : F ⟶ W) {S : Set W} (hS : IsClosed S) {J : D Λ W} {ι : DerivedArrowOver (𝟙 W) 0 (done Λ W) J} (h : IsSub S ι)
    {J' : D Λ F} {ι' : DerivedArrowOver (𝟙 F) 0 (done Λ F) J'} (h' : IsSub (g ⁻¹' S) ι') : ∃ χ : DerivedArrowOver g 0 J' J, χ.IsCartesianOfDegree := by
  obtain ⟨χ, w, -⟩ := IsSub.lift (DerivedArrowOver.u g) h' h (hS.preimage g.continuous) subset_rfl
  exact ⟨χ, IsSub.lift_isCartesianOfDegree _ h' h (DerivedArrowOver.cst_isCartesianOfDegree _) w⟩

theorem sub_comp {S S' : Set W} {K J J' : D Λ W} {ι : DerivedArrowOver (𝟙 W) 0 K J} {a : DerivedArrowOver (𝟙 W) 0 J J'} (h : IsSub S ι) (h' : IsSub S' a) :
    IsSub (S ∪ S') (ι.comp a (𝟙 W) 0) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases r : x.pt ∈ S'
    · exact h'.1 x r
    · exact res_isZero_tgt (h'.2 x r) (h.1 x (hx.resolve_right r))
  · rw [← as₀ _ _ _ (𝟙 W) (Category.comp_id _) (Category.comp_id _)]
    exact (res_comp_iff (h'.2 x fun r => hx (.inr r)) _).1 (h.2 x fun r => hx (.inl r))

theorem Van.open {j : Z ⟶ O} [IsOpenImmersion j] {j' : F ⟶ W} {p' : F ⟶ Z} (sq : IsPullback j' p' p j) {S : Set W} (hS : IsClosed S)
    (h : Van Λ p' (j' ⁻¹' S) (j ⁻¹' T)) : Van Λ p S (T ∩ Set.range j) := fun J ι hι => by
  obtain ⟨J', _, R, s, -⟩ := exists_res_tri (hS.preimage j'.continuous) (done Λ F)
  obtain ⟨χ, c⟩ := sub_pull j' hS hι s
  exact of_open sq c (sub_bdd hι) (h _ _ s)

theorem Van.step {i : Z ⟶ O} [IsClosedImmersion i] {i' : F ⟶ W} [IsClosedImmersion i'] {p' : F ⟶ Z} (w : i' ≫ p = p' ≫ i) {S : Set W} (hS : IsClosed S)
    (h : Van Λ p S T) (h' : Van Λ p' (i' ⁻¹' S) (i ⁻¹' T)) : Van Λ p (S ∪ Set.range i') T := fun J ι hι => by
  have cl := i'.isClosedEmbedding.isClosed_range
  obtain ⟨J₂, _, R₂, s₂, -⟩ := exists_res_tri hS (done Λ W)
  obtain ⟨J₁, P, R, s, r, -⟩ := exists_res_tri cl J₂
  obtain ⟨J', _, R', s', -⟩ := exists_res_tri (hS.preimage i'.continuous) (done Λ F)
  obtain ⟨χ, c⟩ := sub_pull i' hS s₂ s'
  obtain ⟨φ, hφ, -⟩ := IsRes.exists_push i' r c
  have s₁ := sub_comp s₂ s
  obtain ⟨a, ha⟩ := sub_pull (𝟙 W) (hS.union cl) hι s₁
  exact of_push ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a).2 ha) (Category.id_comp p)
    (of_tri R (sub_bdd s₁) (sub_bdd s₂) (h _ _ s₂) (of_push hφ w (of_closed i (sub_bdd s') (h' _ _ s'))))

theorem base {i : Z ⟶ O} [IsClosedImmersion i] {i' : F ⟶ W} [IsClosedImmersion i'] {p' : F ⟶ Z} (w : i' ≫ p = p' ≫ i) (fib : (DerivedArrowOver.u (Λ := Λ) p').IsPush)
    (con : ∀ (L C : D Λ O) (ψ : DerivedArrowOver p 0 (done Λ W) L) (R : Tri (done Λ O) L C), ψ.IsPush → ψ.comp R.a p 0 = DerivedArrowOver.u p → VanOn C (Set.range i)) :
    Van Λ p (Set.range i') (Set.range i) := fun J ι hι => by
  obtain ⟨P, R, rfl⟩ := Tri.exists_cone ι
  obtain ⟨φ, hφ, -, e⟩ := IsRes.exists_push i' (R.isSub_iff_isRes.1 hι) (DerivedArrowOver.cst_isCartesianOfDegree (f := i') _)
  obtain ⟨L₁, L₂, L₃, R', φ₁, φ₂, φ₃, ar, p₁, p₂, p₃⟩ := R.exists_push p (sub_bdd hι) (bounded_single₂ _)
  obtain ⟨η, hη⟩ := (p₂ 0 0 rfl _).2 (DerivedArrowOver.u p)
  obtain ⟨C, Q, rfl⟩ := Tri.exists_cone η
  replace hη : φ₂.comp Q.a p 0 = DerivedArrowOver.u p := hη
  obtain ⟨c, hc⟩ := (fib.bij i _ rfl 0 0 rfl L₃).2 (φ.comp φ₃ _ 0 w)
  replace hc : (DerivedArrowOver.u p').comp c (p' ≫ i) 0 = φ.comp φ₃ _ 0 w := hc
  have pc : c.IsPush := DerivedArrowOver.IsPush.of_comp _ _ (hc.symm ▸ hφ.comp p₃ w (add_zero 0)) fib
  have r : IsRes (Set.range i) (R'.b.comp Q.a (𝟙 O) 0) := by
    refine isRes_of_push (DerivedArrowOver.cst_isCartesianOfDegree (f := i) _) pc ((fib.bij i _ rfl 0 0 rfl _).1 ?_)
    beta_reduce
    rw [← as₀ _ _ _ i rfl (Category.comp_id _), hc, as₀ _ _ _ p, ← as₀ _ _ _ (𝟙 O) (Category.comp_id _) (Category.comp_id _), ← ar.b,
      as₀ _ _ _ p, hη, ← as₀ _ _ _ p (Category.comp_id _) w, e, DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  refine of_one p₁ fun x hx => (res_tri_b R' x.x).1 ((res_comp_iff ((res_tri_a Q x.x).2 (con _ _ _ Q p₂ hη x hx)) _).2 ?_)
  rw [as₀ _ _ _ (𝟙 O)]
  exact r.2 x hx

theorem acyc (j : F ⟶ W) [IsOpenImmersion j] (hT : IsClosed T) (cov : ∀ y, p y ∉ T → y ∈ Set.range j) {K : D Λ W} (b : Bdd K) {K' : D Λ F}
    {α : DerivedArrowOver j 0 K' K} (c : α.IsCartesianOfDegree) (h : PushVan p K T) (h' : PushVan (j ≫ p) ((derivedEtalePullback Λ j).obj K) T) : α.Acyc := by
  obtain ⟨a, _⟩ := (DerivedArrowOver.cart_isCartesianOfDegree j K).bdd b
  obtain ⟨N, θ₀, bN, hθ₀⟩ := DerivedArrowOver.exists_push j ((derivedEtalePullback Λ j).obj K) a
  obtain ⟨θ, hθ⟩ := (hθ₀ 0 0 rfl K).2 (DerivedArrowOver.cartesianArrow j K)
  obtain ⟨Q, R, rfl⟩ := Tri.exists_fiber θ
  replace hθ : θ₀.comp R.b j 0 = DerivedArrowOver.cartesianArrow j K := hθ
  have z := res_fib b hθ₀ R hθ
  have vQ : VanOn Q (Set.range j) := fun x hx => by
    obtain ⟨y, hy⟩ := res_factor_open j x hx
    exact van_lift (T := Set.univ) (DerivedArrowOver.cart_isCartesianOfDegree j Q) (fun x _ => (derivedEtalePullback Λ x.x).map_isZero z) x trivial y hy
  have bQ := R.bdd₁ b ⟨a, bN⟩
  let U : O.Opens := ⟨Tᶜ, hT.isOpen_compl⟩
  have z' : IsZero ((derivedEtalePullback Λ (p ⁻¹ᵁ U).ι).obj Q) := vQ.res_isZero (p ⁻¹ᵁ U).ι fun y => cov y.1 y.2
  have h₁ : PushVan p Q (Set.univ ∩ Set.range U.ι) :=
    of_open (isPullback_morphismRestrict p U).flip (DerivedArrowOver.cart_isCartesianOfDegree (p ⁻¹ᵁ U).ι Q) bQ fun M ψ hψ x _ => (derivedEtalePullback Λ x.x).map_isZero (Excision₂.zero_push hψ z')
  have h₂ := of_tri R bQ b h (of_push hθ₀ rfl h')
  obtain ⟨M, _, _, R', _, _, _, ar, p₁, p₂, p₃⟩ := R.exists_push p bQ b
  have zM : IsZero M := isZero_of_small _ fun x _ => by
    by_cases hx : x.pt ∈ T
    · exact h₂ _ _ p₁ x hx
    · exact h₁ _ _ p₁ x ⟨trivial, by rw [U.range_ι]; exact hx⟩
  have a₁ := (p₃.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree R'.b).2 (R'.isCartesianOfDegree_b_iff.2 zM)) (Category.comp_id p) (add_zero 0)).acyc
  have ab : R.b.Acyc := DerivedArrowOver.Acyc.of_comp_right (Category.id_comp p) (add_zero 0) (by rw [ar.b]; exact a₁) p₂.acyc
  have a₂ := hθ₀.acyc.comp ab (Category.comp_id j) (add_zero 0)
  rw [hθ] at a₂
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j K).bij (𝟙 F) j (Category.id_comp j) 0 0 rfl K').2 α
  replace hβ : β.comp (DerivedArrowOver.cartesianArrow j K) j 0 = α := hβ
  have cβ : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ.symm ▸ c) (DerivedArrowOver.cart_isCartesianOfDegree j K)
  rw [← hβ]
  exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree β).2 cβ).acyc.comp a₂ (Category.id_comp j) (add_zero 0)

end MainClauses.ArithmeticGeometry.Mixed.Restrict
