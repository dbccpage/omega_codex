import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs

set_option maxHeartbeats 200000

noncomputable section

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Bar

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

theorem trans {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} {L : SemilinearOperatorModule.{w} S} (h : ∃ e : M.Hom N, Function.Bijective e.f)
    (h' : ∃ e : N.Hom L, Function.Bijective e.f) : ∃ e : M.Hom L, Function.Bijective e.f := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨⟨e'.f ∘ₗ e.f, fun g x => (congrArg e'.f (e.comm g x)).trans (e'.comm g _)⟩, he'.comp he⟩

theorem symm {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} (h : ∃ e : M.Hom N, Function.Bijective e.f) :
    ∃ e : N.Hom M, Function.Bijective e.f := by
  obtain ⟨e, he⟩ := h
  let E := LinearEquiv.ofBijective e.f he
  refine ⟨⟨E.symm.toLinearMap, fun g x => he.1 ?_⟩, E.symm.bijective⟩
  rw [e.comm]
  exact (E.apply_symm_apply _).trans (congrArg (N.act g) (E.apply_symm_apply x).symm)

theorem of_surj {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} {Z B : Submodule A N.X} (hZ : N.Stable Z) (hB : N.Stable B) (f : Z →ₗ[A] M.X)
    (hs : Function.Surjective f) (hk : ∀ z, f z = 0 ↔ z.1 ∈ B) (hc : ∀ g (z : Z), f ⟨N.act g z.1, hZ g z.1 z.2⟩ = M.act g (f z)) :
    ∃ e : M.Hom (N.sq Z B hZ hB), Function.Bijective e.f := by
  refine symm ⟨⟨(B.submoduleOf Z).liftQ f fun z hz => (hk z).2 hz, fun g x => ?_⟩, ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hc g z
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hk z).1 hx)
  · obtain ⟨z, rfl⟩ := hs y
    exact ⟨Submodule.Quotient.mk z, rfl⟩

theorem exists_bijective_cohomologySubquotient_of_surjective {M : SemilinearOperatorModule.{u} S} {K : Cx.{v} S} (U V : K.Sub) (q : ℕ) (f : ↥(U.W q ⊓ (V.W (q + 1)).comap (K.d q).f) →ₗ[A] M.X)
    (hs : Function.Surjective f) (hk : ∀ z, f z = 0 ↔ z.1 ∈ V.W q ⊔ U.bd q)
    (hc : ∀ g (z : ↥(U.W q ⊓ (V.W (q + 1)).comap (K.d q).f)) h, f ⟨(K.X q).act g z.1, h⟩ = M.act g (f z)) :
    ∃ e : M.Hom (Cx.QuotientComplexCohomology U V q), Function.Bijective e.f :=
  of_surj _ _ f hs hk fun g z => hc g z _

theorem of_quot {K : Cx.{u} S} {L : Cx.{v} S} (U V : K.Sub) (π : ∀ q, U.W q →ₗ[A] (L.X q).X)
    (hs : ∀ q, Function.Surjective (π q)) (hk : ∀ q x, π q x = 0 ↔ x.1 ∈ V.W q)
    (hc : ∀ q g (x : U.W q), π q ⟨(K.X q).act g x.1, U.st q g x.1 x.2⟩ = (L.X q).act g (π q x))
    (hd : ∀ q (x : U.W q), π (q + 1) ⟨(K.d q).f x.1, U.d_mem q x.1 x.2⟩ = (L.d q).f (π q x)) (q : ℕ) :
    ∃ e : (L.H q).Hom (Cx.QuotientComplexCohomology U V q), Function.Bijective e.f := by
  let φ : ↥(U.W q ⊓ (V.W (q + 1)).comap (K.d q).f) →ₗ[A] ↥(L.top.W q ⊓ (L.bot.W (q + 1)).comap (L.d q).f) :=
    (π q ∘ₗ Submodule.inclusion inf_le_left).codRestrict _ fun z =>
      ⟨trivial, (Submodule.mem_bot A).2 ((hd q ⟨z.1, z.2.1⟩).symm.trans ((hk _ _).2 z.2.2))⟩
  refine of_surj (M := L.H q) _ _ (((L.bot.W q ⊔ L.top.bd q).submoduleOf _).mkQ ∘ₗ φ) (fun y => ?_) (fun z => ?_) fun g z => ?_
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := hs q y
    exact ⟨⟨x.1, x.2, (hk _ ⟨_, U.d_mem q x.1 x.2⟩).1 ((hd q x).trans ((Submodule.mem_bot A).1 hy.2))⟩, rfl⟩
  · refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    change π q ⟨z.1, z.2.1⟩ ∈ ⊥ ⊔ L.top.bd q ↔ _
    rw [bot_sup_eq]
    obtain ⟨z, hz, hz'⟩ := z
    clear φ
    cases q with
    | zero =>
      change π 0 ⟨z, hz⟩ ∈ (⊥ : Submodule A _) ↔ z ∈ V.W 0 ⊔ ⊥
      rw [sup_bot_eq, Submodule.mem_bot]
      exact hk 0 _
    | succ q =>
      constructor
      · rintro ⟨y, -, hy⟩
        obtain ⟨x, rfl⟩ := hs q y
        refine Submodule.mem_sup.2 ⟨z - (K.d q).f x.1, ?_, _, ⟨x.1, x.2, rfl⟩, sub_add_cancel _ _⟩
        refine (hk _ (⟨z, hz⟩ - ⟨_, U.d_mem q x.1 x.2⟩)).1 ?_
        rw [map_sub, hd, hy, sub_self]
      · intro h
        obtain ⟨a, ha, _, ⟨x, hx, rfl⟩, e⟩ := Submodule.mem_sup.1 h
        refine ⟨π q ⟨x, hx⟩, trivial, ?_⟩
        rw [← hd, eq_comm, ← sub_eq_zero, ← map_sub]
        refine (hk _ _).2 ?_
        change z - (K.d q).f x ∈ _
        rw [← show a + (K.d q).f x = z from e, add_sub_cancel_right]
        exact ha
  · exact congrArg Submodule.Quotient.mk (Subtype.ext (hc q g ⟨z.1, z.2.1⟩))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Bar
