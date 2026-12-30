import Gln.GaussianModel.Ramanujan.Sheaf.CompactPresentation
import Gln.GaussianModel.Ramanujan.Sheaf.FormalSections
import Gln.GaussianModel.Ramanujan.LengthCategory.ColouredSpaces

namespace RamanujanBound.GrMod
open CategoryTheory Limits Function Variety Filter
noncomputable section

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ : Type} [Group Γ] {π : X.Covering Γ} {ι : Type} [Fintype ι]

@[simps] def secPi {C : Type} [SmallCategory C] [Abelian C] [DecidableEq ι] (E : X.Sheaf C) (A : ι → X.Mod) [∀ i, Module.Finite X.A (A i)]
    [∀ i, HasSat .univ (E.tensor (A i))] [HasSat .univ (E.tensor (.pi A))] (b : X.G) : (E.sec (.pi A)).obj b ≅ ⨁ fun i => (E.sec (A i)).obj b where
  hom := biproduct.lift fun i => (E.secMap (Mod.piProj A i)).app b
  inv := biproduct.desc fun i => (E.secMap (Mod.piIncl A i)).app b
  hom_inv_id := by
    have total : ∑ i, Mod.piProj A i ≫ Mod.piIncl A i = 𝟙 _ := Mod.hom_ext fun w =>
      (LinearMap.congr_fun (Mod.hom_sum ..) w).trans ((LinearMap.sum_apply ..).trans (Finset.univ_sum_single w))
    simpa [biproduct.lift_desc] using
      congr_app ((map_sum (AddMonoidHom.mk' (E.secMap (V := .pi A) (V' := .pi A)) E.secMap_add) ..).symm.trans (congrArg E.secMap total)) b
  inv_hom_id := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, ← comp_app, ← secMap_comp]
    obtain rfl | n := eq_or_ne i j
    · rw [show Mod.piIncl A i ≫ Mod.piProj A i = 𝟙 _ from Mod.hom_ext (Pi.single_eq_same (M := fun i => A i) i)]; simp
    · rw [show Mod.piIncl A i ≫ Mod.piProj A j = 0 from Mod.hom_ext (Pi.single_eq_of_ne (M := fun i => A i) n.symm)]; simp [n]

theorem exists_diagram {V : X.Mod} [Module.Finite X.A V] (l : X.supp V ⊆ π.Z) (A : ι → π.Compact) (f : ∀ i, V ⟶ (A i).V)
    (inj : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ (Δ : Finset Γ) (κ : Type) (_ : Fintype κ) (W : κ → π.Compact), ∀ {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : X.Sheaf C}
      {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] (c : E.Colouring π 𝒞) (b : X.G), X.FlatOn π.Z E.el →
      ∃ (U U' : Coloured 𝒞 C) (d : U.obj ⟶ U'.obj) (q : kernel d ⟶ (E.sec V).obj b), U.density + U'.density ≤ ∑ l, (c.space (W l) b).density ∧
        (∃ g : Γ → (U.obj ⟶ U'.obj), (∀ γ, U.IsMap γ U' (g γ)) ∧ d = ∑ γ ∈ Δ, g γ) ∧ Epi q ∧
        ∀ i, ∃ r : U ⟶ c.space (A i) b, q ≫ (E.secMap (f i)).app b = kernel.ι d ≫ r.f := by
  classical
  have on' {ι : Type} [Fintype ι] (A : ι → π.Compact) : X.supp (Mod.pi fun i => (A i).V) ⊆ π.Z :=
    supp_pi.le.trans (Set.iUnion_subset fun i => (A i).supp_subset)
  have co {P : X.Mod} [Module.Finite X.A P] (F : V ⟶ P) (l : X.supp P ⊆ π.Z) :
      ∃ (κ : Type) (_ : Fintype κ) (B : κ → π.Compact) (G : P ⟶ .pi fun j => (B j).V), Function.Exact F.hom G.hom := by
    obtain ⟨κ, _, B, g, h⟩ := π.exists_embedding (Mod.coker F) ((supp_quot _).trans l)
    refine ⟨κ, ‹_›, B, P.toQuot _ ≫ Mod.piLift g, fun p => .trans ⟨fun e => h _ (congrFun e), fun e => ?_⟩ (Submodule.Quotient.mk_eq_zero F.hom.range)⟩
    exact (congrArg (Mod.piLift g) e).trans (map_zero _)
  obtain ⟨κ, _, B, G, ex⟩ := co (Mod.piLift f) (on' A)
  obtain ⟨Δ, one, hΔ⟩ : ∃ Δ : Finset Γ, 1 ∈ Δ ∧ ∀ i j γ, (B j).piece ⊓ γ • (A i).piece ≠ ⊥ → γ ∈ Δ :=
    ⟨insert 1 (Finset.univ.biUnion fun p : ι × κ => ((B p.2).piece.finite_inf_ne_bot (A p.1).piece).toFinset), by simp, fun i j γ h =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(i, j), by simpa using h⟩)⟩
  refine ⟨Δ, ι ⊕ κ, inferInstance, Sum.elim A B, fun {C _ _ _ E Ω _ _ 𝒞 _} c b flat => ?_⟩
  have R := c.regular
  have _ := R.out _ l
  have _ := R.out _ (on' A)
  have _ := R.out _ (on' B)
  have i : X.InjOn π.Z (Mod.piLift f).hom := .of_injective ((injective_iff_map_eq_zero _).2 fun v e => inj v (congrFun e))
  have _ := E.mono_secMap flat l i
  have zero : E.secMap (Mod.piLift f) ≫ E.secMap G = 0 := by
    rw [← secMap_comp, show Mod.piLift f ≫ G = 0 from Mod.hom_ext ex.apply_apply_eq_zero, secMap_zero]
  have exact : (ShortComplex.mk _ _ zero).Exact := (exact_iff_mod (FreydMitchellEmbedding C) _).2 fun p =>
    ⟨fun z => by simpa using E.exists_secLin_eq flat l (on' A) i (.of_exact ex) (p := p) (by simpa using z),
      by rintro ⟨m, rfl⟩; simpa using congr(modMap (FreydMitchellEmbedding C) $zero m)⟩
  let d := (E.secPi _ b).inv ≫ (E.secMap G).app b ≫ (E.secPi _ b).hom
  have exact : (ShortComplex.mk ((E.secMap (Mod.piLift f)).app b) ((E.secMap G).app b) (congr_app zero b)).Exact := (exact_iff _).1 exact b
  obtain ⟨q, hq⟩ := exact.lift' (kernel.ι d ≫ (E.secPi _ b).inv)
    ((cancel_mono (E.secPi _ b).hom).1 (by rw [zero_comp, Category.assoc, Category.assoc]; exact kernel.condition d))
  dsimp only at q hq
  choose g hg sum using fun i j => c.exists_sum (V := A i) (V' := B j) (Mod.piIncl (fun i => (A i).V) i ≫ G ≫ Mod.piProj _ j) one (hΔ i j)
  refine ⟨.pi fun i => c.space (A i) b, .pi fun j => c.space (B j) b, d, q,
    (add_le_add (Coloured.density_pi_le _) (Coloured.density_pi_le _)).trans (Fintype.sum_sum_type fun l => (c.space (Sum.elim A B l) b).density).ge,
    ⟨fun γ => biproduct.matrix fun i j => (g i j γ).app b, fun γ S => ?_, ?_⟩, ?_, fun i => ⟨⟨biproduct.π _ i, by simp⟩, ?_⟩⟩
  · exact biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simpa using congr_app (hg i j γ S) b
  · exact biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
      simpa [d, Preadditive.comp_sum, Preadditive.sum_comp] using congr_app (sum i j) b
  · refine epi_of_epi_fac (f := kernel.lift d ((E.secMap (Mod.piLift f)).app b ≫ (E.secPi _ b).hom) ?_) (h := 𝟙 _) ?_
    · rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_app_assoc, zero]; simp
    · rw [← cancel_mono ((E.secMap (Mod.piLift f)).app b), Category.assoc, hq, kernel.lift_ι_assoc, Category.assoc, Iso.hom_inv_id]; simp
  · have := hq =≫ (E.secPi _ b).hom ≫ biproduct.π _ i
    rwa [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, secPi_hom E fun i => (A i).V, biproduct.lift_π, ← comp_app, ← secMap_comp] at this

theorem exists_defined (T : Set X.Point) (b : X.G) (J : π.Compact) (j : X.O ⟶ J.V) {n n' : ℕ} (hj : π.I ^ n ≤ j.hom.ker) (le : n ≤ n') :
    ∃ (Δ : Finset Γ) (κ : Type) (_ : Fintype κ) (W : κ → π.Compact), ∀ {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : X.Sheaf C}
      {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] (c : E.Colouring π 𝒞), X.FlatOn π.Z E.el → E.Retracts T π.I b n n' →
      ∃ (U U' : Coloured 𝒞 C) (d : U.obj ⟶ U'.obj) (q : kernel d ⟶ (E.satOn T).obj b), U.density + U'.density ≤ ∑ l, (c.space (W l) b).density ∧
        (∃ g : Γ → (U.obj ⟶ U'.obj), (∀ γ, U.IsMap γ U' (g γ)) ∧ d = ∑ γ ∈ Δ, g γ) ∧ Epi q ∧
        ∃ r : U ⟶ c.space J b, q ≫ (E.jet T j).app b = kernel.ι d ≫ r.f := by
  let u := Mod.desc j (π.I ^ n') ((Ideal.pow_le_pow_right le).trans hj)
  obtain ⟨ι, _, A, f, inj⟩ := π.exists_embedding (X.O.quot (π.I ^ n')) (supp_thickening n')
  obtain ⟨Δ, κ, _, W, D⟩ := exists_diagram (V := X.O.quot (π.I ^ n')) (supp_thickening n') (fun i : Option ι => i.elim J A) (Option.rec u f)
    fun v e => inj v fun i => e (some i)
  refine ⟨Δ, κ, ‹_›, W, fun {C _ _ _ E Ω _ _ 𝒞 _} c flat ⟨p, e, hp⟩ => ?_⟩
  obtain ⟨U, U', d, q, dens, loc, _, r⟩ := D c b flat
  have := epi_of_epi_fac e
  exact ⟨U, U', d, q ≫ p, dens, loc, inferInstance, (r none).imp fun r => ((Category.assoc ..).trans (q ≫= hp u J.supp_subset hj)).trans⟩

end
end RamanujanBound.GrMod
