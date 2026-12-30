import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.NullSpace
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.IteratedJets

namespace SteinbergRankThree.Picard.Modules.Lower

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {T T' R : Frame Ω G P}
  {N A Z : Ω.Sub Unit} {β ψ E : Profile G} {u : ℝ} {g : G} {V : Set G}

variable {v} in
theorem Chain.le_excess_sup_add_excess_mul_rk (h : Chain v u T T' R) (c : Cells S u β (g⁻¹ • ψ) ((Scaling.inner g).app β) E) (cn : v.const N) (fa : v.field A)
    (n : On (R.sites ∪ (T.sites ∪ T'.sites))ᶜ N) (a : On (R.sites ∪ (T.sites ∪ T'.sites))ᶜ A) (z : On (T.sites ∪ T'.sites)ᶜ Z) :
    T.unit * β.area * (T'.unit * ψ.area * (R.unit * β.area)) * exc N A ≤
      exc (T.space ⊓ T'.space ⊓ (R.space ⊓ N)) (T.K v.pt β ⊔ T.D T' ψ ⊔ (R.D T' β ⊔ Z) ⊔ v.jets (R.translate g) E A) +
        exc Z (v.jets (R.translate g) E A) * rk (T.space ⊓ T'.space) := by
  have t := h.translate g
  have k := t.le_excess_chain_jets c cn fa n a
  have f := c.all.fits t.third
  have d := (Set.disjoint_union_left.1 t.off).2.symm
  have da : v.dom (R.translate g) A := ⟨fa, On.mono a (by simp)⟩
  have e : (R.translate g).D (T'.translate g) ((Scaling.inner g).app β) = R.D T' β := by rw [Frame.D_translate]; congr 1; ext; simp
  rw [v.jets_sup t.third.1 f (v.dom_K t.second.1 d _) da, v.jets_K t.third.1 f t.second.1 d (c.last.fits t.third) (c.last.fits t.second), e,
    sup_assoc (R.D ..), sup_of_le_right (a := (R.translate g).K ..) ((pow_unit _).ge.trans (v.K_le_jets _ E A)), Frame.D_translate_right, smul_inv_smul] at k
  have o : On (R.sites ∪ _) _ := v.on_jets t.third.1 f da a
  generalize v.jets (R.translate g) E A = U at k o
  have := h.apart; have := h.off; have := T.on_space; have := T'.on_space
  rw [← excess_inf_eq_mul_rk₂ z (by sites) (by sites), ← sup_assoc, sup_right_comm _ Z,
    ← exc_sup_inf_of_indep (T.K v.pt β ⊔ T.D T' ψ) _ (inf_le_left.trans inf_le_left) (sup_assoc ..) (by simp) (by sites [R.on_D T' β]) (by sites),
    ← exc_sup_inf_of_indep (T.D T' ψ ⊔ R.D T' β) (T.K v.pt β ⊔ U) (inf_le_left.trans inf_le_right) (by ac_rfl) (by simp) (by sites [T.on_K v.pt β]) (by sites), inf_assoc Z,
    sup_assoc _ (R.D ..)]
  refine (k.trans_eq' (by simp)).trans ((excess_triangle₄ _ _ _).trans (add_le_add le_rfl ?_))
  rw [sup_comm _ (Z ⊓ _), Jets.excess_sup_self₁₀]
  exact excess_mono₃ le_rfl (le_sup_right.trans le_sup_right)

theorem thin_le_hull_thick (m : V ∈ 𝓝 g) : ∃ W ∈ 𝓝 (1 : G), ∀ᶠ γ in thin G, ∀ {R p N A Q q₁ q₂ E}, Based v R p N A Q → q₁ ∈ v.frames ∧ 1 ≤ q₁.width →
    q₂ ∈ v.frames → S.Fits R E → S.Fits q₂ E → E ≠ 0 → tsupport E ⊆ W → ∀ ε > (0 : ℝ), ∀ᶠ α in thin G ×ˢ thin G, ∀ M : Sys Ω, M.Over v.const v.field → ∀ Λ ≥ 0,
      ∀ c, (∀ h ∈ V, c ≤ (M * moved v h (sys N A)).hull v.const Λ) → c - 3 * ε * Λ ≤
        (M * (v.pad q₁ α.1 * v.pad q₂ α.2) * sys (R.space ⊓ (p.space ⊓ N)) (v.jets (R.translate g) E (v.act g (v.jets p γ A)))).hull v.const Λ := by
  have near : ∀ᶠ y : G × G in 𝓝 (1, 1), (g * y.1)⁻¹ * y.2 * (g * y.1) ∈ S.nhd ∧ y.2 * (g * y.1) ∈ V :=
    .and (ContinuousAt.eventually_mem (by fun_prop) (by simpa using S.nhd_mem)) (ContinuousAt.eventually_mem (by fun_prop) (by simpa))
  rw [nhds_prod_eq] at near
  obtain ⟨W, w, near⟩ := eventually_prod_self_iff'.1 near
  refine ⟨W, w, ?_⟩
  filter_upwards [eventually_thin_fitsWideFrames S, thin_ne_zero, thin_support w] with γ s zg i R p N A Q q₁ q₂ E b m₁ m₂ f f' z j ε e
  have fp := s.fits ⟨b.base, b.wide⟩
  have n : On p.sitesᶜ N := by sites [b.source]
  have x := over_jets v b.base fp zg b.over n b.dom.2
  obtain ⟨cb, fb, -⟩ := Sys.over_sys.1 x
  have h₁ := thin_le_hull_act v (E.hasCompactSupport.image (continuous_const_mul g)) b.base m₁.1 fp (Set.forall_mem_image.2 fun h k =>
    have t : FitsWideFrames S 1 ((Scaling.inner (g * h)).app γ) :=
      ⟨(Scaling.tsupport_app ..).le.trans (Set.image_subset_iff.2 fun y l => (near h (j k) y (i l)).1), by simpa using s.2⟩
    ⟨t.fits ⟨b.base, b.wide⟩, t.fits m₁⟩) zg b.over n b.dom.2 e
  have h₂ := thin_le_hull_jets v (v.translate_mem b.mem g) m₂ (f.translate g) f' z (over_act v x g)
    (show On R.sitesᶜ _ by sites [b.source, b.apart, p.on_space]) (v.dom_act (b.dom_jets fp) g).2 e
  filter_upwards [(h₁.and ((S.thin_fits (v.subset m₁.1)).and thin_ne_zero)).prod_mk h₂] with α ⟨⟨h₁, fq, za⟩, h₂⟩ M y Λ l c k
  have h := h₂ _ (y.mul (v.over_pad m₁.1 fq za)) Λ l (c - 2 * ε * Λ) fun h s => by
    rw [moved_sys v cb (v.act.mem g fb), ← v.act.mul_apply _ _ fb]
    exact h₁ _ ⟨h, s, rfl⟩ M y Λ l c fun y t => Set.forall_mem_image.2 fun h s => k _ (near h (j s) y (i t)).2
  simp only [← mul_assoc, Frame.translate_space] at h ⊢
  linarith

end SteinbergRankThree.Picard.Modules.Lower
