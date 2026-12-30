import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.NullSpace
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Roots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Lower

variable {Ω : Lin} [Tensor Ω]

theorem Lower.exists_conj {N A N' A' : Ω.Sub Unit} {R Z Q : Set Site} (r : R.Countable) (z : Z.Countable) (q : Q.Countable) (d : Disjoint Z R) (n : On R N)
    (a : On R A) (n' : On (Z ∪ Q)ᶜ N') (a' : On (Z ∪ Q)ᶜ A') (e : sys N A = sys N' A') :
    ∃ σ : Equiv.Perm Site, (∀ s ∈ Z, σ s = s) ∧ Disjoint (Z ∪ Q) (σ '' R) ∧ perm σ N = N' ∧ perm σ A = A' := by
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  obtain ⟨W, l, w, o⟩ := On.exists_countable_family (ι := fun _ : Bool => Unit) (X := fun b => cond b (perm g N) (perm g A)) (Bool.forall_bool.2 ⟨a', n'⟩)
  obtain ⟨h, f, o'⟩ := exists_perm_disjoint w (r.image g) (z.union q) (Set.subset_compl_iff_disjoint_left.1 l)
  rw [Set.image_image] at o'
  obtain ⟨σ, s, t⟩ := Site.exists_glue₂ z r 1 (h * g) d (by simpa using o'.mono_left Set.subset_union_left)
  exact ⟨σ, s, Set.image_congr t ▸ o', by rw [On.congr n t, perm_mul]; exact On.fixed (o true) f, by rw [On.congr a t, perm_mul]; exact On.fixed (o false) f⟩

variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

def Root.Thick (r : Root Ω G P) (X : Sys Ω) (u : ℝ) (γ : Profile G) (δ : ℝ) : Prop := ∀ F : Set Site, F.Countable → Disjoint F r.sites → ∃ p N A,
  Based v r.frame p N A Fᶜ ∧ sys N A = X ∧ r.source = r.frame.space ⊓ (p.space ⊓ N) ∧ r.unit = u ^ 2 * (r.frame.unit * (p.unit * γ.area * exc N A)) ∧
    NearlyInThickJets v r.frame p N A r.null γ (u • (Lower.exists_isCell S).choose) δ

variable [v.Pointed]

theorem Lower.thin_thick {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ᶠ γ : Profile G in thin G, ∀ R ∈ v.frames, ∀ u ≥ 1, u ≤ R.width → ∀ X : Sys Ω, X.Over v.const v.field →
    ∀ w ≥ 1, ∀ᶠ q in v.variety.pads w, ∀ {N A Z Q}, Disjoint R.sites Q → On Q N → On Q A → sys N A = q.1 * X → v.const Z → Z ≤ R.space ⊓ N →
      exc Z (R.K v.pt γ ⊔ A) ≤ δ * (exc R.space (R.K v.pt γ) * exc N A) →
        Root.Thick v ⟨R, R.space ⊓ N, Z, R.sites ∪ Q, q.2 * u ^ 2 * (exc R.space (R.K v.pt γ) * exc N A)⟩ X u γ ε := by
  obtain ⟨C, c, h⟩ := thin_nearlyInThickJets v (Lower.exists_isCell S).choose_spec.1
  refine ⟨ε / C, by positivity, ?_⟩
  filter_upwards [h, eventually_thin_fitsWideFrames S, tendsto_star.eventually (eventually_thin_fitsWideFrames S)] with γ h s s' R m u o l X x w wide
  rw [v.tower.eventually_pads, Level.thin_bot]
  rintro p mp rfl
  wlog d : Disjoint R.sites p.sites generalizing p
  · obtain ⟨σ, d, -⟩ := Frame.exists_moves R.countable fun _ : Unit => p
    simpa only [v.pad_move] using this _ (v.move_mem mp (σ ())) wide (d ()).symm
  obtain ⟨N, A, W, cw, dw, n, a, rfl⟩ := X.exists_off (R.countable.union p.countable)
  have b {Q} (i : R.sites ∪ (p.sites ∪ W) ⊆ Q) : Based v R p N A Q := ⟨m, mp, wide, x, d, by sites, by sites, by sites⟩
  filter_upwards [h (b le_rfl) u o l (ε / C) (by positivity), S.thin_fits (v.subset mp), thin_ne_zero] with α h f z N' A' Z Q dq n' a' eq cz le null F cf
    (df : Disjoint F (R.sites ∪ Q))
  rw [← Sys.rank_sys N', eq, Sys.rank_mul, v.rank_pad f, Sys.rank_sys, S.exc_K (s.fits ⟨m, le_trans o l⟩)] at null ⊢
  rw [Surface.Var.pad, sys_mul_of_disjoint (Set.disjoint_union_left.1 dw).2 p.on_space (p.on_K ..) n a] at eq
  obtain ⟨σ, fix, off, rfl, rfl⟩ := Lower.exists_conj (p.countable.union cw) R.countable cf (by sites) (Class.inf _ (On.inl p.on_space) (On.inr n))
    (Class.sup _ (On.inl (p.on_K ..)) (On.inr a)) (by sites) (by sites) eq.symm
  obtain ⟨Z, rfl⟩ : ∃ Y, perm σ Y = Z := ⟨_, perm_perm_inv ..⟩
  rw [← On.fixed (R.on_K ..) fix, ← Hom.map_sup, Emb.excess_hom_eq] at null
  rw [← On.fixed R.on_space fix, ← Hom.map_inf, Emb.le_iff, ← inf_assoc] at le
  replace b := b (Q := σ ⁻¹' Fᶜ) (by
    rw [← Set.image_subset_iff, Set.image_union, Site.image_of_fix fix]; generalize σ '' _ = U at off; sites)
  have k := (h Z (by simpa using cz) (le.trans inf_le_left) null).move b (((Lower.exists_isCell S).choose_spec.1.fitsWideFrames_one.smul (one_pos.trans_le o)).fits ⟨m, l⟩)
    (s'.fits ⟨mp, wide⟩) σ
  have b := b.move σ
  rw [R.move_eq_self fix] at k b
  rw [σ.image_preimage] at b
  have := Divisor.area_pos.2 z
  exact ⟨_, _, _, b, sys_perm .., by simp, by simp; field_simp, mul_div_cancel₀ ε c.ne' ▸ k⟩

variable {v} {𝓕 : Family v.variety} {Y : ℕ → Sys Ω}

variable (𝓕 Y) in
def Grown (r : ℕ → Root Ω G P) : Prop :=
  ∃ (R γ : _) (s : Flat.IsStem 𝓕 R γ) (p : _) (x : Flat.Rooted s Y p), x.root = r ∧ ∀ δ > 0, ∀ᶠ n in 𝓕.𝒰, (r n).Thick v (Y n) (𝓕.unit n) (γ n) δ

theorem Flat.IsStem.eventually_grown {R γ} (s : IsStem 𝓕 R γ) (y : 𝓕.Over Y) : ∀ᶠ p in 𝓕.bases, ∀ r : Rooted s Y p, Grown 𝓕 Y r.root := by
  suffices ∀ᶠ p in 𝓕.bases, ∀ ε > 0, ∀ r : Rooted s Y p, ∀ᶠ n in 𝓕.𝒰, (r.root n).Thick v (Y n) (𝓕.unit n) (γ n) ε from
    this.mono fun p h r => ⟨R, γ, s, p, r, rfl, fun ε e => h ε e r⟩
  refine Family.eventually_forall_pos (fun ε e => eventually_bind.2 (𝓕.slow_fits.mono fun k t => ?_)) fun _ _ _ _ l h r => (h r).mono fun n h F c d =>
    let ⟨p, N, A, b, x, i, j, z⟩ := h F c d; ⟨p, N, A, b, x, i, j, z.mono l⟩
  obtain ⟨δ, d, h⟩ := thin_thick v e
  filter_upwards [𝓕.pads_of_eventually ((((s.thin.tendsto.eventually h).filter_mono 𝓕.le_atTop).and (y.and (t.eventually_ge_atTop 1))).mono fun n h =>
    h.1 _ (s.mem n) _ (s.one_le n) (s.width n).ge _ h.2.1 _ h.2.2)] with p h r
  filter_upwards [h, r.sys_eq, r.relations.null δ d] with n h e z
  rw [inf_of_le_right (r.le n)] at z
  exact h (r.off.disjoint n) (r.copy.on_source n) (r.copy.on_kernel n) e (r.relations.const n) (r.le n) z

end SteinbergRankThree.Picard.Modules
