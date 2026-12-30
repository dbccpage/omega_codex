import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.BlindFields.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.Main

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Spectrum Maass Algebraicity₂ Algebraicity₂.BlindNearClassOrthogonality Filter Topology MeasureTheory Set Lin.Sub

variable {K N L M K₀ C M₀ : Ground} {j : K.Hom N} {e : K.Hom M} {p : Pair j e} {I J : Type}

theorem mimics {d : K.Hom L} (A : Mod j d) {g : L.Hom M} (comm : g.comp d = e) (cl : SeparablyClosed L.k) (h : p.type ∈ (A.law g).support) : Mimics g p := by
  subst comm
  intro V W ε l κ _ Z Z' R a r bound X off a' lt
  have near : ∀ᶠ t in comap (below g.emb) (𝓝 (below g.emb p.type)) ⊓ ae (A.law g), ε ≤ product j (g.comp d) V W t := mem_iff_ultrafilter.2 fun 𝒰 u => by
    obtain ⟨x, s, t⟩ := Algebraicity₂.BlindNearClassOrthogonality.exists_limit (u.trans inf_le_right)
    refine t ((continuous_product V W).continuousAt.eventually_const_le ?_)
    rwa [A.product_eq V cl W s h (tendsto_nhds_unique (((TermValueList.continuous_restrict ..).tendsto x).mono_left t) (tendsto_iff_comap.2 (u.trans inf_le_left))), product_type]
  obtain ⟨_, ⟨U, u, sub⟩, _, ae, near⟩ := eventually_inf.1 near
  obtain ⟨E, n, m, le⟩ := IsMeasurablyGenerated.exists_measurable_subset u
  obtain ⟨S, s, z⟩ := exists_on Z; obtain ⟨S', s', z'⟩ := exists_on Z'
  let B := label A.emb (.id _) E
  have image : MatrixExtension.map g.emb B = label A.emb g.emb (below g.emb ⁻¹' E) := (congrArg (Label.event · E) (label_image A.emb (.id _) g.emb)).trans (Label.map_apply _ m)
  have rB : rk B = (A.law g).real (below g.emb ⁻¹' E) := by rw [← Label.rk_eq _ (measurable_below _ m), ← image, Emb.rk_eq]
  have pos : 0 < rk B := by rw [Label.rk_eq _ m]; exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).1 (A.below_mem h) E n).ne' (by simp)
  obtain ⟨Y, off, y⟩ := exists_spectator (κ := Fin κ) (E := B) g.emb (A.emb X) (spectral.on_empty (Spectrum.isModule (Algebraicity₂.BlindNearClassOrthogonality.isModule A.emb (.id _))) member_self E) pos
    ((s.union s').union r) subset_union_right (A.emb.on off)
  replace bound := bound Y off
  unfold gap at bound ⊢
  rw [← Lax.map_right] at y; generalize X.right (Fin κ) = X at y ⊢; generalize Y.right (Fin κ) = Y at y bound
  have first : rk (g.emb Y ⊓ (g.comp d).emb Z) = rk (X ⊓ j.emb Z) := by
    have k := Spectrum.isModule (Algebraicity₂.BlindNearClassOrthogonality.isModule A.emb g.emb)
    have := spectral.tight k member_self (below g.emb ⁻¹' E) (member _ _ (X ⊓ j.emb Z)) ⟨univ, on_univ _, On.mono (spectral.on_empty k member_self _) (by simp)⟩
    rw [← rk_reindex (.prodPUnit _), tens_unit, show Spectral.spec _ _ _ = _ from image.symm, Emb.rk_eq] at this
    rw [y _ (SitedFieldEmbedding.on _ (On.inl (On.inl z))), div_eq_iff pos.ne']
    simpa [show A.emb (j.emb Z) = _ from fEmb_congr A.comm Z] using! this
  obtain ⟨q, -, big, r⟩ := A.exists_point (X := X) (Z := Z') (θ := rk (g.emb Y ⊓ Z') - (a' - a)) (measurable_below g.emb m) (isClosed_le continuous_const (continuous_product V W))
    (mem_of_superset ae fun t a e => near t ⟨sub (le e), a⟩) (by rw [← rB, ← image, ← lt_div_iff₀ pos]; exact (sub_lt_self _ (sub_pos.2 lt)).trans_eq (y _ (On.inl (On.inr z'))))
  have second : rk (q.left.emb X ⊓ q.right.emb ((g.comp d).emb Z)) = rk (X ⊓ j.emb Z) := by
    rw [← q.left.emb.rk_eq (X ⊓ _), Hom.map_inf]; exact congrArg (fun f => rk (_ ⊓ f.emb Z)) q.comm.symm
  have : rk (X ⊓ j.emb Z) - rk (g.emb Y ⊓ Z') ≤ a := first ▸ bound
  exact ⟨q, big.trans (product_type V W q).le, by linarith⟩

variable {k : K₀.Hom K} {e₀ : K₀.Hom M₀} {τ : C.Hom M₀}

abbrev pull (p : Pair j e) (g : M₀.Hom M) (c : e.comp k = g.comp e₀) : Pair (j.comp k) e₀ :=
  ⟨p.Ω, p.left, p.right.comp g, (congrArg (·.comp k) p.comm).trans (congrArg p.right.comp c)⟩

protected theorem Mimics.pull {σ : L.Hom M} (h : Mimics σ p) (g : M₀.Hom M) (c : e.comp k = g.comp e₀)
    (b : ∀ m n (Z Z' : M₀.k.Sub (Fin m × Fin n)) R r, Bound τ.emb (.id _) Z Z' R r → Bound σ.emb g.emb Z Z' R r) : Mimics τ (pull p g c) := by
  have same (q : Pair j e) V W : (pull q g c).inner V W = q.inner V (g.prim W) := congrArg _ (Ground.Hom.prim_comp ..)
  intro V W ε l m n Z Z' R r s bound X o r' lt
  have z : e.emb (k.emb Z) = g.emb (e₀.emb Z) := congrArg (·.emb Z) c
  obtain ⟨q, l, t⟩ := h V _ ε (l.trans_eq (same ..)) (Z := k.emb Z) (Z' := g.emb Z') s (z ▸ b _ _ _ _ _ _ bound) X o r' lt
  exact ⟨pull q g c, l.trans (same ..).ge, by rwa [z] at t⟩

protected theorem Mimics.upow {𝒰 : Ultrafilter I} {e : K.Hom (M₀.upow 𝒰)} {p : Pair j e} (h : Mimics (τ.upow 𝒰) p) (c : e.comp k = (M₀.diag 𝒰).comp e₀) :
    Mimics τ (pull p _ c) := h.pull _ c fun _ _ _ _ _ _ b => by simpa using Bound.ulim 𝒰 fun _ => b

protected theorem Typical.pull (h : Typical p) (g : M.Hom M) (c : e.comp K.id = g.comp e) : Typical (pull p g c) := fun _ i τ q cl =>
  (h i (g.comp τ) ((congrArg g.comp q).trans c.symm) cl).pull g c fun _ _ _ _ _ _ b X o => by
    simpa only [gap, Ground.Hom.comp_emb, SitedFieldEmbedding.comp_apply, ← Hom.map_inf, Emb.rk_eq] using! b X o

theorem exists_typical (e : K.Hom M) {𝒱 : Ultrafilter J} [Unbounded (𝒱 : Filter J)] (b : (K.upow 𝒱).Hom N) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)]
    (A : SitedFieldEmbedding N.k (MatrixExtension (FieldUltrapower 𝒰 (FieldUltrapower 𝒱 K.k)))) (X : N.k.Sub Unit) (Z : M.k.Sub Unit) {θ : ℝ} (comm : A.comp b.emb = (MatrixExtension.scalar _).comp (udiag 𝒰 _))
    (l : θ < rk (MatrixExtension.map ((e.emb.upow 𝒱).upow 𝒰) (A X) ⊓ MatrixExtension.scalar _ (udiag 𝒰 _ (udiag 𝒱 _ Z)))) :
    ∃ (j : K.Hom N) (p : Pair j e), Typical p ∧ θ ≤ rk (p.left.emb X ⊓ p.right.emb Z) := by
  let B : Mod b (Ground.diag _ 𝒰) := ⟨A, comm, fun X g => by simpa only [A.map_perm] using Algebraicity₂.BlindNearClassOrthogonality.exists_swap (A X) g⟩
  obtain ⟨p, s, -, r⟩ := B.exists_point (g := (e.upow 𝒱).upow 𝒰) (X := X) (Z := udiag 𝒰 _ (udiag 𝒱 _ Z)) (θ := θ) .univ isClosed_univ (by simp) (by simpa using! l)
  refine ⟨_, pull (k := K.diag 𝒱) (pull (k := Ground.id _) (e₀ := e.upow 𝒱) p (Ground.diag _ 𝒰) (Ground.Hom.ext (SitedFieldEmbedding.ext fun _ _ _ => by simp [-SitedFieldEmbedding.uprod_comp_udiag])))
    (M.diag 𝒱) (Ground.Hom.ext (by simp)), fun C i τ c cl => .upow (.upow ?_ _) _, r⟩
  subst c
  let d := (i.upow 𝒱).upow 𝒰
  have q : ((τ.upow 𝒱).upow 𝒰).comp d = ((τ.comp i).upow 𝒱).upow 𝒰 := Ground.Hom.ext (by simp [d, SitedFieldEmbedding.uprod_comp, SitedFieldEmbedding.upow])
  refine mimics (d := d.comp (Ground.diag _ 𝒰)) ⟨(MatrixExtension.map d.emb).comp A, SitedFieldEmbedding.ext fun _ _ X => ?_, fun X g => ?_⟩ (g := (τ.upow 𝒱).upow 𝒰) (q ▸ rfl) ?_ ?_
  · simp [show A (b.emb X) = _ from fEmb_congr comm X]
  · simpa only [SitedFieldEmbedding.map_perm] using Algebraicity₂.BlindNearClassOrthogonality.exists_swap ((MatrixExtension.map d.emb).comp A X) g
  · exact theorem89Closed 𝒰 _ (fun _ => rich_top) _ (FieldUltraproduct.ultra 𝒰 _) fun _ => theorem89Closed 𝒱 _ (fun _ => rich_top) _ (FieldUltraproduct.ultra 𝒱 fun _ => C.k)
      fun _ M g _ _ _ => M.j.range_apply.1 (cl.2 _ M.j ⊤ g.top trivial)
  have : (MatrixExtension.map ((τ.upow 𝒱).upow 𝒰).emb).comp ((MatrixExtension.map d.emb).comp A) = (MatrixExtension.map (((τ.comp i).upow 𝒱).upow 𝒰).emb).comp A :=
    q ▸ SitedFieldEmbedding.ext fun _ _ _ => by simp [MatrixExtension.map_apply]
  simpa only [Mod.law, Algebraicity₂.BlindNearClassOrthogonality.label, this] using s

end RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
