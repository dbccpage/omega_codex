import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Defs
import Gln.GaussianModel.RankTwo.Congruence.Counting.LatticeBlockProduct
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Heights Heights.Complete Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {X : Frame K P} {V : Space K P} {M : K.Mod Unit} {m : Level} {b k η : ℝ}

private theorem graphIso_on {K : Lin} {φ : K.Map Unit Unit} (b : Function.Bijective φ) {R : K.Sub (Unit ⊕ Unit)} {E : K.Sub Unit}
    (rel : ∀ x y, R.Rel x y ↔ φ x = y ∧ x ∈ E) (keep : ∀ x, φ x ∈ E ↔ x ∈ E) : GraphIso R ⊥ E ⊥ E := by
  constructor <;> ext x
  · rw [mem_map_fst]; simp [rel]
  · rw [mem_comap_inl]; simp +contextual [map_eq_zero_iff _ b.1, rel]
  · obtain ⟨x, rfl⟩ := b.2 x; rw [mem_map_snd]; simp [rel, keep, b.1.eq_iff]
  · rw [mem_comap_inr]; simp [eq_comm, rel]

private theorem graphIso {K : Lin} {φ : K.Map Unit Unit} (b : Function.Bijective φ) : GraphIso φ.graph ⊥ ⊤ ⊥ ⊤ := graphIso_on b (by simp) (by simp)

theorem exists_free_chart (x : X.Valid) (i : M ≤ X.lat) (j : X.lat ≲ M) : ∃ (c : Chart M) (Y : _), Function.Bijective c.φ ∧ X.toSample₂.Iso Y ∧
    Y.map red = sampledSystem₂ (red c.E) (c.kernel X.kernel) ∧ ∀ (w : Weight P) θ Λ, Y.hullAt w θ Λ = w.hullAt θ Λ M X.kernel := by
  have := x.hasLim
  have s : span M = X.source := ((span.mono i).antisymm j.span_le).trans (span_lat _)
  obtain ⟨φ, b, e⟩ := exists_act_lat (M := M) (A := X.source) (core_eq_bot (by within)) (by rw [s])
  have keep (y) : φ y ∈ X.source ↔ y ∈ X.source := by
    rw [← e, span_act, span_lat] at s; nth_rw 1 [← s]; simp [b.1.eq_iff]
  let R := φ.graph ⊓ X.source.comap .fst
  have rel (y y') : R.Rel y y' ↔ φ y = y' ∧ y ∈ X.source := by rw [← Lin.Map.rel_graph]; simp [R, Lin.Sub.Rel]
  refine ⟨⟨φ, _, e⟩, sampledSystem₂ X.source fun z => φ.preimage (X.kernel z), b, ?_, Samp.map_sampled .., fun w θ Λ => ?_⟩
  · have := Samp.iso_sampled_relImage (graphIso_on b rel keep).symm X.kernel
    rwa [sampled_congr (A := fun z => R.relSymm.relImage _) (A' := fun z => φ.preimage (X.kernel z)) fun z => by ext; simp +contextual [rel]] at this
  · rw [Samp.hullAt_sampled, ← w.hullAt_relImage (graphIso b) θ Λ (M := lat _) (by simp), ← act_eq_relImage, e]
    congr; funext z; exact (φ.image_preimage _).trans (by simp [φ.surjective_iff.1 b.2])

theorem Between.block (h : Between 𝓢 X m b k η M) (x : X.Valid) (v : V.Valid) (top : V.source = ⊤) (d : Disjoint V.sites X.sites) (o : Lies V.sitesᶜ M) :
    Between 𝓢 (V • X) m b k η M := by
  have e : (V • X).lat = X.lat := congrArg lat (show V.source ⊓ _ = _ by simp [top])
  have share (w m) : (V • X).share w m M = X.share w m M := by
    change (V * X.toSpace).share w m M = _
    simpa [Space.lat, top] using Space.share_mul_left v x.toValid d w m o (by within [h.le])
  refine ⟨e ▸ h.le, e ▸ h.within, by simpa only [Frame.defect, share] using h.defect, ?_⟩
  have mul (z) : len (twist (b + k) X.lat) (M ⊔ sub ((V • X).kernel z)) = V.rank * len (twist (b + k) X.lat) (M ⊔ sub (X.kernel z)) := by
    have := v.kernel_on z; have := x.kernel_on z; have := x.lies; have := h.within
    rw [show (V • X).kernel z = X.kernel z ⊔ V.kernel z from sup_comm .., Hom.map_sup, ← sup_assoc, Count.len_sup_sub _ _ _, ← v.rank_eq z, top,
      excess_of_ge₂ le_top]; simp
  simp only [e, mul, Weight.const_mul]; have := v.rank_pos
  rw [show (V • X).rank = V.rank * X.rank from rfl]; linear_combination V.rank * h.gauss

theorem Chart.samp_kernel_smul_sup_eq_mul (c : Chart M) (b : Function.Bijective c.φ) (x : X.Valid) (v : V.Valid) (top : V.source = ⊤) (d : Disjoint V.sites X.sites)
    (f : On V.sitesᶜ c.φ.graph) (e : On V.sitesᶜ c.E) {J Z : K.Res.Sub Unit} (j : On V.sitesᶜ J) (o : On V.sitesᶜ Z) (i : J ≤ red c.E) (l : Z ≤ red c.E) :
    sampledSystem₂ J (fun z => c.kernel (V • X).kernel z ⊔ Z) = sampledSystem₂ J (fun z => c.kernel X.kernel z ⊔ Z) * V.toSample₂.map red := by
  have := x.hasLim; have := v.hasLim; have := (x.smul v d).hasLim; have a := x.kernel_on; have q := v.kernel_on
  have k₁ (z) : On V.sitesᶜ (c.E ⊓ c.φ.preimage (X.kernel z)) := by sites
  have k₂ (z) : On V.sitesᶜ (red (c.E ⊓ c.φ.preimage (X.kernel z))) := red.on (k₁ z)
  have k₃ (z) : On V.sitesᶜᶜ (red (V.kernel z)) := by rw [compl_compl]; exact red.on (q z)
  unfold Chart.kernel
  rw [Space.toSample₂, top, Samp.map_sampled_of_le _ fun _ => le_top, show red (⊤ : K.Sub Unit) = ⊤ by simp,
    sampledSystem_mul j (fun z => Class.sup _ (k₂ z) o) (Class.top _) k₃, inf_top_eq]
  refine sampled_congr fun z => ?_
  have fix : c.φ.image (V.kernel z) = V.kernel z := by
    have := relImage_inf_pow (Z := V.kernel z) (graphIso b) (by sites) ⊤
    rwa [(graphIso b).relImage_source, top_inf_eq, pow_unit] at this
  have pre : c.φ.preimage ((V • X).kernel z) = c.φ.preimage (X.kernel z) ⊔ V.kernel z := by
    have := c.φ.preimage_image (c.φ.preimage (X.kernel z) ⊔ V.kernel z)
    rwa [c.φ.image_sup, fix, c.φ.image_preimage, c.φ.surjective_iff.1 b.2, c.φ.injective_iff.1 b.1, top_inf_eq, sup_bot_eq, sup_comm] at this
  have h := inf_inf_sup (N' := ⊤) (A := c.φ.preimage (X.kernel z)) (A' := V.kernel z) e (by sites) (by sites) (by sites)
  rw [inf_top_eq, top_inf_eq] at h
  rw [pre, ← h]
  have oB := k₁ z
  have lB : c.E ⊓ c.φ.preimage (X.kernel z) ≤ c.E := inf_le_left
  generalize c.E ⊓ c.φ.preimage (X.kernel z) = B at *
  have : red (c.E ⊓ (B ⊔ V.kernel z)) = red c.E ⊓ (red B ⊔ red (V.kernel z)) := by
    refine eq_of_le_of_rk_le (le_inf (red.mono inf_le_left) ((red.mono inf_le_right).trans_eq (red.map_sup_of_indep (by sites)))) ?_
    have h := excess_inf_sup_of_on_compl₂ (N' := ⊤) (A' := V.kernel z) e oB (by sites) (by sites)
    have h' := excess_inf_sup_of_on_compl₂ (N' := ⊤) (A' := red (V.kernel z)) (red.on e) (red.on oB) (Class.top _) (k₃ z)
    rw [excess_of_ge₂ lB, excess_of_ge₂ le_top, inf_top_eq, excess_eq_rank_sub_rank_inf₂] at h
    rw [excess_of_ge₂ (red.mono lB), excess_of_ge₂ le_top, inf_top_eq, excess_eq_rank_sub_rank_inf₂] at h'
    simp only [Spec.rk_eq, rk_top] at h h' ⊢; linarith
  rw [this, inf_sup_assoc_of_le _ l, ← inf_assoc, inf_of_le_left i, sup_right_comm]

end RankTwoForms.Congruence.Fibre
