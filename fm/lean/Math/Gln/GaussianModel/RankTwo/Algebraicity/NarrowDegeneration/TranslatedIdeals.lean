import Gln.GaussianModel.RankTwo.Algebraicity.LabelsAndBlindings
import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.TwistedSystems
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Algebraicity₂.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Lin.Sub Surf Filter

variable {K F : Ground} {e : K.Hom F} {Q : Residue e} {P : F.S.Prim} {C : ℕ} {η : ℝ} {β : Type} (L : Labels Q P C η β)

structure Moved (T : Set Site) extends Twist K.S T where
  least : (Fun K.k).Sub Unit
  source : (β → Bool) → (Fun K.k).Sub Unit
  ideal_least : toTwist.Ideal least
  ideal (y) : toTwist.Ideal (source y)
  least_le (y) : least ≤ source y
  cls_least : e.cl (toTwist.cls least) = L.cls e L.least
  cls_whole : e.cl (toTwist.cls whole) = L.cls e L.whole
  cls_source (y) : e.cl (toTwist.cls (source y)) = L.cls e (L.source y)
  translatedBound {y g} : On Tᶜ (perm g (L.φ y).1.graph) → letI b := Fun.map Q.base.emb
    dot (Q.far.cl L.M) (Q.near.cl (Q.N.S.poles ((b (source L.y₀)).prod (b (source y)) ⊓ (perm g (L.φ y).1.graph ⊔ .prod ⊥ (b kernel))))) ≤
      toTwist.rank * (dot L.M (L.cls e (L.source y)) + η)

theorem inf_kernel {Ω : Lin} [Tensor Ω] {A B N Z : Ω.Sub Unit} {φ : Op Ω} (a : A ≤ N) (b : B ≤ N) (i : Indep N φ.graph) :
    A.prod B ⊓ (φ.graph ⊔ .prod ⊥ (N ⊓ Z)) = A.prod B ⊓ (φ.graph ⊔ .prod ⊥ Z) := by
  refine le_antisymm (inf_le_inf_left _ (sup_le_sup_left (fun _ h => ⟨h.1, h.2.2⟩) _)) fun x ⟨m, h⟩ => ⟨m, ?_⟩
  obtain ⟨u, p, v, q, rfl⟩ := Lin.Sub.mem_sup.1 h
  have ⟨m, n⟩ := mem_prod.1 m
  rw [mem_prod, Lin.Sub.mem_bot] at q
  refine Lin.Sub.mem_sup.2 ⟨u, p, v, mem_prod.2 ⟨Lin.Sub.mem_bot.2 q.1, Lin.Sub.mem_inf.2 ⟨?_, q.2⟩⟩, rfl⟩
  convert sub_mem (b n) (Op.apply_mem i (a m)) using 1
  ext ⟨⟩
  simp [show v (.inl ()) = 0 from congrFun q.1 (), Op.rel_graph.1 (mem_iff_rel.1 p)]

theorem exists_moved [Finite β] {S : Set Site} (c : S.Countable) : ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ Nonempty (Moved L T) := by
  obtain ⟨T, cT, d, oK, oW, oL, oS⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint T L.sites ∧ On T L.kernel ∧ On T L.whole ∧ On T L.least ∧ ∀ y, On T (L.source y) := by
    obtain ⟨T, c, k, w, l, s⟩ := Site.exists_large ((eventually_on L.kernel).and ((eventually_on L.whole).and ((eventually_on L.least).and
      (eventually_all.2 fun y => eventually_on (L.source y)))))
    have ⟨k', w', l', s'⟩ := L.off
    exact ⟨_, c.mono Set.inter_subset_left, disjoint_compl_left.mono_left Set.inter_subset_right, On.inter k k', On.inter w w', On.inter l l', fun y => On.inter (s y) (s' y)⟩
  obtain ⟨g, new⟩ := Site.exists_disjoint cT c
  obtain ⟨cW, fK, pos, sK⟩ := fixed_sys.1 L.fixed
  have r : exc L.whole (L.whole ⊓ L.kernel) = exc L.whole L.kernel := by simp [excess_eq_rank_sub_rank_inf₂]
  let t : Twist K.S (g '' T) := ⟨perm g (L.whole ⊓ L.kernel), perm g L.whole, (subsheaf_perm g).2 sK, K.S.V.const.perm_mem g cW, On.image (Class.inf _ oW oK) g,
    On.image oW g, Lax.mono _ inf_le_left, by rwa [Emb.excess_hom_eq, r]⟩
  have r : t.rank = exc L.whole L.kernel := (Emb.excess_hom_eq ..).trans r
  have h {A} (c : K.S.V.const A) (o : On T A) (l : L.least ≤ A) (u : A ≤ L.whole) : t.Ideal (perm g A) ∧ e.cl (t.cls (perm g A)) = L.cls e A := by
    have i : t.Ideal (perm g A) := ⟨K.S.V.const.perm_mem g c, On.image o g, by
      rw [← Hom.map_sup, inf_comm, ← sup_inf_assoc_of_le _ u, inf_of_le_right (L.generate.trans (sup_le_sup_right l _))]⟩
    have k : perm g A ⊓ t.kernel = perm g (A ⊓ L.kernel) := by rw [← Hom.map_inf, ← inf_assoc, inf_of_le_left u]
    refine ⟨i, congrArg e.cl (smul_right_injective _ t.pos.ne' (i.poles_eq.symm.trans ?_))⟩
    have := i.excess_kernel_eq_rank
    rw [excess_eq_rank_sub_rank_inf₂, k, Emb.rk_eq, Emb.rk_eq, ← excess_eq_rank_sub_rank_inf₂] at this
    rw [k, poles_perm, poles_kernel c fK, this]
  have le := (L.least_le L.y₀).trans (L.le_whole _)
  have l := h L.const_least oL le_rfl le
  have s y := h (L.const y) (oS y) (L.least_le y) (L.le_whole y)
  refine ⟨_, cT.image g, new, ⟨t, _, _, l.1, fun y => (s y).1, fun y => Lax.mono _ (L.least_le y), l.2, (h cW oW le le_rfl).2, fun y => (s y).2, fun {y g'} o => ?_⟩⟩
  obtain ⟨U, sub, cU, oU⟩ := On.exists_countable (On.inter (L.on_φ y) (on_perm.1 o))
  have d := d.mono_right (sub.trans Set.inter_subset_left)
  obtain ⟨f, fT, fU⟩ := Site.exists_glue₂ cT cU g g' d (disjoint_compl_right.mono_right (Set.image_subset_iff.2 (sub.trans Set.inter_subset_right)))
  have := L.cheap y
  rw [← inf_kernel (Lax.mono _ (L.le_whole _)) (Lax.mono _ (L.le_whole _)) (On.indep (SitedFieldEmbedding.on _ oW) oU d), ← poles_perm f] at this
  rw [r]
  simpa only [t, Hom.map_inf, Hom.map_sup, Lax.map_prod, Lax.map_bot, ← SitedFieldEmbedding.map_perm, On.congr (oS _) fT, On.congr oK fT, On.congr oW fT, On.congr oU fU] using this

end RankTwoForms.Algebraicity₂.Narrow
