import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Conjugates
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.ImitationSpace
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Defs
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Hensel

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Correction
open Galois MeasureTheory Filter Topology Set Equiv Label

variable [Spectral] {G A : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace A] [Nonempty A] [Fintype A] {K K' Ω : Lin} [Tensor K] [Tensor K'] [Complete K'] [Tensor Ω] {j : SitedFieldEmbedding K Ω} {d : SitedFieldEmbedding K K'}
  {M : MatrixGroup G} {x : A → G} {v : Label Ω A} {η δ ε : ℝ} {P : Spins}

theorem Rigid.exists_array (h : Rigid j M x v η δ) (p : (⊤ : SubField K).HasPackings) (im : Imitation j d (P.sites {0})) {u : Site ↪ Site}
    (r : range u = (P.sites univ)ᶜ) : ∃ (e : ℕ → Emb Ω K') (W : Label K' (ℕ → ℕ → G)),
      (∀ n (X : K.Sub Unit), On {s | u s = s} X → e n (j X) = d X) ∧ (∀ n S (X : Ω.Sub Unit), On S X → On (P.sites {n} ∪ u '' S) (e n X)) ∧
      (∀ (g : Perm Site) (X : Ω.Sub Unit), e 1 (perm g X) = perm (g.viaEmbedding u * P.move (swap 0 1)) (e 0 X)) ∧
      IsArray P W ∧ (∀ᵐ ω ∂W.law, Almost M (6 * η) ω) ∧ (∀ n (X : Ω.Sub Unit), W.Inv (e n X)) ∧
      (∀ m n s, exc (e m (v {s})) (Finset.univ.sup fun t => e m (v {s}) ⊓ e n (v {t})) ≤ δ) ∧
      ∀ s t, rk (e 0 (v {s}) ⊓ e 1 (v {t}) ⊓ W {ω | 4 * η < ‖M (x s * ω 0 1) - M (x t)‖}) ≤ δ := by
  have out s B : u s ∉ P.sites B := fun m => r.le ⟨s, rfl⟩ (P.sites_mono (subset_univ B) m)
  have fix π s : P.move π (u s) = u s := P.move_fix_compl (A := univ) (by simp) _ (out s _)
  obtain ⟨N, _, _, i, b, R⟩ := exists_reveals K' (u := u) (by simp [r])
  obtain ⟨α₀, sc, o⟩ := R.exists_imitation im (range_subset_iff.2 (out · _))
  choose σ σi hσ using fun π => R.exists_auto (fix π)
  obtain ⟨α, scalar, ob, mv⟩ : ∃ α : ℕ → SitedFieldEmbedding Ω N, (∀ n, (α n).comp j = i.comp d) ∧
      (∀ n {ι : Type} [Finite ι] {X : Ω.Sub ι} {S}, On S X → On (P.sites {n} ∪ u '' S) (b (α n X))) ∧
      ∀ π n {ι : Type} [Finite ι] (X : Ω.Sub ι), σ π (α n X) = α (π n) X := by
    refine ⟨fun n => (σ (swap 0 n)).comp α₀, fun n => SitedFieldEmbedding.ext fun _ _ X => (congrArg (σ _ ·) (fEmb_congr sc X)).trans (fEmb_congr (σi _) _),
      fun n _ _ X S k => ?_, fun π n _ _ X => b.eq_iff.1 ?_⟩
    · simpa [hσ, image_union, image_image, fix] using On.image (o k) (P.move (swap 0 n))
    · simp only [SitedFieldEmbedding.comp_apply, hσ]
      exact P.move_copy_off (On.mono (o (on_univ X)) (union_subset (P.sites_subset_compl (by simp)) (image_subset_iff.2 fun s _ => out s _))) π n
  have com := isCommutative_membersOf α fun m n ne ι κ _ _ S X Y k l => by
    have := rk_tens (On.indep (ob m k) (ob n l) (.union_left (.union_right (P.disjoint_sites (by simpa)) (disjoint_right.2 (forall_mem_image.2 fun s _ => out s _)))
      (.union_right (disjoint_left.2 (forall_mem_image.2 fun s _ => out s _)) ((disjoint_image_iff u.injective).2 disjoint_compl_right))))
    rw [← b.rk_eq]; simpa [Lin.Sub.tens] using this
  have mod : IsModule (i.comp d) (membersOf α) := ⟨com, p, fun X => ⟨0, j X, fEmb_congr (scalar 0) X⟩⟩
  let V n := ℕ × Ω.Sub (Fin n)
  let B (κ : ℕ → ℕ) : Family V N := fun _ q => α (κ q.1) q.2
  have mem κ n q : membersOf α (B κ n q) := ⟨_, _, rfl⟩
  let f (τ : TermValueList V) a b := guess x fun q => τ ⟨_, .inf (.var (a, toFin (v {q.1}))) (.var (b, toFin (v {q.2})))⟩
  have mf : Measurable f := by fun_prop
  let W κ := (Spectral.spec (i.comp d) (B κ)).map f mf
  have point {L : Lin} [Tensor L] {φ : ∀ {ι : Type} [Finite ι], N.Sub ι → L.Sub ι} (k : Realises ∅ (membersOf α) @φ) : ∃ τ : ℕ → SitedFieldEmbedding Ω L,
      (∀ m n, (τ m).comp j = (τ n).comp j) ∧ (∀ n (X : Ω.Sub Unit), φ (α n X) = τ n X) ∧
      ∀ κ, f (Family.type fun n q => φ (B κ n q)) = fun a b => difference x v (τ (κ a)) (τ (κ b)) := by
    choose τ e using fun n => exists_fEmb_of_point k (α n) fun _ => ⟨_, _, rfl⟩
    refine ⟨τ, fun m n => SitedFieldEmbedding.ext fun _ _ X => ?_, fun _ _ => (e ..).symm, fun κ => by simp [f, difference, Family.type, B, ← e, ← toFin_inf]⟩
    simp only [SitedFieldEmbedding.comp_apply, e]; exact congrArg φ (fEmb_congr ((scalar m).trans (scalar n).symm) X)
  have rel κ : W κ = (W id).map fun ω a b => ω (κ a) (κ b) := by
    rw [Label.map_map]; ext1 U m
    have m' : MeasurableSet ((fun τ a b => f τ (κ a) (κ b)) ⁻¹' U) := m.preimage (by fun_prop)
    rw [Label.map_apply _ m, Label.map_apply _ m]
    refine le_antisymm (Spectral.le mod (mem _) (mem _) (mf m) m' ?_) (Spectral.le mod (mem _) (mem _) m' (mf m) ?_) <;>
    · intro L _ _ φ k; obtain ⟨τ, -, -, e⟩ := point k; simp [e]
  have δ0 := (exc_nonneg ..).trans (h.commute Classical.ofNonempty Classical.ofNonempty)
  refine ⟨fun n => b.comp (α n).toEmb, (W id).image b, fun n X k => ?_, fun n S X => ob n, fun g X => ?_, ⟨fun a c => ?_, fun a c => ?_⟩, ?_,
    fun n X => (inv_image b).2 (Label.inv_le_map _ (Spectral.inv mod (mem _) (tight_of_member com (X := α n X) ⟨_, _, rfl⟩))), fun m n s => ?_, fun s t => ?_⟩
  · exact (congrArg (b ·) (fEmb_congr (scalar n) X)).trans ((R.shift.eq (g := 1) (d.on k) fun _ => Eq.symm).trans (perm_one _))
  · simp only [Emb.comp_apply, perm_mul, ← hσ, mv, SitedFieldEmbedding.map_perm, R.map_perm, swap_apply_left]
  · let F : SubField N := ⟨(On (P.sites {a, c}ᶜ)ᶜ).preimage b.toHom, (On.closed _).preimage b, fun g X (k : On _ (b X)) => show On _ (b _) by
      have := On.image k (g.viaEmbedding u)
      rwa [Equiv.image_compl, Site.image_of_fix (fix_of_fix fun s m => (out s _ m).elim), ← R.map_perm] at this⟩
    let κ n := if n = 0 then a else c
    have k n {ι : Type} [Finite ι] (X : Ω.Sub ι) : F (α (κ n) X) :=
      On.mono (ob _ (on_univ X)) (union_subset (P.sites_subset_compl (by grind)) (image_subset_iff.2 fun s _ => out s _))
    have : ((W κ).image b).In (On (P.sites {a, c})) := fun U =>
      On.mono (On.inter (R.on ((Spectral.on_empty mod (mem κ)).map U)) ((Spectral.mem (F := F) mod (mem κ)
        (fun _ _ X => scalar (κ 0) ▸ k 0 (j X)) fun _ _ => k _ _).map U)) (by
          rw [r, compl_compl, image_empty, union_empty, ← sdiff_eq, ← P.sites_diff]; exact P.sites_mono (by grind))
    rw [rel κ, Label.image_map (W id)] at this
    have z := this.map (f := fun ω => ω 0 1) (k := by fun_prop)
    rw [Label.map_map] at z; exact z
  · have e : (σ (swap a c)).comp (i.comp d) = i.comp d := congrArg (·.comp d) (σi _)
    have := Spectral.image (σ (swap a c)) mod (mem id) (e.symm ▸ mod) fun _ _ => ⟨_, _, (mv ..).symm⟩
    simp only [e, B, mv] at this
    have k := congrArg (·.image b) ((congrArg (·.map f mf) this).trans (rel (swap a c)))
    rw [← Label.image_map, Label.image_map (W id)] at k
    refine Eq.trans ?_ k; exact Label.ext fun V _ => (hσ _ (W id V)).symm
  · have m : MeasurableSet {ω | ¬Almost M (6 * η) ω} := measurableSet_setOfPred.2 (.not (.forall fun _ => .forall fun _ => .forall fun _ =>
      measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) (by fun_prop))))
    rw [ae_iff, law_image, ← Label.eq_bot_iff _ m, Label.map_apply _ m, ← le_bot_iff]
    refine (Spectral.le mod (mem _) (mem id) (mf m) .empty fun L _ _ φ k z => ?_).trans (Label.empty _).le
    obtain ⟨τ, o, -, e⟩ := point k
    rw [mem_preimage, e] at z
    exact z fun a b c => h.mul ⟨L, fun n => τ ([a, b].getD n c), fun _ _ => o _ _⟩
  · have := h.commute ⟨N, α m, α n, (scalar m).trans (scalar n).symm, fun {X Y} ⟨S, k, l⟩ => by
      have := com.rk_tens (A := α m X) (B := α n Y) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (On.inr ((α m).on k)) (On.inr ((α n).on l))
      rw [← rk_reindex (.prodPUnit Unit), Emb.rk_eq, Emb.rk_eq] at this
      refine .trans ?_ this; congr 1; ext; simp [Unique.forall_iff]⟩ s
    rw [← b.excess_hom_eq, Hom.map_finsetSup] at this; simpa using this
  have m : MeasurableSet {ω : ℕ → ℕ → G | 4 * η < ‖M (x s * ω 0 1) - M (x t)‖} := measurableSet_lt (by fun_prop) (by fun_prop)
  simp only [Emb.comp_apply, image_apply, ← Hom.map_inf, Emb.rk_eq]; rw [Label.map_apply _ m]
  refine (Spectral.rk_inf_le mod (mem _) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (mf m) fun L _ _ φ k z => ?_).trans (mul_le_of_le_one_right δ0 (rk_le_one _))
  obtain ⟨τ, o, q, e⟩ := point k
  rw [mem_preimage, e] at z; rw [q, q]
  exact h.far ⟨L, τ, o⟩ s t z

theorem Rigid.exists_cocycle [Complete Ω] [DiscreteMeasurableSpace A] (h : Rigid j M x v η δ) (p : (⊤ : SubField K).HasPackings)
    (im : Imitation j d (P.sites {0})) {S T : Set Site} {g : Perm Site} (o : v.In (On S)) (dg : Disjoint S (g '' S)) (l : S ∪ g '' S ⊆ T)
    (n : T.Countable) (dP : Disjoint T (P.sites univ)) (η0 : 0 ≤ η) (small : (18 + 54 * M.κ) * (6 * η) ≤ 1)
    (hη : ∀ a b, ‖M a - M b‖ ≤ 28 * η → dist a b ≤ ε) (hδ : Fintype.card A * (δ + Fintype.card A * δ) ≤ ε) :
    ∃ (φ : Emb Ω K') (c : Label K' G) (S' : Set Site) (g' : Perm Site), (∀ X : K.Sub Unit, On T X → φ (j X) = d X) ∧ (∀ s ∈ S, s ∈ S' ∧ g s = g' s) ∧
      c.IsCocycle S' g' ∧ Within ε ((v.map x * ((v.map x).image (perm g))⁻¹).image φ) c := by
  obtain ⟨u, r, fix⟩ := exists_embedding n (P.countable_sites univ) dP
  obtain ⟨e, W, const, oe, pe, arr, al, inv, com, far⟩ := h.exists_array p im r
  obtain ⟨Φ, m, arr', k⟩ := arr.exists_cocycle (by positivity) small al
  specialize pe g
  have f₁ s (m : s ∈ S) : (g.viaEmbedding u * P.move (swap 0 1)) s = g s := by
    rw [Perm.mul_apply, P.move_fix_compl (A := univ) (by simp) s (disjoint_left.1 dP (l (.inl m))), ← fix _ (l (.inr ⟨s, m, rfl⟩)),
      ← Perm.viaEmbedding_apply, fix s (l (.inl m))]
  have f₂ q : (g.viaEmbedding u * P.move (swap 0 1)) (P.site (0, q)) = P.site (1, q) := by
    simpa using Perm.viaEmbedding_apply_of_notMem g u (P.site (1, q)) (by simp [r])
  generalize g.viaEmbedding u * P.move (swap 0 1) = g' at pe f₁ f₂
  have dj : Disjoint (P.sites {0} ∪ S) (g' '' (P.sites {0} ∪ S)) := by
    rw [disjoint_right, forall_mem_image]
    rintro s (⟨⟨_, q⟩, rfl, rfl⟩ | m)
    · simpa [f₂] using fun m => disjoint_left.1 dP (l (.inl m)) (P.site_mem.2 trivial)
    · rw [f₁ s m]
      exact not_or.2 ⟨fun z => disjoint_left.1 dP (l (.inr ⟨s, m, rfl⟩)) (P.sites_mono (subset_univ _) z), disjoint_right.1 dg ⟨s, m, rfl⟩⟩
  have e₂ : ((v.image (e 0)).map x).image (perm g') = ((v.map x).image (perm g)).image (e 1) := by ext1 V m; simp [m, pe]
  have cW (w : Label Ω G) n : W.Commute (w.image (e n)) := fun _ => inv _ _
  have cv n : (v.image (e n)).Commute W := .symm fun _ => inv _ _
  refine ⟨e 1, _, _, g', fun X k => const 1 X (On.mono k fix), fun s m => ⟨.inr m, (f₁ s m).symm⟩,
    isCocycle_twist (a := (v.image (e 0)).map x) (arr'.isCocycle ((ae_map_iff m.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2
      (k.mono fun _ k => k.1 0 1 2)) ((P.countable_sites _).union (n.mono (subset_union_left.trans l))) dj (by simp) f₂)
      (Label.In.map fun V => On.mono (oe 0 S _ (o V)) (union_subset_union_right _ (image_subset_iff.2 fun s m => by simpa [fix s (l (.inl m))])))
      (cv 0).map_left.map_right.map_right (e₂ ▸ (cW _ _).symm.map_right.map_right), ?_⟩
  obtain ⟨y, y₁, y₂⟩ := (cW ((v.map x).image (perm g)) 1).exists_joint
  have ca : (v.image (e 0)).Commute y := .joint (y₁ ▸ cv 0) <| by
    have : (v.image (e 0)).In (On (P.sites {0} ∪ S)) := fun V =>
      On.mono (oe 0 S _ (o V)) (union_subset_union_right _ (image_subset_iff.2 fun s m => by simpa [fix s (l (.inl m))]))
    rw [y₂, ← e₂]; exact this.commute (this.map.copy g') dj
  have cb : (v.image (e 1)).Commute y := .joint (y₁ ▸ cv 1) (by rw [y₂, commute_image]; exact o.commute (o.map.copy g) dg)
  have q : (v.image (e 0)).map x * (W.map Φ m).map (fun ω => ω 0 1) * (y.map Prod.snd)⁻¹ = (v.image (e 0)).map x * y.map fun p => Φ p.1 0 1 * p.2⁻¹ := by
    rw [← y₁, Label.map_map, Label.map_map, ca.map_left.map_right.mul_assoc ca.map_left.map_right.inv_right (by simp)]; simp
  rw [e₂, Label.image_mul, Label.image_inv, ← y₂, q, Label.image_map, inv_map]
  have bad s t {D} (mD : MeasurableSet D) (z : ∀ p ∈ D, ¬dist (x s * (Φ p.1 0 1 * p.2⁻¹)) (x t * p.2⁻¹) ≤ ε) : rk (e 0 (v {s}) ⊓ e 1 (v {t}) ⊓ y D) ≤ δ := by
    have m : MeasurableSet {ω : ℕ → ℕ → G | 4 * η < ‖M (x s * ω 0 1) - M (x t)‖} := measurableSet_lt (by fun_prop) (by fun_prop)
    refine le_trans (rk_mono (inf_le_inf_left _ ?_)) (far s t)
    subst y₁
    rw [y.map_apply m, event_congr mD (mD.inter (measurable_fst m)) ((ae_of_ae_map measurable_fst.aemeasurable k).mono fun p k => ?_)]
    · exact y.mono (measurable_fst m) inter_subset_right
    refine propext (iff_self_and.2 fun i => lt_of_not_ge fun (le : ‖M _ - M _‖ ≤ 4 * η) => z p i (hη _ _ ?_))
    grw [← mul_assoc, M.norm_sub_right, norm_sub_le_norm_sub_add_norm_sub _ (M (x s * p.1 0 1)), le, M.norm_sub_left, norm_sub_rev, k.2]; linarith
  have mF : Measurable fun p : (ℕ → ℕ → G) × G => Φ p.1 0 1 * p.2⁻¹ := by fun_prop
  have mF' : Measurable fun p : (ℕ → ℕ → G) × G => p.2⁻¹ := by fun_prop
  intro V c
  have m₁ := c.measurableSet; have m₂ := (Metric.isClosed_cthickening (δ := ε) (E := V)).measurableSet
  refine ⟨(excess_mul_le_of_near_commute cb ca x _ _ m₁ m₂ (com 1 0) fun t s => ?_).trans hδ, (excess_mul_le_of_near_commute ca cb x _ _ m₁ m₂ (com 0 1) fun s t => ?_).trans hδ⟩
  · rw [inf_comm (v.image _ _)]
    exact bad s t ((mF'.const_mul _ m₁).diff (mF.const_mul _ m₂)) fun p i z => i.2 (Metric.mem_cthickening_of_dist_le _ _ _ _ i.1 z)
  · exact bad s t ((mF.const_mul _ m₁).diff (mF'.const_mul _ m₂)) fun p i z => i.2 (Metric.mem_cthickening_of_dist_le _ _ _ _ i.1 (by rwa [dist_comm]))

end GaussianFoundations.Nullstellensatz.Correction
