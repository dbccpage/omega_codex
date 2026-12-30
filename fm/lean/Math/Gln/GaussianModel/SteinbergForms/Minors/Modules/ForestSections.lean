import Gln.GaussianModel.SteinbergForms.Lamination.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.FrameFamilies

noncomputable section
namespace SteinbergForms.Lam.Diag
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology Finset
open SteinbergRankThree (AdicField)
open scoped Pointwise

theorem spaces_inf_iSup {K : Lin} [Tensor K] [Complete K] {G : DimGroup} {P V ι : Type} [MulAction G P] [Fintype ι] {T : V → Frame K G P}
    (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites) {X : ι → K.Sub Unit} (h : ∀ b v, X b ≤ (T v).space ∨ On (T v).sitesᶜ (X b)) (A : Finset V) :
    letI E := A.inf fun v => (T v).space; E ⊓ ⨆ b, X b = ⨆ b, E ⊓ X b := by
  simp only [← sup_univ_eq_iSup]
  induction A using cons_induction with
  | empty => simp
  | cons v A n ih =>
    simp only [inf_cons, inf_assoc, ih]
    exact SteinbergRankThree.Picard.Stars.inf_finsetSup_of_on (T v).on_space (fun b => (h b v).imp inf_le_of_right_le <| (On _).inf <|
      inf_induction (p := (On _ ·)) (by simp) (fun _ a _ => (On _).inf a) fun u m => On.mono (T u).on_space (d (by grind)).subset_compl_right) _

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  {up tip : ι → V} {a : V} {A : Cell 𝔾}

variable (up tip) in
abbrev joins (k : ι) : Edge V := ⟨.inl (up k), tip k⟩

variable (forest : IsForest (joins up tip)) (root : ∀ k, a ≠ tip k)
include forest root

omit [Fintype ι] in
theorem exists_forestJets (L : Cuts K (V → Hs₂) (V → LeafGroup)) (δ : ι → D'ˣ) (r : ι → Width) (S : Finset ι) : ∃ Φ : L.End,
    (∀ s, L.only .univ s = s → (Φ s = 0 ↔ s ∈ ⨆ k ∈ S, L.boxIdeal ((joins up tip k).dist (δ k)) (r k))) ∧ (∀ Z s, L.only Z (Φ s) = Φ (L.only Z s)) ∧
      (∀ x γ u, ∀ s ∈ L.boxIdeal (Edge.dist ⟨.inr x, a⟩ γ) u, Φ s ∈ L.boxIdeal (Edge.dist ⟨.inr x, a⟩ γ) u) ∧
        ∀ (W : ℕ) (t : Width) s, t.Pos → (∀ k j, r k j ≤ W * t j) → Grows W t L s → Grows (36 ^ #S * W) t L (Φ s) := by
  classical
  obtain ⟨d, deep⟩ := forest.depth
  induction S using Finset.induction_on_max_value (fun k => d (tip k)) with
  | empty => exact ⟨1, by simp⟩
  | insert k S new max ih =>
    obtain ⟨Φ, ker, only, keep, grow⟩ := ih
    have n : up k ≠ tip k := by simpa using forest.ne k
    have comm (Z s) : L.only Z (graphJets L (up k) (tip k) (δ k) (r k) s) = _ := only_app _ ((isBox_graph n (δ k)).isOper ..) ..
    refine ⟨Φ * graphJets L (up k) (tip k) (δ k) (r k), fun s e => ?_, by simp [only, comm], fun x γ u s h => keep _ _ _ _ <|
      (isBox_graph n _).app_mem h (by simp) (fun _ _ => Edge.dist_slot _ _ (by simp) (fun e => (root k e).elim) _) _ 0, fun W t s p l h => ?_⟩
    · rw [Finset.iSup_insert]
      refine (ker _ (by rw [comm, e])).trans ((isBox_graph n _).mem_sup_iff ?_ e).symm
      refine fun s h => Submodule.mem_comap.1 (SetLike.le_def.1 (iSup₂_le fun i m s h => Submodule.mem_comap.2 ?_) h)
      exact Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem m <| (isBox_graph n (δ k)).app_mem h (by simp) (fun _ _ =>
        Edge.dist_slot (joins up tip k) _ (fun e => (deep i _ e).not_ge (max i m)) (fun e => (ne_of_mem_of_not_mem m new (forest.injective e)).elim) _) _ 0
    · convert grow _ t _ p (fun i j => (l i j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (p j).le)) (h.graphJets n (δ k) p (l k)) using 1
      rw [card_insert_of_notMem new]; ring

variable (K) in
theorem exists_forest_list (z : A ≠ 0) (w w' : Width) : ∃ S : Finset Hs₂, ∀ t : Width, t.Pos → ∀ T : DisjointFramings K V, ∑ v, (T v).w ≤ t * w →
    ∀ (ψ : ι → Cell 𝔾) (g : 𝔾), (∀ k, (ψ k).peak ≤ t * w') → ∀ X ≤ T.source.space,
      (∀ y ∈ S, X ≤ (⨆ k, T.ofEdge (joins up tip k) (ψ k)) ⊔ T.ofEdge ⟨.inr (1, y), a⟩ (g • t • A)) →
        X ≤ T.source.sub (jointKer T.label.toCuts (joins up tip) (ψ ·)) := by
  obtain ⟨u, c, z⟩ := Cell.ne_zero.1 z
  obtain ⟨W, large⟩ := (eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const (Cell.pos z j)).eventually_ge_atTop (w j ⊔ w' j)).exists
  have o : IsOpen {u : Gd | (u, c) ∈ A} := A.isOpen.preimage (continuous_id.prodMk continuous_const)
  refine (exists_net V K o ⟨u, z⟩ (A.isCompact_supp.closure_of_subset fun _ => Cell.mem_supp) (36 ^ Fintype.card ι * ((m + 1) * W))).imp
    fun S net t p T wide ψ k thick X x h => ?_
  have le (j) : t j * (w j ⊔ w' j) ≤ W * (t * c) j := (mul_le_mul_of_nonneg_left (large j) (p j).le).trans_eq (mul_left_comm ..)
  simp only [mul_max_of_nonneg _ _ (p _).le, sup_le_iff] at le
  have q := p.mul (Cell.pos z)
  choose Φ ker only keep grow using fun δ r => exists_forestJets forest root T.label.toCuts δ r univ
  simp only [mem_univ, iSup_pos] at ker
  let atop (y : Hs₂) : T.label.Sub := ⨅ (δ : ι → _) (r : ι → _) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, ∀ k, ((joins up tip k).addr (δ k) g, r k) ∈ ψ k),
    (Edge.ker ⟨.inr (1, y), a⟩ T.label.toCuts (SetLike.coe (k • t • A))).comap (T.label.only Z * Φ δ r)
  refine le_trans ?_ (T.source.sub_mono (A := T.label.sections T.cocycle ⊓ ⨅ y : S, atop y) fun s ⟨sec, h⟩ => ?_)
  · have full (y) : SteinbergRankThree.Lam.Full (atop y) := by
      iterate 5 refine .iInf fun _ => ?_
      exact (Edge.full_ker (by simp) ..).comap _
    rw [T.source.sub_sections_inf, T.source.sub_iInf fun _ => full _]
    refine le_inf x (le_iInf fun y => (h y y.2).trans (sup_le (iSup_le fun i => T.source.sub_mono fun s h => ?_) (T.source.sub_mono fun s h => ?_))) <;>
      simp only [atop, Submodule.mem_iInf, Submodule.mem_comap, Module.End.mul_apply] <;> intro δ r Z z l
    · rw [only, (ker δ r _ (only_univ_cut z s)).2 (Submodule.mem_iSup_of_mem i (Edge.mem_ker.1 h _ _ Z z fun g m => l g m i))]; exact zero_mem _
    · exact only_mem_ker z (Edge.mem_ker.2 fun γ u Y y l => only δ r Y s ▸ keep δ r _ _ _ _ (Edge.mem_ker.1 h γ u Y y l))
  simp only [jointKer, atop, SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap, Module.End.mul_apply] at h ⊢
  intro δ r Z z l
  obtain rfl | ⟨g, mem⟩ := Z.eq_empty_or_nonempty
  · simp
  rw [← ker δ r _ (only_univ_cut z s), ← only]
  refine net (t * c) q _ _ a k⁻¹ ((grow δ r _ _ s q (fun i j => ?_) (grows T sec fun j => by simpa only [Finset.sum_apply] using (wide j).trans (le j).1)).only z)
    fun γ y s => Edge.mem_ker.1 (h ⟨y, s⟩ δ r Z z l) γ _ _
      (o.preimage (f := fun g : V → LeafGroup => k⁻¹ * shift 1 (g a) γ) (by fun_prop)).measurableSet fun g h => Cell.mem_translate.2 ((Cell.mul_mem_scale p).2 h)
  exact ((Cell.le_peak (l g mem i) j).trans ((thick i j).trans (le j).2)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ m.succ_pos)) (q j).le)

omit root in
theorem inf_le_ofEdge (T : DisjointFramings K V) (φ : ι → Cell 𝔾) (y) :
    T.source.space ⊓ ((⨆ k, (T (up k)).frame.D (T (tip k)).frame (φ k)) ⊔ (T a).frame.K (place 1 y) A) ≤
      (⨆ k, T.ofEdge (joins up tip k) (φ k)) ⊔ T.ofEdge ⟨.inr (1, y), a⟩ A := by
  have d : Pairwise fun u v => Disjoint (T u).frame.sites (T v).frame.sites := by simpa only [Framing.frame_sites] using T.disjoint
  have e := spaces_inf_iSup d (X := Option.elim' ((T a).frame.K (place 1 y) A) fun k => (T (up k)).frame.D (T (tip k)).frame (φ k)) (by
    rintro (_ | k) v
    · exact (eq_or_ne a v).imp (by simp +contextual [-Framing.frame_space, -Framing.frame_K]) fun n => On.mono (Frame.on_K ..) (d n).subset_compl_right
    by_cases! e : up k = v ∨ tip k = v
    exacts [.inl (by obtain rfl | rfl := e <;> simp [-Framing.frame_space]),
      .inr (On.mono (Frame.on_D ..) (Set.union_subset (d e.1).subset_compl_right (d e.2).subset_compl_right))]) univ
  simp only [Framing.frame_space, inf_univ_eq_iInf, ← T.space_eq, iSup_option, Option.elim'_none, Option.elim'_some] at e
  rw [sup_comm, e, sup_comm]
  exact sup_le_sup (iSup_mono fun k => (T.sub_ker_graph (by simpa using forest.ne k) _).ge) (T.sub_ker_cell (1, y) a A).ge

variable (K) in
theorem listed_forest (z : A ≠ 0) (w w' : Width) : ∃ (n : ℕ) (y : Fin n → Point), ∀ t : Width, t.Pos → ∀ U : V → _, (∀ v, U v ∈ frames K) →
    Pairwise (fun u v => Disjoint (U u).sites (U v).sites) → ∑ v, (U v).width = t * w → ∀ ψ : ι → Cell 𝔾,
      (∀ k, (ψ k).peak ≤ t * w' ∧ Sparse graphSpread (ψ k).supp) → (∀ v j, rate * unitThicknessEdgeWidthCost * ∑ k, (joins up tip k).deg v * (ψ k).peak j < (U v).width j) →
        letI N := univ.sup fun k => (U (up k)).D (U (tip k)) (ψ k)
        (univ.inf fun v => (U v).space) ⊓ (univ.inf fun i => N ⊔ (U a).K (y i) (t • A)) ≤ N := by
  obtain ⟨S, h⟩ := exists_forest_list K forest root z (rate⁻¹ • w) w'
  refine ⟨_, fun j => place 1 (S.equivFin.symm j), fun t p U mem d l ψ small wide => ?_⟩
  choose B g e using mem
  simp only [← e, Frame.translate_sites, Framing.frame_sites, Frame.translate_width, Framing.frame_width, Pi.smul_apply, smul_eq_mul, mul_assoc] at d l wide
  obtain ⟨T, rfl⟩ : ∃ T : DisjointFramings K V, T.toFun = B := ⟨⟨B, d⟩, rfl⟩
  simp only [← e, Frame.D_translate, Frame.translate_space, Frame.translate_K, Framing.frame_space, sup_univ_eq_iSup, inf_univ_eq_iInf, ← T.space_eq]
  have fits := T.fits_of_sparse (α := fun k => (g (tip k) • ψ k).about (g (up k))⁻¹) forest
    (fun k => ((small k).2.translate (g (tip k))⁻¹ (g (up k))).mono le_rfl fun u h => by
      rw [Cell.supp_about_eq, Cell.supp_translate_eq] at h; simpa [mul_assoc] using h)
  have peak (k) : ((g (tip k) • ψ k).about (g (up k))⁻¹).peak = (ψ k).peak := by rw [Cell.peak_about, Cell.peak_translate]
  simp only [peak] at fits
  refine (h t p T ?_ _ (g a) (fun k => (peak k).trans_le (small k).1) _ inf_le_left fun y k => ?_).trans <|
    (fits fun v j => lt_of_mul_lt_mul_left (wide v j) rate_pos.le).sub_jointKer_le.trans
      (iSup_mono fun k => (T.sub_ker_graph (by simpa using forest.ne k) _).trans_le inf_le_right)
  · rw [mul_smul_comm, ← l, ← smul_sum, inv_smul_smul₀ rate_pos.ne']
  · exact le_trans (inf_le_inf_left _ (iInf_le_of_le (S.equivFin ⟨y, k⟩) (by rw [Equiv.symm_apply_apply]))) (inf_le_ofEdge forest T _ y)

end SteinbergForms.Lam.Diag
