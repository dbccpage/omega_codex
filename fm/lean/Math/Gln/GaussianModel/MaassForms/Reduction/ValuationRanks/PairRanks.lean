import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.SmithForm

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t : ℝ} {P : Class L}
  {A : L.Sub ι} {e : L.Map ι ι}

structure IsProj (A : L.Sub ι) (e : L.Map ι ι) : Prop where
  pol : pol (val v) e ≤ 0
  mem (u) : e u ∈ A
  fix {u} : u ∈ A → e u = u

variable {v} in
theorem IsProj.range (h : IsProj v A e) : e.range = A := by
  ext u; simpa using ⟨fun ⟨_, k⟩ => k ▸ h.mem _, fun m => ⟨u, h.fix m⟩⟩

variable {v} in
theorem IsProj.value (h : IsProj v A e) {e'} (k : HasValue (val v) e e') : e'.range = val v A :=
  ((val v).eq_of_ge (by simpa [h.range] using (val v).image_le k ⊤) (by rw [k.rk_eq fun _ => h.fix (h.mem _), h.range])).symm

variable [HasCopies L]

theorem exists_proj (h : OverConsts P) (m : P A) : ∃ e, P.HasMap e ∧ IsProj v A e := by
  obtain ⟨S, n, off, const⟩ := h
  obtain ⟨Q, q, compl⟩ := exists_complements v n
  obtain ⟨C, n, o, i⟩ := compl (q (off m))
  exact ⟨projAlong (isCompl_of_val i), hasMap_projAlong _ m (const n o), (pol_proj i.disjoint (by simp) (by simp)).le, by simp, by simp⟩

def proj (A : L.Sub ι) : L.Map ι ι := (exists_proj v .top (A := A) trivial).choose
theorem isProj (A : L.Sub ι) : IsProj v A (proj v A) := (exists_proj v .top (A := A) trivial).choose_spec.2

theorem exists_lattice (l : Neutral ≤ P) (m : P A) {d : L.Map κ κ} (n : Neutral.HasMap d) (r : rk A = rk d.range) :
    ∃ (i : L.Map κ ι) (q : L.Map ι κ), P.HasMap i ∧ Neutral.HasMap q ∧ pol (val v) i ≤ 0 ∧ q.range = d.range ∧ ∀ y x, i y = x ↔ x ∈ A ∧ q x = d y := by
  obtain ⟨Q, q, compl⟩ := exists_complements v Set.countable_empty
  obtain ⟨C, c, -, k⟩ := compl (q (X := A) (by simp))
  have k' := isCompl_of_val k
  obtain ⟨q, (h : Neutral.HasMap q), rfl, im⟩ := (Integers.rich le_rfl).exists_map (F := d.range) c (n.image (Class.top _)) (by linarith [rk_add_of_isCompl k'])
  let R : L.Sub (κ ⊕ ι) := A.comap .snd ⊓ (Lin.Map.copair (-d) q).ker
  have rel (y x) : R.Rel y x ↔ x ∈ A ∧ q x = d y := by simp [R, Lin.Sub.Rel, neg_add_eq_zero, eq_comm (b := d y)]
  have onto : q.image A = d.range := by rw [← im, Lin.Map.range, ← k'.sup_eq_top, q.image_sup, q.image_preimage]; simp
  let i := Lin.Map.ofGraph R (top_unique fun y _ => by simpa only [mem_map_fst, rel, Lin.Map.mem_image] using onto.ge (Lin.Map.mem_image.2 ⟨y, mem_top, rfl⟩))
    (by rw [← k'.inf_eq_bot]; ext; rw [mem_comap_inr, rel]; simp)
  have e (y x) : i y = x ↔ x ∈ A ∧ q x = d y := by rw [← Lin.Map.rel_graph, Lin.Map.graph_ofGraph, rel]
  refine ⟨i, q, ?_, h, (rk_eq_zero.2 (le_bot_iff.1 (k.disjoint ?_ fun x m => ?_))).le, im, e⟩
  · rw [Class.HasMap, Lin.Map.graph_ofGraph]; exact P.inf (P.comap m) (l ((n.neg.copair h).preimage (Class.bot _)))
  · exact (poles_le ..).trans ((val v).mono (Lin.Map.image_le_iff.2 fun y _ => Lin.Map.mem_preimage.2 ((e ..).1 rfl).1))
  · obtain ⟨q', hq⟩ := exists_value (pol_neutral (v := v) h).le; obtain ⟨d', hd⟩ := exists_value (pol_neutral (v := v) n).le
    have := HasValue.one.rel.1 (hd.rel_map hq (mem_poles.1 m) (1 : L.Map κ κ).graph (by simp +contextual [-forall_eq', e]))
    rw [Lin.Map.ker, Lin.Map.preimage, relPreimage_bot, val_comap _ _ h, mem_comap_inl, hq.rel]; simpa using this.symm

namespace Powers
variable {v} (ϖ : Powers v) (s) (f : L.Map ι κ) (A) (B : L.Sub ι)

def rOn : ℝ := ϖ.r s (f.comp (proj v A))

variable {A} in
theorem le_rOn {b : L.Map μ ι} (h : pol (val v) b ≤ 0) (m : ∀ u, b u ∈ A) : ϖ.r s (f.comp b) ≤ ϖ.rOn s A f :=
  le_of_eq_of_le (by congr 1; ext1; simp [(isProj v A).fix (m _)]) (ϖ.r_comp_right s h)

variable {A} in
theorem rOn_eq (h : IsProj v A e) : ϖ.rOn s A f = ϖ.r s (f.comp e) :=
  (le_of_eq_of_le (by rw [rOn]; congr 1; ext1; simp [h.fix ((isProj v A).mem _)]) (ϖ.r_comp_right s (isProj v A).pol)).antisymm (ϖ.le_rOn s f h.pol h.mem)

theorem monotone_rOn : Monotone (ϖ.rOn · A f) := ϖ.monotone_r _

theorem rOn_le_rk : ϖ.rOn s A f ≤ rk (f.image A) := (ϖ.r_le_rk ..).trans (by simp [(isProj v A).range])

variable {s f} in
theorem rk_le_rOn {f'} (h : HasValue (val v) f f') (p : 0 < s) : rk (f'.image (val v A)) ≤ ϖ.rOn s A f := by
  obtain ⟨e, k⟩ := exists_value (isProj v A).pol
  simpa [(isProj v A).value k, rOn] using ϖ.rk_value_le (h.comp k) p

theorem rankOn_le_add_excess : ϖ.rOn s A f ≤ ϖ.rOn s B f + exc A B := by
  have a := isProj v A; have b := isProj v (A ⊓ B)
  refine (ϖ.r_le_add_rk s _ ((f.comp (proj v (A ⊓ B))).comp (proj v A))).trans
    (add_le_add ((ϖ.r_comp_right s a.pol).trans (ϖ.le_rOn s f b.pol fun _ => (b.mem _).2)) ?_)
  rw [show f.comp (proj v A) - _ = f.comp ((1 - proj v (A ⊓ B)).comp (proj v A)) by ext1; simp]
  grw [rk_comp_le_right, Lin.Map.range, Lin.Map.image_comp, ← Lin.Map.range, a.range, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  exact sub_le_sub_left (rk_mono (le_inf inf_le_left fun u m => by simp [b.fix m])) _

theorem lipschitz_rOn : LipschitzWith 1 (ϖ.rOn s · f) := .of_le_add fun A B => by grw [ϖ.rankOn_le_add_excess s A f B, excess_le_dist₂]

theorem rOn_eq_poles : ϖ.rOn s A f = rk (poles (val v) (A.comap .fst ⊓ ((ϖ s)⁻¹ • f).graph)) := by
  have a := isProj v A
  rw [rOn, r, ← smul_comp, pol]; generalize (ϖ s)⁻¹ • f = f
  refine congrArg _ (le_antisymm (fun w m => ?_) (comap_mono _ ((val v).mono (rel_le_iff.2 (by simp +contextual [a.fix])))))
  simpa using (exists_value a.pol).choose_spec.rel_map .one (mem_poles.1 m) (A.comap .fst ⊓ f.graph) (by simp [a.mem])

variable {s} in
theorem rOn_graph (p : 0 < s) : ϖ.rOn s f.graph (.ofMat .snd) = ϖ.r s f := by
  rw [rOn_eq_poles, r, pol]
  refine congrArg _ (le_antisymm (fun w m => ?_) fun w m => ?_)
  · simpa [← Pi.zero_def] using (HasValue.ofMat .fst).rel_map .one (mem_poles.1 m) ((ϖ s)⁻¹ • f).graph (by simp +contextual [smul_def, Lin.Map.mem_graph])
  · have k (u) : diag κ (Adic.Scalars.val (ϖ s)) (((ϖ s)⁻¹ • f) u) = f u := congr($(smul_inv_smul₀ (ϖ.ne_zero s) f) u)
    simpa [Lin.Sub.Rel] using ((HasValue.one.prod (ϖ.zero p).diag).pair (.ofMat .snd)).mem (mem_poles.1 m)
      (Y := f.graph.comap .fst ⊓ ((ϖ s)⁻¹ • Lin.Map.ofMat .snd).graph) fun u m => by
        rw [Lin.Map.mem_graph] at m; simp [Lin.Map.mem_graph, ← m, k]; simp [smul_def]

structure General (f : Mat ι κ) (A : L.Sub ι) : Prop where
  small : Tendsto (ϖ.rOn · A (.ofMat f)) (𝓝[>] 0) (𝓝 (rk ((val v A).map f)))
  large : Tendsto (ϖ.rOn · A (.ofMat f)) atTop (𝓝 (rk (A.map f)))

theorem isClosed_general (f : Mat ι κ) : IsClosed {A | ϖ.General f A} := by
  have e := (LipschitzWith.uniformEquicontinuous _ _ fun s => ϖ.lipschitz_rOn s (.ofMat f)).equicontinuous
  convert (e.isClosed_setOfPred_tendsto (l := 𝓝[>] 0) (f := fun A => rk ((val v A).map f)) (by fun_prop)).inter
    (e.isClosed_setOfPred_tendsto (l := atTop) (f := fun A => rk (A.map f)) (by fun_prop)) using 1
  exact Set.ext fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end Powers
end
end Maass.Reduction.ValuationRanks.Valuations
