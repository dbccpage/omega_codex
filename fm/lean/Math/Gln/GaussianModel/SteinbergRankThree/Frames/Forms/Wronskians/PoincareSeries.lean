import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.DecayingTerm
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Rank
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Products
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.InclusionCriterion

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology MeasureTheory Extension MulOpposite Stars SteinbergRankThree.Wronskian

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Fintype J] [DecidableEq J] {t q h u w ε : ℝ}
  {L : Label K (Option J → Hs) (Option J → Γ) (Option J → G)} {T U : Option J → Frame K 𝔾 Point}

theorem IsProduct.spreads {w w' s s'} (a : IsProduct (L := L) w s T) (b : IsProduct (L := L) w' s' U) {A : Option J → Profile 𝔾} {y F}
    (m : F ∈ L.sections (bundle w')) (e : op s.proj • F = F)
    (k : ∀ x (c : (Bop K)ᵐᵒᵖ), c • s.sec ∈ L.boxKer Finset.univ.toList (fun a => if a = none then x else y) (A ·) →
      c • F ∈ L.boxKer Finset.univ.toList (fun _ => x) (A ·))
    (r : (1 - ε) * jets U A ≤ realModuleDim₂ ((Submodule.span _ {F}).map (L.boxKer Finset.univ.toList (fun _ => y) (A ·)).mkQ)) :
    Spreads T U A none y ε (Bop.val (s'.code F)) := by
  let Φ : L.End := ⟨⟨fun u => op (s.code u) • F, by simp [add_smul]⟩, by simp [mul_smul]⟩
  replace e : Φ s.sec = F := e
  have i {B} (l : B ≤ L.sections (bundle w)) := s.sub_map s' (Φ := Φ) (e ▸ m) l
  rw [e] at i
  have j : (Bop.val (s'.code F)).image (spaces T) = s'.sub (.span _ {F}) := by
    rw [← a.space, ← s.sub_sections, ← i le_rfl, ← s.span_sec, Submodule.map_span, Set.image_singleton, e]
  refine ⟨j ▸ b.space ▸ s'.sub_le _, fun x => ?_, r.trans ?_⟩
  · rw [← a.kernel, ← s.sub_sections_inf, ← i inf_le_left]
    exact (s'.sub_mono (Submodule.map_le_iff_le_comap.2 fun u m => k x _ ((s.code_smul_sec m.1).symm ▸ m.2))).trans ((b.kernel ..).trans_le inf_le_right)
  have := s'.excess_sub_eq_realModuleDim (.span _ {F}) (L.boxKer Finset.univ.toList (fun _ => y) (A ·))
  rw [inf_eq_right.2 ((Submodule.span_singleton_le_iff_mem ..).2 m)] at this
  rw [j, ← this, b.kernel, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, ← b.space, inf_eq_left.2 (s'.sub_le _), kernels]

theorem Slow.exists_spreads (S : Slow σ J t q h) (p : 0 < q) (z : 0 ≤ h) (hu : Fintype.card J * (extensionWidthCost 1 * (2 * t)) ≤ u) (hw : extensionWidthCost 1 * (2 * t) ≤ w)
    (wide : ∀ a : Option J, 12 * t ≤ a.elim (u + ∑ _ : J, (w + t / 3)) fun _ => w) (o : 1 ∈ L.window) {s s'}
    (a : IsProduct (L := L) (·.elim (u + ∑ _ : J, (w + t / 3)) fun _ => w) s T) (b : IsProduct (L := L) (·.elim (u + 12 * q) fun _ => w) s' U) :
    ∃ V ∈ 𝓝 (1 : Gt), ∀ A : Option J → Profile 𝔾, (∀ a, tsupport (A a) ⊆ V) → (∀ a u, A a u ≤ t) →
      (1 - ε) * ∏ j : J, (A j).area ≤ (1 - h) * ∏ j : J, volume.real {u | A j u = t} * t ^ 2 → ∃ f, Spreads T U A none (point S.y) ε f := by
  obtain ⟨N, n, far⟩ := exists_distant
  obtain ⟨Δ, D, far⟩ := far 1
  obtain ⟨F, d, l⟩ := S.exists_term p D hu hw s.sec_mem
  replace d := d.smul (.op s.proj)
  replace l := l.smul (.op s.proj)
  rw [← map_smul, ← map_smul, s.proj_smul_sec] at l
  have e : MulOpposite.op s.proj • MulOpposite.op s.proj • F = MulOpposite.op s.proj • F := by rw [smul_smul, ← op_mul, s.proj_mul_proj]
  generalize MulOpposite.op s.proj • F = F at d l e
  have f := eventually_fills S.mem S.pos wide o s (isMult_damper q) (isMult_inv_damper q) fun i => by ext; simp [rootPeak₂]
  replace f := fills_series (e := L.mul (rootPeak₂ q) s.sec - L.app S.op (L.mul (rootPeak₂ q) s.sec)) (isProjection_taylorBox (fun _ => S.y) fun _ => S.pos.le) d <|
    f.mono fun Z f m u => by rw [← box, map_add, l.same _ fun _ => ⟨S.pos.le, le_rfl⟩, ← map_add, add_sub_cancel]; exact f m u
  obtain ⟨B, k, f⟩ := eventually_smallSets.1 (f.and (eventually_smallSets_subset.2 (L.isOpen_window.mem_nhds o)))
  obtain ⟨_, Y, y, k⟩ := mem_pi'.1 (nhds_pi (a := (1 : Option J → G)) ▸ k)
  obtain ⟨C, x, c, cpt⟩ := local_compact_nhds (x := (1 : G)) (inter_mem (iInter_mem.2 y) (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) n))
  obtain ⟨V, v, div⟩ := exists_nhds_split_inv n
  refine ⟨V ∩ onLeaf 1 '' C, inter_mem v (by simpa [onLeaf] using (isOpenEmbedding_onLeaf 1).image_mem_nhds.2 x), fun A small thin share => ?_⟩
  have sub (a u) (p : A a u ≠ 0) := small a (subset_tsupport _ p)
  let Z (a : Option J) := a.elim C fun j => onLeaf 1 ⁻¹' {u | A j u = t}
  have m : ∀ a, MeasurableSet (Z a) := Option.rec cpt.measurableSet fun j => measurable_onLeaf 1 ((A j).continuous.measurable (.singleton t))
  have flat (j : J) : {u | A j u = t} ⊆ onLeaf 1 '' C := fun u (e : _ = _) => (sub j u (e ▸ S.pos.ne')).2
  have le : ∀ a, Z a ⊆ C := Option.rec le_rfl fun j g e => (isOpenEmbedding_onLeaf 1).injective.mem_set_image.1 (flat j e)
  obtain ⟨f, W⟩ := f (.pi .univ Z) fun g m => k fun a _ => Set.mem_iInter.1 (c (le a (m a trivial))).1 a
  replace d := decays_only d (.univ_pi m)
  refine ⟨_, a.spreads b (L.series_mem (L.only (.pi .univ Z) F)) (by rw [← d.series_smul, ← map_smul, e]) (fun x r k => ?_) <| le_trans ?_ <|
    S.mul_area_le_realModuleDim z (f (.univ_pi m)) m W cpt.closure (thin _) (fun u p => (sub _ u p).2) fun _ _ e => Eq.ge e⟩
  · rw [← d.series_smul, ← map_smul]
    refine series_mem_boxKer (S.only_mem (isMult_damper q) (by simpa using l.smul r) k thin m (fun _ _ e => Eq.ge e) fun j g a g' b u u' p q δ n e => ?_) _
    exact far g g' δ (by simpa using (c (le _ a)).2) (by simpa using (c (le _ b)).2) (e ▸ div_eq_mul_inv u' u ▸ div _ (sub _ _ q.ne').1 _ (sub _ _ p.ne').1) n
  have vol (j : J) : volume.real (Z j) * (t ^ 2 / 2) = haarRatio / 2 * (volume.real {u | A j u = t} * t ^ 2) := by
    rw [volume_onLeaf 1, show onLeaf 1 '' Z j = _ from Set.image_preimage_eq_of_subset ((flat j).trans (Set.image_subset_range ..))]; ring
  have := L.unit_pos; have := haarRatio_pos; have := (A none).area_nonneg
  rw [jets, Finset.prod_mul_distrib, b.unit, Fintype.prod_congr _ _ vol, Finset.prod_mul_distrib, Fintype.prod_option, Fintype.prod_option]
  linear_combination L.unit * (haarRatio / 2) * (∏ _ : J, haarRatio / 2) * (A none).area * share

end SteinbergRankThree.Lam.Wronskian
