import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.RationalFormula.RationalJets

namespace SteinbergForms.Thick

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Variety.Var Functions
open SteinbergRankThree.FreeModuleBetweenJets (excess_top_sup_of_compl excess_le_one₂ exists_powers exists_small_drop)

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} [IsRich E] (R : 𝓕.Family) {𝒯 : Set (Fn.Sub Unit)} (rates : ∀ i, (R.ρ i).HasRates 𝒯) (balls : HasBalls G)
  {α : Cell G} {t : Width} {δ : ℝ}
include rates balls

theorem exists_holds (e : R.Cells α) (W : R.I → Width) (p : 0 < δ) :
    ∃ B, 0 < exc ⊤ B ∧ ∀ i g, Holds (R.v i) δ (W i) ((R.τ i).app α) (R.emb i (perm g B)) := by
  obtain ⟨w, w0, wide⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop ((R.ρ i).S.bound * α.peak j)).and
    ((tendsto_id.atTop_mul_const ((R.τ i).scale_pos j)).eventually_ge_atTop (W i j)))).exists
  obtain ⟨⟨_, B, _, pos, rfl⟩, -, has⟩ := exists_tame_has R.τ rates balls e w0 (fun i j => (wide i j).1) (half_pos p)
  choose T m eq _ into using fun i => (has i 1 one_pos).into δ (half_lt_self p)
  obtain ⟨r, r₀, small, r₁⟩ := ((eventually_all.2 fun i => eventually_le_nhds (mul_pos (T i).unit_pos (e i).pos)).and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨V, cV, o, -⟩ := Sys.exists_sites B B
  obtain ⟨Q, q, oQ, rQ⟩ := 𝓕.const.rich_range.ample.exists_rk cV (sub_nonneg.2 r₁) (sub_le_self _ r₀.le)
  replace rQ : exc ⊤ Q = r := by simp [exc, rQ]
  have top := rQ ▸ excess_top_sup_of_compl o oQ
  refine ⟨_, top ▸ mul_pos pos r₀, fun i g => ⟨T i, m i, fun j => by simpa [eq] using (wide i j).2, ?_, ?_⟩⟩
  · grw [excess_top_embedding, Isolation.excess_top_perm, top, excess_le_one₂, one_mul, small i]
  · have x := into_mul (R.v i).rich ((R.v i).rich.swaps_iff_le_exchangeable.2 (R.v i).field_le_overfield_const) (sys ⊤ (R.emb i B))
      (Sys.over_sys.2 ⟨Class.top _, (R.ρ i).mem Q, by rwa [excess_top_embedding, rQ]⟩)
    rw [sys_mul (Class.top _) ((R.emb i).on o) (Class.top _) ((R.emb i).on oQ), ← sys_perm g (⊤ ⊓ ⊤)] at x
    specialize into i
    rw [level_one, push_sys, Lax.map_top] at into
    simpa using into.trans x

theorem hasImitations (pads : R.HasPads) (pt : t.Pos) (iso : R.HasIsolation t) : R.HasApproximations t := fun A ε p => by
  have := 𝓕.isRich_field
  have mem i (X : Fn.Sub Unit) := (R.ρ i).mem X
  have le {ψ} (e : R.Cells ψ) (i Y) : (R.v i).acts ((R.τ i).app ψ) Y (R.emb i A) ≤ exc ⊤ A :=
    ((R.v i).acts_le_excess (e i) (mem i A) (Class.top _) le_top).trans (excess_top_embedding ..).le
  obtain z | pA := le_or_gt (exc ⊤ A) 0
  · exact (R.plateau_cells pt).mono fun ψ e _ _ _ => ⟨A, 0, le_rfl, fun i Y _ => by grw [zero_mul, sub_zero, abs_of_nonneg (acts_nonneg ..), le e, z, p]⟩
  obtain ⟨c, pc, η, pη, l, reads⟩ := exists_reads R pads pt iso (ε := min 2⁻¹ (ε / 34)) (by positivity)
  obtain ⟨l₁, l₂⟩ := le_min_iff.1 (mul_min_of_nonneg _ _ pc.le ▸ l)
  obtain ⟨J, hJ⟩ := exists_lt_nsmul pη (1 + η)
  filter_upwards [R.plateau_cells pt, reads, eventually_all.2 fun i => (R.τ i).tendsto_app_plateau.eventually (plateau_nhdsSet (R.ρ i).S.nhd_mem)]
    with ψ cell reads int U cU oA
  obtain ⟨β, e, thin⟩ := (R.thin_cells.and (eventually_all.2 fun i =>
    (R.τ i).tendsto_app_thin.eventually (thin_between (R.v i) (int i) (cell i).2 (mem i A) ((R.emb i).on oA) pη))).exists
  obtain ⟨B, pB, holds⟩ := exists_holds R rates balls e (fun i => (R.ρ i).S.bound • (2 * ((R.τ i).app ψ).peak)) pη
  obtain ⟨N, W, hN, next⟩ := exists_powers (F := ⊤) trivial pB cU
  choose cW dW _ oN pN using hN
  have oN' j : On (U ∪ ⋃ j, W j) (N j) := On.inr (On.mono (oN j) (Set.subset_iUnion W j))
  obtain ⟨M, Z, V, cV, d, ⟨oM, pM⟩, mono, z, reads⟩ := reads (ι := Fin (2 * J + 1) ⊕ Fin (2 * J + 1)) (Sum.elim (N ·) (A ⊔ N ·))
    (cU.union (Set.countable_iUnion cW)) (Sum.forall.2 ⟨fun j => ⟨oN' j, pN j⟩, fun j => ⟨Class.sup _ (On.inl oA) (oN' j),
      (mul_pos pA (pN j)).trans_eq (excess_top_sup_of_compl oA (On.mono (oN j) (dW j).subset_compl_left)).symm⟩⟩)
  replace mono i : Monotone fun τ => R.emb i (Z τ) := fun _ _ l => (R.emb i).mono (mono l)
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
  simp only [Sum.forall, Fin.forall_iff, Sum.elim_inl, Sum.elim_inr, sup_assoc, Nat.lt_succ_iff] at reads
  choose! D near using reads.2
  have oj j : On (W j ∪ V) (N j ⊔ M) := Class.sup _ (On.inl (oN j)) (On.inr oM)
  have dj j := (dW j).union_right d.1
  have pj j : 0 < exc ⊤ (N j ⊔ M) := excess_top_sup_of_compl (oN j) (On.mono oM (d.2 j).subset_compl_left) ▸ mul_pos (pN j) pM
  have rank i j : exc ⊤ (R.emb i (A ⊔ (N j ⊔ M))) = exc ⊤ A * exc ⊤ (N j ⊔ M) :=
    (excess_top_embedding ..).trans (excess_top_sup_of_compl oA (On.mono (oj j) (dj j).subset_compl_left))
  have bounds {j} (l : j ≤ 2 * J) : c * exc ⊤ A / 2 ≤ exc ⊤ (D j) / exc ⊤ (N j ⊔ M) ∧ exc ⊤ (D j) / exc ⊤ (N j ⊔ M) ≤ 1 + η := by
    obtain ⟨i⟩ := R.nonempty
    have h := near j l i
    have h₁ := abs_le.1 (h.near (Class.top _))
    have h₂ := h.large
    have b := mem i (A ⊔ (N j ⊔ M))
    have h₃ : cut .. ≤ _ := (intervalIntegral.integral_mono zero_le_one (SteinbergRankThree.Flags.integrable monotone_const (((R.v i).monotone_shade (cell i) b).sup (mono i)) 0 1)
      ((R.v i).integrable_excess_shade (cell i) b ⊤ 0 1) fun _ => excess_mono₃ le_rfl le_sup_left).trans_eq ((R.v i).integral_excess_shade_source (cell i) b (Class.top _) le_top)
    rw [rank] at h₁ h₂ h₃
    rw [excess_top_embedding] at h₁
    rw [le_div_iff₀ (pj j), div_le_iff₀ (pj j)]
    have one := mul_le_of_le_one_left (pj j).le (excess_le_one₂ ⊤ A)
    constructor <;> linarith [mul_le_mul_of_nonneg_right l₁ (mul_pos pA (pj j)).le, mul_le_mul_of_nonneg_left one pη.le]
  have step {j} (l : j + 1 ≤ 2 * J) (i) : ∃ q, ∀ Y, On U Y →
      exc Y (R.emb i (D (j + 1))) / exc ⊤ (N (j + 1) ⊔ M) ≤ q * (R.v i).acts ((R.τ i).app ψ) Y (R.emb i A) + 8 * η ∧
        q * (R.v i).acts ((R.τ i).app ψ) Y (R.emb i A) ≤ exc Y (R.emb i (D j)) / exc ⊤ (N j ⊔ M) + 8 * η := by
    obtain ⟨g, eq, oB⟩ := next j
    replace oB : On (U ∪ (W j ∪ V))ᶜ (perm g B) := On.mono oB fun _ h k =>
      k.elim (Set.disjoint_right.1 (dW _) h.1) fun k => k.elim h.2 (Set.disjoint_left.1 (d.2 _) h.1)
    have same : R.emb i (perm g B) ⊔ R.emb i (N j ⊔ M) = R.emb i (N (j + 1) ⊔ M) := by rw [eq, sup_assoc, ← Hom.map_sup]
    have prod : exc ⊤ (N (j + 1) ⊔ M) = exc ⊤ (N j ⊔ M) * exc ⊤ (perm g B) := by rw [eq, sup_assoc, sup_comm, excess_top_sup_of_compl (On.inr (oj j)) oB]
    obtain ⟨_, tight⟩ := reads.1 _ l
    obtain ⟨q, h⟩ := thin i (holds i g) ⟨cU.union ((cW j).union cV), dj j, ⟨mem _ _, mem _ _⟩, ⟨(R.emb i).on oB, (R.emb i).on (oj j)⟩,
      ⟨mono i, fun τ => ⟨(R.ρ i).const_emb (z τ).1, (R.emb i).on (On.inr (z τ).2)⟩⟩,
      fun c o e => same ▸ (tight i).tight c (On.mono o (Set.compl_subset_compl.2 Set.subset_union_right)) (by rw [eq, Hom.map_sup, ← sup_assoc, e, top_sup_eq])⟩
    refine ⟨q / exc ⊤ (N (j + 1) ⊔ M), fun Y y => ?_⟩
    have close {j} (l : j ≤ 2 * J) := abs_le.1 (((near j l i).near (On.inl y)).trans (mul_le_mul_of_nonneg_left
      ((rank i j).trans_le (mul_le_of_le_one_left (pj j).le (excess_le_one₂ ⊤ A))) pη.le))
    replace h := h Y y
    rw [same, ← Hom.map_sup, ← Hom.map_sup, excess_top_embedding, excess_top_embedding] at h
    have p₀ := pj j
    have p₁ := pj (j + 1)
    constructor <;> refine le_of_mul_le_mul_right ?_ p₁ <;> rw [add_mul, div_mul_eq_mul_div q, div_mul_cancel₀ (q * _) p₁.ne']
    · rw [div_mul_cancel₀ _ p₁.ne']; linarith only [h.1, (close l).2]
    · rw [prod] at h ⊢
      rw [← mul_assoc, div_mul_cancel₀ _ p₀.ne']
      linarith only [h.2, mul_le_mul_of_nonneg_right (close (Nat.le_of_succ_le l)).1 (exc_nonneg ⊤ (perm g B))]
  have cA := mul_pos pc pA
  obtain ⟨j, l, drop⟩ := exists_small_drop (x := fun j => exc ⊤ (D j) / exc ⊤ (N j ⊔ M)) (J := J) (η := η) (by
    rw [nsmul_eq_mul] at hJ; linarith only [hJ, (bounds (Nat.zero_le _)).2, (bounds le_rfl).1, cA])
  have big := (bounds (j := j) (by lia)).1
  refine ⟨D (j + 1), exc ⊤ A / (exc ⊤ (D j) / exc ⊤ (N j ⊔ M)) / exc ⊤ (N (j + 1) ⊔ M),
    div_nonneg (div_nonneg pA.le (div_nonneg (exc_nonneg ..) (pj _).le)) (pj _).le, fun i Y y => ?_⟩
  obtain ⟨q, h⟩ := step (j := j) (by lia) i
  obtain ⟨q', h'⟩ := step (j := j + 1) l i
  have h₂ := (h ⊤ (Class.top _)).2
  have h₄ := (h' ⊤ (Class.top _)).1
  rw [(R.v i).acts_const_left (cell i) (mem i A) (Class.top _), excess_top_embedding, excess_top_embedding] at h₂ h₄
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact SteinbergRankThree.FreeModuleBetweenJets.abs_sub_le (acts_nonneg ..) (le cell i Y) pA pc pη.le (by linarith only [l₂]) (by linarith only [big]) (h Y y).1 h₂ (h' Y y).2
    (by linarith only [h₄, drop])

end SteinbergForms.Thick
