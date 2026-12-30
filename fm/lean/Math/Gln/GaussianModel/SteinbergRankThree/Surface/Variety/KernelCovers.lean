import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology MeasureTheory Finset

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {T : Frame Ω G P} {ψ χ : Profile G} {U : Level G} {Λ ε : ℝ}

theorem raw_sys_inf_mul_le_add (k : SubField Ω) (l : 0 ≤ Λ) (N A B : Ω.Sub Unit) (M : Sys Ω) :
    (sys N (A ⊓ B) * M).raw k Λ ≤ (sys N A * M).raw k Λ + (sys N B * M).raw k Λ := by
  obtain ⟨Q, C, R, n, a, -, b, q, c, rfl⟩ := M.exists_apart₄ N A N B
  have e := inf_sup_pow (On.indep_compl a c) (On.indep_compl b c)
  have h := unnormalisedHull_submodular (k := k) l (N ⊓ Q) (A ⊔ C) (N ⊓ Q) (B ⊔ C)
  rw [Lin.Sub.pow_unit] at e; rw [inf_idem] at h
  rw [sys_mul n a q c, sys_mul n b q c, sys_mul n (Class.inf _ a b) q c, e]
  simpa using (le_add_of_nonneg_left (unnormalisedHull_nonneg l)).trans h

theorem tendsto_area_cut (ψ χ : Profile G) : Tendsto (fun t : ℝ => (ψ ⊓ t • χ ⊔ (ψ - t • χ)).area) atTop (𝓝 ψ.area) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => (integrable_sq _).1)
    (.of_forall fun t => .of_forall fun g => ?_) ψ.integrable_sq (.of_forall fun g => .pow (tendsto_nhds_of_eventually_eq ?_) 2)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Divisor.nonneg ..) (le_def.1 (sup_le inf_le_left tsub_le_self) g) 2
  have n : 0 ≤ ψ g := ψ.nonneg g
  obtain z | p := (show 0 ≤ χ g from χ.nonneg g).eq_or_lt'
  · simp [z, n]
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.atTop_mul_const p).eventually_ge_atTop (ψ g)] with t a (b : _ ≤ t * _)
  simp [a, b, n]

variable [Complete Ω] {S : Surface Ω G P} (v : S.Var)

theorem raw_pad_zero_mul_nonpos (m : T ∈ v.frames) {M : Sys Ω} (o : M.Over v.const ⊤) (l : 0 ≤ Λ) : (v.pad T 0 * M).raw v.const Λ ≤ 0 :=
  (Sys.raw_le_mul_rank (Sys.source_mem_mul (v.source_pad m 0) o.source) l).trans (by simp [pad, T.K_zero])

theorem exists_preHull_le (m : T ∈ v.frames) (f : U.Fixes ψ) {g : G} (w : S.Fits T (g⁻¹ • ψ)) : ∃ Y, v.Width U Y (3 * T.width) ∧
    ∀ M : Sys Ω, M.Over v.const ⊤ → ∀ Λ ≥ 0, (v.pad T ψ * M).raw v.const Λ ≤ T.unit * M.rank * ψ.area * (Y * M).hull v.const Λ := by
  obtain rfl | z := eq_or_ne ψ 0
  · exact ⟨1, Width.one.mono (by linarith [T.width_pos]), fun M o Λ l => by simpa using v.raw_pad_zero_mul_nonpos m o l⟩
  refine ⟨_, v.width_pad' (T := T.translate g) (v.translate_mem m g) (w.translate g) ((smul_ne_zero_iff_ne _).2 z) (f.translate _), fun M o Λ l => le_of_eq ?_⟩
  have r : (v.pad T ψ).rank = T.unit * ψ.area := by simpa using v.rank_pad (w.translate g)
  rw [← Sys.rank_mul_hull (Sys.source_mem_mul (v.source_pad m ψ) o.source) l, Sys.rank_mul, r, pad_translate, smul_inv_smul]; ring

theorem exists_raw_pad_mul_le_of_kernel_cover (m : T ∈ v.frames) (x : U.Fixes χ) (small : tsupport χ ⊆ S.nhd) (s : Finset G) (f : U.Fixes ψ)
    (w : S.bound * ψ.peak ≤ T.width) (c : ∀ u, ψ u ≠ 0 → ∃ g ∈ s, χ (g⁻¹ * u) = 1) (e : 0 < ε) : ∃ Y, v.Width U Y (3 * #s * T.width) ∧
      ∀ M : Sys Ω, M.Over v.const ⊤ → ∀ Λ ≥ 0, (v.pad T ψ * M).raw v.const Λ ≤ T.unit * M.rank * (ψ.area * (Y * M).hull v.const Λ + ε * Λ) := by
  have := T.unit_pos
  induction s using Finset.cons_induction generalizing ψ ε with
  | empty =>
    obtain rfl : ψ = 0 := Divisor.ext (by simpa using c)
    exact ⟨1, Width.one.mono (by simp), fun M o Λ l => (v.raw_pad_zero_mul_nonpos m o l).trans (by have := o.pos; rw [area_zero, zero_mul]; positivity)⟩
  | cons g s _ ih =>
    obtain ⟨t, big, area⟩ := ((eventually_ge_atTop ψ.peak).and ((tendsto_area_cut ψ (g • χ)).eventually_const_le (sub_lt_self _ (half_pos e)))).exists
    have x' := (x.translate g).smul t
    have wide {φ} (l : φ ≤ ψ) := (mul_le_mul_of_nonneg_left (peak_mono l) S.bound_pos.le).trans w
    obtain ⟨X, x, a⟩ := v.exists_preHull_le m (f.inf x') (g := g)
      ⟨v.subset m, ((tsupport_subset (le_def.2 (by simp))).trans (tsupport_smul_subset t χ)).trans small, by simpa using wide inf_le_left⟩
    obtain ⟨Y, y, b⟩ := ih (f.sub x') (wide tsub_le_self) (fun u z => by
      obtain ⟨h, i, one⟩ := c u fun e => z (((le_def.1 tsub_le_self u).trans e.le).antisymm (Divisor.nonneg ..))
      exact ⟨h, (mem_cons.1 i).resolve_left fun e => z (by simp [← e, one, (ψ.le_peak u).trans big]), one⟩) (half_pos e)
    refine ⟨X * Y, (x.mul y).mono (le_of_eq (by simp; ring)), fun M o Λ l => ?_⟩
    generalize t • g • χ = φ at *
    have sum : (ψ ⊓ φ).area + (ψ - φ).area ≤ ψ.area := (integral_add (integrable_sq _) (integrable_sq _)).ge.trans <|
      integral_mono ((integrable_sq _).add (integrable_sq _)) ψ.integrable_sq fun u => by
        obtain h | h := le_total (ψ u) (φ u) <;> simp [h]
        nlinarith [show 0 ≤ φ u from φ.nonneg u]
    have near : exc (T.space ⊓ T.K v.pt (ψ ⊓ φ ⊔ (ψ - φ))) (T.K v.pt ψ) ≤ T.unit * (ε / 2) := by
      grw [inf_le_right (a := T.space), T.exc_le _ (sup_le inf_le_left tsub_le_self), ← area, sub_sub_cancel]
    have hx := Sys.covers_mul v.rich x.over y.over M o Λ l
    have hy := Sys.covers_mul v.rich y.over x.over M o Λ l
    have := o.pos; have := (ψ ⊓ φ).area_nonneg; have := (ψ - φ).area_nonneg; have := Sys.hull_nonneg (X := X * Y * M) (k := v.const) l
    refine (Sys.mul_le_add_inf (v.const_space m) o.source l _ (T.K v.pt (ψ ⊓ φ ⊔ (ψ - φ)))).trans ?_
    unfold pad at a b
    grw [near, T.K_sup, raw_sys_inf_mul_le_add _ l, a M o Λ l, b M o Λ l, hx, hy, ← sum, mul_comm Y]
    exact le_of_eq (by ring)

theorem exists_covers (u : S.nhd ∈ 𝓝ˢ (U : Set G)) {V : Set G} (c : IsCompact V) : ∃ C ≥ 0, ∀ T ∈ v.frames, ∀ ψ : Profile G, ψ ≠ 0 → U.Fixes ψ →
    tsupport ψ ⊆ V → S.bound * ψ.peak ≤ T.width → (v.pad T ψ).rank = T.unit * ψ.area →
      ∀ ε > 0, ∃ Y, v.Width U Y (C * T.width) ∧ Sys.Covers v.const ε Y (v.pad T ψ) := by
  obtain ⟨χ, x, small, -, one, -⟩ := U.exists_flat u one_pos
  obtain ⟨s, -, cover⟩ := c.elim_nhds_subcover (fun g => {u | χ (g⁻¹ * u) = 1}) fun g _ =>
    ((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually (one.filter_mono (nhds_le_nhdsSet (one_mem U)))
  refine ⟨3 * #s, by positivity, fun T m ψ z f i w r ε e => ?_⟩
  obtain ⟨Y, y, h⟩ := v.exists_raw_pad_mul_le_of_kernel_cover m x small s f w (fun u z => by simpa using cover (i (subset_tsupport _ z))) (mul_pos (area_pos.2 z) e)
  refine ⟨Y, y, fun M o Λ l => ?_⟩
  rw [Sys.hull_eq_div, Sys.rank_mul, r, div_le_iff₀ (mul_pos (mul_pos T.unit_pos (area_pos.2 z)) o.pos)]
  exact (h M o Λ l).trans_eq (by ring)

end SteinbergRankThree.Surface.Var
