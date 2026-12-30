import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Entropy.Points
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.GeneratingSections
import Gln.GaussianModel.SteinbergForms.Variety.Flat
import Gln.GaussianModel.SteinbergForms.Variety.Sections

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell SteinbergRankThree.Entropy

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {ι κ : Type} [Finite ι]
  [Finite κ] (v : S.Var) {A : Ω.Sub Unit} {ε ρ : ℝ}

namespace Entropy

theorem jets_relImage_le {W α} (m : W ∈ v.frames) (f : S.Fits W α) {R : Ω.Sub (ι ⊕ κ)} {X X'} (c : v.const R) (o : On W.sitesᶜ R) (x : v.dom W X)
    (o' : On W.sitesᶜ X') (l : v.jets W α X ≤ X' ⊔ (W.K v.pt α).pow ι) : v.jets W α (R.relImage X) ≤ R.relImage X' ⊔ (W.K v.pt α).pow κ := by
  have i {μ : Type} [Finite μ] {X : Ω.Sub μ} (o : On W.sitesᶜ X) := (On.indep_compl (W.on_K v.pt α) o).symm
  have r := v.dom_const c o
  have l' : v.jets W α R ≤ R ⊔ (W.K v.pt α).pow _ := by rw [v.jets_const m f c o, Frame.mark]; order
  grw [relImage, v.jets_map m f (Class.inf _ (Class.comap _ x) r), v.jets_inf m f (Class.comap _ x) r, v.jets_comap m f x,
    inf_le_left (b := W.space.pow _), l, l', comap_sup_pow (i o'), ← inf_sup_pow (i (Class.comap _ o')) (i o), Lin.Sub.map_sup]
  exact sup_le (sup_le_sup_left (map_le_iff.2 fun v m => mem_pow.2 fun k => by simpa using mem_pow.1 m (.inr k)) _) le_sup_right

theorem exists_fills (a : v.field A) (e : 0 < ε) : ∃ U L K Y B, Fills v.const v.field U L K Y B ε ∧ On Uᶜ A ∧ dist A B ≤ ε := by
  have e := half_pos e
  obtain ⟨n, T, ψ, R, m, c, d⟩ := v.exists_expr_fits a univ_mem e
  obtain ⟨δ, p, lower⟩ := (Frame.eventually_dist_block_lower T ψ e).exists_gt
  obtain ⟨α, graphs, z, small⟩ := ((eventually_all.2 fun i => thin_inGraphs (ψ i) p).and (thin_ne_zero.and
    (thin_support (interior_mem_nhds.2 S.nhd_mem)))).exists
  rw [subset_interior_iff_mem_nhdsSet] at small
  obtain ⟨C, C0, w₀, grid⟩ := v.exists_le_excess_grid (subset_of_mem_nhdsSet small)
  obtain ⟨-, D, deficit⟩ : v.SmallDeficitClass (R.relImage (Frame.block T ψ v.pt)) :=
    Class.relImage _ (v.smallDeficitClass_of_const c) (Class.pi _ fun i => v.smallDeficitClass_K (m i).1 (m i).2.1)
  have area := Cell.area_pos.2 z
  obtain ⟨w, pos, wide, strict, fits, tiny⟩ := ((eventually_gt_atTop (0 : ℝ)).and <| (eventually_ge_atTop w₀).and <|
    (eventually_gt_atTop ‖S.bound • α.peak‖).and <| (eventually_all.2 fun i => eventually_ge_atTop ‖S.bound • (ψ i).peak‖).and <|
    (tendsto_id.const_div_atTop (C * D)).eventually_le_const (mul_pos area e)).exists
  obtain ⟨U, u, oR, oA⟩ := Site.exists_large ((eventually_on R).and (eventually_on A))
  obtain ⟨W, mem, eq, off⟩ := v.exists_frame_off (u.union (Set.countable_iUnion fun i => (T i).countable)) (Width.pos_const.2 pos)
  obtain rfl : W.width.least = w := by simp [eq]
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at off
  obtain ⟨f, grid⟩ := grid W mem wide
  replace oR := On.compl oR off.1
  have block (φ) : v.dom W (Frame.block T φ v.pt) := ⟨v.field_block (fun i => (m i).1) φ, Frame.on_compl_block off.2 ..⟩
  have dom (φ) := Class.relImage _ (v.dom_const c oR) (block φ)
  have near : dist (R.relImage (Frame.block T ψ v.pt)) (R.relImage (Frame.block T (fun i => (ψ i).lower δ) v.pt)) ≤ ε / 2 := by
    grw [dist_comm, dist_relImage, dist_self, zero_add, lower]
  have pad := v.over_pad mem f z
  have J : 0 < exc W.space (W.K v.pt α) := (Sys.over_sys.1 pad).2.2
  refine ⟨W.sites, W.space, W.K v.pt α, v.Γ W (R.relImage (Frame.block T ψ v.pt)), _,
    ⟨⟨W.countable, W.on_space, W.on_K .., (dom fun i => (ψ i).lower δ).2⟩, ⟨v.const_space mem, v.field_K mem _, v.const_Γ .., (dom _).1⟩, J,
      fun ρ l => ?_, by simpa using v.Γ_le W (ι := Unit) _, ?_, ?_⟩, On.compl oA off.1, (dist_triangle ..).trans ((add_le_add d.le near).trans (by simp))⟩
  · obtain ⟨C, h⟩ := (v.few_const_pad (ι := Unit) (fun _ => mem) (fun _ => small) 
      (fun _ j => ((Width.le_norm _ j).trans_lt strict).trans_le (Width.least_le _ j)) fun _ => z).prod_pow ((one_lt_div J).2 l)
    refine ⟨max C 1, le_max_right .., fun m Λ q => ?_⟩
    have h := h m Λ q
    have := J.trans l
    rw [Fintype.prod_unique, Sys.hull_eq_div, Variety.Var.pad, Sys.rank_pow, Sys.rank_sys, div_pow, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (pow_pos J m)] at h
    grw [h, ← le_max_left]
  · grw [v.Γ_le_jets mem f (dom ψ), jets_relImage_le v mem f c oR (block ψ) (block fun i => (ψ i).lower δ).2, Generation.pow_unit, sup_comm]
    rw [Frame.block, v.jets_pi mem f fun i => ⟨v.field_K (m i).1 _, On.compl ((T i).on_K ..) (off.2 i)⟩]
    refine le_trans' (Generic.pi_le_sup (R := ⊤) fun i => ?_) (le_inf le_rfl (by simp))
    grw [inf_top_eq, v.jets_K mem f (m i).1 (off.2 i) ⟨f.mem, (m i).2.1.small, Width.le_of_norm_le (fits i)⟩ (m i).2.1, W.D_le_box (T i) v.pt (graphs i), Frame.box]
    order
  · have h := deficit W mem (dom ψ).2
    have := W.unit_pos
    have g := grid (v.isSection_Γ mem (dom ψ)) (dom ψ)
    rw [Generation.pow_unit] at g
    rw [Variety.Var.deficit] at h
    rw [id] at tiny
    rw [S.exc_K f]
    linear_combination g + W.unit * (C * h + tiny + α.area * (abs_le.1 ((abs_rk_sub_le ..).trans near)).1)

theorem tendsto_of_rates {f : ℕ → ℝ → ℝ} {a q : ℝ} (p : 0 ≤ a) (l : 1 < q) (n : ∀ m, ∀ Λ > 0, 0 ≤ f m Λ)
    (h : ∀ ρ > a, ∃ C, ∀ m, ∀ t ≥ 1, f m (t ^ 2) ≤ C * ρ ^ m / t) : Tendsto (fun m => f m (q ^ m) / a ^ m) atTop (𝓝 0) := by
  obtain rfl | p := p.eq_or_lt
  · exact tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun m z => by simp [z])
  obtain ⟨r, one, rfl⟩ : ∃ r > 1, r ^ 2 = q := ⟨√q, Real.lt_sqrt_of_sq_lt (by simpa), Real.sq_sqrt (by linarith)⟩
  obtain ⟨ρ, lo, hi⟩ := exists_between (lt_mul_of_one_lt_left p one)
  obtain ⟨C, h⟩ := h ρ lo
  have := p.trans lo
  refine squeeze_zero (g := fun m => C * (ρ / (r * a)) ^ m) (fun m => div_nonneg (n _ _ (by positivity)) (by positivity)) (fun m => ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 hi)).const_mul C)
  grw [pow_right_comm, h m _ (one_le_pow₀ one.le), div_pow, mul_pow, div_div, mul_div_assoc]

end Entropy

namespace Variety.Var
open Entropy

theorem raw_sys_top_pow_le_geometric (a : v.field A) (l : exc ⊤ A < ρ) : ∃ C, ∀ (m : ℕ), ∀ t ≥ 0, (sys ⊤ A ^ m).raw v.const (t ^ 2) ≤ C * t * ρ ^ m :=
  direct_le v.rich (fun _ => exists_fills v a) l

theorem raw_sys_bot_pow_le_geometric (a : v.field A) (l : rk A < ρ) : ∃ C, ∀ (m : ℕ), ∀ t > 0, (sys A ⊥ ^ m).raw v.const (t ^ 2)⁻¹ ≤ C * ρ ^ m / t := by
  obtain ⟨η, p, small⟩ := (ContinuousAt.eventually_lt (x₀ := 0) (f := fun η : ℝ => (1 + η) * (rk A + η ^ 2 / 2 + η)) (by fun_prop)
    (continuousAt_const (y := ρ)) (by simpa)).exists_gt
  obtain ⟨U, L, K, Y, B, f, o, d⟩ := exists_fills v a (ε := η ^ 2 / 2) (by positivity)
  obtain ⟨C, one, few⟩ := f.growsOfExcessLt ((1 + η) * exc L K) (lt_mul_of_one_lt_left f.pos (by linarith))
  refine ⟨2 * C + 4, fun m t q => ?_⟩
  have pad := (Sys.over_sys.2 ⟨f.mem.1, f.mem.2.1, f.pos⟩).pow m
  have mem := have x : v.field (sys A ⊥).source := Sys.source_mem_sys.2 a; ((Sys.IsSub.refl x).pow x m).source
  have few := few m
  obtain ⟨U, V, L', K', A', -, off, oL, oK, oA, e, e', h⟩ := f.traps o d p (by linarith) m
  obtain ⟨Y', D, y, c, -, oD, yl, yd, err, size⟩ := h t q
  rw [← e, Sys.over_sys] at pad
  rw [← e', Sys.source_mem_sys] at mem
  rw [mul_pow, ← Sys.rank_sys, ← Sys.rank_pow, ← e] at few
  obtain ⟨R, r, rel, corank, oR⟩ := exists_relations pad.1 (by simpa only [Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys] using few)
  have J := pad.2.2
  have b : 0 < rk A + η ^ 2 / 2 + η := by have := rk_nonneg A; positivity
  generalize rk A + η ^ 2 / 2 + η = β at *
  have big : 1 ≤ (1 + η) ^ m := one_le_pow₀ (by linarith)
  have := rk_nonneg D
  grw [← e', Sys.raw_sys_eq_unnormalisedHull, rawHull_le_exc_div_add v oL oK (oR _ oL oK) (On.compl oA off) (On.compl oD off) pad.1 r y pad.2.1 mem c
    (rel.trans inf_le_right) yl yd (by positivity) (n := ⌊2 * C * (1 + η) ^ m⌋₊ + 1)
    (by push_cast; linear_combination 2 * corank + exc L' K' * Nat.lt_floor_add_one (2 * C * (1 + η) ^ m)),
    Nat.cast_succ, Nat.floor_le (by positivity), size, (le_div_iff₀' q).2 err, ← small.le, mul_pow]
  field_simp
  linarith

theorem noEntropy (a : v.field A) : SteinbergRankThree.NoEntropy v.const A where
  direct l := by
    simpa only [Sys.hull_eq_div, Sys.rank_pow, Sys.rank_sys, div_right_comm _ (exc ⊤ A ^ _)] using
      tendsto_of_rates (f := fun m Λ => (sys ⊤ A ^ m).raw v.const Λ / Λ) (exc_nonneg ⊤ A) l (fun _ _ p => div_nonneg (Sys.unnormalised_nonneg p.le) p.le)
        fun ρ l => (v.raw_sys_top_pow_le_geometric a l).imp fun C h m t p => by grw [h m t (by positivity)]; exact le_of_eq (by field_simp)
  opposite l := by
    simpa only [Sys.hull_eq_div, Sys.rank_pow, Sys.rank_sys, excess_bot₂] using
      tendsto_of_rates (f := fun m Λ => (sys A ⊥ ^ m).raw v.const Λ⁻¹) (rk_nonneg A) l (fun _ _ p => Sys.unnormalised_nonneg (by positivity))
        fun ρ l => (v.raw_sys_bot_pow_le_geometric a l).imp fun C h m t p => h m t (by positivity)

end Variety.Var
end SteinbergForms
