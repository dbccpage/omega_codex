import Gln.GaussianModel.Foundations.Lines.PolynomialModel.Grading

noncomputable section
namespace GaussianFoundations.Lines.Example
open Filter Topology Module Set
open scoped Nat
variable {K : Type} [Field K] (a b : K)

theorem ncard_strip (n m : ℕ) (t ε : ℝ) :
    {p : ℕ × ℕ | p.1 < m ∧ |(p.1 / n ! + p.2 / n ! : ℝ) - t| < ε}.encard ≤ (m * cut (2 * ε) n : ℕ) := by
  have k {p : ℕ × ℕ} (h : |(p.1 / n ! + p.2 / n ! : ℝ) - t| < ε) : cut (t - ε) n ≤ p.1 + p.2 := cut_le.1 (by push_cast; grind)
  refine (encard_le_encard_of_injOn (f := fun p => (p.1, p.1 + p.2 - cut (t - ε) n)) (t := ↑(Finset.range m ×ˢ Finset.range (cut (2 * ε) n)))
    (fun p h => ?_) fun p h q h' e => ?_).trans (by rw [encard_coe_eq_coe_finsetCard]; simp)
  · refine Finset.mem_product.2 ⟨Finset.mem_range.2 h.1, Finset.mem_range.2 (lt_cut.1 ?_)⟩
    rw [Nat.cast_sub (k h.2), Nat.cast_add, sub_div, add_div]
    linarith [cut_le.2 (le_refl (cut (t - ε) n)), (abs_lt.1 h.2).2]
  · have := k h.2; have := k h'.2
    simp only [Prod.ext_iff] at e ⊢; omega

theorem region_le {R : Set (ℝ × ℝ)} {T : Ind (field K) (ℕ × ℕ)} (t : ℝ) (h : ∀ p : ℝ × ℝ, p.1 + p.2 ≠ t → ∃ O ∈ 𝓝 p, region a b (R ∩ O) ≤ T) :
    region a b R ≤ T := by
  refine (plane K).le_of_box fun w => excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε : ℝ => w * max (2 * ε) 0)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε (pos : 0 < ε) => ?_)
  let Q : Set (ℝ × ℝ) := Icc 0 (w, w) ∩ {p | ε ≤ |p.1 + p.2 - t|}
  have c : IsCompact Q := isCompact_Icc.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have l : region a b (R ∩ Q) ≤ T := c.induction_on (p := fun Q => region a b (R ∩ Q) ≤ T)
    (let ⟨_, _, l⟩ := h (t, 1) (by simp); (region_mono a b (by simp)).trans l) (fun _ _ s => (region_mono a b (by grw [s])).trans)
    (fun _ _ l l' => by rw [inter_union_distrib_left, region_union]; exact sup_le l l')
    fun p m => (h p fun e => pos.not_ge (by simpa [e] using m.2)).imp fun _ => .imp_left mem_nhdsWithin_of_mem_nhds
  have s : (region a b R).on ((plane K).box w) ≤ (region a b Qᶜ).on _ ⊔ (region a b (R ∩ Q)).on _ :=
    (plane K).on_le_sup fun n => by simp only [cube_plane a b, ← sp_inter_eq_inf, ← basisSpan_union]; exact basisSpan_mono _ (by clear_value Q; grind)
  refine (excess_mono₃ s (Ind.part_mono l _)).trans <| (excess_sup_le₂ ..).trans ?_
  rw [excess_self₃, add_zero]
  refine (excess_le_rk₂ ..).trans (le_of_tendsto_of_tendsto' ((plane K).tendsto_rk _ w) ((tendsto_cut _).const_mul _) fun n => ?_)
  rw [cube_plane a b, ← sp_inter_eq_inf, finrank_basisSpan]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.2 (encard_le_coe_iff_finite_ncard_le.1
    ((encard_mono fun p m => ?_).trans (ncard_strip n (w * n !) t ε))).2) (by positivity)).trans_eq (by simp; field_simp)
  have i {i : ℕ} (h : i < w * n !) : (i / n ! : ℝ) ≤ w := (div_le_iff₀ (by positivity)).2 (mod_cast h.le)
  exact ⟨m.2.1, not_le.1 fun k => m.1 ⟨⟨⟨by dsimp; positivity, by dsimp; positivity⟩, i m.2.1, i m.2.2⟩, k⟩⟩

theorem total_Iio (t : ℝ) : ⨆ s, (piece a (Iio s)).tens (piece b (Iio (t - s))) = region a b {p | p.1 + p.2 < t} := by
  simp only [piece_tens]
  refine le_antisymm (iSup_le fun s => region_mono a b fun _ => by grind) (region_le a b t fun p n => ?_)
  let s := (p.1 + t - p.2) / 2
  obtain l | l := n.lt_or_gt
  · exact ⟨Iio s ×ˢ Iio (t - s), prod_mem_nhds (Iio_mem_nhds (by grind)) (Iio_mem_nhds (by grind)), le_iSup_of_le s (region_mono a b inter_subset_right)⟩
  · exact ⟨Ioi s ×ˢ Ioi (t - s), prod_mem_nhds (Ioi_mem_nhds (by grind)) (Ioi_mem_nhds (by grind)), le_iSup_of_le s (region_mono a b fun _ => by grind)⟩

theorem total_Ici (t : ℝ) : ⨆ s, (piece a (Ici s)).tens (piece b (Ici (t - s))) = region a b {p | p.1 + p.2 < t}ᶜ := by
  simp only [piece_tens]
  refine le_antisymm (iSup_le fun s => region_mono a b fun _ => by grind) (region_le a b t fun p n => ?_)
  let s := (p.1 + t - p.2) / 2
  obtain l | l := n.lt_or_gt
  · exact ⟨Iio s ×ˢ Iio (t - s), prod_mem_nhds (Iio_mem_nhds (by grind)) (Iio_mem_nhds (by grind)), le_iSup_of_le s (region_mono a b fun _ => by grind)⟩
  · exact ⟨Ioi s ×ˢ Ioi (t - s), prod_mem_nhds (Ioi_mem_nhds (by grind)) (Ioi_mem_nhds (by grind)), le_iSup_of_le s (region_mono a b fun _ => by grind)⟩

theorem add_lt_cut {i j n : ℕ} {t : ℝ} : (i / n ! + j / n ! : ℝ) < t ↔ i + j < cut t n := by rw [← lt_cut, Nat.cast_add, add_div]

def graph (c : ℝ) : Ind (field K) (ℕ × ℕ) := (plane K).up fun n => multiples (linear a b ^ cut c n)

theorem graph_anti : Antitone (graph a b) := fun c d h => Chart.up_mono _ fun n => by
  obtain ⟨f, e⟩ := pow_dvd_pow (linear a b) (show cut c n ≤ cut d n by unfold cut; gcongr)
  rintro _ ⟨g, rfl⟩; exact ⟨f * g, by simp [e]⟩

theorem graph_of_nonpos {c : ℝ} (h : c ≤ 0) : graph a b c = ⊤ := by
  have (n : ℕ) : cut c n = 0 := Nat.le_zero.1 (cut_le.1 (by simpa))
  simp [graph, this, multiples]

theorem graph_box (z : K) (u v : ℝ) : graph a b (u + v) ≤ (piece (a * z + b) (Ici u)).tens ⊤ ⊔ .tens ⊤ (piece z (Ici v)) := by
  nth_rw 1 [← piece_univ z]; rw [← piece_univ (a * z + b), piece_tens, piece_tens, ← region_union]
  refine Chart.up_mono _ fun n => ((isForm_linear a b z).pow _).multiples_le.trans (basisSpan_mono _ fun p m => ?_)
  have := add_lt_cut.not.2 (not_lt.2 m)
  simp only [mem_ofPred, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and]
  contrapose! this; linarith

theorem graph_homogeneous (z : K) (c t : ℝ) : graph a b c ≤
    graph a b c ⊓ region (a * z + b) z {p | p.1 + p.2 < t} ⊔ graph a b c ⊓ region (a * z + b) z {p | p.1 + p.2 < t}ᶜ := by
  simp only [graph, region, ← Chart.up_inf, mem_compl_iff, mem_ofPred, add_lt_cut]
  exact Chart.up_le_sup _ fun n w => by rw [cube_plane (a * z + b) z]; exact ((isForm_linear a b z).pow _).homogeneous ..

theorem graph_density (z : K) {c : ℝ} (h : 0 ≤ c) (t : ℝ) :
    (graph a b c ⊓ region (a * z + b) z {p | p.1 + p.2 < t}).excess ⊥ = .ofReal (max (t - c) 0 ^ 2 / 2) := by
  simp only [graph, region, ← Chart.up_inf, mem_ofPred, add_lt_cut]
  refine Chart.rank_up _ (w := ⌈t⌉₊) (fun n => inf_le_right.trans ?_) ?_
  · rw [cube_plane (a * z + b) z]; exact basisSpan_mono _ fun _ => by have := cut_le_ceil t n; grind
  · have l := tendsto_cut_sub t (tendsto_cut c)
    rw [max_eq_left h] at l
    convert (l.mul (l.add tendsto_scale.inv_tendsto_atTop)).div_const 2 using 2 with n
    · rw [((isForm_linear a b z).pow _).finrank_eq]; simp only [Nat.card_prod, Nat.card_fin, Nat.cast_mul, Pi.inv_apply]; ring
    · ring

end GaussianFoundations.Lines.Example
