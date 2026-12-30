import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Span

noncomputable section

open Set Topology MetricLattice
open Filter hiding map_sup map_inf

namespace FontaineMazurTheory.Cover.Ideal

open Bundle

variable {Λ : DepthSpace} (G : Ground Λ) (f g : ℕ ↪ ℕ) (U : G.Sub) {a B ε : ℝ}

def names : ℕ ↪ ℕ := IndexRelabelling.join IndexRelabelling.even (f.trans IndexRelabelling.odd) fun m n => by simp; omega

theorem relabelling_ne_trans_odd {f g : ℕ ↪ ℕ} (ne : ∀ m n, f m ≠ g n) (m n : ℕ) : names f m ≠ g.trans IndexRelabelling.odd n := by
  rw [names, IndexRelabelling.join_apply]
  split_ifs
  · simp; omega
  · simpa using ne _ _

abbrev onRight : Embedding G.toBundle G.toBundle := G.rename (names f)

@[simp] theorem onRight_left : (onRight G f).sub (G.tensor.left U) = G.tensor.left U := by
  simp [G.left_eq, G.rename_rename_sub, names]

theorem rename_trans_odd : (G.rename (f.trans IndexRelabelling.odd)).sub U = G.tensor.right ((G.rename f).sub U) := by
  rw [G.right_eq, G.rename_rename_sub]

@[simp] theorem onRight_right : (onRight G f).sub (G.tensor.right U) = G.tensor.right ((G.rename f).sub U) := by
  simp [G.right_eq, G.rename_rename_sub, names]

theorem onRight_lat (Y : G.Lat) : (onRight G f).lat (G.tensor.lat G.o Y) = (G.rename (f.trans IndexRelabelling.odd)).lat Y := by
  simp [G.unit_lat, G.rename_rename_lat, names]

theorem exists_lines_copies (pos : 0 < ε) : ∃ m > (0 : ℝ), ∀ Z : G.Sub, 0 < val Z →
    ∃ (k : ℕ) (C : ℕ → G.Sub), k * val Z ≤ m ∧ (∀ i, (C i).DegGE 0) ∧ (∀ i, val (C i) = m⁻¹) ∧
      1 - ε ≤ val ((Finset.range k).sup fun j => (G.copy (some j)).sub Z ⊓ (G.copy (none : Option ℕ)).sub (C j)) := by
  obtain ⟨m, hm, small⟩ := Real.exists_nat_pos_inv_lt (lt_min (half_pos pos) (pow_pos (half_pos pos) 2))
  rw [lt_min_iff] at small
  obtain ⟨C, deg, hC⟩ := G.exists_lines hm
  have hm' : (0 : ℝ) < m := by positivity
  refine ⟨m, hm', fun Z hZ => ?_⟩
  have le : ⌊m / val Z⌋₊ * val Z ≤ m := (le_div_iff₀ hZ).1 (Nat.floor_le (by positivity))
  have ge := (div_lt_iff₀ hZ).1 (Nat.lt_floor_add_one (m / val Z))
  generalize ⌊m / val Z⌋₊ = k at le ge
  have one : val Z ≤ 1 := (val_mono le_top).trans G.dim_eq.le
  refine ⟨k, C, le, deg, fun i => by simpa [Nat.cast_inv_le_one] using hC {i}, le_trans ?_ <|
    Overlap.le_val_of_spanMod fun δ hδ => G.le_spanMod (fun j : ℕ => {some j}) (R := fun j => (G.copy (some j)).sub Z)
      (C := (G.copy (none : Option ℕ)).sub ∘ C) (w := (m : ℝ)⁻¹) (fun j => G.on_copy_self Z)
      (fun i j h => G.on_copy (by simpa) Z) (fun i j => G.on_copy (by simp) _)
      (fun i => Embedding.degGE_sub _ (deg i)) (fun u => by rw [← map_finset_sup, Embedding.val_sub, hC])
      (.range k) hδ (half_pos pos) ?_⟩
  all_goals simp only [Embedding.val_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have : 1 - (m : ℝ)⁻¹ ≤ min 1 ((m : ℝ)⁻¹ * (k * val Z)) := le_min (by simp) (by field_simp; linarith)
    linarith [small.1]
  · exact le_trans (by field_simp; linarith) small.2.le

theorem exists_limit_sup {α : Type*} (p : ℝ → α → Prop) (F : α → ℝ) (bdd : ∀ x, p 1 x → F x ≤ B)
    (ne : ∀ ε > 0, ∃ x, p ε x ∧ a ≤ F x) :
    ∃ m ≥ a, (∀ ε > 0, ∃ x, p ε x ∧ m - ε ≤ F x) ∧ ∀ ε > 0, ∃ δ > 0, ∀ x, p δ x → F x ≤ m + ε := by
  set s := {b | ∀ ε > 0, ∃ x, p ε x ∧ b ≤ F x}
  have above : BddAbove s := ⟨B, fun b hb => let ⟨x, hx, le⟩ := hb 1 one_pos; le.trans (bdd x hx)⟩
  refine ⟨sSup s, le_csSup above ne, fun ε pos => ?_, fun ε pos => ?_⟩
  · obtain ⟨b, hb, lt⟩ := exists_lt_of_lt_csSup (s := s) ⟨a, ne⟩ (sub_lt_self _ pos)
    exact (hb ε pos).imp fun x h => ⟨h.1, lt.le.trans h.2⟩
  · by_contra! h
    have : sSup s + ε ≤ sSup s := le_csSup above fun δ hδ => (h δ hδ).imp fun x h => ⟨h.1, h.2.le⟩
    linarith

theorem exists_equal_copies {E : Bundle Λ} (e e' : Embedding E E) (p : ℝ → E.Sub → Prop)
    (mono : ∀ ε ε' U, ε ≤ ε' → p ε U → p ε' U) (ne : ∀ ε > 0, ∃ U, p ε U ∧ a ≤ val U)
    (sup : ∀ ε > 0, ∃ δ > 0, ∀ U U', p δ U → p δ U' → p ε (e.sub U ⊔ e'.sub U')) :
    ∃ U, e.sub U = e'.sub U ∧ a ≤ val U ∧ ∀ ε > 0, U ∈ closure {W | p ε W} := by
  obtain ⟨m, le, near, max⟩ := exists_limit_sup p val (fun U _ => val_mono le_top) ne
  choose W hW large using fun n : ℕ => near (1 / (n + 1)) (by positivity)
  have ev : ∀ ε > 0, ∀ᶠ n in atTop, p ε (W n) ∧ m - ε ≤ val (W n) := fun ε pos =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos).mono fun n h =>
      ⟨mono _ _ _ h (hW n), by linarith [large n]⟩
  have key : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, dist (e.sub (W i)) (e'.sub (W j)) ≤ ε := fun ε pos => by
    obtain ⟨δ, hδ, max⟩ := max (ε / 4) (by positivity)
    obtain ⟨δ', hδ', sup⟩ := sup δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev δ' hδ').and (ev (ε / 4) (by positivity)))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_relVal_add_relVal, relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, sup_comm (e'.sub _), e.val_sub,
      e'.val_sub]
    linarith [max _ (sup _ _ (hN i hi).1.1 (hN j hj).1.1), (hN i hi).2.2, (hN j hj).2.2]
  obtain ⟨U, lim⟩ := cauchySeq_tendsto_of_complete (u := W) <| Metric.cauchySeq_iff.2 fun ε pos =>
    (key (ε / 3) (by positivity)).imp fun N h i hi j hj => by
      linarith [h i hi j hj, h j hj j hj, e.dist_sub (W i) (W j),
        dist_triangle_right (e.sub (W i)) (e.sub (W j)) (e'.sub (W j))]
  refine ⟨U, eq_of_forall_dist_le fun ε pos => ?_, le_of_forall_sub_le fun ε pos => ?_, fun ε pos =>
    mem_closure_of_tendsto lim ((ev ε pos).mono fun _ h => h.1)⟩
  · exact le_of_tendsto (((e.continuous_sub.dist e'.continuous_sub).tendsto U).comp lim)
      (eventually_atTop.2 ((key ε pos).imp fun N h i hi => h i hi i hi))
  · exact ge_of_tendsto ((continuous_val.tendsto U).comp lim)
      ((ev ε pos).mono fun _ h => le_trans (by linarith) h.2)

end FontaineMazurTheory.Cover.Ideal
