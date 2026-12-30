import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.MatrixLength

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι a b : Type} [Fintype a] [Fintype b] (X : Stage G ι) {U : Set Site} {y z : ℕ → ∀ i, Op (X.E i)} {r : ℝ}

def slow : Filter (ℕ → ℕ) :=
  .ofCountableInter {s | ∃ p : ℕ → ℕ → Prop, (∀ n, ∀ᶠ i in X.𝒰, p n i) ∧ ∀ k : ℕ → ℕ, Tendsto k X.𝒰 atTop → (∀ᶠ i in X.𝒰, p (k i) i) → k ∈ s} (fun S c h => by
    obtain ⟨e, j⟩ := Set.countable_iff_exists_injective.1 c
    choose p m h using fun s : S => h s.2
    exact ⟨_, fun n => ((Set.finite_Iic n).preimage j.injOn).eventually_all.2 fun s _ => m s n, fun k t q s n =>
      h ⟨s, n⟩ k t ((t.eventually_ge_atTop _).mp (q.mono fun _ h => h _))⟩)
  fun _ _ h l => h.imp fun _ h => ⟨h.1, fun k t q => l (h.2 k t q)⟩

instance : CountableInterFilter X.slow := countableInter_ofCountableInter ..

instance : X.slow.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, m, h⟩ => have ⟨k, t, q⟩ := exists_slow m; ⟨k, h k t (q.mono fun _ h => h _ le_rfl)⟩

theorem slow_atTop : ∀ᶠ k in X.slow, Tendsto k X.𝒰 atTop := ⟨fun _ _ => True, by simp, fun _ t _ => t⟩

theorem eventually_slow {p : ℕ → ℕ → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ i in X.𝒰, p n i) : ∀ᶠ k in X.slow, ∀ᶠ i in X.𝒰, p (k i) i :=
  ⟨fun n i => (∀ᶠ i in X.𝒰, p n i) → p n i, fun _ => eventually_imp_distrib_left.2 id, fun _ t => (t.eventually h).mp⟩

theorem slow_tendsto {f : ℕ → ℕ → ℝ} {c : ℕ → ℝ} (h : ∀ᶠ n in atTop, Tendsto (f n) X.𝒰 (𝓝 (c n))) (l : Tendsto c atTop (𝓝 r)) :
    ∀ᶠ k in X.slow, Tendsto (fun i => f (k i) i) X.𝒰 (𝓝 r) := by
  filter_upwards [X.slow_atTop, X.eventually_slow (h.mono fun n h => Metric.tendsto_nhds.1 h _ (Nat.one_div_pos_of_nat (n := n)))] with k t e
  exact (l.comp t).congr_dist (squeeze_zero' (by simp) (e.mono fun _ h => (dist_comm ..).trans_le h.le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t))

theorem slow_eq (h : ∀ n, limOp X.𝒰 (y n) = limOp X.𝒰 (z n)) : ∀ᶠ k in X.slow, limOp X.𝒰 (fun i => y (k i) i) = limOp X.𝒰 fun i => z (k i) i :=
  (X.slow_tendsto (.of_forall fun n => limOp_eq_iff.1 (h n)) tendsto_const_nhds).mono fun _ => limOp_eq_iff.2

theorem slow_norm (h : Tendsto (fun n => ‖limOp X.𝒰 (y n)‖) atTop (𝓝 r)) : ∀ᶠ k in X.slow, ‖limOp X.𝒰 fun i => y (k i) i‖ = r :=
  (X.slow_tendsto (.of_forall fun n => tendsto_norm_limOp (y n)) h).mono fun _ => tendsto_nhds_unique (tendsto_norm_limOp _)

theorem slow_on (h : ∀ᶠ n in atTop, On U (limOp X.𝒰 (y n)).graph) : ∀ᶠ k in X.slow, On U (limOp X.𝒰 fun i => y (k i) i).graph := by
  obtain ⟨A, h⟩ := skolem.1 (h.mono fun _ => exists_ultralimit_on)
  filter_upwards [X.slow_tendsto (h.mono fun _ h => ultralimit_eq_iff.1 (h.2.2.trans (graph_limOp _))) tendsto_const_nhds, X.slow_atTop] with k e t
  rw [graph_limOp, ← ultralimit_eq_iff.2 e]; exact on_ultralimit ((t.eventually h).mono fun i h => h.2.1 i)

theorem slow_len [Fintype ι] (R : X.Root) {f : ℕ → ∀ i, Matrix a b (Op (X.E i))} (h : ∀ᶠ n in atTop, R.len (limMat X.𝒰 (f n)) ≤ r) :
    ∀ᶠ k in X.slow, R.len (limMat X.𝒰 fun i => f (k i) i) ≤ r := by
  obtain ⟨g, o⟩ := R.exists_off fun p : ℕ × ℕ => (mat (f p.1 p.2)).ker
  simp only [← R.len_move g] at h ⊢
  generalize R.move g = R at o h
  have e (k : ℕ → ℕ) : R.len (limMat X.𝒰 fun i => f (k i) i) ≤ r ↔
      (Fintype.card b * widthVolume G R.width - r) * R.unit ≤ rk (R.Γ (ulim X.𝒰 fun i => (mat (f (k i) i)).ker)) := by
    rw [Root.len, ker_limMat, R.size_eq (on_ultralimit (.of_forall fun i => o (k i, i))), _root_.sub_le_comm, le_div_iff₀ R.unit_pos]
  choose B _ q using fun n => exists_ultralimit_eq (R.Γ (ulim X.𝒰 fun i => (mat (f n i)).ker))
  filter_upwards [X.slow_atTop, X.eventually_slow (.of_forall fun n => (R.le_sections fun i => o (n, i)).1 (q n).le _ (Nat.one_div_pos_of_nat (n := n))),
    X.slow_tendsto (h.mono fun n h => min_eq_right (q n ▸ (e fun _ => n).1 h) ▸ (tendsto_rk_ultralimit X.𝒰 (B n)).min tendsto_const_nhds) tendsto_const_nhds] with k t n l
  refine (e k).2 ((le_of_tendsto_of_tendsto' l (tendsto_rk_ultralimit _ fun i => B (k i) i) fun _ => min_le_left ..).trans
    (rk_mono ((R.le_sections fun i => o (k i, i)).2 fun ε p => ?_)))
  filter_upwards [n, (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const p] with i n l using n.mono fun _ h => h.mono l

end SteinbergForms.Twigs.Stage
