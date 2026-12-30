import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.BaseFunctions

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt)
open scoped MatrixGroups
open Local (IsInt square)
open SteinbergForms.Leaf (Pt toC)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G] {θ r t α : ℝ} {w : Cl}

theorem exists_kernel {J : Type} [Fintype J] (a : J → Bop K) (h : ∀ j, (a j).rank ≤ r) : ∃ e : Bop K, IsProj e ∧ e.rank ≤ Fintype.card J * r ∧ ∀ j, a j * e = a j := by
  obtain ⟨e, n, i, ran⟩ := Bop.exists_proj (Finset.univ.inf fun j => (a j).val.ker)
  have k (s : Finset J) : 1 - s.card * r ≤ rk (s.inf fun j => (a j).val.ker) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ k =>
      have x : exc (s.inf fun j => (a j).val.ker) (a j).val.ker ≤ r := (Lin.Map.rk_image ..).ge.trans ((rk_mono (Lin.Map.image_mono _ le_top)).trans (h j))
      rw [excess_eq_rank_sub_rank_inf₂, inf_comm] at x; simp only [Finset.inf_cons, Finset.card_cons, Nat.cast_succ]; linarith
  refine ⟨1 - e, .compl ⟨by simpa, i⟩, by rw [Bop.rank_one_sub i, Bop.rank, ran]; exact sub_le_comm.1 (k _), fun j => ?_⟩
  rw [mul_one_sub, sub_eq_self, ← Bop.rank_eq_zero, Bop.rank, Bop.range_mul, Lin.Map.rk_image, ran]
  exact excess_eq_zero₂.2 (Finset.inf_le (f := fun j => (a j).val.ker) (Finset.mem_univ j))

variable (K) in
structure Lines where
  blocks : ℕ
  η : ℝ
  pos : 0 < η
  chart : Chart fun i : σ => Fin (blocks + 1) × Fin ⌊η * σ.N i⌋₊
  full : Full K chart
  sites : Set Site
  countable : sites.Countable
  subset : ↑chart.sites ⊆ sites
  cond : Fin (blocks + 1) → Bop K
  norm_cond (j) : ‖cond j‖ ≤ 1
  on_cond (j) : (cond j).On sites

namespace Lines
variable (l : Lines K)

instance : HasChart fun i : σ => Fin (l.blocks + 1) × Fin ⌊l.η * σ.N i⌋₊ :=
  ⟨((Scale.Poly.const (l.blocks + 1)).mul ((Scale.Poly.const ⌈l.η⌉₊).mul .N)).mono (.of_forall fun i => by
    simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; exact Nat.floor_le_of_le (by push_cast; gcongr; exact Nat.le_ceil _)),
    (((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop l.pos).eventually_ge_atTop 1).mono fun _ h => ⟨0, 0, Nat.floor_pos.2 h⟩⟩

def op (w : Cl) : Bop K := ordOp K l.chart fun _ => jetMat _ _ w
def lattice (w : Cl) : K.Mod Unit := marked l.chart (fun _ _ => jetMat _ _ w) l.cond

theorem ball_le (w) : ball 0 ≤ l.lattice w := ball_le_marked l.norm_cond

theorem le_lattice (h : ‖w‖ ≤ 1) {M : K.Mod Unit} (m : M ≤ ball 0) : M ≤ twist θ (l.lattice w) ↔ ∀ j, (l.op w).val.act ((l.cond j).val.act M) ≤ ball θ := by
  rw [lattice, marked, twist_sol, le_sol]
  exact forall_congr' fun j => .trans (by rw [Pi.zero_apply, add_zero, ← act_comp]; rfl)
    (act_square_le (isInt_jetMat h _) ((act_mono _ m).trans (Bop.norm_le_one_iff.1 (l.norm_cond j))))

theorem within {M : K.Mod Unit} (m : M ≤ ball 0) (w θ) : M ≲ twist θ (l.lattice w) := by have := m.trans (l.ball_le w); within

def Close (θ r : ℝ) : Prop := ∀ w w' : Cl, ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ‖w - w'‖ ≤ r → ∀ t ∈ Ioc 0 θ, ∀ J : Bop K, IsProj J → J.On l.sitesᶜ →
  ∀ Λ ≤ J.lattice, cost (l.lattice w) t Λ ≤ cost (l.lattice w') t Λ + J.rank

theorem exists_close (θ) : ∃ r ∈ Ioc 0 1, l.Close θ r := by
  obtain ⟨δ, d, one⟩ : ∃ δ > 0, ((l.blocks + 1) * |θ| + 1) * δ = 1 := ⟨_, by positivity, mul_inv_cancel₀ (by positivity)⟩
  obtain ⟨U, ⟨W, m, le⟩, slow⟩ := (margins_jetMat (σ := σ) (n := l.blocks) (f := fun w : {w : Cl // ‖w‖ ≤ 1} => w.1) Algebra.mem_top (·.2) l.pos θ).slow δ d
  obtain ⟨r, q, inside⟩ := Metric.nhds_basis_closedBall.mem_iff.1 m
  obtain ⟨E, slow⟩ := Filter.skolem.1 slow
  refine ⟨min r 1, ⟨by positivity, inf_le_right⟩, fun w w' a b near t i J j o Λ h => ?_⟩
  have bd := h.trans (Bop.deep_iff.1 j.deep)
  obtain ⟨φ, n, on, rank, key⟩ := exists_omit (K := K) (R := l.chart) (isInt_jetMat a _) (slow.mono fun _ => And.left)
  obtain ⟨e, p, re, kill⟩ := exists_kernel (fun k => φ * l.cond k * J) fun k => show _ ≤ δ * J.rank by
    have := J.rank_nonneg
    grw [((l.on_cond k).commute o disjoint_compl_right).right_comm, Bop.rank_mul_le_left, (on.mono l.subset).rank_mul o disjoint_compl_right, rank]
  have pe := Bop.ball_le_preact (Bop.deep_zero_iff.1 p.deep) t
  have c₁ := cost_colength_add_le (θ := t - δ) (l.ball_le w) (.of_le bd) d.le
  have w₁ := l.within bd w' t
  have c₂ : cost (l.lattice w) (t - δ) Λ ≤ cost (l.lattice w') t Λ + len Λ (e.val.submodulePreimage (ball t)) := by
    refine le_trans (le_of_le_of_eq (len_mono_right _ ((l.le_lattice a (inf_le_of_right_le bd)).2 fun k => ?_)) (len_inf' ..)) (len_inf_le ..)
    generalize eq : twist t (l.lattice w') ⊓ e.val.submodulePreimage (ball t) ⊓ Λ = M
    obtain ⟨⟨x, y⟩, z⟩ := (le_inf_iff.1 eq.ge).imp_left le_inf_iff.1
    have m := (act_mono _ (z.trans bd)).trans (Bop.norm_le_one_iff.1 (l.norm_cond k))
    refine (act_square_le (isInt_jetMat a _) m).1 <| key (t - δ) _ m (act_le_ball_of_vanishing (α := Unit) (fun _ => isInt_jetMat b _) (isInt_square _) m
      (fun _ => (l.le_lattice b (z.trans bd)).1 x k) ?_) ?_
    · refine slow.mono fun k h v e dies => (approxKernel_square_iff (isInt_omitRows _ (isInt_jetMat a _)) (small_gt ..).le).2 fun u => ?_
      rw [omitRows_mulVec]; split; · simpa using (small_gt ..).le
      exact h.2 (⟨w, a⟩, ⟨w', b⟩) (le (inside (mem_closedBall_zero_iff.2 (le_min_iff.1 near).1))) v t
        (e.trans (by simpa [Local.small] using small_le_small (sub_nonpos.2 i.2) k)) (dies ()) u ‹_›
    obtain ⟨X, rfl⟩ := Bop.exists_lattice M (.of_le (z.trans bd))
    obtain ⟨Y, -, rfl⟩ := Bop.lattice_le_iff.1 (z.trans h)
    rw [← act_le_iff] at y; simp only [← Bop.lattice_mul, ← Bop.deep_iff] at y ⊢
    exact (((Bop.deep_zero_iff.2 (mul_int n (l.norm_cond k))).mul j.deep le_rfl).mul y).of_eq (by
      rw [← mul_assoc _ e, kill, ← mul_assoc _ J Y, mul_assoc _ J J, j.idem]; simp only [mul_assoc])
  have c₃ := (len_mono_left bd (e.val.submodulePreimage (ball t))).trans_eq (by simpa using (Bop.len_mul e 1 t).symm : _ = e.len t)
  have := J.rank_nonneg; have := i.1
  grw [p.len i.1.le, re, Fintype.card_fin, i.2.trans (le_abs_self θ)] at c₃
  grw [sub_add_cancel, (span.mono h).trans_eq J.span_lattice] at c₁
  push_cast at c₃; rw [← Bop.rank] at c₁; linarith [congr($one * J.rank)]

variable (G) (ξ : Pt n → ℂ_[ℓ])

def problem : Problem K n G where
  sites := l.sites
  free := ∅
  countable := l.countable
  subset := empty_subset _
  scale := 1
  scale_pos := one_pos
  inst _ θ _ z := {L | ∃ w r, ‖w‖ ≤ 1 ∧ l.Close θ r ∧ ‖toC w - ξ z‖ ≤ r ∧ L = l.lattice w}
  mono _ := subset_rfl
  ball_le := fun ⟨_, _, _, _, _, e⟩ => e ▸ l.ball_le _
  lies := fun ⟨_, _, _, _, _, e⟩ => e ▸ lies_sol (fun j => ((on_ordOp ..).mono l.subset).mul (l.on_cond j)) _
  new := 1
  isProj := .one
  on_new := .one

variable {G ξ} {𝒟 : Set (Pt n)} [NeZero n]

variable {l} in
theorem Close.of_near {r' w' x} (h : l.Close θ r) (k : l.Close θ r') (a : ‖toC w - x‖ ≤ r) (b : ‖toC (w' : Cl) - x‖ ≤ r') : l.Close θ ‖w - w'‖ := by
  have := dist_triangle_max (toC w) x (toC w')
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm', ← map_sub, Leaf.norm_toC, le_max_iff] at this
  exact fun u v p q d => this.elim (fun e => h u v p q (by linarith)) fun e => k u v p q (by linarith)

variable (K) in
theorem uniform {ξ : ℕ → Pt n → ℂ_[ℓ]} (toG : Γ →* G) (toSL : Γ →* SL(n, ℚ_[ℓ])) (bd : ∀ k, ∀ z ∈ 𝒟, ‖ξ k z‖ ≤ 1) (inv : ∀ k (γ : SL(n, ℚ_[ℓ])) z, ξ k (γ • z) = ξ k z)
    (an : ∀ k V, Local.Tame V → ∀ r > 0, ∃ f ∈ Leaf.analytic V, ∀ z ∈ V, ‖toC (f z) - ξ k z‖ ≤ r) :
    Uniform toG toSL 𝒟 {Q | ∃ (k : ℕ) (l : Lines K), l.problem G (ξ k) = Q} := by
  refine ⟨1, fun _ _ _ V sub t _ => ⟨0, fun γ => (eventually_ge_atTop 1).mono fun C c => ?_⟩⟩
  rintro _ ⟨k, l, rfl⟩ g z Θ θ p _ ⟨w, r, a, close, d, rfl⟩
  replace bd := bd k; replace inv := inv k; replace an := an k
  obtain ⟨r', i, close'⟩ := l.exists_close θ
  obtain ⟨f, m, e⟩ := an V t r' i.1
  have b (y : V) : ‖f y‖ ≤ 1 := by simpa using Local.add_le ((e y y.2).trans i.2) (bd y (sub y.2))
  have M := margins_jetMat (σ := σ) (n := l.blocks) (mem_analyticOn m) b l.pos Θ
  refine ⟨fun y => l.lattice (f y), ⟨Fin _, inferInstance, _, _, inferInstance, l.chart, _, _, _, l.full, l.subset, fun j => ⟨l.norm_cond j, l.on_cond j⟩,
    fun _ => ⟨M.int, M.mem, fun ε p => (M.slow ε p).imp fun _ => .imp_left fun h => mem_iInf_of_mem _ (mem_iInf_of_mem (mem_analyticOn m) h)⟩, fun _ => rfl⟩,
    fun y => ⟨_, _, b y, close', e y y.2, rfl⟩, fun J j o Λ h _ => ?_⟩
  grw [close.of_near close' (inv _ _ ▸ d) (e z z.2) _ _ a (b z) le_rfl θ ⟨p, le_rfl⟩ J j o Λ h]
  gcongr; exact le_mul_of_one_le_left J.rank_nonneg (c.trans (one_mul _).ge)

def Solves (α : ℝ) : Prop := ∀ w, ‖w‖ ≤ 1 → ∃ Z : Bop K, IsProj Z ∧ α ≤ Z.rank ∧ ∀ j, l.op w * l.cond j * Z = 0

theorem fills [TopologicalSpace G] (h : l.Solves α) {Y} (bd : ∀ z ∈ Y, ‖ξ z‖ ≤ 1) (cont : ∀ r > 0, ∃ δ > 0, ∀ z ∈ Y, ∀ y, Cells.apart z y ≤ δ → ‖ξ z - ξ y‖ ≤ r) (C Θ) :
    ∃ V ∈ 𝓝 (1 : G), ∃ r > 0, ∀ g, ∀ z ∈ (Y : Set (Pt n)), ∃ Z : Bop K, IsProj Z ∧ (l.problem G ξ).new * Z = Z ∧ Z.On (l.problem G ξ).freeᶜ ∧ α ≤ Z.rank ∧
      ∀ u ∈ V, ∀ y ∈ Y, Cells.apart z y ≤ r → ∀ θ ∈ Ioc 0 Θ, ∀ L ∈ (l.problem G ξ).inst C θ (g * u) y, cost L θ ((l.problem G ξ).old ⊔ Z.lattice) ≤ 0 * θ + 1 := by
  obtain ⟨r, i, close⟩ := l.exists_close Θ
  obtain ⟨δ, p, near⟩ := cont r i.1
  refine ⟨univ, univ_mem, δ, p, fun g z m => ?_⟩
  obtain ⟨w, e⟩ := (Leaf.InC.dense (K := Cl)).exists_dist_lt (ξ z) i.1
  replace e := (dist_eq_norm' ..).ge.trans e.le
  have b : ‖w‖ ≤ 1 := by simpa using Local.add_le (e.trans i.2) (bd z m)
  obtain ⟨Z, proj, big, kill⟩ := h w b
  refine ⟨Z, proj, one_mul _, by simpa [problem] using Z.exists_on.choose_spec.2.mono (subset_univ _), big, ?_⟩
  rintro _ _ y k d θ o _ ⟨w', r', a, close', e', rfl⟩
  have int := Bop.deep_iff.1 proj.deep
  rw [show (l.problem G ξ).old = ⊥ by simp [Problem.old, problem], bot_sup_eq]
  refine (close'.of_near (fun u v p q d t i => close u v p q d t ⟨i.1, i.2.trans o.2⟩) e' (by simpa using Local.add_le e (near z m y d))
    _ _ a b le_rfl θ ⟨o.1, le_rfl⟩ 1 .one .one _ (int.trans Bop.lattice_one.ge)).trans ?_
  rw [cost, len_of_le ((l.le_lattice b int).2 fun j => by simp [← Bop.lattice_mul, ← mul_assoc, kill])]; simp

end Lines
end SteinbergForms.Filling.Chow
