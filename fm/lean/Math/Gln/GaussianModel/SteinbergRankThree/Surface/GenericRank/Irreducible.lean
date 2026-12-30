import Gln.GaussianModel.SteinbergRankThree.Surface.GenericRank.KernelBlocks
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergRankThree.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  (S : Surface Ω G P) {T : ι → Frame Ω G P} {ψ : ι → Profile G} {ε : ℝ}

theorem exists_plain_list {T} (m : T ∈ S.frames) (p : 0 < ε) : ∃ (n : ℕ) (x : Fin n → P) (β : Fin n → Profile G),
    (∀ j, (β j).peak ≤ ε) ∧ ∑ j, (β j).area ≤ T.width ^ 2 + ε ∧ rk (T.space ⊓ univ.inf fun j => T.K (x j) (β j)) ≤ ε := by
  have u := T.unit_pos
  have s : S.IsStar T (ι := Fin 0) Fin.elim0 Fin.elim0 := ⟨m, by simpa using T.width_pos.le, finZeroElim, finZeroElim, fun i => i.elim0⟩
  obtain ⟨n, x, β, a, b, c⟩ := S.exists_list s (lt_min p (div_pos p u))
  refine ⟨n, x, β, fun j => (Divisor.peak_le.2 (a j).2).trans (min_le_left ..), b.trans (by simp), ?_⟩
  simp [excess_eq_rank_sub_rank_inf₂, T.rk_space] at c
  linarith [(le_div_iff₀ u).1 (min_le_right ε (ε / T.unit))]

theorem iInf_K_eq_bot {T} (m : T ∈ S.frames) {α : Profile G} (z : α ≠ 0) : ⨅ x, T.K x α = ⊥ := by
  obtain ⟨g, z⟩ := DFunLike.ne_iff.1 z
  obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 (thin_le_profile (ψ := α.about g⁻¹) (by simpa [Divisor.apply_pos] using z))
  have s : ⨅ x, T.K x α ≤ T.space := iInf_le_of_le S.nonempty.some (T.K_le ..)
  refine rk_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_) (rk_nonneg _))
  obtain ⟨n, x, β, a, -, c⟩ := S.exists_plain_list m (lt_min p d)
  refine (rk_mono (le_inf s (Finset.le_inf fun j _ => ?_))).trans (c.trans (min_le_left ..))
  obtain ⟨k, φ, u, b, e⟩ := (β j).exists_sup_about v
  rw [← e, K_finsetSup]
  refine le_inf s (Finset.le_inf fun i _ => iInf_le_of_le (g⁻¹ • u i • x j) ?_)
  rw [← T.K_smul, T.K_smul g⁻¹]; apply T.K_anti
  rcases eq_or_ne (φ i) 0 with z | z
  · simp [z]
  exact h _ z ((subset_tsupport _).trans (b i).1) (Divisor.peak_le.1 ((b i).2.trans ((a j).trans (min_le_right ..))))

theorem le_rk_diagonals_special (f : ∀ i, S.Fits (T i) (ψ i)) (p : 0 < ε) : ∃ C, ∀ᶠ α in thin G, ∀ T₀ ∈ S.frames,
    (∀ i, Disjoint T₀.sites (T i).sites) → ∀ X, On T₀.sitesᶜ X → ∀ c, (∀ x, c ≤ rk (block T ψ x ⊓ X)) →
      (c - C / T₀.width) * rk T₀.space + ε * exc T₀.space (⨅ (x) (_ : c + 2 * ε ≤ rk (block T ψ x ⊓ X)), T₀.K x α) ≤
        rk (T₀.diagonals T ψ ⊓ X) := by
  obtain ⟨C, r⟩ := S.exists_le_rk_diagonals f
  obtain ⟨y⟩ := S.nonempty
  refine ⟨C, (thin_shareLe T ψ p).mono fun α h T₀ m d X o c l => ?_⟩
  have e x : rk (block T ψ x ⊔ X) = rk (block T ψ y) + rk X - rk (block T ψ x ⊓ X) := by
    linarith [rk_sup_add_inf (block T ψ x) X, S.rk_block_eq f x y]
  have a : ShareLe T₀.sites (T₀.diagonals T ψ ⊔ X) ⊥ (rk (block T ψ y) + rk X - c) := .of_forall_pos fun δ q => by
    obtain ⟨β, z, h⟩ := (thin_ne_zero.and (thin_shareLe T ψ q)).exists
    rw [← S.iInf_K_eq_bot m z]
    exact .iInf (by linarith [e y, l y, rk_nonneg (block T ψ y ⊔ X)]) fun x => (h T₀ d X o x).2.mono (by linarith [e x, l x])
  have b : rk (T₀.diagonals T ψ) + rk X * rk T₀.space = rk ((T₀.diagonals T ψ ⊔ X) ⊓ T₀.space.pow _) + rk (T₀.diagonals T ψ ⊓ X) := by
    have s := T₀.diagonals_le_space T ψ
    rw [← rk_inf_pow (On.indep_compl T₀.on_space o).symm, ← rk_sup_add_inf, sup_inf_assoc_of_le _ s, ← inf_assoc, inf_right_comm, inf_eq_left.2 s]
  specialize r T₀ m d y
  by_cases s : ∃ x, c + 2 * ε ≤ rk (block T ψ x ⊓ X)
  · obtain ⟨x, s⟩ := s
    have n : 0 ≤ rk (block T ψ y) + rk X - c - ε := by linarith [e x, rk_nonneg (block T ψ x ⊔ X)]
    linarith [a.rk_le_sub (.iInf n fun x => .iInf n fun s : c + 2 * ε ≤ rk (block T ψ x ⊓ X) => (h T₀ d X o x).2.mono (by linarith [e x])) T₀.on_space]
  · simp only [not_exists.1 s, iInf_false, iInf_top, excess_eq_zero₂.2 le_top]
    linarith [a.rk_le T₀.on_space]

theorem le_rk_diagonals_inf (f : ∀ i, S.Fits (T i) (ψ i)) : ∃ C, ∀ T₀ ∈ S.frames, (∀ i, Disjoint T₀.sites (T i).sites) → ∀ X, On T₀.sitesᶜ X →
    ∀ c, (∀ x, c ≤ rk (block T ψ x ⊓ X)) → (c - C / T₀.width) * rk T₀.space ≤ rk (T₀.diagonals T ψ ⊓ X) := by
  obtain ⟨C, h⟩ := S.le_rk_diagonals_special f one_pos
  obtain ⟨α, h⟩ := h.exists
  exact ⟨C, fun T₀ m d X o c l => le_trans (by simp) (h T₀ m d X o c l)⟩

theorem rk_diagonals_cell (f : ∀ i, S.Fits (T i) (ψ i)) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ T₀ ∈ S.frames, (∀ i, (T i).width ≤ T₀.width) →
    (∀ i, Disjoint T₀.sites (T i).sites) → ∀ X, On T₀.sitesᶜ X → ∀ (x) (s : ℝ), T₀.K x (s • α) = ⊥ →
      rk (T₀.diagonals T ψ ⊓ X) ≤ (rk (block T ψ x ⊓ X) + ε) * rk T₀.space := by
  obtain ⟨φ, r, h⟩ := exists_inGraphs_block T ψ p
  filter_upwards [h] with α h T₀ m w d X o x s z
  have b := on_compl_block d φ x
  have l : T₀.diagonals T ψ ⊓ X ≤ T₀.space.pow _ := inf_le_left.trans (T₀.diagonals_le_space T ψ)
  have a (n : ℕ) : ShareLe T₀.sites (T₀.diagonals T ψ ⊓ X) (T₀.K x (n • α)) (rk (block T φ x ⊓ X)) := by
    induction n with
    | zero => rw [zero_smul, T₀.K_zero]; exact .of_le_pow T₀.on_space l (rk_nonneg _)
    | succ n ih =>
      have k := T₀.on_K x (n • α + α)
      rw [succ_nsmul, ← inf_eq_right.2 (T₀.K_anti x (le_self_add (a := n • α) (b := α)))]
      refine ih.trans (.of_le k ((On _).inf b o) ?_)
      rw [inf_sup_pow (On.indep_compl k b).symm (On.indep_compl k o).symm, inf_right_comm]
      refine inf_le_inf (Generic.pi_le_sup fun i => ?_) le_sup_left
      exact (S.D_inf_le ((f i).of_width_le m (w i)) (f i) (d i) x (le_self_add (b := α)) (B := φ i) (by simpa using h i)).trans
        (sup_le (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_left))
  have : T₀.K x (⌈s⌉₊ • α) = ⊥ := le_bot_iff.1 <| z ▸ T₀.K_anti x (Divisor.le_def.2 fun u => by
    simpa using mul_le_mul_of_nonneg_right (max_le (Nat.le_ceil s) (Nat.cast_nonneg _)) (α.nonneg u))
  rw [← inf_eq_left.2 l]; exact ((this ▸ a ⌈s⌉₊).mono (r x X).1).rk_le T₀.on_space

omit [Complete Ω] in
theorem _root_.SteinbergRankThree.Generic.exists_sum (X : Ω.Sub (ι × Unit)) (Y : Ω.Sub (κ × Unit)) : ∃ Z, ∀ A : ι ⊕ κ → Ω.Sub Unit,
    rk (Lin.Sub.pi A ⊓ Z) = rk (Lin.Sub.pi (fun i => A (.inl i)) ⊓ X) + rk (Lin.Sub.pi (fun k => A (.inr k)) ⊓ Y) := by
  refine ⟨(X.prod Y).reindex (Equiv.sumProdDistrib ..).symm, fun A => ?_⟩
  rw [← rk_prod, ← rk_reindex (Equiv.sumProdDistrib ..).symm]; congr 1; ext; simp; tauto

theorem exists_rk_add_lt {L : κ → Frame Ω G P} {φ : κ → Profile G} (f : ∀ i, S.Fits (T i) (ψ i)) (g : ∀ k, S.Fits (L k) (φ k)) (X Y x y) (p : 0 < ε) :
    ∃ z, rk (block T ψ z ⊓ X) + rk (block L φ z ⊓ Y) < rk (block T ψ x ⊓ X) + rk (block L φ y ⊓ Y) + ε := by
  by_contra! l
  have q : 0 < ε / 3 := by positivity
  obtain ⟨Z, e⟩ := Generic.exists_sum X Y
  obtain ⟨C, c⟩ := S.le_rk_diagonals_inf (T := Sum.elim T L) (ψ := Sum.elim ψ φ) (Sum.forall.2 ⟨f, g⟩)
  obtain ⟨α, z, a, b⟩ := (thin_ne_zero.and ((S.rk_diagonals_cell f q).and (S.rk_diagonals_cell g q))).exists
  obtain ⟨s, k⟩ := S.connected z
  obtain ⟨w, w₀, w₁, w₂⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun i => eventually_ge_atTop (Sum.elim T L i).width).and
    (((tendsto_const_nhds (x := C)).div_atTop tendsto_id).eventually_lt_const q))).exists
  obtain ⟨T₀, m, rfl, k⟩ := k w w₀
  obtain ⟨A, n, oX, oY, oZ, oT⟩ := Site.exists_large ((eventually_on X).and ((eventually_on Y).and ((eventually_on Z).and
    (eventually_all.2 fun i => Site.eventually_subset (Sum.elim T L i).countable))))
  obtain ⟨u, d⟩ := Site.exists_disjoint T₀.countable n
  replace m := S.move_mem m u
  have D i : Disjoint (T₀.move u).sites _ := d.symm.mono_right (oT i)
  replace a := a _ m (fun i => w₁ (.inl i)) (fun i => D (.inl i)) X (On.compl oX d.symm) x (s * T₀.width) (by simp [k])
  replace b := b _ m (fun i => w₁ (.inr i)) (fun i => D (.inr i)) Y (On.compl oY d.symm) y (s * T₀.width) (by simp [k])
  replace c := ((c _ m D Z (On.compl oZ d.symm) _ fun z => (l z).trans_eq (e fun i => (Sum.elim T L i).K z (Sum.elim ψ φ i)).symm).trans_eq (e _)).trans
    (add_le_add a b)
  rw [← add_mul, mul_le_mul_iff_left₀ (rk_pos _), move_width] at c
  simp only [id] at w₂; linarith

end SteinbergRankThree.Surface
