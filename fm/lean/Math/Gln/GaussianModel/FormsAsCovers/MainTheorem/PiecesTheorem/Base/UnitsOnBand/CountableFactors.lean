import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.AuxiliarySubspaces
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Rules Lin.Sub Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [PurePlaces c] [GraphHeights c]
  [GraphBoxes c] {θ φ ψ γ : Z → ℝ} {δ ε : ℝ} {z : Z}

theorem HasTriangle.exchange {G : Factor c.square} (tri : HasTriangle G) (t : Triangle c δ θ ψ) (p : IsProfile φ) (k : Continuous φ) (le : φ ≤ Z.pullback z θ) (pos : 0 < mass φ)
    (thin : Thin δ z γ) (fin : c.square.Fin γ) (room : mass φ + comass γ < G.width) (e : 0 < ε) :
    ∀ᶠ w in atTop, ∀ F : Factor c.square, F.width = w → Disjoint F.sites G.sites → w * exc (F.K ψ) (G.Γ (F.K γ) ⊔ G.K φ) ≤ ε ∧
      w * exc ⊤ (F.T (mass γ) ⊔ (G.Γ (F.K γ) ⊔ G.K φ)) ≤ ε := by
  have co := comass_nonneg thin.1
  have v : G.width - mass φ ≤ G.width := by linarith
  have bdl := G.bundle_kernel_of_finite fin.adj
  have x := G.ht_K_T fin.adj (by rw [mass_adj]; linarith) le_rfl; have y := G.ht_K_T fin.adj (by rw [mass_adj]; linarith) v
  have a := G.rk_K fin.adj.profile; have b := G.rk_K_T fin.adj.profile v; have r := G.rk_K p
  rw [mass_adj] at a b; rw [max_eq_left (by linarith)] at a b r; rw [comass_adj] at x y; rw [G.T_width, inf_top_eq] at x
  filter_upwards [(tendsto_sub_h0 (Class.inf _ bdl (c.C.bundle_of_constant (G.const_T (G.width - mass φ))))).eventually_const_le (sub_lt_self _ e), eventually_ge_atTop (mass γ)]
  rintro _ few wide F rfl d
  have out {A : L.Sub Unit} (o : On G.sites A) := On.mono o d.subset_compl_left
  have off := On.mono (F.on_K γ) d.subset_compl_right
  have large := tri t p k le pos (by linarith) F d thin (Class.top _) (Class.top _) (F.alg_K γ) off le_rfl
  have same : rk (G.Γ (F.K γ) ⊓ G.K φ) = rk (F.Γ (G.K (Z.adj γ) ⊓ G.T (G.width - mass φ))) := mul_left_cancel₀ G.width_pos.ne' <| by
    rw [F.Γ_inf, F.Γ_const (G.const_T _) (out (G.on_T _)), ← Factor.symm d fin.1, G.rk_Γ_T _ v ⟨F.reg_K γ, off⟩, ← G.rk_Γ_K _ p le_rfl ⟨F.reg_K γ, off⟩, G.T_width, inf_top_eq]
  have many := le_h0_bot bdl le_rfl F.width; have s := F.rk_K thin.1
  rw [← F.rk_Γ _ ⟨G.reg_K _, out (G.on_K _)⟩, ← Factor.symm d fin.1] at many; rw [max_eq_left (by linarith)] at s
  rw [← F.rk_Γ _ ⟨Class.inf _ (G.reg_K _) (c.square.const_reg (G.const_T _)), out (Class.inf _ (G.on_K _) (G.on_T _))⟩, ← same] at few
  simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at large
  have w := F.width_pos; have W := G.width_pos
  have small : F.width * (1 - rk (G.Γ (F.K γ) ⊔ G.K φ)) ≤ (1 - rk (G.K φ)) * mass γ + ε := le_of_mul_le_mul_left (by
    linear_combination G.width * (many + few - F.width * rk_sup_add_inf (G.Γ (F.K γ)) (G.K φ)) + x - y + F.width * (b - a) + (mass γ - F.width) * r) W
  have seed := (tri t p k le pos (by linarith) F d thin (F.const_T (mass γ)) (On.mono (F.on_T _) d.subset_compl_right) (F.alg_K γ) off le_rfl).trans
    (excess_mono₃ le_rfl (sup_le_sup_right le_sup_left _))
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm, F.K_inf_T_eq_bot thin.1 wide le_rfl, rk_bot, exc] at seed
  rw [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, exc, sup_left_comm, ← sup_assoc]
  exact ⟨by linear_combination F.width * large + small + (1 - rk (G.K φ)) * s,
    by linear_combination F.width * seed + small - (1 - rk (G.K φ)) * (F.rk_T wide).trans (max_eq_left (mass_nonneg thin.1))⟩

def IsFine (C : Set Z) (ε : ℝ) (α : Z → ℝ) : Prop := ∃ s : Finset (Set Z), s.card * mass α ≤ ε ∧ C ⊆ ⋃₀ s ∧
  ∀ U ∈ s, IsOpen U ∧ ∀ σ ∈ U, ∀ τ ∈ U, ∀ x, Z.shift σ α x ≤ Z.shift τ α x + ε * mass α

variable (c) in
theorem exists_fine {C : Set Z} (k : IsCompact C) (e : 0 < ε) : ∃ α, (∃ n : ℕ, n * mass α = 1) ∧ c.square.Diagonal ε α ∧ IsFine C ε α := by
  classical
  obtain ⟨ψ, h⟩ := c.square.exists_diagonal e
  obtain ⟨t, d, z : 0 < t⟩ := (h.and self_mem_nhdsWithin).exists
  have m := d.mass_pos
  obtain ⟨δ, pos, near⟩ := Metric.uniformContinuous_iff.1 (d.thin.1.3.uniformContinuous_of_continuous d.continuous) _ (mul_pos e m)
  obtain ⟨s, -, cover⟩ := k.elim_nhds_subcover (Metric.ball · (δ / 2)) fun x _ => Metric.ball_mem_nhds x (half_pos pos)
  have lim : Tendsto (fun n : ℕ => (n * mass (t • ψ))⁻¹ * t) atTop (𝓝[>] 0) := by
    simpa [div_eq_inv_mul, Function.comp_def, mul_comm t] using tendsto_inv_atTop_nhdsGT_zero.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const m).atTop_div_const z)
  obtain ⟨n, diag, big, one⟩ := ((lim.eventually h).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (s.card / ε)).and (eventually_gt_atTop 0))).exists
  rw [mul_smul] at diag; generalize t • ψ = ψ at *
  have eq : mass ((n * mass ψ)⁻¹ • ψ) = (n : ℝ)⁻¹ := by rw [mass_smul]; field_simp
  refine ⟨_, ⟨n, by rw [eq]; field_simp⟩, diag, s.image (Metric.ball · (δ / 2)), ?_, by simpa using cover, Finset.forall_mem_image.2 fun y _ => ⟨Metric.isOpen_ball, fun σ a τ b x => ?_⟩⟩
  · grw [eq, Finset.card_image_le]; exact (div_le_comm₀ e (mod_cast one)).1 big
  have := (abs_lt.1 (near (a := x * σ⁻¹) (b := x * τ⁻¹) (by rw [dist_mul_left, dist_inv_inv]; linarith [dist_triangle_right σ τ y, Metric.mem_ball.1 a, Metric.mem_ball.1 b]))).2
  rw [mass_smul, mul_left_comm ε]
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 this.le) (by positivity)).trans_eq (mul_add ..)

variable (c) in
structure FactorDiagonalFamily where
  F : ℕ → Factor c.square
  disjoint {m n} : m ≠ n → Disjoint (F m).sites (F n).sites
  width (n) : (F n).width = n + 1
  triangle (n) : HasTriangle (F n)
  (α γ : ℕ → Z → ℝ)
  diagonal (i : ℕ) : c.square.Diagonal (1 / (i + 1)) (α i)
  unit (i) : ∃ n : ℕ, n * mass (α i) = 1
  fine (i : ℕ) : IsFine (Metric.closedBall 1 i) (1 / (i + 1)) (α i)
  within (i) : Within (α i) (γ i)
  fin (i) : c.square.Fin (γ i)
  thin (i : ℕ) : Thin (2 * (1 / (i + 1))) 1 (γ i)
  close (i : ℕ) : mass (γ i) ⊔ comass (γ i) < (1 + 1 / (i + 1)) * mass (α i)

theorem exists_around {α} (d : c.square.Diagonal δ α) (e : 0 < δ) : ∃ γ, Within α γ ∧ c.square.Fin γ ∧ Thin (2 * δ) 1 γ ∧ mass γ ⊔ comass γ < (1 + δ) * mass α := by
  have p := d.thin.1
  have sub : tsupport α ⊆ Metric.ball 1 (2 * δ) := (closure_minimal (fun _ n => d.thin.3 n) Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨f, one, zero, s, l⟩ := exists_continuous_one_zero_of_isCompact p.3 Metric.isOpen_ball.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 sub)
  have q : IsProfile f := ⟨(l · |>.1), f.continuous.integrable_of_hasCompactSupport s, s⟩
  obtain ⟨t, z, le, small⟩ : ∃ t > 0, t ≤ δ ∧ (mass f + comass f) * t < δ * mass α := let ⟨t, z, h⟩ := exists_pos_mul_lt (mul_pos e d.mass_pos) (mass f + comass f)
    ⟨_, lt_min z e, min_le_right .., (mul_le_mul_of_nonneg_left (min_le_left ..) (add_nonneg (mass_nonneg q) (comass_nonneg q))).trans_lt h⟩
  have o := IsOpenProfile.of_continuous (p.add (q.smul z.le)) (d.continuous.add (f.continuous.const_smul t))
  obtain ⟨γ, el, w, w'⟩ := c.square.exists_elementary ⟨p, d.continuous, fun σ m => by simpa [one m]⟩ o
  refine ⟨γ, w, el.fin, Thin.of_le ⟨o.profile, fun σ => ?_, fun {σ} n => not_lt.1 fun h => n ?_⟩ w'.profile (w'.le o),
    (sup_le_sup (mass_mono w'.profile o.profile (w'.le o)) (comass_mono w'.profile o.profile (w'.le o))).trans_lt ?_⟩
  · dsimp; nlinarith [d.thin.2 σ, (l σ).2]
  · have m : σ ∉ Metric.ball 1 (2 * δ) := h.asymm
    simp [zero m, image_eq_zero_of_notMem_tsupport (m <| sub ·)]
  · rw [comass_add p (q.smul z.le), comass_smul, d.comass, mass_add p (q.smul z.le), mass_smul, sup_lt_iff]
    constructor <;> nlinarith [mass_nonneg q, comass_nonneg q]

instance : Nonempty (FactorDiagonalFamily c) := by
  choose next width off tri using fun (S : {S : Set Site // S.Countable}) (n : ℕ) => exists_triangle c S.2 n.succ_pos
  let S (n : ℕ) : {S : Set Site // S.Countable} := n.rec ⟨∅, Set.countable_empty⟩ fun n S => ⟨_, S.2.union (next S n).countable⟩
  have mono : Monotone (S · |>.1) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have apart {m n} (l : m < n) : Disjoint (next (S m) m).sites (next (S n) n).sites := (off ..).mono_left (Set.subset_union_right.trans (mono l))
  choose α unit d fine using fun i : ℕ => exists_fine c (isCompact_closedBall 1 i) i.one_div_pos_of_nat
  choose γ w fin thin close using fun i => exists_around (d i) i.one_div_pos_of_nat
  exact ⟨fun n => next (S n) n, (·.lt_or_gt.elim apart (apart · |>.symm)), by simp [width], fun _ => tri _ _, α, γ, d, unit, fine, w, fin, thin, close⟩

theorem FactorDiagonalFamily.eventually_le (e : 0 < ε) : ∀ᶠ i : ℕ in atTop, 1 / (i + 1 : ℝ) ≤ ε := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e

theorem FactorDiagonalFamily.eventually_below (k : FactorDiagonalFamily c) (p : IsProfile φ) (h : Continuous φ) (pos : 0 < φ 1) : ∀ᶠ i in atTop, k.α i ≤ φ := by
  obtain ⟨δ, d, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((h.tendsto 1).eventually_const_le (half_lt_self pos))
  filter_upwards [FactorDiagonalFamily.eventually_le d, FactorDiagonalFamily.eventually_le (half_pos pos)] with i a b σ
  obtain e | n := eq_or_ne (k.α i σ) 0
  exacts [e.trans_le (p.1 σ), (((k.diagonal i).thin.2 σ).trans b).trans (near (((k.diagonal i).thin.3 n).trans a))]

end FormsAsCovers.Summit.Prime
