import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.EqualMass
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetPresentation

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory SteinbergForms.Leaf
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {Y : Set (Pt n)}

theorem Exponents.vol_mul {P : CellParameters G} {S : Shape} {D D' : Discs S} (E : Exponents σ n P D) (F : Exponents σ n P D') (a : D.outer = D.inner)
    (b : D'.outer = D'.inner) : E.vol * D'.order P = F.vol * D.order P := by
  classical
  have mem {D : Discs S} (E : Exponents σ n P D) (a : D.outer = D.inner) (i J) :
      J ∈ E.F i ↔ J none < ⌈D.order P * σ.N i⌉₊ ∧ ∑ j, P.depth / S.thick * J (some j) < P.depth * σ.N i := by
    rw [E.mem, Nat.lt_ceil, Discs.order, div_mul_eq_mul_div, lt_div_iff₀' D.log_pos]; simp [wt, Shape.expo, a]
  have lim {D : Discs S} (E : Exponents σ n P D) (D' : Discs S) := E.shapes.tendsto.mul ((tendsto_nat_ceil_mul_div_atTop (a := D'.order P)
    (div_nonneg (add_nonneg D'.rise_nonneg P.depth_pos.le) D'.log_pos.le)).comp (tendsto_natCast_atTop_atTop.comp σ.tendsto_N))
  refine tendsto_nhds_unique (lim E D') ((lim F D).congr fun i => ?_)
  let f (p : (Option (Eqn n) →₀ ℕ) × ℕ) := (p.1.update none p.2, p.1 none)
  have inv : Function.Involutive f := fun p => by simp [f]
  have := Finset.card_equiv (s := F.F i ×ˢ .range ⌈D.order P * σ.N i⌉₊) (t := E.F i ×ˢ .range ⌈D'.order P * σ.N i⌉₊) inv.toPerm fun p => by
    simp [mem E a, mem F b, f]; tauto
  simp only [Finset.card_product, Finset.card_range] at this
  simp only [Function.comp, div_mul_div_comm, ← Nat.cast_mul, this]

theorem eventually_exists_twig_rank_eq_mul_order (L : Setting K n Γ G) (P : CellParameters G) (two : 2 ≤ n) (o : P.radius < 1) (b : Leaf.Bounded Y) : ∀ᶠ S in thin, ∃ c, ∀ D : Discs S,
    D.order P ≤ 2 → ∀ Z, L.sites ⊆ Z → (Z \ L.sites).Infinite → ∃ τ : CellJets L P D Z Y, D.outer = D.inner → τ.rank = c * D.order P := by
  obtain ⟨_, _⟩ := And.intro L.haar ell_gt_zero
  have u : 0 < L.unit * volume.real P.leaves.supp :=
    mul_pos L.unit_pos (ENNReal.toReal_pos (P.leaves.isOpen_supp.measure_ne_zero _ ⟨_, P.leaves.one_mem⟩) P.leaves.finite)
  rw [thin_iff]; filter_upwards [eventually_charts P o b] with a ⟨μ, q, H⟩
  filter_upwards [H, self_mem_nhdsWithin, nhdsWithin_le_nhds (((by fun_prop : Continuous fun η : ℝ => L.unit * volume.real P.leaves.supp * μ * (2 * η ^ (2 * (n - 1)))).tendsto'
    0 0 (by simp [zero_pow (show 2 * (n - 1) ≠ 0 by omega)])).eventually_le_const one_half_pos)] with η H (p : 0 < η) (s : _ ≤ _)
  filter_upwards [H] with M H
  obtain ⟨v, hv⟩ : ∃ v, ∀ (D : Discs ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩) (E : Exponents σ n P D), D.outer = D.inner → E.vol = v * D.order P := by
    by_contra! h
    obtain ⟨D, E, e, -⟩ := h 0
    obtain ⟨D', F, f, k⟩ := h (E.vol / D.order P)
    have : 0 < D.order P := div_pos (add_pos_of_nonneg_of_pos D.rise_nonneg P.depth_pos) D.log_pos
    exact k (by rw [div_mul_eq_mul_div, E.vol_mul F e f, mul_div_cancel_right₀ _ this.ne'])
  refine ⟨L.unit * volume.real P.leaves.supp * μ * v, fun D l Z t room => ?_⟩
  obtain ⟨E⟩ := nonempty_exponents σ n P D p
  obtain ⟨k, H, big, κ⟩ := ((H D).and ((eventually_ge_atTop L.level).and (((tendsto_const_nhds (x := L.unit * volume.real P.leaves.supp)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ ell_gt (NeZero.ne (n ^ 2))))).eventually_le_const one_half_pos))).exists
  rw [← pow_mul'] at κ
  obtain ⟨v₀, v₁⟩ := E.vol_mem
  replace s : L.unit * volume.real P.leaves.supp * μ * E.vol ≤ 1 / 2 := by grw [v₁, l, s]
  choose c h using fun x : {x : G × Pt n // x.1 • P.leaves.supp ⊆ L.window ∧ x.2 ∈ Y} =>
    show ∃ c : Cell L P D Z (L.unit * volume.real P.leaves.supp * μ * E.vol) x, c.Packed L k by
      obtain ⟨U, F, m, h, e, X⟩ := H _ x.2.2
      obtain ⟨𝕜, ⟨X⟩⟩ := X.exists
      replace e : (m : ℝ) = μ * ℓ ^ (k * n ^ 2) := by rw [sq]; exact_mod_cast e
      exact h.exists_cell X E ((Nat.cast_pos (α := ℝ)).1 (by rw [e]; positivity)) big t room x.2.1 rfl (by rw [e]; field_simp) (by linarith)
  exact ⟨⟨_, ⟨by positivity, by linarith⟩, c, fun x _ => presented _ (h <| x ·) big fun j => (x j).2.1 ⟨1, P.leaves.one_mem, mul_one _⟩⟩,
    fun e => by rw [mul_assoc _ v, ← hv D E e]⟩

theorem eventually_nonempty_twig (L : Setting K n Γ G) (P : CellParameters G) (two : 2 ≤ n) (o : P.radius < 1) (b : Leaf.Bounded Y) : ∀ᶠ S in thin, ∀ D : Discs S, D.order P ≤ 2 →
    ∀ Z, L.sites ⊆ Z → (Z \ L.sites).Infinite → Nonempty (CellJets L P D Z Y) :=
  (eventually_exists_twig_rank_eq_mul_order L P two o b).mono fun _ ⟨_, h⟩ D l Z t i => (h D l Z t i).nonempty

end SteinbergForms.Filling.Cells
