import Gln.GaussianModel.RankTwo.Planes.Sheets.CongruenceLevels
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Defs
import Gln.GaussianModel.RankTwo.Planes.Codes.Count

noncomputable section
namespace RankTwoForms.Planes.Sheets
open GaussianFoundations Maass Lattices Letters Filter Topology Matrix
open Codes (Sums deep deep_modulus tendsto_deep)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {d : ℕ} {A lip : ℝ} {n : Ideal FldInt}

structure ProblemGauge (d : ℕ) (A lip : ℝ) where
  count : Problem → Stage d → ℝ
  defect : Problem → Stage d → L.Div → ℝ
  abs_le (P k) : |count P k| ≤ A
  defect_mem (P k) {V} : Modulus W V → defect P k V ∈ Set.Icc 0 A
  sums {P l} (k) : Tame P l → Sums W (defect P k) (A * l)
  linked {V h P Q u} (k) : Modulus W V → Tied W V h lip d P Q u → |count P (k * u) + defect P (k * u) V - (count Q k + defect Q k V)| ≤ A * h

structure Script (d : ℕ) (A : ℝ) where
  T : Type
  [fintype : Fintype T]
  [nonempty : Nonempty T]
  (S J : Set Site)
  countable : S.Countable ∧ J.Countable
  disjoint : Disjoint S J
  lip : ℝ
  one_le : 1 ≤ lip
  word : Problem → Stage d → Word L T S J
  bounded (P k) : (word P k).Bounded A
  size {P l} (k) : Tame P l → (word P k).Size W (A * l)
  close {V h P Q u} (k) : Modulus W V → Tied W V h lip d P Q u → (word P (k * u)).Close (word Q k) V (A * h)
  unstable : ProblemGauge W d A lip
  unstable_nonneg (P k) : 0 ≤ unstable.count P k
  unstable_one (k) : unstable.count ⟨1, 1, 1, 0⟩ k = 0
attribute [instance] Script.fintype Script.nonempty

variable {W}

theorem exists_bound (P : Board) : ∃ l, P.Bound l := by
  obtain ⟨l, b⟩ := Problem.exists_bound ⟨P.B, P.s, P.w, P.α⟩
  exact ⟨l * max 1 (‖P.area.root.1‖ / fldRoot (P.s * P.w)), 1, _, one_ne_zero, le_max_left _ (‖P.area.root.1‖ / fldRoot (P.s * P.w)), fun _ a _ => ⟨a, one_mul _⟩,
    by grw [← le_max_right]; simp, by rwa [mul_div_cancel_right₀ _ (by positivity)]⟩

theorem tendsto_sums {e : L.Div → ℝ} {M} (s : Sums W e M) (p : ∀ V, Modulus W V → 0 ≤ e V) : Tendsto e (deep W) (𝓝 0) :=
  tendsto_deep (M := M) fun V m => ⟨p V m, by simpa using s {()} (fun _ => V) (by simpa) (by simp)⟩

theorem count_eq (g : Gauge W n A lip) {P Q u} (c : ∀ V, Linked W n lip V 0 P Q u) (k) : g.count Q k = g.count P (k * u) := by
  have t P k := (tendsto_sums (g.sums k (exists_bound P).choose_spec) fun _ m => (g.defect_mem P k m).1).const_add (g.count P k)
  symm; simpa [sub_eq_zero] using le_of_tendsto ((t P (k * u)).sub (t Q k)).abs ((deep_modulus W).mono fun V m => g.linked k m (c V))

theorem cell_eq (X : Alphabet W n A) (ρ : Reader W X.T X.S X.J) {P Q u} (c : ∀ V, Linked W n X.lip V 0 P Q u) (k) :
    ρ.cell (X.word Q k) = ρ.cell (X.word P (k * u)) := by
  have t P k := tendsto_sums (ρ.sums (X.size k (exists_bound P).choose_spec)) fun _ => ρ.defect_nonneg _
  have d i := (tendsto_deep (W := W) fun V m => ⟨sub_nonneg.2 (distAt_le_dist m.toPosDiv _ _),
    distAt_liouville m.nonneg (ρ.bdl (X.word P (k * u)) i) (ρ.bdl (X.word Q k) i)⟩).const_sub (dist (ρ.cell (X.word P (k * u)) i) (ρ.cell (X.word Q k) i))
  have := le_of_tendsto_of_tendsto (((tendsto_finsetSum .univ fun i _ => d i).div_const (Fintype.card X.T : ℝ)).pow 2) ((t P (k * u)).add (t Q k))
    ((deep_modulus W).mono fun V m => by simpa [Fintype.expect_eq_sum_div_card] using (ρ.close m (X.close k m (c V))).2)
  symm; simpa [Finset.sum_eq_zero_iff_of_nonneg, funext_iff] using this

theorem exists_free (d) {r : Leg} (z : r.cls = 0) (o : ((1 : Leg) : ℝ) ≤ r) (σ) : ∃ ε ≤ 1, ∃ δ, down (d := d) (δ, 1) = 1 ∧ ∀ lip B (j : ℕ) V,
    Linked W _ lip V 0 (.free (B * (dil (.mu ^ ε))⁻¹ * ofSL (upper (auxMu ^ ε * j))) r z) (board ⟨B, r, 1, j⟩ (step (d := d) ⟨B, r, 1, j⟩ σ))
      (δ * reduce (upper (auxMu ^ ε * j))) := by
  obtain ⟨a, ε, l, e⟩ : ∃ a ε : ℕ, ε ≤ 1 ∧ step ⟨1, r, 1, 0⟩ σ = (a + (a + ε) : ℕ) :=
    let ⟨i, e⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans (le_step ⟨1, r, 1, 0⟩ σ)); ⟨i / 2, i % 2, by omega⟩
  obtain ⟨δ, D, one⟩ := exists_diagonal d toModN_auxMu ![a, a + ε]
  refine ⟨ε, l, δ, one 1, fun lip B j V => ?_⟩
  have p := le_step ⟨B, r, 1, j⟩ σ
  rw [show step ⟨B, r, 1, j⟩ σ = _ from e] at p ⊢
  refine .change (diagonal (auxMu ^ ![a, a + ε] ·) * (upper (auxMu ^ ε * j)).1) (by rw [Matrix.map_mul, Units.val_mul, D]; congr 1; simp) (fun t => ?_) ?_
    (.basis rfl rfl (.inl o) (by simp [-coe_upper]; simp; ring))
  · have E m : problemExponentAt ⟨B, r, 1, j⟩ (a + (a + ε) : ℕ) m = (![a, a + ε] m : ℤ) := by ext; fin_cases m <;> simp [problemExponentAt, expo, z] <;> omega
    simp only [mem_board p, E, ideal_const, FractionalIdeal.mem_spanSingleton, ← mulVec_mulVec, Board.pts_free, Submodule.mem_top, true_and]
    refine Iff.trans ?_ (SpecialLinearGroup.toLin' (upper (auxMu ^ ε * j))).surjective.exists (b := ∃ x, diagonal (auxMu ^ ![a, a + ε] ·) *ᵥ x = t)
    simp only [Classical.skolem, funext_iff, mulVec_diagonal, ← NumberField.RingOfIntegers.eq_iff, Algebra.smul_def, zpow_natCast, mul_comm, map_mul, map_pow]
  have val (k : ℕ) : (Leg.mu ^ k).val = toAdele auxMu ^ k := by induction k <;> simp [pow_succ, Leg.val_mul, *]
  refine Eq.trans ?_ (axes_mul (A := diagonal ![(Leg.mu ^ a).val, (Leg.mu ^ (a + ε)).val] * (ofSL (upper (auxMu ^ ε * j))).1) (r := .mu ^ a * .mu ^ (a + ε))
    ((board_area p).trans (by rw [zpow_natCast, pow_add _ a, mul_one, mul_comm])) ?_)
  · congr 1; ext i k : 1; fin_cases i <;> simp [val, -coe_upper, -ofSL_upper]
  have := site_ofPoint (g := B * (dil (.mu ^ ε))⁻¹) (s := 1) (w := 1) (.mu ^ a) (.mu ^ (a + ε))
  rw [mul_one, mul_one, div_one, dil_one, mul_one, show Leg.mu ^ (a + ε) / .mu ^ a = .mu ^ ε by simp [pow_add], inv_mul_cancel_right] at this
  rw [← mul_assoc, board_B, this, Matrix.smul_mul]; rfl

@[reducible] def script (X : Alphabet W (datum.N ^ (d + 1)) A) : Script W d (A * skewConst) :=
  have l := le_mul_of_one_le_right ((abs_nonneg _).trans (X.unstable.abs_le (.free 1 1 rfl) 1)) one_le_skewConst
  have up {V h P Q u} (c : Tied W V h X.lip d P Q u) := mul_le_mul_of_nonneg_right l (c.nonneg (zero_le_one.trans X.one_le))
  { X with
    word P k := X.word (board P (step P k.2)) k.1
    bounded _ _ := (X.bounded ..).imp l.trans' fun h V => (h V).trans l
    size _ t := mul_assoc A .. ▸ X.size _ (t.2 _)
    close k m c := (X.close k.1 m (c k.2)).imp (up c).trans' fun h Y o => (h Y o).trans (up c)
    unstable := {
      count P k := X.unstable.count (board P (step P k.2)) k.1
      defect P k := X.unstable.defect (board P (step P k.2)) k.1
      abs_le _ _ := (X.unstable.abs_le ..).trans l
      defect_mem _ _ _ m := Set.Icc_subset_Icc_right l (X.unstable.defect_mem _ _ m)
      sums _ t _ S V m d := (X.unstable.sums _ (t.2 _) S V m d).trans (mul_assoc ..).ge
      linked k m c := (X.unstable.linked k.1 m (c k.2)).trans (up c) }
    unstable_nonneg _ _ := X.unstable_nonneg ..
    unstable_one k := by
      obtain ⟨ε, l, _, -, c⟩ := exists_free (W := W) d (r := 1) rfl le_rfl k.2
      simpa [X.unstable_one _ ε l] using count_eq X.unstable (c _ 1 0) k.1 }

end RankTwoForms.Planes.Sheets
