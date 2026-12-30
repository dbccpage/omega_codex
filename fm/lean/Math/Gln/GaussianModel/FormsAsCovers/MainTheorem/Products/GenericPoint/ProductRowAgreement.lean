import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.RowAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.ComplexFormulaApproximation

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps Rough.Remote

variable {P ι : Type} [Divisors P] {d q σ b : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {Z : W.Sub} {x : ℝ}

def rowAgreementConstantCost (σ q : ℕ) : ℝ := (126 * (2 ^ σ) ^ 4) ^ q

theorem one_le_rowAgreementConstantCost : 1 ≤ rowAgreementConstantCost σ q := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ one_le_two)))

theorem defect_eq_exactnessDefectAt_mul (y : F.Axis) (t g) (Z : W.Sub) (n) :
    Rough.submoduleKoszulLength (fun j => (W.Y n).all.cen (F.deg (y.i.by t) n) ((W.vertex y t j).1 n)) (F.deg (y.i.by t) n) (Z n) (F.deg g n) = exactnessDefectAt y t g ⊥ Z n * W.unit n := by
  have eq : (fun T : Finset (Fin (y.r + 1)) => F.deg g n + #T • F.deg (y.i.by t) n) = fun T => F.deg (g + #T • y.i.by t) n := funext fun T => by
    rw [F.deg_add, show #T • y.i.by t = y.i.by (#T * t) by ext1 i; by_cases e : i = y.i <;> simp [e], F.deg_by, F.deg_by]; push_cast; module
  rw [exactnessDefectAt_eq, div_mul_cancel₀ _ (W.pos n).ne', Rough.submoduleKoszulLength, Rough.chains_zero]
  simp only [Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot]
  exact congrArg (fun a => Rough.homol (W.koszul y t n a) (.pi .univ ((Z n).1 <| a ·))) eq

theorem eventually_line (y : F.Axis) {t} {o : ℕ → Lat.Point} (next : ∀ i, o i + y.i.by t = o (i + 1)) (few : y.r < σ) (fit : b + σ ≤ q) (pos : 0 < x)
    (reg : ∀ i, i + (y.r + 1) ≤ q → Stage.fault (W.vertex y t) (o i) Z ⊤ < x) : ∀ᶠ n in F.𝒰, ∀ ⦃Q : (W.Y n).Cx H⦄ (p : W.M n ⟶ Transport.Frame.rowsOf Q),
      (∀ i < σ, Agrees p (F.deg (o (b + i)) n) ((Z n).1 _) (x * W.unit n)) → ∀ i ≤ q, Agrees p (F.deg (o i) n) ((Z n).1 _) (rowAgreementConstantCost σ q * x * W.unit n) := by
  filter_upwards [(eventually_all_finset (Iic q)).2 fun i _ => eventually_imp_distrib_left.2 fun l => (tendsto_fault (o i) Z y t).eventually_le_const (reg i l)] with n small Q p known i le
  have unit := W.pos n
  rw [mul_assoc]
  refine agrees_all (o := fun i => F.deg (o i) n) (b := b) (e := F.deg (y.i.by t) n) (fun _ => Tests.Filtration.of_mem ..) (divides_vertex y t n).noZero (by positivity) (pow_le_pow_right₀ one_le_two few)
    (fun i j => j.rec (by simp) fun j ih => by rw [succ_nsmul, ← add_assoc, ih, ← F.deg_add, next]; rfl) ⟨y.r.succ_pos, by omega⟩
    (fun i l => ⟨(defect_eq_exactnessDefectAt_mul ..).trans_le (mul_le_mul_of_nonneg_right (small i (mem_Iic.2 (by omega)) l) unit.le), ?_⟩) (fun i _ => known i (by omega)) le
  have zero : exactnessDefectAt y t (o i) ⊥ (⊤ : W.Sub) n = 0 := by
    simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, Pi.top_apply, GradedSubmodules.top_apply, Submodule.pi_top, Submodule.map_top]
    have := Rough.dim_range_eq_sub_dim_ker (W.koszul y t n fun T => F.deg (o i + #T • y.i.by t) n)
    rw [ker_koszul] at this; exact div_eq_zero_iff.2 (.inl (by linarith! only [this]))
  exact (defect_eq_exactnessDefectAt_mul y t (o i) (⊤ : W.Sub) n).trans_le (by rw [zero, zero_mul]; positivity)

def IsSpread (q e : ℕ) (g : Lat.Point) (Z : W.Sub) (x : ℝ) : Prop := ∀ a ≤ q, ∀ b ≤ e * (q - 1),
  (a + (F.r₁ + 1) ≤ q → Stage.fault (W.vertex F.first ((1 : ℕ) / q)) (g + grid q a b 0) Z ⊤ ≤ x) ∧
    (b + (F.r₂ + 1) ≤ e * (q - 1) → Stage.fault (W.vertex F.second ((1 : ℕ) / (2 * q))) (g + grid q a b 0) Z ⊤ ≤ x)

theorem spread_multiple {𝒦 : Filter ℕ} [𝒦.NeBot] {L : Leg ι} {e g r} {j : ℕ} (l : 𝒦 ≤ atTop) (h : ∀ᶠ K in 𝒦, IsSpread q e (g + L.up K) Z (r * K)) (one : 1 ≤ j) (lt : j * r < x) :
    ∀ᶠ K in 𝒦, IsSpread q e (g + L.up (j * K)) Z (x * K) := by
  refine ((eventually_all_finset (Iic q)).2 fun a m => (eventually_all_finset (Iic (e * (q - 1)))).2 fun b k => ?_).mono fun _ h a m b k => h a (mem_Iic.2 m) b (mem_Iic.2 k)
  replace h := h.mono fun _ h => h a (mem_Iic.1 m) b (mem_Iic.1 k)
  simp only [add_right_comm g (L.up _)] at h ⊢
  exact (eventually_imp_distrib_left.2 fun z => rate_fault (isIrregularityMeasure_koszul ..) l (.of_le (h.mono fun _ k => k.1 z)) one _ lt).and
    (eventually_imp_distrib_left.2 fun z => rate_fault (isIrregularityMeasure_koszul ..) l (.of_le (h.mono fun _ k => k.2 z)) one _ lt)

theorem IsSpread.eventually {e g r} (h : IsSpread q e g Z r) (one : e ≤ 1) (few : F.r₁ < σ ∧ e * F.r₂ < σ) (fit : b + σ < q) (pos : 0 < x) (lt : r < x) :
    ∀ᶠ n in F.𝒰, ∀ ⦃Q : (W.Y n).Cx H⦄ (p : W.M n ⟶ Transport.Frame.rowsOf Q), (∀ i < σ, ∀ j < σ, Agrees p (F.deg (g + grid q (b + i) ((b + j) * e) 0) n) ((Z n).1 _) (x * W.unit n)) →
      ∀ i ≤ q, ∀ j ≤ e * (q - 1), Agrees p (F.deg (g + grid q i j 0) n) ((Z n).1 _) (rowAgreementConstantCost σ (q - 1) * (rowAgreementConstantCost σ q * x) * W.unit n) := by
  have more := le_mul_of_one_le_left pos.le (one_le_rowAgreementConstantCost (σ := σ) (q := q))
  have first := (eventually_all_finset (Iic (e * (q - 1)))).2 fun j m => eventually_line (Z := Z) (t := (1 : ℕ) / q) (o := (g + grid q · j 0)) F.first
    (fun _ => by ext1 c; cases c <;> simp [grid]; ring) few.1 fit.le pos fun i l => ((h i (by omega) j (mem_Iic.1 m)).1 l).trans_lt lt
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 one
  · refine first.mono fun n first Q p known i l j m => ?_
    obtain rfl : j = (b + 0) * 0 := by omega
    exact (first _ (mem_Iic.2 m) p (known · · 0 (by omega)) i l).mono (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pos.le.trans more) one_le_rowAgreementConstantCost) (W.pos n).le)
  filter_upwards [first, (eventually_all_finset (Iic q)).2 fun i m => eventually_line (Z := Z) (t := (1 : ℕ) / (2 * q)) (o := (g + grid q i · 0)) (q := q - 1) (b := b) F.second
    (fun _ => by ext1 c; cases c <;> simp [grid]; ring) (one_mul F.r₂ ▸ few.2) (by omega) (pos.trans_le more)
      fun j l => ((h i (mem_Iic.1 m) j (by omega)).2 (l.trans (one_mul _).ge)).trans_lt (lt.trans_le more)] with n first second Q p known i l j m
  exact second i (mem_Iic.2 l) p (fun j k => first _ (mem_Iic.2 (by omega)) p (fun i l => mul_one (b + j) ▸ known i l j k) i l) j (by omega)

end FormsAsCovers.Summit.Products.Generic
