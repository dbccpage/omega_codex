import Gln.GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.ProductFormula
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.CostInequalities

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open GaussianFoundations.Cost Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
variable {K ι P : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ} [Fintype ι] [DecidableEq ι] {T : Letters ι} {q : ℝ} {Q : Base} {A A' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (A' n)] [Fintype P] {V : P → AbsoluteValue K ℝ} {O : Subring K}

theorem ex_product {A R : Type} [Fintype A] [Fintype R] {k : ℕ} {M : Matrix R (A × (Fin k → ι)) (Pol K)} {κ H d b c X : ℝ} {x : P → ℝ}
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a) (h : ∀ p, HasBoundedExpansion (V p) κ H d (fun y => Funnel T q b (x p + y)) M) (hκ : 0 ≤ κ)
    (hc : card (R × A × (Fin k → ι)) ≤ exp c) (hX : ∑ p, (x p - X + κ * (H + c + d)) < 0) (e : ℝ) (hT : ∀ i j, (M i j).coeff e ∈ O) :
    ∃ F, Near (exp H) F (M.map (·.coeff e)) ∧ F.card ≤ card P * (exp d * exp d) ∧ ∀ f ∈ F, Funnel T q b (X + e) f := by
  classical
  choose I _ E S hI hS r F h1 h2 h3 h4 using h
  refine ⟨(Finset.univ.biUnion fun p => Finset.univ.biUnion (F p)).filter (Funnel T q b (X + e)),
    fun ℓ hℓ hF => ?_, ?_, fun f hf => (Finset.mem_filter.1 hf).2⟩
  swap
  · refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)))).trans ?_
    push_cast
    refine (Finset.sum_le_sum (g := fun _ => exp d * exp d) fun p _ => ?_).trans (by simp)
    exact (Finset.sum_le_sum fun i _ => h3 p i).trans (by simp; gcongr; exact hI p)
  by_contra h0
  have small (p) : HasLogSizeLe (V p) κ (x p - X + κ * (H + c + d)) (pair ℓ (M.map (·.coeff e))) := by
    have : pair ℓ (M.map (·.coeff e)) = ∑ i, if E p i = e then pair ℓ (S p i) else 0 := by
      simp only [pair, Matrix.map_apply, hS p, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        Finset.mul_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [Finset.sum_comm (t := (.univ : Finset (I p)))]
      simp
    rw [this]
    refine (HasLogSizeLe.sum (r := κ * H + (x p - X) + κ * c) (fun i _ => ?_) hκ (hI p)).mono (by linarith)
    split_ifs with he
    swap; · simp
    by_cases hr : r p i ≤ x p - X
    · rw [pair, ← Fintype.sum_prod_type']
      exact .sum (fun _ _ => (HasLogSizeLe.int hκ (hℓ _ _)).mul ((h1 _ _ _ _).mono hr)) hκ hc
    · rw [h2 p i ℓ hℓ fun f hf => hF f (Finset.mem_filter.2
        ⟨by simpa using ⟨p, i, hf⟩, (h4 p i f hf).mono le_rfl (by linarith)⟩)]
      simp
  have := Real.log_nonneg (hO (pair ℓ (M.map (·.coeff e))) (sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (intCast_mem _ _) (hT _ _)) h0)
  rw [Real.log_prod fun p _ => (V p).ne_zero h0] at this
  have h5 := Finset.sum_le_sum (s := .univ) fun p _ => small p h0
  rw [← Finset.mul_sum] at h5
  linarith [mul_nonneg hκ this]

section
variable {Ω : Type} {S : Scale Q Ω} {j : Ω → ℕ} {x r : Ω → ℝ} {M : Fam K ι S j A A'}

variable (T q A A' S j x M) in
def ByShifts : Prop := ∀ᶠ b in atTop, ∀ H : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ ω in S.F, ∀ e, ∃ F, Near (exp (H * S.sz ω)) F ((M ω).map (·.coeff e)) ∧
  F.card ≤ exp (δ * S.k ω) ∧ ∀ f ∈ F, Funnel T q (exp (b * S.sz ω)) (x ω + δ * S.k ω + e) f

theorem ByShifts.expands (h : ByShifts T q A A' S j x M) {s : Ω → Finset ℝ} (hs : IsSubexponential S fun ω => (s ω).card) (hM : ∀ ω a b, (M ω a b).coeff.support ⊆ s ω)
    (hr : ∀ᶠ ω in S.F, ∀ a b e, HasLogSizeLe v (Q.κ (S.n ω)) (r ω) ((M ω a b).coeff e)) : Expands v T q S j (fun ω => x ω + r ω) A A' M := by
  filter_upwards [h] with b h H δ hδ
  filter_upwards [h H δ hδ, hs δ hδ, hr] with ω h hs hr
  refine ⟨s ω, inferInstance, (↑), fun e => (M ω).map (·.coeff e), by simpa,
    fun a b => (sum_single_coeff (hM ω a b)).symm.trans (Finset.sum_coe_sort _ _).symm, fun e => ?_⟩
  obtain ⟨F, h1, h2, h3⟩ := h e
  exact ⟨r ω, F, fun _ _ => hr _ _ _, h1, h2, fun f hf => (h3 f hf).mono le_rfl (by linarith)⟩

theorem Expands.byShifts [Low Q A] [Low Q A'] [Linear S j] [Nonempty P] {y : P → Ω → ℝ} (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, Expands (V p) T q S j (y p) A A' M) (hx : ∀ ω, ∑ p, y p ω ≤ card P * x ω) (hM : ∀ᶠ ω in S.F, ∀ a b e, (M ω a b).coeff e ∈ O) :
    ByShifts T q A A' S j x M := by
  filter_upwards [eventually_all.2 h, (S.poly fun ω => ((Fin (j ω) → A' (S.n ω)) × (Fin (j ω) → ι)) × (Fin (j ω) → A (S.n ω)) × (Fin (j ω) → ι)).ev] with c h hc C δ hδ
  have h4 : 0 < δ / 4 := by positivity
  filter_upwards [eventually_all.2 fun p => h p C _ h4, hc, hM, S.slight (C + c + δ / 4) h4, S.large (fun _ => card P) h4] with ω h hc hM hs hk e
  have hP : (0 : ℝ) < card P := by positivity
  have hκ := Q.nonneg (S.n ω)
  obtain ⟨F, h1, h2, h3⟩ := ex_product (X := x ω + δ * S.k ω) hO h hκ hc (by
    have : Q.κ (S.n ω) * (δ / 4 * S.k ω) ≤ Q.κ (S.n ω) * (δ / 4 * S.sz ω) := by gcongr; exact S.le_sz ω
    have := mul_pos hP (show 0 < 3 * (δ / 4 * S.k ω) - Q.κ (S.n ω) * (C * S.sz ω + c * S.sz ω + δ / 4 * S.k ω) by linarith)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith [hx ω]) e fun _ _ => hM _ _ _
  refine ⟨F, h1, h2.trans ?_, h3⟩
  calc _ ≤ exp (δ / 4 * S.k ω) * (exp (δ / 4 * S.k ω) * exp (δ / 4 * S.k ω)) := by gcongr; linarith [Real.add_one_le_exp (δ / 4 * S.k ω)]
    _ ≤ _ := by simp only [← Real.exp_add, Real.exp_le_exp]; linarith
end

variable [Low Q A] [Low Q A'] {x : ℕ → ℝ} {M M₁ : ∀ n, Arr (A n) ι (A' n) ι (Pol K)} {E : Finset ℝ}

theorem LinearExpansionBound.product [Nonempty P] {y : P → ℕ → ℝ} (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a) (h : ∀ p, LinearExpansionBound (V p) T q Q (y p) M) (hx : ∀ n, ∑ p, y p n ≤ card P * x n)
    (hM : ∀ᶠ n in Q.U, ∀ i j, M n i j ∈ Pol.over O) (hE : ∀ n i j, (M n i j).coeff.support ⊆ E) {Q' : Base} (hU : Q'.U = Q.U) (hΛ : Q'.Λ = Q.Λ) :
    LinearExpansionBound (zero K) T q Q' x M := by
  obtain ⟨U, Λ, κ, _, _, _⟩ := Q'
  subst hU hΛ
  intro Ω S' j hj'
  let S : Scale Q Ω := ⟨S'.F, S'.n, S'.k, S'.ev⟩
  have hj : Linear S j := ⟨hj'.out⟩
  have := Expands.byShifts (x := fun ω => x (S.n ω) * j ω) hO (fun p => h p S j hj) (fun ω => by rw [← Finset.sum_mul, ← mul_assoc]; gcongr; exact hx _)
    ((S.base hM).mono fun ω h i k => show ∏ t, M _ (i.1 t, i.2 t) (k.1 t, k.2 t) ∈ Pol.over O from Subring.prod_mem _ fun _ _ => h _ _)
  exact (ByShifts.expands (S := S') (r := 0) this (hj'.few_card_sums_of_linear E) (fun _ _ _ => support_prod fun _ => hE _ _ _)
    (.of_forall fun _ _ _ _ => sz_zero le_rfl _)).le fun _ => (add_zero _).le

theorem LinearExpansionBound.compare {L : Type} [Fintype L] {δ : ℝ} (hδ : 0 < δ) (b : L → ℝ) (d : ∀ n, A' n → L) (h : LinearExpansionBound (zero K) T q Q x M)
    (hM : ∀ n i j, M₁ n i j = single (b (d n i.1)) 1 * M n i j) (hE : ∀ n i j, (M n i j).coeff.support ⊆ E)
    (hb : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ i j, HasCoefficientBound v (Q.κ n) 0 (b (d n i.1) + δ) (M n i j)) : LinearExpansionBound v T q Q (fun n => x n + δ) M₁ := by
  intro Ω S j hj
  let s ω := Finset.univ.image fun a : Fin (j ω) → L => ∑ t, b (a t)
  have l := hj.over s
  have h0 := (h _ _ l).pull (C := A) (C' := A') (M' := fun p => pull ⊤ (fun a => ∑ t, b (d _ (a t)) = p.2) id id id id (power (j p.1) (M (S.n p.1))))
    fun p => ⟨le_rfl, _, _, _, _, rfl⟩
  have h1 := Expands.byShifts (P := Unit) (O := ⊤) (x := fun p => x (S.n p.1) * j p.1) (fun a _ h => by simp [GaussianFoundations.Cost.zero_apply h]) (fun _ => h0) (by simp) (by simp)
  have h2 := h1.expands (v := v) (r := fun p => p.2 + δ * j p.1) (l.few_card_sums_of_linear E) (fun p i k => by
    simp only [pull, Matrix.of_apply]; split_ifs; exacts [support_prod fun _ => hE _ _ _, by simp]) <| by
    obtain ⟨η, hη, h⟩ := l.hasCoefficientBound_prod E v hδ
    filter_upwards [h, (S.over s).base (hb η hη)] with p h h' i k e
    simp only [pull, Matrix.of_apply]; split_ifs with hi
    · exact (h 0 (fun t => b (d _ (i.1 t))) _ (fun t => h' (i.1 t, _) _) (fun _ => hE _ _ _) e).mono (by simp [hi.1])
    · simp
  refine .sum s ((h2.smul (·.2) 0 1 (by simp [HasLogSizeLe])).le fun p => by simp; linarith) (.of_le hj (fun _ => card L) fun _ => card_sums_le _ _) fun ω a c => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∑ t, b (d _ (a.1 t)))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  simp [power, pull, hM, Finset.prod_mul_distrib]

end Maass.HardSubspace₂.MatrixWeightRulesCost
