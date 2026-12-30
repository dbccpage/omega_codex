import Gln.GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.TriangularBlocks
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.Expansions

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open GaussianFoundations.Cost Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
variable {K ι : Type} [Field K] {v : AbsoluteValue K ℝ} [Fintype ι] [DecidableEq ι] {T : Letters ι} {q δ : ℝ} {Q : Base} {x y : ℕ → ℝ} {A A' C C' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (C n)] [∀ n, Fintype (C' n)] {M M₁ : ∀ n, Arr (A n) ι (A' n) ι (Pol K)}
  {M' : ∀ n, Arr (C n) ι (C' n) ι (Pol K)} {E : Finset ℝ} {L : Type} [Fintype L]

variable (Q v T q x M) in
def LinearExpansionBound : Prop := ∀ ⦃Ω : Type⦄ (S : Scale Q Ω) (j : Ω → ℕ), Linear S j →
  Expands v T q S j (fun ω => x (S.n ω) * j ω) A A' fun ω => power (j ω) (M (S.n ω))

open Classical in
def values (α : L → Pol K) (l : L → ℕ) (k : ℕ) : Finset (Pol K × ℕ) := Finset.univ.image fun g : Fin k → L => (∏ t, α (g t), ∑ t, l (g t))

theorem mem_values {α : L → Pol K} {l k p} : p ∈ values α l k ↔ ∃ g : Fin k → L, (∏ t, α (g t), ∑ t, l (g t)) = p := by simp [values]

theorem power_left {A R C : Type} [Fintype A] [Fintype R] [Fintype C] (f : Arr R ι C ι (Pol K)) (M : Arr A ι R ι (Pol K)) (k a b) :
    power k (f * M) a b = ∑ p ∈ values (fun g : _ × _ => f g.1 g.2) 0 k,
      p.1 * wrap (fun (_ : Unit) a b => (power k f a b, 0) = p) (fun _ (_ : Unit) => Eq) (fun _ => 1) (power k M) a b := by
  have m c : (power k f a c, 0) ∈ values (fun g : _ × _ => f g.1 g.2) 0 k := mem_values.2 ⟨fun t => ((a.1 t, a.2 t), c.1 t, c.2 t), by simp [power]⟩
  simp [wrap, Matrix.one_apply, Finset.mul_sum, Finset.sum_comm (s := values ..), power_mul, Matrix.mul_apply]
  rw [Fintype.sum_eq_single b.1 (by simp +contextual), ite_eq_left rfl]
  exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_eq_single_of_mem _ (m c) fun _ _ h => ite_eq_right h.symm, ite_eq_left rfl]

theorem power_right {A R C : Type} [Fintype A] [Fintype R] [Fintype C] {f : Arr C ι A ι (Pol K)} {α : L × A × C → Pol K} {w : L → Matrix ι ι ℤ}
    (h : ∀ i j, f i j = ∑ u, α (u, i.1, j.1) * w u i.2 j.2) (l : L → ℕ) (M : Arr A ι R ι (Pol K)) (k a b) :
    power k (M * f) a b = ∑ p ∈ values α (l ·.1) k, p.1 * wrap (fun _ : Unit => Eq)
      (fun _ (u : Fin k → L) a c => (∏ t, α (u t, a t, c t), ∑ t, l (u t)) = p) (fun u => Letters.tensor (w ∘ u)) (power k M) a b := by
  simp only [wrap, Matrix.of_apply, Fintype.sum_unique, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  have m (u : Fin k → L) (a : Fin k → A) := (mem_values (α := α) (l := (l ·.1))).2 ⟨fun t => (u t, a t, b.1 t), rfl⟩
  rw [power_mul, Matrix.mul_apply, Fintype.sum_prod_type, eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [power, Matrix.of_apply, h, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single_of_mem _ (m u c) fun _ _ h => by rw [ite_eq_right h.symm, mul_zero], ite_eq_left rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single a fun _ h => by simp [h.symm]]; simp [mul_left_comm]

theorem exists_sort {k i : ℕ} (P : Finset (Fin k)) (h : P.card = i) : ∃ e : Fin i ⊕ Fin (k - i) ≃ Fin k,
    ∀ f g : Fin k → Pol K, (∏ t ∈ P, f t) * ∏ t ∈ Pᶜ, g t = (∏ t, f (e (.inl t))) * ∏ t, g (e (.inr t)) := by
  have e := (P.equivFinOfCardEq h).symm
  have e' := (Pᶜ.equivFinOfCardEq (n := k - i) (by simp [Finset.card_compl, h])).symm
  refine ⟨(e.sumCongr (e'.trans (.subtypeEquivRight fun _ => Finset.mem_compl))).trans (.sumCompl (· ∈ P)), fun f g => ?_⟩
  rw [← P.prod_coe_sort, ← Pᶜ.prod_coe_sort, ← e.prod_comp, ← e'.prod_comp]; rfl

theorem Expands.by_values [CharZero K] {Ω : Type} {S : Scale Q Ω} {j} [hj : Linear S j] {x : Ω → ℝ} {y : ℝ} (α : ∀ n, C n → Pol K) (l : ∀ n, C n → ℕ) {V M}
    (h : Expands v T q (S.over fun ω => values (α (S.n ω)) (l (S.n ω)) (j ω)) (j ·.1) (fun p => x p.1 + q * p.2.2) A A' V)
    (hE : ∀ n g, (α n g).coeff.support ⊆ E) (hα : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ g, HasCoefficientBound v (Q.κ n) 1 (y - q * l n g + δ) (α n g)) (hδ : 0 < δ)
    (hM : ∀ ω a b, M ω a b = ∑ u ∈ values (α (S.n ω)) (l (S.n ω)) (j ω), u.1 * V (ω, u) a b) :
    Expands v T q S j (fun ω => x ω + (y + δ) * j ω) A A' M := by
  classical
  let s ω := values (α (S.n ω)) (l (S.n ω)) (j ω)
  refine .sum s (V := fun p => p.2.1 • V p) ?_ (.of_le hj (fun n => card (C n) + card (C n)) fun ω => ?_) hM
  swap
  · rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul (card_prods_le (α _) _) (card_sums_le (l _) _))
    rw [← Finset.card_product]
    refine Finset.card_le_card fun p m => ?_
    obtain ⟨g, rfl⟩ := mem_values.1 m; simp
  have h : Expands v T q ((S.over s).over fun p => sums E (j p.1)) (j ·.1.1) (fun p => x p.1.1 + q * p.1.2.2) A A' (V ·.1) :=
    Eventually.mono h fun b h H δ hδ => (S.over s).ev_over.2 ((h H δ hδ).mono fun _ h _ _ => h)
  obtain ⟨η, hη, b⟩ := hj.hasCoefficientBound_prod E v hδ
  have h := h.smul (·.2) (fun p => p.2 + (y + δ) * j p.1.1 - q * p.1.2.2) (fun p => p.1.2.1.coeff p.2) <| (S.over s).ev_over.2 <| S.ev_over.2 <| by
    filter_upwards [b, S.base (hα η hη)] with ω b h p m e _
    obtain ⟨g, rfl⟩ := mem_values.1 m
    exact (b 1 _ _ (fun t => h (g t)) (fun _ => hE _ _) e).mono (by simp [← Finset.mul_sum]; linarith)
  refine (Expands.sum (S := S.over s) (j := (j ·.1)) (x := fun p => x p.1 + (y + δ) * j p.1) (M := fun p => (∑ e ∈ sums E (j p.1), single e (p.2.1.coeff e) : Pol K) • V p)
    (fun p => sums E (j p.1)) (h.le fun _ => by linarith) ((hj.over s).few_card_sums_of_linear E) fun _ _ _ => Finset.sum_mul ..).weaken (S.ev_over.2 (.of_forall fun ω p m => ⟨le_rfl, ?_⟩))
  obtain ⟨g, rfl⟩ := mem_values.1 m
  rw [sum_single_coeff (support_prod fun _ => hE _ _)]

namespace LinearExpansionBound

theorem weaken (h : LinearExpansionBound v T q Q x M) (hx : ∀ n, x n ≤ y n) (e : ∀ᶠ n in Q.U, M n = M₁ n) : LinearExpansionBound v T q Q y M₁ := fun Ω S j hj =>
  (h S j hj).weaken ((S.base e).mono fun _ e => ⟨by grw [hx], by rw [e]⟩)

theorem le (h : LinearExpansionBound v T q Q x M) (hx : ∀ n, x n ≤ y n) : LinearExpansionBound v T q Q y M := h.weaken hx (by simp)

theorem smul (h : LinearExpansionBound v T q Q x M) (a : ℝ) : LinearExpansionBound v T q Q (fun n => x n - a) fun n => (single a 1 : Pol K) • M n := fun Ω S j hj =>
  ((h S j hj).smul (fun ω => j ω * a) 0 1 (by simp [HasLogSizeLe])).weaken <| .of_forall fun ω =>
    ⟨by simp; linarith, Matrix.ext fun _ _ => by simp [power, Finset.prod_mul_distrib]⟩

variable [Low Q A]

variable (A) in
theorem one [∀ n, DecidableEq (A n)] [∀ n, Nonempty (A n)] : LinearExpansionBound v T q Q (fun n => log (card (A n))) fun n => (1 : Arr (A n) ι (A n) ι (Pol K)) :=
  fun _ _ _ _ => Expands.one.weaken (.of_forall fun _ => ⟨le_rfl, (power_one _).symm⟩)

variable [Low Q A'] [Low Q C] [Low Q C']

protected theorem pull (h : LinearExpansionBound v T q Q x M) (e : ∀ n, ∃ P P' f f', M' n = pull P P' f id f' id (M n)) : LinearExpansionBound v T q Q x M' := by
  refine fun Ω S j hj => (h S j hj).pull fun ω => ⟨le_rfl, ?_⟩
  obtain ⟨P, P', f, f', e⟩ := e (S.n ω)
  refine ⟨fun a => ∀ t, P (a t), fun a => ∀ t, P' (a t), (f ∘ ·), (f' ∘ ·), Matrix.ext fun _ _ => ?_⟩
  simp only [e, power, pull, Matrix.of_apply, Finset.prod_ite_zero]
  congr 1; simp [forall_and]

protected theorem zero (h : ∀ n, M n = 0) : LinearExpansionBound v T q Q x M := fun Ω S j hj =>
  have k : LinearExpansionBound v T q Q _ M := (one fun _ => Unit).pull fun n => ⟨⊥, ⊥, 0, 0, Matrix.ext (by simp [h, pull])⟩
  ((k S j hj).smul (fun ω => -(x (S.n ω) * j ω)) 0 1 (by simp [HasLogSizeLe])).weaken <| .of_forall fun ω =>
    ⟨by simp, Matrix.ext fun _ _ => by by_cases e : j ω = 0 <;> simp [power, h, e, ← AddMonoidAlgebra.one_def]⟩

theorem graded (h : LinearExpansionBound v T q Q x M) (w : L → ℕ) (d : ∀ n, A n → L) (d' : ∀ n, A' n → ℕ) (h0 : ∀ n i j, M n i j ≠ 0 → d' n i.1 ≤ w (d n j.1))
    (hM : ∀ n i j, M₁ n i j = if d' n i.1 = w (d n j.1) then M n i j else 0) : LinearExpansionBound v T q Q x M₁ := by
  intro Ω S j hj
  let s ω := Finset.univ.image fun a : Fin (j ω) → L => ∑ t, w (a t)
  have l := hj.over s
  refine .sum s (V := fun p => pull (fun a => ∑ t, w (d _ (a t)) = p.2) (fun a => ∑ t, d' _ (a t) = p.2) id id id id (power (j p.1) (M (S.n p.1))))
    ((h _ _ l).pull fun p => ⟨le_rfl, _, _, _, _, rfl⟩) (.of_le hj (fun _ => card L) fun _ => card_sums_le _ _) fun ω a b => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∑ t, w (d _ (b.1 t)))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  simp only [power, pull, Matrix.of_apply, hM, Finset.prod_ite_zero, id, and_true]
  by_cases h1 : ∏ t, M _ (a.1 t, a.2 t) (b.1 t, b.2 t) = 0
  · simp [h1]
  · simp only [Finset.sum_eq_sum_iff_of_le fun t ht => h0 _ _ _ (Finset.prod_ne_zero_iff.1 h1 t ht)]
    congr

theorem inflate (h : LinearExpansionBound v T q Q x M) (w : L → ℕ+) (d : ∀ n, A n → L) (d' : ∀ n, A' n → L) (f : ∀ n, C n → A n) (f' : ∀ n, C' n → A' n)
    (c : ∀ n, C n → ℕ) (c' : ∀ n, C' n → ℕ) (h0 : ∀ n i j, M n i j ≠ 0 → d' n i.1 = d n j.1)
    (hc : ∀ n a, c n a < w (d n (f n a))) (hc' : ∀ n a, c' n a < w (d' n (f' n a)))
    (hM : ∀ n i j, M' n i j = if c' n i.1 = c n j.1 then single (log (w (d n (f n j.1)) : ℕ)) 1 * M n (f' n i.1, i.2) (f n j.1, j.2) else 0) :
    LinearExpansionBound v T q Q x M' := by
  intro Ω S j hj
  choose enc dec h1 _ using @exists_code
  obtain ⟨B, hB⟩ := Finite.exists_le fun l => (w l : ℕ)
  let s ω := prods w (j ω)
  have l := hj.over s
  have key := (h _ _ l).sum_pull (C := C) (C' := C') (y := fun p => x (S.n p.1) * j p.1 + log (p.2 : ℕ))
    (M' := fun p => ∑ u : Fin p.2, pull (fun a => ∏ t, w (d _ (f _ (a t))) = p.2 ∧ u = enc (fun t => w (d _ (f _ (a t)))) (c _ ∘ a))
      (fun a => u = enc (fun t => w (d' _ (f' _ (a t)))) (c' _ ∘ a)) (f _ ∘ ·) id (f' _ ∘ ·) id (power (j p.1) (M (S.n p.1)))) B <|
    S.ev_over.2 <| .of_forall fun ω => Finset.forall_mem_image.2 fun a _ =>
      ⟨∏ t, w (a t), by simpa using Finset.prod_le_pow_card .univ (fun t => (w (a t) : ℕ)) B fun _ _ => hB _, le_rfl, _, _, _, _, rfl⟩
  refine .sum s ((key.smul (fun p => log (p.2 : ℕ)) 0 1 (by simp [HasLogSizeLe])).le (by simp)) (.of_le hj (fun _ => card L) fun _ => card_prods_le _ _) fun ω a b => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∏ t, w (d _ (f _ (b.1 t))))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, Matrix.sum_apply, hu.symm]).symm
  obtain ⟨b1, b2⟩ := h1 (fun t => w (d _ (f _ (b.1 t)))) (c _ ∘ b.1) fun t => hc _ _
  rw [Matrix.smul_apply, Matrix.sum_apply, Fintype.sum_eq_single ⟨_, b1.trans_eq (by simp)⟩ fun u hu => by simp [pull, Fin.val_ne_of_ne hu]]
  simp only [power, pull, Matrix.of_apply, hM, Finset.prod_ite_zero, Finset.prod_mul_distrib, Function.comp_apply, id]
  by_cases h2 : ∏ t, M _ (f' _ (a.1 t), a.2 t) (f _ (b.1 t), b.2 t) = 0
  · simp [h2]
  have e t : d' _ (f' _ (a.1 t)) = d _ (f _ (b.1 t)) := h0 _ _ _ (Finset.prod_ne_zero_iff.1 h2 t (by simp))
  obtain ⟨-, a2⟩ := h1 (fun t => w (d _ (f _ (b.1 t)))) (c' _ ∘ a.1) fun t => e t ▸ hc' _ _
  have e' : enc (fun t => w (d _ (f _ (b.1 t)))) (c _ ∘ b.1) = enc (fun t => w (d _ (f _ (b.1 t)))) (c' _ ∘ a.1) ↔ ∀ t, c' _ (a.1 t) = c _ (b.1 t) :=
    ⟨fun h => congrFun (a2.symm.trans (h ▸ b2)), fun h => congrArg _ (funext h).symm⟩
  simp [e, e', Real.log_prod]

variable [CharZero K]

theorem left (h : LinearExpansionBound v T q Q x M) {f : ∀ n, Arr (A' n) ι (C' n) ι (Pol K)} (y : ℝ) (hδ : 0 < δ) (hE : ∀ n i j, (f n i j).coeff.support ⊆ E)
    (hf : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ i j, HasCoefficientBound v (Q.κ n) 1 (y + δ) (f n i j)) : LinearExpansionBound v T q Q (fun n => x n + (y + δ)) fun n => f n * M n := by
  intro Ω S j hj
  have l := hj.over fun ω => values (fun g : _ × _ => f (S.n ω) g.1 g.2) 0 (j ω)
  refine .le (.by_values (x := fun ω => x (S.n ω) * j ω) (y := y) (fun n (g : _ × _) => f n g.1 g.2) (fun _ => 0)
    (V := fun p => wrap (fun (_ : Unit) a b => (power _ (f _) a b, 0) = p.2) (fun _ (_ : Unit) => Eq) (fun _ => 1) (power (j p.1) (M (S.n p.1))))
    ((h _ _ l).wrap 1 (S.ev_over.2 <| .of_forall fun ω p m => ⟨Unit, Unit, _, ⟨()⟩, _, _, _, fun _ => 1, 0, ?_, ?_, by simp, fun _ => bdd_one (by simp), ?_, rfl, fun _ _ _ _ _ => .one⟩))
    (fun _ _ => hE _ _ _) (fun δ hδ => (hf δ hδ).mono fun _ h _ => by simpa using h _ _) hδ fun _ => power_left _ _ _) fun _ => by linarith
  all_goals obtain ⟨g, rfl⟩ := mem_values.1 m; simp

theorem right (h : LinearExpansionBound v T q Q x M) {f : ∀ n, Arr (C n) ι (A n) ι (Pol K)} (w : L → Matrix ι ι ℤ) (l : L → ℕ) (hw : ∀ u, T.Word (w u) (l u))
    (α : ∀ n, L × A n × C n → Pol K) (hδ : 0 < δ) (hE : ∀ n g, (α n g).coeff.support ⊆ E)
    (hα : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ g, HasCoefficientBound v (Q.κ n) 1 (0 - q * l g.1 + δ) (α n g)) (hf : ∀ n i j, f n i j = ∑ u, α n (u, i.1, j.1) * w u i.2 j.2) :
    LinearExpansionBound v T q Q (fun n => x n + δ) fun n => M n * f n := by
  intro Ω S j hj
  obtain ⟨B, b1, b2, b3⟩ := ((eventually_ge_atTop (card L + 1)).and <| (eventually_all.2 fun u => eventually_ge_atTop (2 ^ l u)).and <|
    eventually_all.2 fun u : L × ι × ι => eventually_ge_atTop (w u.1 u.2.1 u.2.2).natAbs).exists
  have o := hj.over fun ω => values (α (S.n ω)) (l ·.1) (j ω)
  suffices k : Expands v T q (S.over fun ω => values (α (S.n ω)) (l ·.1) (j ω)) (j ·.1) (fun p => x (S.n p.1) * j p.1 + q * p.2.2) C A' fun p =>
      wrap (fun _ : Unit => Eq) (fun _ (u : Fin (j p.1) → L) a c => (∏ t, α (S.n p.1) (u t, a t, c t), ∑ t, l (u t)) = p.2)
        (fun u => Letters.tensor (w ∘ u)) (power (j p.1) (M (S.n p.1))) by
    refine (Expands.by_values (x := fun ω => x (S.n ω) * j ω) α (fun _ g => l g.1) k hE hα hδ fun ω a b => ?_).le fun _ => by linarith
    exact power_right (hf _) l _ _ a b
  refine (h _ _ o).wrap B (S.ev_over.2 (.of_forall fun ω p m => ?_))
  refine ⟨Unit, Fin (j ω) → L, inferInstance, ⟨()⟩, inferInstance, fun _ => Eq, fun _ u a c => (∏ t, α (S.n ω) (u t, a t, c t), ∑ t, l (u t)) = p,
    fun u => Letters.tensor (w ∘ u), p.2, ?_, ?_, ?_, fun u a b => ?_, ?_, rfl, ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · simp; gcongr; omega
  · obtain ⟨g, rfl⟩ := mem_values.1 m
    simpa [Finset.prod_pow_eq_pow_sum] using Finset.prod_le_pow_card .univ (fun t => 2 ^ l (g t).1) B fun _ _ => b2 _
  · have := Finset.prod_le_pow_card .univ _ B fun t _ => b3 (u t, a t, b t)
    rify at this; simpa [Finset.abs_prod] using this
  · simp
  · exact fun _ u _ _ e => ⟨_, _, fun t => hw (u t), (congrArg Prod.snd e).le, rfl⟩

theorem add {a b : ℝ} (h : LinearExpansionBound v T q Q (fun n => x n + a) M) (h' : LinearExpansionBound v T q Q (fun n => x n + b) M₁) :
    LinearExpansionBound v T q Q (fun n => x n + log (exp a + exp b)) fun n => M n + M₁ n := by
  intro Ω S j hj
  let s ω := Finset.range (j ω + 1)
  have hs : ∀ᶠ p in (S.over s).F, p.2 ≤ j p.1 := S.ev_over.2 (by simp [s])
  have l0 := hj.over s
  have l1 : Linear (S.over s) fun p => p.2 := l0.of_le 1 (by simpa using hs)
  have l2 : Linear (S.over s) fun p => j p.1 - p.2 := l0.of_le 1 (by simp)
  refine .sum s (Expands.shuffle (j := fun p => j p.1) (z := fun p => (x (S.n p.1) + log (exp a + exp b)) * j p.1)
    (M := fun p => .of fun i k => ∑ P : {P : Finset (Fin (j p.1)) // P.card = p.2},
      (∏ t ∈ P.1, M (S.n p.1) (i.1 t, i.2 t) (k.1 t, k.2 t)) * ∏ t ∈ P.1ᶜ, M₁ (S.n p.1) (i.1 t, i.2 t) (k.1 t, k.2 t))
    (h _ _ l1) (h' _ _ l2) (hs.mono fun p hp => ?_)) (.of_le hj 1 (by simp [s])) fun ω _ _ => ?_
  · have c0 := Nat.choose_pos hp
    choose e k using fun P : {P : Finset (Fin (j p.1)) // P.card = p.2} => exists_sort (K := K) P.1 P.2
    refine ⟨{P : Finset (Fin (j p.1)) // P.card = p.2}, inferInstance, Fintype.card_pos_iff.1 (by simpa), e, by simpa using Nat.choose_le_two_pow _ _, ?_, fun _ _ => ?_⟩
    · have : log (exp a ^ p.2 * exp b ^ (j p.1 - p.2) * (j p.1).choose p.2) ≤ log ((exp a + exp b) ^ j p.1) := by
        refine Real.log_le_log (by positivity) ?_
        rw [add_pow]
        exact Finset.single_le_sum (f := fun m => exp a ^ m * exp b ^ (j p.1 - m) * (j p.1).choose m) (fun _ _ => by positivity) (by simpa)
      simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_exp, Nat.cast_sub hp, Fintype.card_finset_len, Fintype.card_fin] at this ⊢
      linarith
    · simp only [power, Matrix.of_apply, deal_apply, k]
  · simp only [power, Matrix.of_apply, Matrix.add_apply, Fintype.prod_add]
    rw [← Finset.sum_fiberwise_of_maps_to (t := s ω) (g := Finset.card) fun P _ => by simpa [s] using card_finset_fin_le P]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_subtype _ (by simp) _

theorem found [Nonempty ι] (h : LinearExpansionBound v T q Q x M) {Z : ℕ} (hZ : T.mass ≤ Z) (Z0 : 0 < Z) (hq : 0 ≤ q) :
    HasComplexityLe Q v 1 q 0 (fun n => x n + (log (card ι) + q * log Z)) M := fun _ S j hj =>
  ((h S j hj).built hZ Z0 hq).le (.of_forall fun _ => by linarith) fun _ => rfl

end LinearExpansionBound
end Maass.HardSubspace₂.MatrixWeightRulesCost
