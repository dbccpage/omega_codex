import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.PrimewiseBarycentre
import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.DigitsAndCarries
import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.CombMarkings
import Gln.Reciprocity.FontaineMazur.Fibres.PrimesInShortIntervals
import Gln.Reciprocity.FontaineMazur.Registers.Main

noncomputable section

open Finset Filter Real Discrete FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.Fibres
open FontaineMazurTheory.Traces (weight)
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Tate

variable {J i j p : ℕ} {A : Finset ℕ} {x ε : ℝ}

theorem tooth_subset (h : i < J) : tooth J i ⊆ Set.Icc (-1) 0 := fun _ hu =>
  ⟨le_trans (neg_le_neg (div_le_one_of_le₀ (mod_cast h) J.cast_nonneg)) hu.1,
    hu.2.le.trans (neg_nonpos.2 (by positivity))⟩

theorem le_of_mem_tooth (hi : x ∈ tooth J i) (hj : x ∈ tooth J j) : i ≤ j := by
  by_contra! h
  have : (j + 1 : ℝ) / J ≤ i / J := by gcongr; exact_mod_cast h
  linarith [hi.2, hj.1]

open Classical in
def toothPrimes (J i : ℕ) (x : ℝ) : Finset ℕ :=
  (Primes.between (exp x) (exp (x + 1))).filter fun p => x - log p ∈ tooth J i

def teeth (J : ℕ) (A : Finset ℕ) (x : ℝ) : Finset ℕ := A.biUnion fun i => toothPrimes J i x

theorem mem_toothPrimes (h : i < J) : p ∈ toothPrimes J i x ↔ p.Prime ∧ x - log p ∈ tooth J i := by
  have := @tooth_subset _ _ h (x - log p)
  simp only [toothPrimes, mem_filter, Primes.mem_between_exp]
  grind

theorem mem_teeth (h : A ⊆ range J) : p ∈ teeth J A x ↔ p.Prime ∧ ∃ i ∈ A, x - log p ∈ tooth J i := by
  have (i) (hi : i ∈ A) := mem_toothPrimes (p := p) (x := x) (mem_range.1 (h hi))
  simp only [teeth, mem_biUnion]
  grind

theorem teeth_subset : teeth J A x ⊆ Primes.between (exp x) (exp (x + 1)) :=
  biUnion_subset.2 fun _ _ => by simp [toothPrimes]

theorem of_mem_teeth (h : p ∈ teeth J A x) : p.Prime ∧ x ≤ log p ∧ log p ≤ x + 1 :=
  Primes.mem_between_exp.1 (teeth_subset h)

theorem prime_teeth : ∀ p ∈ teeth J A x, p.Prime := fun _ h => (of_mem_teeth h).1

theorem weight_teeth_le : weight (teeth J A x) ≤ 4 :=
  Primes.sum_weight_le_four (exp_pos x) (by rw [← exp_add, add_comm]; exact teeth_subset)

theorem disjoint_toothPrimes (ne : i ≠ j) : Disjoint (toothPrimes J i x) (toothPrimes J j x) := by
  simp only [Finset.disjoint_left, toothPrimes, mem_filter]
  exact fun p a b => ne ((le_of_mem_tooth a.2 b.2).antisymm (le_of_mem_tooth b.2 a.2))

theorem sum_teeth (f : ℕ → ℝ) : ∑ p ∈ teeth J A x, f p = ∑ i ∈ A, ∑ p ∈ toothPrimes J i x, f p :=
  sum_biUnion fun _ _ _ _ => disjoint_toothPrimes

theorem abs_weight_toothPrimes_sub_le (spread : Spread ε x) (h : i < J) :
    |weight (toothPrimes J i x) - 1 / J| ≤ ε := by
  have h₁ : x ≤ x + i / J := le_add_of_nonneg_right (by positivity)
  have h₂ : x + i / J ≤ x + (i + 1) / J := by gcongr; linarith
  have up := spread.sum_le (s := toothPrimes J i x) h₁ h₂ fun p hp => by
    obtain ⟨hp, a, b⟩ := (mem_toothPrimes h).1 hp
    exact ⟨hp, by linarith, by linarith⟩
  have down := spread.le_sum (s := toothPrimes J i x) h₁ h₂ fun p hp a b =>
    (mem_toothPrimes h).2 ⟨hp, by linarith, by linarith⟩
  rw [add_div] at up down
  rw [weight, abs_le]
  constructor <;> linarith

theorem abs_weight_teeth_sub_le (spread : Spread ε x) (h : A ⊆ range J) : |weight (teeth J A x) - #A / J| ≤ #A * ε := by
  have := (abs_sum_le_sum_abs _ A).trans
    (sum_le_sum fun i hi => abs_weight_toothPrimes_sub_le spread (mem_range.1 (h hi)))
  simpa [weight, sum_teeth, div_eq_mul_inv] using this

theorem eventually_spread_exp : ∀ᶠ l in atTop, ∀ x, 21 * l ≤ x → Spread (exp (-l)) x := by
  obtain ⟨C, pos, h⟩ := exists_spread
  filter_upwards [eventually_ge_atTop (20 * log C)] with l hl x hx
  refine h (exp_pos _) ?_
  rw [← exp_log pos, ← exp_sub, ← exp_nat_mul, exp_le_exp]
  push_cast
  linarith

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] (P : PrimeDepths Λ) (t : ℝ) (s : Finset ℕ)
  {Ω B V : Type} [Finite Ω] [Nonempty Ω] [Finite B] [Nonempty B] [AddCommGroup V] [Finite V]

def pointPool (z : ℕ → Point G Ω) : Point G Ω := (exp t)⁻¹.toNNReal • Point.gradient (apart_pool P t s) z

theorem filt_pointPool (z : ℕ → Point G Ω) : (pointPool P t s z).filt = pool P t s fun p => (z p).filt := rfl

theorem relabel_pointPool (e : Ω ≃ B) (z : ℕ → Point G Ω) :
    relabel e (pointPool P t s z) = pointPool P t s fun p => relabel e (z p) :=
  Point.ext (by simp only [filt_relabel, filt_pointPool, Ground.perm_filt, perm_pool])

theorem smul_pointSum (c : ℝ≥0) (x : Point G Ω) (y : Point G B) : c • Point.sum x y = .sum (c • x) (c • y) :=
  G.points.smul_sum c x y

theorem sum_pointPool (z : ℕ → Point G Ω) (z' : ℕ → Point G B) :
    Point.sum (pointPool P t s z) (pointPool P t s z') = pointPool P t s fun p => .sum (z p) (z' p) := by
  simp only [pointPool, gradient_sum, smul_pointSum]

variable {s} in
theorem dist_pointPool_le (hs : ∀ p ∈ s, p.Prime) {z z' : ℕ → Point G Ω} (le : ∀ p ∈ s, dist (z p) (z' p) ≤ ε) :
    dist (pointPool P t s z) (pointPool P t s z') ≤ weight s * ε :=
  dist_pool_le P t hs (z := fun p => (z p).filt) (z' := fun p => (z' p).filt) le

def comb (w : ℕ) (u : Point G V) (J : ℕ) (A : Finset ℕ) (β x : ℝ) : Point G V :=
  pointPool P (β + x) (teeth J A x) fun p => times (p ^ w) u

theorem norm_comb_le (w : ℕ) (u : Point G V) (β : ℝ) : ‖comb P w u J A β x‖ ≤ weight (teeth J A x) * ‖u‖ :=
  norm_pool_le P _ prime_teeth (z := fun p => (times (p ^ w) u).filt) (by simp)

theorem norm_comb_le_four (w : ℕ) (u : Point G V) (β : ℝ) : ‖comb P w u J A β x‖ ≤ 4 * ‖u‖ :=
  (norm_comb_le ..).trans (mul_le_mul_of_nonneg_right weight_teeth_le (EuclideanCone.norm_nonneg _))

theorem htLE_of_isMark {u : Point G Ω} (h : G.points.IsMark u) : HtLE u.filt 0 := by
  obtain ⟨z, e⟩ := exists_eq_point_of_isMark h
  exact e ▸ htLE_point z

structure Bounds (k : ℕ) (γ : ℝ) : Prop where
  pos : 0 < k
  two_le : 2 ≤ γ
  log_le : 2 * log k ≤ γ
  prime_le : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ γ

theorem Bounds.mono {k : ℕ} {γ γ' : ℝ} (h : Bounds k γ) (le : γ ≤ γ') : Bounds k γ' :=
  ⟨h.pos, h.two_le.trans le, h.log_le.trans le, fun p a b => (h.prime_le p a b).trans le⟩

theorem Bounds.coprime {k : ℕ} {l : ℝ} (h : Bounds k (exp l)) (hp : p.Prime) (lt : l < log p) : p.Coprime k :=
  hp.coprime_iff_not_dvd.2 fun d => lt.not_ge ((log_le_iff_le_exp (mod_cast hp.pos)).2 (h.prime_le p hp d))

structure Fits (k : ℕ) (l : ℝ) (u : Point G V) (J : ℕ) (A : Finset ℕ) : Prop where
  bounds : Bounds k (exp l)
  killed : ∀ v : V, k • v = 0
  isMark : G.points.IsMark u
  norm_le : ‖u‖ ≤ exp l
  teeth_le : J ≤ exp l
  subset : A ⊆ range J

structure IsComb (ℓ k w : ℕ) (loss : ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ) (C l β : ℝ) (η : ℝ → Point G V) :
    Prop where
  close : ∀ {x γ δ : ℝ} {p : ℕ}, Bounds k γ → γ ≤ exp l → C * l ≤ x → p.Prime → p.Coprime k → 0 ≤ δ →
    δ * (C * (γ + l)) ≤ exp (β + x) → Close (δ • P p) (exp (-l)) (η (x + log p)).filt (times (p ^ w) (η x)).filt
  norm_le : ∀ {x x' : ℝ}, C * l ≤ x → C * l ≤ x' → ‖η x‖ ≤ ‖η x'‖ + exp (-l)
  loss_le : ℓ ∣ k → ∀ {x δ : ℝ} {y : Point G V}, C * l ≤ x → exp (β + x - l) ≤ δ → δ ≤ exp (β + x) →
    (∀ p : ℕ, p.Prime → p.Coprime k → log p ≤ C * x →
      Close (δ • P p) (exp (-(C * l))) (η (x + log p)).filt (times (p ^ w) (η x)).filt) →
    dist y (η x) ≤ exp (-(C * l)) →
    loss (δ.toNNReal • fun κ => (times (κ.1.val ^ w) y).filt) ≤ δ ^ 2 * exp (-l)

def HasCombs (ℓ : ℕ) (loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ) (C l : ℝ) : Prop :=
  ∀ ⦃V : Type⦄ [AddCommGroup V] [Finite V] ⦃k J : ℕ⦄ ⦃u : Point G V⦄ ⦃A : Finset ℕ⦄, Fits k l u J A →
    ∀ w β, IsComb P ℓ k w (loss k) C l β (comb P w u J A β)

end FontaineMazurTheory.DeRham.Tate
