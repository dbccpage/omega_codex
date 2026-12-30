import Gln.GaussianModel.SteinbergForms.Theta.Adic.ModerateSeries

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology Maass SteinbergRankThree SteinbergRankThree.Half Matrix MvPowerSeries Abelian
open Finsupp (weight)

variable [SteinbergRankThree.Datum] (num : Qbar →+* Cl) {σ : Scale} {κ κ' μ μ' ρ ρ' : σ → Type} {ι ι' : Type} (ω : ι → ℝ) {ν ν' η : ℝ}

open Classical in
def jetRows (ν : ℝ) (f : ∀ i, κ i → MvPowerSeries ι Qbar) (i : σ) : Matrix (ι →₀ ℕ) (κ i) Cl :=
  .of fun d u => if weight ω d < ν * σ.N i then num (coeff d (f i u)) else 0

def rowSpan {m n : Type} [Fintype n] (P : Matrix m n Cl) (t : ℝ) : AddSubgroup (n → Qbar) where
  carrier := {v | ∀ x, ∀ ε > 0, (∀ r, ‖(P *ᵥ x) r‖ ≤ ε) → ‖∑ u, num (v u) * x u‖ ≤ Real.exp t * ε}
  zero_mem' _ _ _ _ := by simp; positivity
  add_mem' a b x ε p l := by
    simpa only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a x ε p l) (b x ε p l))
  neg_mem' := by simp

variable [∀ i, Fintype (κ i)]

def JetRowControl (P : ∀ i, Matrix (ρ i) (κ i) Cl) (ν : ℝ) (f : ∀ i, μ i → κ i → MvPowerSeries ι Qbar) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ j d, weight ω d < ν * σ.N i → (fun u => coeff d (f i j u)) ∈ rowSpan num (P i) (C * σ.N i)

theorem leads_self₂ (ν) (f : ∀ i, κ i → MvPowerSeries ι Qbar) (μ : σ → Type := fun _ => Unit) : JetRowControl num ω (jetRows num ω ν f) ν fun i (_ : μ i) => f i :=
  ⟨0, .of_forall fun i _ d l x ε _ h => by simpa [jetRows, mulVec, dotProduct, l] using h d⟩

variable {num ω}

theorem mul_mem_rowSpan {m n : Type} [Fintype n] {P : Matrix m n Cl} {s t : ℝ} {v c} (h : v ∈ rowSpan num P t) (l : ‖num c‖ ≤ Real.exp (s - t)) :
    (fun u => c * v u) ∈ rowSpan num P s := fun x ε p k => by
  simp only [map_mul, mul_assoc, ← Finset.mul_sum]
  grw [norm_mul, l, h x ε p k, ← mul_assoc, ← Real.exp_add, sub_add_cancel]

theorem sum_mem_rowSpan {m n α : Type} [Fintype n] {P : Matrix m n Cl} {t : ℝ} {s : Finset α} {v : α → n → Qbar} (h : ∀ a ∈ s, v a ∈ rowSpan num P t) :
    (fun u => ∑ a ∈ s, v a u) ∈ rowSpan num P t := Finset.sum_fn s v ▸ sum_mem h

theorem jetRows_mul {f : ∀ i, κ i → MvPowerSeries ι Qbar} {g : ∀ i, κ' i → MvPowerSeries ι Qbar} {i} {T : Matrix (κ i) (κ' i) Qbar}
    (h : ∀ v, g i v = ∑ u, T u v • f i u) : jetRows num ω ν g i = jetRows num ω ν f i * T.map num := by
  ext d v; by_cases l : weight ω d < ν * σ.N i <;> simp [jetRows, mul_apply, l, h, mul_comm (num (T _ _))]

namespace JetRowControl
variable {P : ∀ i, Matrix (ρ i) (κ i) Cl} {f : ∀ i, μ i → κ i → MvPowerSeries ι Qbar}

theorem rows (h : JetRowControl num ω P ν f) {Q : ∀ i, Matrix (ρ' i) (κ i) Cl}
    (k : ∀ᶠ i in σ.𝒰, ∀ r, ∃ j d, ∀ u, Q i r u = if weight ω d < ν * σ.N i then num (coeff d (f i j u)) else 0) : Controls P Q := h.imp fun C h => by
  filter_upwards [h, k] with i h k x ε p l r
  obtain ⟨j, d, e⟩ := k r
  simp only [mulVec, dotProduct, e]; split
  · exact h j d ‹_› x ε p l
  · simp; positivity

theorem controls {f : ∀ i, κ i → MvPowerSeries ι Qbar} (h : JetRowControl num ω P ν fun i (_ : Unit) => f i) : Controls P (jetRows num ω ν f) :=
  h.rows (.of_forall fun _ d => ⟨(), d, fun _ => by simp [jetRows]⟩)

theorem mono (h : JetRowControl num ω P ν f) (l : ν' ≤ ν) : JetRowControl num ω P ν' f := h.imp fun _ h => h.mono fun _ h j d k => h j d (by grw [← l]; exact k)

theorem of_sums {ω' : ι' → ℝ} {g : ∀ i, μ' i → κ i → MvPowerSeries ι' Qbar} (h : JetRowControl num ω P ν f)
    (k : ∀ᶠ i in σ.𝒰, ∀ S : AddSubgroup (κ i → Qbar), (∀ j d, weight ω d < ν * σ.N i → (fun u => coeff d (f i j u)) ∈ S) →
      ∀ j d, weight ω' d < ν' * σ.N i → (fun u => coeff d (g i j u)) ∈ S) : JetRowControl num ω' P ν' g :=
  h.imp fun _ h => by filter_upwards [h, k] with i h k using k _ h

theorem comp (h : JetRowControl num ω P ν f) (e : ∀ i, μ' i → μ i) : JetRowControl num ω P ν fun i j => f i (e i j) := h.of_sums (.of_forall fun _ _ h _ => h _)

theorem congr {g} (h : JetRowControl num ω P ν f) (e : ∀ᶠ i in σ.𝒰, ∀ j u, f i j u = g i j u) : JetRowControl num ω P ν (μ := μ) g := h.of_sums (e.mono fun _ e => by simp [e])

theorem sum (h : JetRowControl num ω P ν f) {α : σ → Type} (s : ∀ i, μ' i → Finset (α i)) (e : ∀ i, μ' i → α i → μ i) : JetRowControl num ω P ν fun i j u => ∑ a ∈ s i j, f i (e i j a) u :=
  h.imp fun _ h => h.mono fun _ h j d l => by simp only [map_sum]; exact sum_mem_rowSpan fun _ _ => h _ d l

end JetRowControl

variable [Fintype ι] [Fintype ι'] (p : ∀ i, 0 < ω i)
include p

omit [∀ i, Fintype (κ i)] in
theorem Mild.exists_disc {f : ∀ i, κ i → MvPowerSeries ι Qbar} (h : Mild num f) (ν : ℝ) :
    ∃ (𝕜 : Coef) (C : ℝ), ∀ᶠ i in σ.𝒰, ∀ u d, weight ω d < ν * σ.N i → coeff d (f i u) ∈ disc num 𝕜 (C * σ.N i) := by
  obtain ⟨B, h⟩ := h.exists
  obtain ⟨C, z, c⟩ := exists_degree_le p
  exact ⟨B.1, B.2 + C * ν * B.2, h.mono fun i h u d l => disc_mono (h u d) (by grw [weight_const, c, l]; linarith)⟩

omit [∀ i, Fintype (κ i)] in
theorem finite_jetRows (ν) (f : ∀ i, κ i → MvPowerSeries ι Qbar) (i) : (Set.range (jetRows num ω ν f i)).Finite :=
  (((finite_weight_lt p (ν * σ.N i)).image (jetRows num ω ν f i)).insert 0).subset <| Set.range_subset_iff.2 fun d => by
    by_cases l : weight ω d < ν * σ.N i; exacts [.inr ⟨d, l, rfl⟩, .inl (funext fun _ => by simp [jetRows, l])]

theorem Mild.isRows {f : ∀ i, κ i → MvPowerSeries ι Qbar} (h : Mild num f) (ν : ℝ) : IsRows (jetRows num ω ν f) := by
  obtain ⟨𝕜, C, h⟩ := h.exists_disc p ν
  refine isRows_of_finite ⟨⟨C, h.mono fun i h d u => ?_⟩, 𝕜, h.mono fun i h d u => ?_⟩ (finite_jetRows p ν f)
  · dsimp [jetRows]; split; exacts [(h u d ‹_›).2, by simp [Real.exp_nonneg]]
  · dsimp [jetRows]; split; exacts [(h u d ‹_›).1, zero_mem _]

namespace JetRowControl
variable {P : ∀ i, Matrix (ρ i) (κ i) Cl} {f : ∀ i, μ i → κ i → MvPowerSeries ι Qbar} {g : ∀ i, μ i → MvPowerSeries ι Qbar}

theorem mul_above (h : JetRowControl num ω P ν f) (m : Mild num g) (a : ∀ᶠ i in σ.𝒰, ∀ j, g i j ∈ above ω (η * σ.N i)) : JetRowControl num ω P (ν + η) fun i j u => g i j * f i j u := by
  classical
  obtain ⟨C, h⟩ := h
  obtain ⟨𝕜, D, m⟩ := m.exists_disc p (ν + η)
  refine ⟨C + D, ?_⟩
  filter_upwards [h, m, a] with i h m a j d l
  simp only [coeff_mul]
  refine sum_mem_rowSpan fun e k => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 k, map_add] at l
  obtain z | z := lt_or_ge (weight ω e.1) (η * σ.N i)
  · simp only [a j _ z, zero_mul]; exact zero_mem _
  exact mul_mem_rowSpan (h j _ (by linarith)) (disc_mono (m j _ (by linarith [weight_nonneg p e.2])) (by linarith)).2

theorem mul (h : JetRowControl num ω P ν f) (m : Mild num g) : JetRowControl num ω P ν fun i j u => g i j * f i j u :=
  (h.mul_above (η := 0) p m (by simp [mem_above_zero p])).mono (by simp)

theorem pull {ω' : ι' → ℝ} {f : ∀ i, μ i → κ i → MvPowerSeries ι' Qbar} (h : JetRowControl num ω' P ν' f) {x : Germ ι ι' Qbar} (c : ∀ i, Converges num (x i))
    (a : ∀ n > (0 : ℝ), ∀ f ∈ above ω' (ν' * n), x.pull f ∈ above ω (ν * n)) : JetRowControl num ω P ν fun i j u => x.pull (f i j u) := by
  classical
  obtain ⟨C, h⟩ := h
  obtain ⟨B, b⟩ := (eventually_mono c 0).exists
  obtain ⟨𝕜, D, m⟩ := (Mild.of (num := num) (f := fun _ : σ => x.mono) (𝕜 := B.1) (ρ := fun _ => B.2) 0 (by simpa using b)).exists_disc p ν
  refine ⟨C + D, ?_⟩
  filter_upwards [h, m] with i h m j d l
  simp only [x.coeff_pull, mul_comm (coeff _ (f i j _))]
  refine sum_mem_rowSpan fun e _ => ?_
  obtain z | z := lt_or_ge (weight ω' e) (ν' * σ.N i)
  · exact mul_mem_rowSpan (h j _ z) (disc_mono (m e d l) (by linarith)).2
  have := a _ (mod_cast σ.N_pos i) (monomial e 1) (fun d l => coeff_monomial_ne (by rintro rfl; linarith) _) d l
  rw [x.pull_eq, subst_monomial x.hasSubst, map_one, one_mul] at this
  simp only [Germ.mono, this, zero_mul]; exact zero_mem _

end SteinbergForms.Theta.JetRowControl
