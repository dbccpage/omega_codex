import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.Main

namespace SteinbergForms.Factor.Koszul

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Filter
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H ι : Type} [Leaf P] {a b : P → ℝ≥0} {𝕜 : Coef}

theorem height_entry [Fintype ι] (z : ι → P) (i) : height (z i) ≤ height z := (height_pi_le.1 le_rfl).2 i

theorem height_le_prod [Fintype ι] (z : ι → P) : height z ≤ ∏ i, height (z i) :=
  height_pi_le.2 ⟨Finset.one_le_prod (by simp), fun i => Finset.single_le_prod (f := fun i => height (z i)) (by simp) (Finset.mem_univ i)⟩

def Moderate (a : P → ℝ≥0) : Prop := ∃ n, ∀ z, a z ≤ (ℓ * height z) ^ n

namespace Moderate

theorem mono (h : Moderate a) (l : ∀ z, b z ≤ a z) : Moderate b := h.imp fun _ h z => (l z).trans (h z)

theorem eventually (h : Moderate a) : ∀ᶠ n in atTop, ∀ z, a z ≤ (ℓ * height z) ^ n :=
  let ⟨n, h⟩ := h; (eventually_ge_atTop n).mono fun _ l z => (h z).trans (pow_le_pow_right₀ (one_le_ell_height z) l)

theorem const (c : ℝ≥0) : Moderate fun _ : P => c :=
  (pow_unbounded_of_one_lt c one_lt_ell).imp fun n h z => by grw [← one_le_height z]; simpa using h.le

protected theorem height : Moderate (height (P := P)) := ⟨1, fun z => by simpa using one_lt_ell.le⟩

theorem mul : Moderate a → Moderate b → Moderate fun z => a z * b z :=
  fun ⟨n, h⟩ ⟨m, k⟩ => ⟨n + m, fun z => (mul_le_mul' (h z) (k z)).trans (pow_add ..).ge⟩

theorem pow (h : Moderate a) (k : ℕ) : Moderate fun z => a z ^ k :=
  let ⟨n, h⟩ := h; ⟨n * k, fun z => (pow_le_pow_left' (h z) k).trans (pow_mul ..).ge⟩

theorem sup (h : Moderate a) (k : Moderate b) : Moderate fun z => a z ⊔ b z :=
  (h.eventually.and k.eventually).exists.imp fun _ h z => sup_le (h.1 z) (h.2 z)

theorem nnnorm {f : P → Cl} (h : IsFn 𝕜 f) : Moderate (‖f ·‖₊) := by
  obtain ⟨n, h⟩ := h.exists_bound
  refine ⟨2 * n, fun z => ?_⟩
  obtain ⟨R, a, b⟩ := exists_nat_pow_near (one_le_height z) one_lt_ell
  dsimp only; grw [h _ z (mem_region_iff_height.2 b.le), ← a, ← pow_succ', ← pow_mul]
  exact pow_le_pow_right₀ one_lt_ell.le (by nlinarith)

theorem pi [Fintype ι] {f : P → ι → Cl} (h : ∀ i, IsFn 𝕜 (f · i)) : Moderate (‖f ·‖₊) :=
  (eventually_all.2 fun i => (nnnorm (h i)).eventually).exists.imp fun _ h z => pi_nnnorm_le_iff.2 (h · z)

end Moderate

variable [TopologicalSpace H] [MeasureSpace H] {μ ρ τ : σ → H → P → ℝ≥0} {L : Cuts K P H} {Y : Set P} {u : ℤ} {n : σ → ℕ}

theorem Moderate.poly (h : Moderate a) (c : IsCount n) : Poly fun i (_ : H) z => a z ^ n i := let ⟨m, h⟩ := h; .power c m h

theorem Poly.pow (h : Poly μ) (n : ℕ) : Poly (μ ^ n) := by simpa [Pi.pow_def] using Poly.prod (.range n) fun _ => h

theorem polys_mono (h : Poly μ) (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ μ i g z * τ i g z) : polys L ρ ≤ polys L τ :=
  fun _ ⟨_, a, b⟩ => ⟨_, a.mul h, le_congr b (l.mono fun _ l g z => (mul_le_mul_right (l g z) _).trans (mul_assoc ..).ge)⟩

theorem Tame.majorant (h : Tame Y u τ) (o : ∀ z, 1 ≤ a z) (k : ℕ) (l : ∀ z ∉ Y, ℓ * height z ≤ a z ^ k) :
    ∃ n : σ → ℕ, IsCount n ∧ ∀ᶠ i in σ.𝒰, ∀ g z, τ i g z ≤ size u i * a z ^ n i := by
  obtain ⟨n, b⟩ := ((Poly.size (-u)).mul h.1).out
  refine ⟨fun i => k * (n * σ.N i), by ordinary, (b.and h.2).mono fun i ⟨b, c⟩ g z => ?_⟩
  by_cases m : z ∈ Y; · exact le_mul_of_le_of_one_le (c g z m) (one_le_pow₀ (o z))
  grw [pow_mul, ← l z m, ← b g z]; simp [size_neg]

end SteinbergForms.Factor.Koszul
