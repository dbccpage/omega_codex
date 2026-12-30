import Gln.Reciprocity.FontaineMazur.Automorphy.Adeles
import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs

noncomputable section

open NumberField Filter Topology Real
open scoped Classical

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k k' j : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def divisible : Filter ℕ := ⨅ N₀ : ℕ+, 𝓟 {N | 0 < N ∧ (N₀ : ℕ) ∣ N}

theorem eventually_divisible {P : ℕ → Prop} : (∀ᶠ N in divisible, P N) ↔ ∃ N₀ > 0, ∀ N > 0, N₀ ∣ N → P N := by
  rw [divisible, (hasBasis_iInf_principal (s := fun N₀ : ℕ+ => {N | 0 < N ∧ (N₀ : ℕ) ∣ N}) fun a b => ⟨a * b, fun _ h => ⟨h.1, dvd_of_mul_right_dvd h.2⟩,
    fun _ h => ⟨h.1, dvd_of_mul_left_dvd h.2⟩⟩).eventually_iff]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, a.2, fun _ p d => h ⟨p, d⟩⟩, fun ⟨a, p, h⟩ => ⟨⟨a, p⟩, trivial, fun N q => h N q.1 q.2⟩⟩

instance : divisible.NeBot := ⟨fun h =>
  let ⟨N, p, k⟩ := eventually_divisible.1 (eventually_false_iff_eq_bot.2 h)
  k N p dvd_rfl⟩

theorem eventually_dvd {N₀ : ℕ} (h : 0 < N₀) : ∀ᶠ N in divisible, N₀ ∣ N := eventually_divisible.2 ⟨N₀, h, fun _ _ => id⟩

theorem divisible_le_atTop : divisible ≤ atTop := tendsto_id'.1 <| tendsto_atTop.2 fun M =>
  eventually_divisible.2 ⟨M + 1, M.succ_pos, fun _ p d => M.le_succ.trans (Nat.le_of_dvd p d)⟩

theorem eventually_multiples {P : ℕ → Prop} (h : ∀ᶠ N in divisible, P N) : ∀ᶠ N in divisible, ∀ M > 0, N ∣ M → P M :=
  let ⟨N₀, p, h⟩ := eventually_divisible.1 h
  (eventually_dvd p).mono fun _ d M q e => h M q (d.trans e)

theorem tendsto_pow_divisible {c : ℕ} (hc : c ≠ 0) : Tendsto (· ^ c) divisible divisible := fun s h => by
  filter_upwards [(eventually_multiples (P := (· ∈ s)) h).and (divisible_le_atTop (eventually_gt_atTop 0)) |>
    image_mem_map (m := (· ^ c))]
  rintro _ ⟨N, ⟨h, p⟩, rfl⟩
  exact h _ (pow_pos p c) (dvd_pow_self N hc)

def off (N : ℕ) (a : Place K → ι → ℂ) (v : Place K) : ι → ℂ := if Divides v N then 0 else a v

def tensor (a : Place K → ι → ℂ) (b : Place K → κ → ℂ) (v : Place K) (i : ι × κ) : ℂ := a v i.1 * b v i.2

def logNorm (e : Place K →₀ ℕ) : ℝ := e.sum fun v m => m * log (RamanujanSelberg.q v)

def coefficient (a : Place K → ι → ℂ) (e : Place K →₀ ℕ) : ℂ :=
  e.prod fun v m => PowerSeries.coeff m (∏ i, PowerSeries.mk fun l => a v i ^ l)

def invCoefficient (a : Place K → ι → ℂ) (e : Place K →₀ ℕ) : ℂ :=
  e.prod fun v m => PowerSeries.coeff m (∏ i, (1 - PowerSeries.C (a v i) * PowerSeries.X))

def smoothSum (α : ℝ → ℝ) (a : Place K → ι → ℂ) (x : ℝ) : ℂ := ∑ᶠ e, α (x - logNorm e) * coefficient a e

def doubleSum {ν : Type} [Fintype ν] (α : ℝ → ℝ) (a : Place K → ι → ℂ) (b : Place K → κ → ℂ) (c : Place K → ν → ℂ)
    (x t : ℝ) : ℂ :=
  ∑ᶠ e, coefficient b e * smoothSum α a (x - logNorm e) *
    ∑ᶠ f, α (t - logNorm e - logNorm f) * (exp (-logNorm f) * invCoefficient c f)

def IsUnitary (a : Place K → ι → ℂ) : Prop := ∀ v i, ‖a v i‖ = 1

def HasDirichletMean (f : Place K → ℝ) (m : ℝ) : Prop :=
  Tendsto (fun s : ℝ => (∑' v, f v * RamanujanSelberg.q v ^ (-s)) / log (s - 1)⁻¹) (𝓝[>] 1) (𝓝 m)

structure IsIrreducible (a : Place K → Fin n → ℂ) : Prop where
  mean : HasDirichletMean (fun v => ‖∑ i, a v i‖ ^ 2) 1
  large : ¬HasDirichletMean (fun v => if (n : ℝ) - 1 / 2 < ‖∑ i, a v i‖ then 1 else 0) 0

def IsCuspidal (β : Place K → Fin n → ℂ) : Prop :=
  ∃ φ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm φ ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (Finset.univ.val.map (β v))

structure IsForm (N : ℕ) (β : Place K → Fin n → ℂ) (φ : G K n → ℂ) : Prop where
  continuous : Continuous φ
  automorphic : IsAutomorphic φ
  cuspidal : ∀ k, 0 < k → k < n → constantTerm k φ = 0
  central : ∀ z : (Adele K)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = c * φ g
  eigen : ∀ v, ¬Divides v N → IsEigenAt v (β v) φ

def HasComplexity (N m : ℕ) (β : Place K → Fin n → ℂ) : Prop :=
  ∃ φ, IsForm N β φ ∧ HasOscillation N m 1 φ ∧ ∃ g, 1 ≤ N * ‖φ g‖

variable (K) in
def HasAuxiliaryForms : Prop := ∀ k : ℕ, ∃ (l : ℕ) (rank : Fin l → ℕ) (τ : ∀ i, Place K → Fin (rank i) → ℂ),
  (∀ i, k ≤ rank i ∧ IsUnitary (τ i) ∧ IsCuspidal (τ i)) ∧ ∀ᶠ v in cofinite, ∀ e : ℕ, ∃ i, ∑ r, τ i v r ^ e ≠ 0

structure IsSeed (N m : ℕ) (w : G K j → ℂ) : Prop where
  whittaker : IsWhittaker w
  osc : HasOscillation N m 1 w
  support : ∀ g, w g ≠ 0 → ∃ x, upper x * g ∈ ball K j N
  large : 1 ≤ N * ‖w 1‖

def SmallSeries (a : Place K → Fin n → ℂ) (j : ℕ) (θ : ℝ) : Prop :=
  ∀ B m c : ℕ, ∃ N₀ ≥ 2, (discr K).natAbs ∣ N₀ ∧ ∀ᶠ e : ℕ in atTop, ∃ w : G K j → ℂ, IsSeed (N₀ ^ e) m w ∧
    ∀ u h, e * log N₀ ≤ degree h → degree h ≤ c * (e * log N₀) → SlopesLE (θ * degree h) h →
      ‖series (lower (off N₀ a) w) u h‖ ≤ exp (-B * degree h)

def SmallPairing (a : Place K → Fin n → ℂ) (j : ℕ) (θ : ℝ) : Prop :=
  ∃ c₀ : ℕ, ∀ B c : ℕ, ∃ m, ∀ᶠ N : ℕ in divisible, ∀ Θ : G K j → ℂ, IsAutomorphic Θ → HasOscillation N m 1 Θ →
    (∀ g, Θ g ≠ 0 → c₀ * log N ≤ degree g ∧ degree g ≤ c * log N ∧ SlopesLE (θ * degree g) g) →
    ‖whittaker (raise (off N a) Θ) 1‖ ≤ ((N : ℝ) ^ B)⁻¹

def SmallSums (b : ℕ → Place K → Fin n → ℂ) (k : ℕ) : Prop :=
  ∀ c > 0, ∃ c₀ : ℕ, ∀ α, Weil.IsTest α → ∀ B : ℕ, ∃ m, ∀ᶠ N : ℕ in divisible, ∀ β : Place K → Fin k → ℂ,
    HasComplexity (N ^ c) m β → ∀ x ≥ c₀ * log N, ‖smoothSum α (tensor (b N) β) x‖ ≤ exp (-B * x)

def SmallDoubleSums (a : Place K → Fin n → ℂ) (k k' : ℕ) : Prop :=
  ∃ η > (0 : ℝ), ∃ c₀ : ℕ, ∀ α, Weil.IsTest α → ∀ B : ℕ, ∃ m, ∀ᶠ N : ℕ in divisible,
    ∀ (β : Place K → Fin k → ℂ) (τ : Place K → Fin k' → ℂ), HasComplexity N m β → HasComplexity N m τ →
    ∀ x ≥ c₀ * log N, ∀ t, |t - x| ≤ η * x →
      ‖doubleSum α (tensor (off N a) β) (tensor (off N a) τ) (tensor (off N τ) β⁻¹) x t‖ ≤ exp (-B * x)

def SmallOperators (b : ℕ → Place K → Fin n → ℂ) (k : ℕ) : Prop :=
  ∀ c > 0, ∃ c₀ : ℕ, ∀ B c' : ℕ, ∃ m, ∀ᶠ N : ℕ in divisible, ∀ F : G K k → ℂ, IsAutomorphic F → HasOscillation (N ^ c) m 1 F →
    ∀ g, (∀ y, F y ≠ 0 → degree g - degree y ∈ Set.Icc (c₀ * log N) (c' * log N)) → ‖lower (b N) F g‖ ≤ ((N : ℝ) ^ B)⁻¹

end FontaineMazurTheory.Automorphy
