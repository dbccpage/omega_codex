import Gln.GaussianModel.RankTwo.Heights.Exponents.SignChange
import Gln.GaussianModel.RankTwo.Heights.Exponents.GeneralLatticeSection

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology Points Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {σ τ ρ : NeutralLattice 𝓛} {C c : ℝ} {u : MainLog} {δ ε η η' ζ ζ' : ℝ} {s e : 𝓛.Q.P → ℝ}

namespace NeutralLattice

theorem gap_mem (σ : NeutralLattice 𝓛) (u z) (p : 0 ≤ c) : gap (σ.law u z) c ∈ Icc 0 c := ⟨gap_nonneg, (gap_le ..).trans (by simp [p])⟩

theorem Close.mean (h : σ.Close τ ε) (u) (l : ∀ z, s z ∈ Icc 0 c) :
    |(𝓛.Q.w fun z => Exponents.gap (σ.law u z) (s z)) - 𝓛.Q.w fun z => Exponents.gap (τ.law u z) (s z)| ≤ c * ε := by
  have := Bdd.of_mem l
  exact 𝓛.Q.w.abs_sub_le.trans (by simpa using h.gap u l (τ.bdd_gap u this))

theorem Opposes.of_close (h : τ.Opposes ρ u c η ζ) (k : ρ.Close σ ε) (p : 0 ≤ c) (a : η + ε ≤ η') (b : ζ + 2 * ε ≤ ζ') : τ.Opposes σ u c η' ζ' := by
  have ⟨x, y⟩ := abs_le.1 (k.mean u fun _ => ⟨p, le_refl c⟩)
  refine ⟨fun {m} l => ?_, by linear_combination h.complete + y + c * a⟩
  have := h.sound l
  simp only [Weight.map_add, Weight.map_sub] at this ⊢
  linear_combination this + x + c * b + (abs_le.1 (k.mean (s := fun z => c - m z) (c := c) u (by grind))).2

theorem exists_whole {i H X} (h : 𝓛.HasSize i H X) : ∃ σ : NeutralLattice 𝓛, σ.Γ = σ.N ∧ σ.sys = X := by
  obtain ⟨M, K, -, -, -, -, -, rfl⟩ := h.exists_off countable_empty
  obtain ⟨m, a, q, -⟩ := Sizes.hasSize_sys.1 h
  obtain ⟨σ, rfl, whole, rfl⟩ := exists_of_sys m a q
  exact ⟨σ, whole, rfl⟩

theorem exists_degree {H a : ℝ} (d : δ ∈ Ioc 0 (H / 4)) (z : 0 ≤ a) (few : 200 * a ≤ η * H) (e : η ∈ Ioc 0 1) :
    ∃ n : ℕ, n * δ ∈ Icc (H / 4) H ∧ n * δ + a ∈ Icc (H / 4) H ∧ (n * δ + a) ^ 2 ≤ (1 + η / 20) * (n * δ) ^ 2 := by
  obtain ⟨d0, d1⟩ := d; obtain ⟨e0, e1⟩ := e
  have : 0 < H := by linarith
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, H / 4 ≤ n * δ ∧ n * δ ≤ H / 2 := ⟨⌈H / 4 / δ⌉₊, (div_le_iff₀ d0).1 (Nat.le_ceil _), by
    grw [(Nat.ceil_lt_add_one (by positivity)).le, add_mul, div_mul_cancel₀ _ d0.ne']; linarith⟩
  refine ⟨n, ⟨lo, by linarith⟩, ⟨by linarith, by nlinarith⟩, ?_⟩
  grw [show a ≤ η / 50 * (n * δ) by nlinarith]; linear_combination (n * δ) ^ 2 * η / 2500 * (by linarith : η ≤ 25)

theorem exists_opposes (F : 𝓛.HasFrames) (B : 𝓛.HasBases) (sec : 𝓛.Sections C) : Moderate fun θ ξ => ∀ r : ℝ, 1 ≤ ξ * r → ∀ H : ℝ, ∀ z ∈ Ioc 0 H, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ (σ : NeutralLattice 𝓛) (n : ℕ) D (h c η ζ : ℝ), σ.sys = prod S j (blocks δ r n n) * D → Degrees S j (fun _ => ζ * H / 10 ^ 5) D → (∀ i, 𝓛.HasSize i h σ.sys) →
      H * (1 + log r) ≤ h → c ∈ Icc (θ * H) H → θ ≤ ζ → η ∈ Icc ζ 1 → 200 * (n * δ) ≤ η * H →
      ∃ τ : NeutralLattice 𝓛, Shape 𝓛 r δ H (h ^ 2 / (ξ * c)) z τ.sys ∧ 𝓛.Likely ζ fun u => τ.Opposes σ u c η ζ := by
  obtain ⟨A, _, sized⟩ := exists_size 𝓛
  refine ((exists_flat F B).and (moderate_le (2 * C * (20 * C * (A + 2)) ^ 2) 4)).step 20 1 fun θ θ' ξ _ _ _ _ θ_le x _ ⟨flat, small⟩ r big H z ⟨z0, z1⟩ => ?_
  rw [pow_one] at θ_le
  have pos := z0.trans_le z1; have := sec.one_le
  have one : 1 ≤ r := by nlinarith
  obtain ⟨l, _, base, flat⟩ := flat r big H pos z z0
  filter_upwards [flat, Ioc_mem_nhdsGT (show 0 < H / 4 by positivity)] with δ flat ⟨d0, d1⟩ σ n D h c η ζ eq deg size le ⟨c0, c1⟩ _ ⟨e0, e1⟩ few
  obtain ⟨ε, rfl⟩ : ∃ ε, ζ = 20 * ε := ⟨ζ / 20, by ring⟩
  have e : 0 < ε := by linarith
  have mem : ε ∈ Icc θ' 1 := ⟨by linarith, by linarith⟩
  grw [mem.1] at small
  obtain ⟨N, one', two, near⟩ := exists_degree ⟨d0, d1⟩ (by positivity) few ⟨by linarith, e1⟩
  obtain ⟨g, Z, scalar, eq', rank, close⟩ := σ.exists_general e
  have deep : θ' * H ≤ c := le_trans (by gcongr) c0
  have : c ≤ h := by linear_combination c1 + le + H * log_nonneg one
  have p : 0 < c := c0.trans_lt' (by positivity)
  obtain ⟨⟨O, κ⟩, ⟨(k : 0 < κ), o⟩, f, f'⟩ := (base.and ((flat N 1 c ε one' (Degrees.one.mono fun _ => (by positivity : 0 ≤ ε * H / 999)) deep mem).and
    (flat (N + n) _ c ε (by rwa [Nat.cast_add, add_mul]) ((scalar.degrees_mul deg).mono fun _ => by linarith only [mul_pos e pos]) deep mem))).exists
  have shape : Shape 𝓛 r δ H 0 z (O * prod S j (blocks δ r N N)) := ⟨N, 1, O, one'.2, .one, o, by simp [mul_comm]⟩
  obtain ⟨X, whole, same⟩ := exists_whole (sized shape one d0 0)
  obtain ⟨ρ, d, sys_eq, law_eq, r₁, r₂⟩ := g.exists_off X.countable
  have := p.trans_le this; have : 0 < N * δ := by linarith only [one'.1, pos]
  obtain ⟨τ, Z', scalar', e', likely⟩ := exists_opposes_of_flat (H := (A + 2) * h) (η := η / 20) (μ := (N * δ) ^ 2 * κ) (μ' := (N * δ + n * δ) ^ 2 * κ) sec X ρ d whole
    (by rw [r₁, r₂, rank]) (by simpa only [same, mul_one] using f.balanced)
    (by simpa only [same, sys_eq, eq', eq, prod_blocks_add, mul_assoc, Nat.cast_add, add_mul] using f')
    (fun i => by rw [same, sys_eq, eq']; exact ((sized shape one d0 i).mul ((size i).mul (scalar.2 i))).mono (by grw [le]; linarith [mul_nonneg pos.le (log_nonneg one)])) p
    (‹c ≤ h›.trans (le_mul_of_one_le_left (by positivity) (by linarith))) (by positivity) (by positivity) (by linear_combination κ * near) e (by linarith) (by linarith)
  refine ⟨τ, e' ▸ same ▸ (shape.scalar scalar').mono le_rfl ?_ le_rfl, (likely.of_le (by linarith)).mono fun u ⟨a, b⟩ =>
    .of_close ⟨law_eq ▸ a, law_eq ▸ b⟩ close p.le (by linarith) (by linarith)⟩
  calc _ = 2 * C * (20 * C * (A + 2)) ^ 2 * ξ / ε ^ 4 * (h ^ 2 / (ξ * c)) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ small (by positivity))

theorem exists_opposes_any (F : 𝓛.HasFrames) (B : 𝓛.HasBases) (sec : 𝓛.Sections C) : Moderate fun η ξ => ∀ r : ℝ, 1 ≤ ξ * r → ∀ c > (0 : ℝ), ∀ z > (0 : ℝ), ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ σ : NeutralLattice 𝓛, Small 𝓛 (c / η) σ.sys →
      ∃ τ : NeutralLattice 𝓛, Shape 𝓛 r δ (c / ξ) (c / ξ * (1 + log r) ^ 2) z τ.sys ∧ 𝓛.Likely η fun u => τ.Opposes σ u c η η := by
  refine ((exists_opposes F B sec).slack 1 3).step (10 ^ 5) 2 fun η θ ξ e _ t _ θ_le x _ ⟨ξ', x', _, le, small, h⟩ r big c p z z0 => ?_
  have := log_nonneg (show 1 ≤ r by nlinarith)
  have l : c ≤ c / θ := le_div_self p.le t (by linarith)
  filter_upwards [h r (by nlinarith) (c / θ) (min z c) ⟨by positivity, min_le_of_right_le l⟩] with δ h σ s
  obtain ⟨τ, shape, k⟩ := h σ 0 σ.sys _ c η η (by simp [blocks]) (s.2.mono fun _ => by field_simp; linarith)
    (fun i => (s.1 i).mono (le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by linarith)))) le_rfl ⟨by field_simp; rfl, l⟩ ‹_›
    ⟨le_rfl, by linarith⟩ (by simp; positivity)
  refine ⟨τ, shape.mono (by gcongr) ?_ (min_le_left ..), k⟩
  field_simp; grw [← le]; linarith

theorem exists_opposes_plain (F : 𝓛.HasFrames) (B : 𝓛.HasBases) (sec : 𝓛.Sections C) : Moderate fun ζ ξ => ∀ r : ℝ, 1 ≤ ξ * r → ∀ c > (0 : ℝ), ∀ η ∈ Icc ζ 1,
    ∀ z ∈ Ioc 0 (ξ * c), ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ σ : NeutralLattice 𝓛, Shape 𝓛 r δ (c / η) (c / η * (1 + log r) ^ 2) z σ.sys →
      ∃ τ : NeutralLattice 𝓛, Shape 𝓛 r δ (10 ^ 5 * c / η ^ 2) (c / ξ * (1 + log r) ^ 4) z τ.sys ∧ 𝓛.Likely ζ fun u => τ.Opposes σ u c η ζ := by
  obtain ⟨A, _, sized⟩ := exists_size 𝓛
  refine ((exists_opposes F B sec).slack ((A + 2) ^ 2) 3).step (10 ^ 5) 2 fun ζ θ ξ e _ t _ θ_le x _ ⟨ξ', x', _, le, small, h⟩ r big c p η ⟨e0, e1⟩ z ⟨z0, z1⟩ => ?_
  have one : 1 ≤ r := by nlinarith
  have L : 1 ≤ 1 + log r := by linarith [log_nonneg one]
  have := e.trans_le e0
  have l : c ≤ 10 ^ 5 * c / η ^ 2 := by grw [e1]; linarith
  have l' : 10 ^ 5 * c / η ^ 2 ≤ c / θ := by grw [← e0]; field_simp; linarith
  filter_upwards [h r (by nlinarith) _ z ⟨z0, le_trans (by nlinarith) l⟩, eventually_mem_nhdsWithin] with δ h d σ s
  have ⟨n, Z, O, few, scalar, o, eq⟩ := s
  obtain ⟨τ, shape, k⟩ := h σ n (O * Z) ((A + 2) * (c / θ * (1 + log r) ^ 2)) c η ζ (by rw [eq]; ac_rfl)
    ((scalar.degrees_mul o.2).mono fun _ => by grw [e1]; nlinarith) (fun i => (sized s one d i).mono (by
      rw [add_mul, two_mul, ← add_assoc]; gcongr
      exacts [by linarith, by nlinarith, by linarith, by grw [← L, show θ ≤ 1 by linarith]; nlinarith]))
    (le_trans (by gcongr ?_ * ?_; nlinarith) (le_mul_of_one_le_left (by positivity) (by linarith))) ⟨(le_div_iff₀' t).1 l', l⟩ ‹_› ⟨e0, e1⟩
    (by grw [few]; field_simp; norm_num)
  refine ⟨τ, shape.mono le_rfl ?_ le_rfl, k⟩
  field_simp; grw [← le]; linarith

theorem Opposes.gap (h : τ.Opposes σ u c η ζ) (l : ∀ z, e z ∈ Icc 0 c) {t} (k : t ∈ Icc 0 c) :
    (𝓛.Q.w fun z => |gap (τ.law u z) t - max (t - e z) 0|) ≤ (η + 3 * ζ) * c +
      4 * (𝓛.Q.w fun z => |gap (σ.law u z) c - e z|) + 3 * 𝓛.Q.w fun z => gap (σ.law u z) (c - e z) := by
  have := Bdd.of_mem l
  have a (z) : |Exponents.gap (τ.law u z) t - max (t - e z) 0| ≤ 3 * Exponents.gap (τ.law u z) (e z) + (c - e z - Exponents.gap (τ.law u z) c) := by
    have g := gap_sub_le (τ.law u z)
    have := g t (e z); have := g c t; have := g c (e z); have := l z; have := τ.gap_mem u z k.1; have := τ.gap_mem u z (l z).1
    clear g l; grind
  have a := 𝓛.Q.w.mono a; have b := h.sound l
  have ⟨_, _⟩ := abs_le.1 (𝓛.Q.w.abs_sub_le (σ.bdd_gap u (.const c)) this)
  simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at a b
  linarith [h.complete]

end NeutralLattice
end RankTwoForms.Heights.Exponents
