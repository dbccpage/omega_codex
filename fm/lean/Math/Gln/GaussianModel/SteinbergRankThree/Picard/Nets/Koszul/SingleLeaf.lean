import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.SectionRing
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.PartialSums

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Filter Finset
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H κ : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasurableSpace H] [MulAction Γ H]
  {μ : Line P Γ H} {v w : ℝ} {q : κ → σ → H → P → Cl} {𝕜 : Coef} {R : ℕ}

theorem koszul_le_mul [LinearOrder κ] {q : κ → P → Cl} {f : Finset κ → P → Cl} {z a b} (h : ∀ c, ‖q c z‖₊ ≤ a) (k : ∀ S, ‖f S z‖₊ ≤ b) (S) :
    ‖koszul q f S z‖₊ ≤ a * b := by simpa using nnnorm_koszul_le (w := 1) (k := 0) (c := a) (b := b) (by simpa using h) (by simpa using k) S

theorem isFn_koszul [LinearOrder κ] {q : κ → P → Cl} {f : Finset κ → P → Cl} (h : ∀ c, IsFn ⊥ (q c)) (k : ∀ S, IsFn 𝕜 (f S)) (S) :
    IsFn 𝕜 (koszul q f S) :=
  mem_Fn.1 (sum_mem fun c _ => mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (mem_Fn.2 ((h c).mono bot_le))) (mem_Fn.2 (k _)))

def Line.term (μ : Line P Γ H) (ρ : σ → H → P → ℝ≥0) (v w : ℝ) (k : ℕ) (i : σ) (g : H) (z : P) : ℝ≥0 := ρ i g z * μ.ω g z ^ (expo v i + k * expo w i)

theorem Line.term_eq (μ : Line P Γ H) (ρ : σ → H → P → ℝ≥0) (v w k) :
    μ.term ρ v w k = fun i g z => ρ i g z * (μ.weight v i g z * μ.weight w i g z ^ k) := by ext : 3; simp only [term, weight]; ring

theorem Line.isNef_term (μ : Line P Γ H) {ρ : σ → H → P → ℝ≥0} (h : IsNef ρ) (v w k) : IsNef (μ.term ρ v w k) :=
  μ.term_eq .. ▸ h.mul ((μ.isNef v).mul ((μ.isNef w).pow k))

theorem Line.isWide_term (μ : Line P Γ H) {ρ : σ → H → P → ℝ≥0} {ω} (h : IsWide ω ρ) (v w k) : IsWide ω (μ.term ρ v w k) :=
  μ.term_eq .. ▸ h.mul_right ((μ.isNef v).mul ((μ.isNef w).pow k))

namespace IsNet

variable [Fintype κ] (h : IsNet μ w q) (pos : 0 < w)
include h pos

theorem exists_generators (R g) : ∃ n > 0, ∃ c < 1, ∃ p : κ → P → Cl, (∀ a, IsFn ⊥ (p a)) ∧ (∀ z ∈ region P R, univ.sup (‖p · z‖₊) = μ.ω g z ^ n) ∧
    ∀ᶠ i in σ.𝒰, ∀ a, ∀ z ∈ region P R, ‖q a i g z - p a z ^ (expo w i / n)‖₊ ≤ c * μ.ω g z ^ expo w i := by
  choose n n0 c c1 p fn near using fun a => (h.power a).power R g
  have N0 : 0 < ∏ a, n a := prod_pos fun a _ => n0 a
  choose d e using fun a => dvd_prod_of_mem n (mem_univ a)
  have C1 : univ.sup c < 1 := (Finset.sup_lt_iff one_pos).2 fun a _ => c1 a
  generalize ∏ a, n a = N at N0 e
  replace near : ∀ᶠ i in σ.𝒰, ∀ a, ∀ z ∈ region P R, ‖q a i g z - (p a z ^ d a) ^ (expo w i / N)‖₊ ≤ univ.sup c * μ.ω g z ^ expo w i := by
    filter_upwards [eventually_all.2 near, eventually_dvd_exponent w N0.ne'] with i l ⟨k, eq⟩ a z m
    have : d a * (expo w i / N) = expo w i / n a := by rw [eq, Nat.mul_div_cancel_left _ N0, e a, mul_assoc, Nat.mul_div_cancel_left _ (n0 a)]
    grw [← pow_mul, this, ← le_sup (mem_univ a), ← l a z m]; simp
  refine ⟨N, N0, _, C1, fun a z => p a z ^ d a, fun a => (fn a).pow _, fun z m => ?_, near⟩
  obtain ⟨a, u⟩ := h.cover (g, z)
  obtain ⟨i, u, near, le, dv, ne⟩ := (Eventually.and u <| near.and <| (eventually_all.2 fun a => (h.power a).le R g).and <|
    (eventually_dvd_exponent w N0.ne').and (scaledExponent_pos pos)).exists
  obtain ⟨k, eq⟩ := dv
  simp only [Line.zero_ω, one_pow, mul_one, eq, Nat.mul_div_cancel_left _ N0, pow_mul] at u near le ne
  replace ne := (Nat.pos_of_mul_pos_left ne).ne'
  refine le_antisymm (Finset.sup_le fun a _ => le_of_pow_le_pow_left₀ ne zero_le ?_) (le_sup_of_le (mem_univ a) (le_of_pow_le_pow_left₀ ne zero_le ?_))
  · simpa using nnnorm_sub_le_of (le a z m) ((near a z m).trans (mul_le_of_le_one_left zero_le C1.le))
  · by_contra! l
    have := IsUltrametricDist.nnnorm_add_le_max (q a i g z - (p a z ^ d a) ^ k) ((p a z ^ d a) ^ k)
    rw [sub_add_cancel, u, nnnorm_pow] at this
    exact this.not_gt (max_lt ((near a z m).trans_lt (mul_lt_of_lt_one_left l.bot_lt C1)) l)

variable [LinearOrder κ] (v0 : 0 < v) {ρ : σ → H → P → ℝ≥0}
include v0

theorem exact {g} (n : NefSeq 𝕜 (region P R) (ρ · g)) : ∀ᶠ i in σ.𝒰, ∀ (m : ℕ) (f : Finset κ → P → Cl),
    letI W (m : ℕ) (S : Finset κ) := Sec 𝕜 (region P R) fun z => (ℓ : ℝ≥0)⁻¹ ^ m * μ.term ρ v w #S i g z
    (∀ S, f S ∈ W 0 S) → (∀ S, koszul (q · i g) f S ∈ W m S) → ∃ y : Finset κ → P → Cl, (∀ S, y S ∈ W 0 S) ∧ ∀ S, f S - koszul (q · i g) y S ∈ W m S := by
  classical
  obtain ⟨N, N0, c, c1, p, fn, sup, near⟩ := h.exists_generators pos R g
  replace fn (a) : IsFn 𝕜 (p a) := (fn a).mono bot_le
  obtain ⟨𝓡, nf, mem⟩ := n.out
  obtain ⟨n, ex⟩ := ((domain_region 𝕜 R).koszul_exact (𝓡 := insert (μ.ω g · ^ N) 𝓡)
    (forall_mem_insert .. |>.2 ⟨Koszul.nefOn_of_sup fn sup, nf⟩) fn sup).exists
  filter_upwards [near, mem, eventually_dvd_exponent w N0.ne', eventually_dvd_exponent v N0.ne', (tendsto_exponent_atTop v0).eventually_ge_atTop (N * n)] with i near ⟨τ, mem, eq⟩ ⟨k, a⟩ ⟨l, b⟩ le
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left (b ▸ le) N0)
  have e (m : ℕ) (S : Finset κ) : (Sec 𝕜 (region P R) fun z => (ℓ : ℝ≥0)⁻¹ ^ m * μ.term ρ v w #S i g z) =
      Sec 𝕜 (region P R) ((ℓ : ℝ≥0)⁻¹ ^ m • (τ * (μ.ω g · ^ N) ^ l * (μ.ω g · ^ N) ^ (n + ∑ _c ∈ S, k))) := by
    ext f; refine and_congr_right' (forall₂_congr fun z r => iff_of_eq (congrArg _ ?_))
    simp only [Line.term, a, b, show ρ i g z = _ from eq r, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, sum_const]; ring
  simp only [e]
  refine ex _ (mul_mem (Submonoid.closure_mono (by simp) mem) (pow_mem (Submonoid.subset_closure (by simp)) _)) (fun _ => k) _ c c1 fun c =>
    ⟨(((h.power c).isFn i g).mono bot_le).sub ((fn c).pow _), fun z r => ?_⟩
  simpa [a, N0, pow_mul] using near c z r

theorem exists_depth (n : IsNef ρ) (nef : ∀ k, IsNef (μ.term ρ v w k)) {C : Set H} (c : IsCompact C) :
    ∀ᶠ 𝕜 in atTop, ∀ R t, ∃ T, ∀ g ∈ C, ∀ᶠ i in σ.𝒰, ∀ f : Finset κ → P → Cl, (∀ S, f S ∈ Sec 𝕜 (region P R) (μ.term ρ v w #S i g)) →
      (∀ S, ∀ z ∈ region P R, ‖koszul (q · i g) f S z‖₊ ≤ size T i) → ∃ y : Finset κ → P → Cl,
        (∀ S, y S ∈ Sec 𝕜 (region P R) (μ.term ρ v w #S i g)) ∧ ∀ S, ∀ z ∈ region P R, ‖f S z - koszul (q · i g) y S z‖₊ ≤ size t i := by
  filter_upwards [n.eventually_seq, eventually_all.2 fun S : Finset κ => (nef #S).schwarz] with 𝕜 n sc R t
  choose u sc using fun S => sc S R C c
  obtain ⟨b, bdd⟩ := (eventually_all.2 fun S : Finset κ => (nef #S).1.eventually_le R c).exists
  obtain ⟨T, hT⟩ := (eventually_all.2 fun S => eventually_lt_atBot (0 ⊓ -(b - t + 1) - u S)).exists
  simp only [lt_sub_iff_add_lt, lt_inf_iff] at hT
  refine ⟨T, fun g m => ?_⟩
  filter_upwards [h.exact pos v0 (n R g), eventually_all.2 sc, eventually_all.2 bdd, eventually_all.2 fun S => size_le_inv_pow_exponent (hT S).1 (hT S).2,
    inv_pow_exponent_le_size (s := b - t + 1) (t := t - b) (by linarith), eventually_all.2 fun c => (h.power c).le R g] with i ex sc bdd lo hi le f hf small
  have k (S) : koszul (q · i g) f S ∈ Sec 𝕜 (region P R) fun z => 1 * μ.term ρ v w #S i g z :=
    ⟨isFn_koszul (fun c => (h.power c).isFn i g) (fun S => (hf S).1) S, fun z r => by
      simpa [Line.term, pow_add, mul_assoc] using nnnorm_koszul_le (q := (q · i g)) (c := 1) (w := μ.ω g z) (k := fun _ => expo w i) (b := ρ i g z * μ.ω g z ^ expo v i)
        (fun c => by simpa using le c z r) (fun S => by simpa [Line.term, pow_add, mul_assoc] using (hf S).2 z r) S⟩
  obtain ⟨y, a, e⟩ := ex (expo (b - t + 1) i) f (by simpa using hf) fun S => ⟨(k S).1, fun z r => by
    grw [sc S g m 1 _ _ (k S) (small S) z r, ← size_add, lo]⟩
  exact ⟨y, by simpa using a, fun S z r => ((e S).2 z r).trans (by dsimp only; grw [hi, bdd S g m z r, ← size_add, sub_add_cancel])⟩

end IsNet

end SteinbergRankThree.Picard
