import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.VanishingOrders

noncomputable section

namespace SteinbergRankThree.Hodge.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Filter Topology Set

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓈 : Scale V} {L : Sys Ω → ℝ → Prop} {N K A M W B Z : Ω.Sub Unit} {φ : ℝ → ℝ} {S : Set Site}
  {θ C U v w u e y g b l γ ε : ℝ}

def Rates (𝓈 : Scale V) (L : Sys Ω → ℝ → Prop) (θ U C : ℝ) (φ : ℝ → ℝ) (v : ℝ) : Prop := ∀ ⦃X ξ : Sys Ω⦄ ⦃u e y t : ℝ⦄, X.Over V.const V.field →
  ξ.Over V.const V.field → u ∈ Icc 0 U → (u - e) * X.rank ≤ fill 𝓈 v X u → y * θ * ξ.rank ≤ fill 𝓈 v ξ θ → 0 < t → t ≤ y - φ u - C * e → L (X * ξ) t

structure IsPair (V : Variety Ω) (S : Set Site) (N K A : Ω.Sub Unit) : Prop where
  on_N : On S N
  on_K : On S K
  on_A : On S A
  source : V.const N
  mem : V.const K
  kernel : V.field A
  le : K ≤ N

theorem IsCut.pair {s X T Z} (c : IsCut 𝓈 w s ε X T N A Z) (sub : T ⊆ S) (E : Finset _) : IsPair V S N (N ⊓ E.inf Z) A :=
  ⟨On.mono c.on_N sub, On.mono (c.on_meet E) sub, On.mono c.on_A sub, c.source, c.meet_mem E, c.kernel, inf_le_left⟩

variable (θ0 : 0 < θ) (C0 : 0 ≤ C) (φ0 : ∀ u, 0 ≤ φ u)
include θ0 C0 φ0

theorem Rates.chain {D r : ℝ} (h : Rates 𝓈 L θ U C φ v) (n : V.const N) (a : V.field A) (m : V.const M) (b : V.field B) (hu : u ∈ Icc 0 U)
    (full : u * exc N A - fill 𝓈 v (sys N A) u ≤ D) (le : exc M B ≤ r) (full' : y * θ * r ≤ fill 𝓈 v (sys M B) θ) :
    Chain V.const L (sys N A * sys M B) (r * (exc N A * (y - φ u) - C * D)) := by
  refine (le_or_gt _ 0).elim .nonpos fun pos => ?_
  have h₁ := (fill_mem (𝓈 := 𝓈) (X := sys N A) (Sys.source_mem_sys.2 n) hu.1 v).2
  have h₂ := full'.trans (fill_mem (Sys.source_mem_sys.2 m) θ0.le v).2
  rw [Sys.rank_sys] at h₁ h₂
  have D0 : 0 ≤ D := by linarith
  have value := pos_of_mul_pos_right pos ((exc_nonneg ..).trans le)
  have r0 := pos_of_mul_pos_left pos value.le
  have both : 0 < exc N A * (y - φ u) := by linarith [mul_nonneg C0 D0]
  have gap := pos_of_mul_pos_right both (exc_nonneg ..)
  have p := pos_of_mul_pos_left both gap.le
  have y0 : 0 < y := by linarith [φ0 u]
  have q := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₂) θ0.le
  refine (Chain.piece (div_pos pos (mul_pos p q)) (h (e := D / exc N A) (y := y * r / exc M B) (Sys.over_sys.2 ⟨n, a, p⟩) (Sys.over_sys.2 ⟨m, b, q⟩) hu
    ?_ ?_ (div_pos pos (mul_pos p q)) ?_)).mono (le_of_eq (by simp only [Sys.rank_mul, Sys.rank_sys]; field))
  · rw [Sys.rank_sys]; linear_combination (norm := (apply le_of_eq; field)) full
  · rw [Sys.rank_sys]; linear_combination (norm := (apply le_of_eq; field)) full'
  · have := φ0 u
    linear_combination (norm := (apply le_of_eq; field)) (φ u + C * (D / exc N A)) / exc M B * le

variable [Complete Ω] (g0 : 0 < g) (l0 : 0 ≤ l)
include g0 l0

theorem Rates.refuse {κ d : ℝ} {J : ℕ} (h : Rates 𝓈 L θ U C φ v) (x : IsPair V S N K A) (ξ : IsPair V Sᶜ M W B) (hu : u ∈ Icc g U) (b0 : 0 ≤ b)
    (chord : ∀ x ∈ Icc 0 g, φ (u - x) ≤ φ u + b * x) (k0 : 0 < κ) (d0 : 0 < d) (steps : J * d = g) (hN : (u - e) * exc N A ≤ fill 𝓈 v (sys N A) u)
    (hK : (u - e - γ) * exc N A ≤ rawHull V.const (κ * u) K A / κ) (hM : y * θ * exc M B ≤ fill 𝓈 v (sys M B) θ)
    (hW : (y - l) * θ * exc M B ≤ fill 𝓈 v (sys W B) θ)
    (flat : ∀ j ≤ J, ∀ I, IsMinimiser V.const (κ * (u - j * d)) K A I → (u - j * d) * exc I A - fill 𝓈 v (sys I A) (u - j * d) ≤ ε * exc N A)
    (z : V.const Z) (left : K ⊓ M ≤ Z) (right : N ⊓ W ≤ Z) :
    Chain V.const L (sys Z (A ⊔ B)) (exc N A * exc M B * (y - φ u - (b + l / g) * (e + γ) - C * e - b * d - (J + 1) * C * ε)) := by
  have u0 := g0.trans_le hu.1
  have price : 0 ≤ κ * (u - J * d) := mul_nonneg k0.le (by linarith [hu.1])
  obtain ⟨I, i, oI⟩ : ∃ I, IsMinimiser V.const (κ * (u - J * d)) K A I ∧ On S I := ⟨_, isMinimiser x.mem price A, on_minimiser price x.on_K x.on_A⟩
  have accepted := Chain.layers (L := L) (Y := sys M B) (a := exc M B * (y - φ u - b * u)) (e := exc M B * C * (ε * exc N A)) J k0 d0
    (mul_nonneg (exc_nonneg M B) b0) i fun j le I E m c => by
      have mem : j * d ∈ Icc 0 g := ⟨by positivity, by grw [le, steps]⟩
      have lo : 0 ≤ u - j * d := by linarith [mem.2, hu.1]
      refine (h.chain θ0 C0 φ0 m.mem (V.field.sup x.kernel (V.le c)) ξ.source ξ.kernel ⟨lo, by linarith [mem.1, hu.2]⟩
        ((deficit_anti m.mem lo le_sup_left v).trans (flat j le I m)) le_rfl hM).mono ?_
      linarith [mul_le_mul_of_nonneg_left (chord _ mem) (mul_nonneg (exc_nonneg M B) (exc_nonneg I (A ⊔ E)))]
  have refused := h.chain θ0 C0 φ0 (D := e * exc N A) x.source (V.field.sup x.kernel (V.le i.mem)) ξ.mem ξ.kernel ⟨u0.le, hu.2⟩
    ((deficit_anti x.source u0.le le_sup_left v).trans (by linarith)) (excess_mono₃ ξ.le le_rfl) hW
  refine (accepted.blend refused x.on_N oI x.on_A ξ.on_N ξ.on_K ξ.on_A z (V.const.inf i.mem ξ.source) ((inf_le_inf_right M i.le).trans left) right).mono ?_
  have sub := i.le.trans x.le
  have deficit : u * exc I A + g * (exc N A - exc I A) - (e + γ) * exc N A ≤ rawHull V.const (κ * u) I A / κ := by
    grw [rawHull_le_add_excess (by positivity) K I A, i.corank_le, x.le, steps] at hK
    linear_combination (norm := (apply le_of_eq; field)) hK
  have cap : rawHull V.const (κ * u) I A / κ ≤ u * exc I A := (div_le_iff₀' k0).2 (by linarith [unnormalisedHull_le_mul (A := A) i.mem (mul_pos k0 u0).le])
  have := exc_nonneg M B
  rw [exc_sup_eq_sub_of_le sub]
  linear_combination (norm := (apply le_of_eq; field)) exc M B * ((b + l / g) * deficit + l / g * cap + b * (g + d) * excess_mono₃ sub (le_refl A))

theorem eventually_refuse (sharp : V.IsSharp) {L : Scale V → _} (h : ∀ᶠ v in 𝓝[>] 0, ∀ 𝓈, Rates 𝓈 (L 𝓈) θ U C φ v)
    (k : ℝ) (w0 : 0 < w) (ε0 : 0 < ε) : ∀ᶠ v in 𝓝[>] 0,
    ∀ {𝓈 S N K A M W B Z} {u b e y γ : ℝ}, IsPair V S N K A → IsPair V Sᶜ M W B → Sᶜ.Countable → u ∈ Icc g U → b ∈ Icc 0 k →
      (∀ x ∈ Icc 0 g, φ (u - x) ≤ φ u + b * x) → (u - e) * exc N A ≤ fill 𝓈 v (sys N A) u → (u - e - γ) * exc N A ≤ fill 𝓈 v (sys K A) u →
      y * θ * exc M B ≤ fill 𝓈 v (sys M B) θ → (y - l) * θ * exc M B ≤ fill 𝓈 v (sys W B) θ → V.const Z → K ⊓ M ≤ Z → N ⊓ W ≤ Z →
        Padded 𝓈 w (L 𝓈) (sys Z (A ⊔ B)) (exc N A * exc M B * (y - φ u - (b + l / g) * (e + γ) - C * e - ε)) := by
  obtain ⟨J, fine, J0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (k * g)).eventually_lt_const ε0).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt (sub_pos.2 fine) (θ⁻¹ + 2 * (k + l / g) + 2 * (J + 2) * C)
  have steps : J * (g / J) = g := by field
  filter_upwards [eventually_plateau sharp (J + 1) (max U θ) d0 w0 h] with v plateau 𝓈 S N K A M W B Z u b e y γ x ξ cS hu hb chord hN hK hM hW z left right
  have prices (j) (le : j ≤ J) : u - j * (g / J) ∈ Icc 0 (max U θ) :=
    ⟨by grw [le, steps, ← hu.1, sub_self], le_max_of_le_left ((sub_le_self _ (by positivity)).trans hu.2)⟩
  have price : u ∈ Icc 0 (max U θ) := by simpa using prices 0 J0.le
  have kK : V.const (sys K A).source := Sys.source_mem_sys.2 x.mem
  obtain ⟨v', p, h, width, guides, mono, flat⟩ := plateau 𝓈 _ kK _ fun j lt => prices j (Nat.le_of_lt_succ lt)
  replace mono {K N} (A) {Λ} (m : V.const K) (le : K ≤ N) (l : Λ ∈ Icc 0 (max U θ)) : fill 𝓈 v (sys K A) Λ ≤ fill 𝓈 v' (sys K A) Λ + δ * exc N A := by
    grw [mono _ (Sys.source_mem_sys.2 m) Λ l, Sys.rank_sys, excess_mono₃ le (le_refl A)]
  obtain ⟨R, cR, sub, oN, oK, oA, oB, oZ⟩ := Site.exists_large ((Site.eventually_subset cS).and <| (eventually_on N).and <| (eventually_on K).and <|
    (eventually_on A).and <| (eventually_on B).and (eventually_on Z))
  obtain ⟨P, D, T, -, dj, oP, oD, eq⟩ := p.1.exists_off cR
  have inside : T ⊆ S := disjoint_compl_left_iff_subset.1 (dj.mono_left sub)
  have mul {N A} (n : On R N) (a : On R A) : sys (P ⊓ N) (D ⊔ A) = p.1 * sys N A := by rw [← eq, sys_mul_of_disjoint dj.symm oP oD n a]
  have rank : exc (P ⊓ N) (D ⊔ A) = p.1.rank * exc N A := by simpa using congr(Sys.rank $(mul oN oA))
  obtain ⟨kP, fD, -⟩ := Sys.over_sys.1 (eq ▸ guides.over)
  have k0 := guides.pos
  have r := guides.over.pos
  have pair : IsPair V S (P ⊓ N) (P ⊓ K) (D ⊔ A) := ⟨Class.inf _ (On.mono oP inside) x.on_N, Class.inf _ (On.mono oP inside) x.on_K,
    Class.sup _ (On.mono oD inside) x.on_A, V.const.inf kP x.source, V.const.inf kP x.mem, V.field.sup fD x.kernel, inf_le_inf_left P x.le⟩
  refine ⟨_, width, ?_⟩
  rw [← mul oZ (Class.sup _ oA oB), ← sup_assoc]
  refine ((h 𝓈).refuse θ0 C0 φ0 g0 l0 (e := e + 2 * δ) (y := y - δ / θ) (ε := 2 * δ) (γ := γ) pair ξ hu hb.1 chord k0 (by positivity) steps ?_ ?_ ?_ ?_
    (fun j le I m => ?_) (V.const.inf kP z) (by grw [inf_assoc, left]) (by grw [inf_assoc, right])).mono ?_
  · rw [rank, mul oN oA]
    linear_combination fill_le_mul (𝓈 := 𝓈) guides.over.source (X := sys N A) (Sys.source_mem_sys.2 x.source) price.1 v' +
      p.1.rank * (hN + mono A x.source le_rfl price + δ * exc_nonneg N A)
  · rw [rank, ← Sys.raw_sys_eq_unnormalisedHull, mul oK oA, le_div_iff₀ k0]
    have := guides.le_rawHull_of_fill kK price
    rw [Sys.rank_sys] at this
    linear_combination this + p.2 * p.1.rank * (hK + mono A x.mem x.le price + δ * excess_mono₃ x.le (le_refl A))
  · linear_combination (norm := (apply le_of_eq; field)) hM + mono B ξ.source le_rfl ⟨θ0.le, le_max_right ..⟩
  · linear_combination (norm := (apply le_of_eq; field)) hW + mono B ξ.mem ξ.le ⟨θ0.le, le_max_right ..⟩
  · have := (guides.minimiser kK (prices j le) (mul oK oA) m).trans (flat j (Nat.lt_succ_of_le le))
    rw [Sys.rank_sys] at this
    rw [rank]
    exact le_of_mul_le_mul_left (by linear_combination this + 2 * p.2 * p.1.rank * δ * excess_mono₃ x.le (le_refl A)) k0
  · have := exc_nonneg N A
    have := exc_nonneg M B
    rw [rank]
    linear_combination p.1.rank * exc N A * exc M B * (small.le + (2 * δ + g / J) * hb.2)

end SteinbergRankThree.Hodge.Minkowski
