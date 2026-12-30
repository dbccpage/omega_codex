import Gln.GaussianModel.TensorProducts.Base.Infinity.ConvexBands
import Gln.GaussianModel.TensorProducts.Base.BandValues

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Finset Filter Topology
open FormsAsCovers.Graph.GraphBandOrders (Decays profile)

variable {I P : Type} {n : I → ℕ} [Factors I n P] {δ : ℝ}

namespace Base.Infinity
variable {K : ℕ} {M N : ℝ} {ψ : ℝ → ℝ} {H : P → ℝ} {p : P}

theorem decays_mono (l : M ≤ N) : Decays K M ψ → Decays K N ψ := .imp fun _ => .imp fun _ h σ => ⟨(h σ).1, (h σ).2.1, (h σ).2.2.trans (by gcongr)⟩

theorem decays_sum {s : Finset ℤ} {ψ : ℤ → ℝ → ℝ} (h : ∀ a ∈ s, Decays K M (ψ a)) : Decays K (#s * M) fun σ => ∑ a ∈ s, ψ a σ := by
  induction s using cons_induction with
  | empty => exact ⟨fun _ => 0, fun _ => 0, by simp [hasDerivAt_const]⟩
  | cons a s m k => simpa [add_mul, add_comm M, -cons_eq_insert] using (h a (by simp)).add (k fun a m => h a (by simp [m]))

theorem decays_plateau (d : 0 < δ) (K : ℕ) : ∃ D, ∀ a b N, a ≤ b → |a| + |b| + δ ≤ N → Decays K (D * exp N ^ K) (plateau a b δ) := by
  have flat {f : ℝ → ℝ} {N c x : ℝ} (h : ∀ x, N < |x| → f x = c) (l : N < |x|) : f =ᶠ[𝓝 x] fun _ => c := (continuous_abs.continuousAt.eventually_const_lt l).mono h
  obtain ⟨d₀, c₁⟩ := contDiff_infty_iff_deriv.1 (smoothTransition.contDiff (n := ⊤))
  obtain ⟨d₁, c₂⟩ := contDiff_infty_iff_deriv.1 c₁
  have s : HasCompactSupport (deriv smoothTransition) := .intro (isCompact_Icc (a := 0) (b := 1)) fun x m => (not_and_or.1 m).elim
    (fun l => IsLocalMin.deriv_eq_zero (.of_forall fun y => (smoothTransition.zero_of_nonpos (le_of_not_ge l)).trans_le (smoothTransition.nonneg y)))
    fun l => IsLocalMax.deriv_eq_zero (.of_forall fun y => (smoothTransition.le_one y).trans (smoothTransition.one_of_one_le (le_of_not_ge l)).ge)
  obtain ⟨A, hA⟩ := s.exists_bound_of_continuous c₁.continuous
  obtain ⟨B, hB⟩ := s.deriv.exists_bound_of_continuous c₂.continuous
  have A0 := (norm_nonneg _).trans (hA 0); have B0 := (norm_nonneg _).trans (hB 0)
  simp only [norm_eq_abs] at hA hB
  refine ⟨1 + (A + A) / δ + (B + B) / δ / δ, fun a b N l le => ?_⟩
  have der {f : ℝ → ℝ} (h : Differentiable ℝ f) (σ) :
      HasDerivAt (fun σ => f ((σ - a) / δ + 1) - f ((σ - b) / δ)) ((deriv f ((σ - a) / δ + 1) - deriv f ((σ - b) / δ)) / δ) σ :=
    (((h _).hasDerivAt.comp σ ((((hasDerivAt_id' σ).sub_const a).div_const δ).add_const 1)).sub
      ((h _).hasDerivAt.comp σ (((hasDerivAt_id' σ).sub_const b).div_const δ))).congr_deriv (by ring)
  refine ⟨_, _, fun σ => ⟨der d₀ σ, (der d₁ σ).div_const δ, ?_⟩⟩
  obtain k | k := le_or_gt |σ| N
  · simp only [abs_div, abs_of_pos d, abs_of_nonneg (plateau_nonneg l d)]
    grw [plateau_le_one, abs_sub, abs_sub, hA, hA, hB, hB, mul_assoc, ← exp_nat_mul, ← exp_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by nlinarith [K.cast_nonneg (α := ℝ)]))
  have z₀ (x) (k : N < |x|) : plateau a b δ x = 0 := by_contra fun e => by have := plateau_ne_zero l d e; grind
  have z₁ (x) (k : N < |x|) := (der d₀ x).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq (flat z₀ k))
  rw [z₀ σ k, z₁ σ k, ((der d₁ σ).div_const δ).unique ((hasDerivAt_const σ 0).congr_of_eventuallyEq (flat z₁ k))]
  simp only [abs_zero, add_zero]; positivity

variable (P) in
theorem exists_profile : ∃ K : ℕ, ∃ C ≥ 0, ∀ t, ∃ u ∈ units P, Tracks (C * exp |t| ^ K) (fun σ => profile 1 (σ - t)) u := by
  have p := FormsAsCovers.Graph.GraphBandOrders.isPair_seed (d := 1)
  obtain ⟨F, e⟩ := p.schwartz
  simpa only [e, profile] using exists_unit P (F := F) (G := F) (e ▸ p) (by simp [e]) (by simp [e])

variable (P) in
theorem exists_tracks (d : 0 < δ) : ∃ C ≥ 0, ∀ a b ε : ℝ, a ≤ b → |ε| = 1 →
    ∃ H : P → ℝ, IsConvex H ∧ Tracks (C * exp (C * (|a| + |b|))) (fun σ => ε * plateau a b δ σ) H := by
  obtain ⟨K, C, -, convex⟩ := exists_convex P
  obtain ⟨J, U, U0, h⟩ := exists_profile P
  choose u unit tr using h
  obtain ⟨D, dec⟩ := decays_plateau d K
  obtain ⟨E, prof⟩ := FormsAsCovers.Graph.GraphBandOrders.decays_profile 1 K
  obtain ⟨A, A0, low⟩ := FormsAsCovers.Graph.GraphBandOrders.exists_le_profile (d := 1) one_le_two (contDiff_plateau (k := 0)).continuous (plateau_compact zero_le_one one_pos)
  have lin : Bounded (fun N : ℕ => exp N) fun N => (#(Icc (-N : ℤ) N) : ℝ) := .of_le_mul_pow 2 1 fun N => by
    rw [show #(Icc (-N : ℤ) N) = 2 * N + 1 by simp; omega, norm_natCast]; push_cast; linarith [add_one_le_exp N]
  have self : Bounded (fun N : ℕ => exp N) fun N => exp N := .self
  let M (N : ℕ) := max (1 * (D * exp N ^ K) + |A| * (#(Icc (-N : ℤ) N) * (E * exp N ^ K))) 1
  obtain ⟨B, k, B0, le⟩ := (bounded_iff fun N : ℕ => one_le_exp N.cast_nonneg).1
    (show Bounded (fun N : ℕ => exp N) fun N => C * M N + |-A| * (#(Icc (-N : ℤ) N) * (U * exp N ^ J)) by unfold M; bounded)
  refine ⟨B * exp (δ + 1) ^ k + k, by positivity, fun a b ε l e => ?_⟩
  have N1 := Nat.le_ceil (|a| + |b| + δ)
  have N2 := (Nat.ceil_lt_add_one (a := |a| + |b| + δ) (by positivity)).le
  generalize ⌈|a| + |b| + δ⌉₊ = N at N1 N2
  have mem {j} (m : j ∈ Icc (-N : ℤ) N) : |(j : ℝ)| ≤ N := mod_cast abs_le.2 (mem_Icc.1 m)
  have pos (σ) := (FormsAsCovers.Graph.GraphBandOrders.profile_pos (d := 1) one_le_two σ).le
  have E0 := prof.nonneg
  obtain ⟨H, c, t⟩ := convex (M N) (by positivity) _ (decays_mono (le_max_left ..) ((e ▸ (dec a b N l N1).mul ε).add
    ((decays_sum fun j m => decays_mono (by rw [exp_nat_mul]; gcongr; exact mem m) (prof.translate j)).mul A))) fun σ => by
      obtain z | z := eq_or_ne (plateau a b δ σ) 0
      · simpa [z] using mul_nonneg A0 (sum_nonneg fun _ _ => pos _)
      have m : |σ| ≤ N := by have := plateau_ne_zero l d z; grind
      have x := low (σ - ⌊σ⌋)
      rw [plateau_eq_one (σ := σ - ⌊σ⌋) one_pos (Int.fract_nonneg σ) (Int.fract_lt_one σ).le, abs_one] at x
      dsimp only [Pi.zero_apply]
      grw [← single_le_sum (a := ⌊σ⌋) (fun _ _ => pos _) (mem_Icc.2 ⟨Int.le_floor.2 (mod_cast (abs_le.1 m).1), mod_cast (Int.floor_le σ).trans (abs_le.1 m).2⟩),
        ← x, ← neg_abs_le (ε * _), abs_mul, e, abs_of_nonneg (plateau_nonneg l d), plateau_le_one]
      simp
  refine ⟨fun p => H p + -A * ∑ j ∈ Icc (-N : ℤ) N, u j p, c.add (.of_unit ?_), ?_⟩
  · convert Submodule.smul_mem _ (-A) (sum_mem (t := Icc (-N : ℤ) N) fun j _ => unit j); simp
  have := t.add ((Tracks.sum (M := U * exp N ^ J) fun j m => (tr (j : ℤ)).mono (by gcongr; exact mem m)).mul (-A))
  refine Tracks.mono (by convert this using 2; ring) ((le_abs_self _).trans ((le N).trans ?_))
  grw [N2, add_assoc, exp_add _ (δ + 1), mul_pow, mul_comm (_ ^ k), ← mul_assoc, ← exp_nat_mul (|a| + |b|)]
  gcongr; exacts [le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)]

theorem exists_orders (p : P) : ∃ τ : ℝ → ℝ, IsOrder (det p) τ ∧ ∀ t, IsOrder (det (flow t p)) fun σ => τ (σ + t) :=
  (exists_order (det p)).imp fun τ h => ⟨by simpa using h 0, by simpa only [det_flow]⟩

theorem Tracks.finite (h : Tracks M ψ H) (f : z p = 0 ∨ z' p = 0) : |H p - tauFunctional ψ p| ≤ M * (z p + z' p) := by
  obtain ⟨τ, o, -⟩ := exists_orders p
  obtain ⟨u, a, b⟩ := h.eq o
  rwa [← a.tsum_eq, o.eq_dwell f] at b

theorem Tracks.nonneg (h : Tracks M ψ H) (l : ∀ σ, 0 ≤ ψ σ) (p : P) : -(M * (z p + z' p)) ≤ H p := by
  obtain ⟨τ, o, -⟩ := exists_orders p
  obtain ⟨u, a, b⟩ := h.eq o
  linarith [a.nonneg fun σ => mul_nonneg (o.nonneg σ) (l σ), abs_le.1 b]

end Base.Infinity

variable (P) in
theorem exists_actualBand (d : 0 < δ) : ∃ C ≥ 0, ∀ a b ε : ℝ, a ≤ b → ε = 1 ∨ ε = -1 → letI M := C * exp (C * (|a| + |b|))
    ∃ H : P → ℝ, IsConvex H ∧ SizeLE H M ∧ (∀ p, z p = 0 ∨ z' p = 0 → |H p - ε * tauFunctional (plateau a b δ) p| ≤ M * (z p + z' p)) ∧
      ∀ p, -(M * (z p + z' p)) ≤ ε * H p := by
  refine (Base.Infinity.exists_tracks P d).imp fun C => .imp_right fun h a b ε l e => ?_
  have e : |ε| = 1 := (abs_eq zero_le_one).2 e
  obtain ⟨H, c, t⟩ := h a b ε l e
  refine ⟨H, c, t.size, fun p f => by simpa only [tauFunctional, mul_left_comm _ ε, tsum_mul_left] using t.finite f, ?_⟩
  simpa only [e, one_mul] using (t.mul ε).nonneg fun σ => mul_assoc ε .. ▸ mul_nonneg (mul_self_nonneg ε) (plateau_nonneg l d)

end GaussianTensorProducts
