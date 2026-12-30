import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.OrderOfVanishing
import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.EisensteinTheorem
import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.TaylorExpansion
import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.MeromorphicLemmas

noncomputable section

open IntermediateField WithZero

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

theorem exists_disc {ℓ : ℕ} (prime : ℓ.Prime) (ne : ℓ ≠ p) (ι : Ω →+* 𝕂) {τ : Ω} {τ₀ : ℚ_[p]} (rational : ι τ = algebraMap ℚ_[p] 𝕂 τ₀)
    (out : τ ∉ Set.range (algebraMap k Ω)) [Algebra.IsAlgebraic k⟮τ⟯ Ω] (S : Finset Ω) :
    ∃ (M : IntermediateField k Ω) (I : Type) (v : I → Valuation M ℤᵐ⁰) (c₀ : I), τ ∈ M ∧
      (∀ x ∈ Algebra.adjoin k (S : Set Ω), ∃ y : M, (y : Ω) = x ∧ ∀ c, v c y ≤ 1) ∧
      (∀ u : M, (∀ c, (ℓ : ℤ) ∣ log (v c u)) → ∃ α : M, α ^ ℓ = u) ∧ (∃ y : M, 1 < v c₀ y) ∧
      ∀ (g : Gal(𝕂/ℚ_[p])) (γ : Ω ≃+* Ω) (γ₀ : k ≃+* k), (∀ x, ι (γ x) = g (ι x)) →
        (∀ x, γ (algebraMap k Ω x) = algebraMap k Ω (γ₀ x)) →
        (∀ x, γ x ∈ M ↔ x ∈ M) ∧ ∀ x y : M, (y : Ω) = γ x → v c₀ y = v c₀ x := by
  obtain ⟨m, θ, taylor, bdd⟩ := Disc.exists_isTaylor_bounded ι out S
  have const : ∀ x : k, θ (algebraMap k Ω x) ∈ Bounded p := fun x => by
    rw [taylor.const]; exact isBounded_C _
  choose w order using fun c : {c : 𝕂 // ‖c‖ < 1} => exists_isOrder c.2
  set M := Disc.fractions (Bounded p) θ const
  have mem : ∀ x, x ∈ M ↔ ∃ r s : Bounded p, s ≠ 0 ∧ θ x * s = r := fun _ => Iff.rfl
  have mem' : ∀ x, θ x ∈ Bounded p → x ∈ M := fun x h => (mem x).2 ⟨⟨_, h⟩, 1, one_ne_zero, by simp⟩
  have ex : ∀ c, ∃ v : Valuation M ℤᵐ⁰, ∀ (x : M) (r s : Bounded p), θ x * s = r → v x * w c s = w c r := fun c =>
    Disc.exists_valuation (θ.comp (algebraMap M Ω)) (fun x => (mem x).1 x.2) (w c) (order c).eq_zero
  choose v hv using ex
  have hv' : ∀ c (x : M) (r : Bounded p), θ x = r → v c x = w c r := fun c x r h => by
    have := hv c x r 1 (by simp [h])
    rwa [map_one, mul_one] at this
  have hX : PowerSeries.X ∈ Bounded p := by
    have := isBounded_X_sub (0 : 𝕂)
    rwa [map_zero, sub_zero] at this
  have hτ : τ ∈ M := mem' τ (by
    rw [taylor.gen]
    exact add_mem (isBounded_C _) (mul_mem (isBounded_C _) hX))
  obtain ⟨q, c, hc, hq⟩ := Disc.exists_rat τ₀ m
  let c₀ : {c : 𝕂 // ‖c‖ < 1} := ⟨algebraMap ℚ_[p] 𝕂 c, by rwa [norm_algebraMap']⟩
  refine ⟨M, _, v, c₀, hτ, fun x hx => ?_, fun u hu => ?_, ?_, fun g γ γ₀ above base => ?_⟩
  · have h : θ x ∈ Bounded p := by
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact bdd x hx
      | algebraMap x => exact const x
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    refine ⟨⟨x, mem' x h⟩, rfl, fun c => ?_⟩
    rw [hv' c _ ⟨_, h⟩ rfl]
    exact (order c).le_one _
  · by_cases u0 : u = 0
    · exact ⟨0, by rw [u0, zero_pow prime.ne_zero]⟩
    obtain ⟨r, s, s0, e⟩ := (mem u).1 u.2
    have e' : θ u * (s ^ ℓ : Bounded p) = (r * s ^ (ℓ - 1) : Bounded p) := by
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow, ← e, mul_assoc, ← pow_succ',
        Nat.sub_add_cancel prime.one_le]
    obtain ⟨f, hf⟩ := exists_pow_eq_of_dvd order prime ne (f := r * s ^ (ℓ - 1)) fun c => by
      rw [← hv c u _ _ e', map_pow, log_mul ((v c).ne_zero_iff.2 u0)
        (pow_ne_zero _ fun h => s0 ((order c).eq_zero _ h)), log_pow, nsmul_eq_mul]
      exact dvd_add (hu c) (dvd_mul_right _ _)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (u : Ω) prime.pos
    have h : θ α * s ∈ Bounded p := Disc.mem_of_pow_eq prime.pos f.2 (by
      rw [mul_pow, ← map_pow, hα, ← Subalgebra.coe_pow, e', ← hf, Subalgebra.coe_pow])
    exact ⟨⟨α, (mem α).2 ⟨⟨_, h⟩, s, s0, rfl⟩⟩, Subtype.ext hα⟩
  · let y : M := ⟨τ - algebraMap k Ω q, sub_mem hτ (M.algebraMap_mem _)⟩
    have y0 : y ≠ 0 := fun h => out ⟨q, (sub_eq_zero.1 (congrArg Subtype.val h)).symm⟩
    have hq' : ι (algebraMap k Ω q) = ι τ + (p : 𝕂) ^ m * c₀.val := by
      haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
      rw [map_ratCast, map_ratCast, ← map_ratCast (algebraMap ℚ_[p] 𝕂), hq, map_add, map_mul, map_pow, map_natCast, rational]
    have lt : v c₀ y < 1 := by
      rw [hv' c₀ y (⟨_, isBounded_X_sub c₀.val⟩ * ⟨_, isBounded_C ((p : 𝕂) ^ m)⟩) ?_]
      · exact ((order c₀).lt_one _).2 (dvd_mul_right _ _)
      · change θ (τ - algebraMap k Ω q) = (PowerSeries.X - PowerSeries.C c₀.val) * PowerSeries.C ((p : 𝕂) ^ m)
        rw [map_sub, taylor.gen, taylor.const, hq', map_add, map_mul]; ring
    refine ⟨y⁻¹, ?_⟩
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((v c₀).ne_zero_iff.2 y0))).2 lt
  · have back := Disc.equivariant rational out taylor above base
    have forth : ∀ x, PowerSeries.map (g : 𝕂 →+* 𝕂) (θ x) = θ (γ x) := fun x => by
      rw [← back x]; exact Disc.map_symm_map g.symm _
    have move : ∀ (g : Gal(𝕂/ℚ_[p])) (x y : Ω), PowerSeries.map (g : 𝕂 →+* 𝕂) (θ x) = θ y → x ∈ M → y ∈ M := by
      intro g x y h hx
      obtain ⟨r, s, s0, e⟩ := (mem x).1 hx
      refine (mem y).2 ⟨⟨_, IsBounded.map r.2 g⟩, ⟨_, IsBounded.map s.2 g⟩, fun z => s0 (Subtype.ext ?_), ?_⟩
      · have z' : PowerSeries.map (g : 𝕂 →+* 𝕂) s.val = 0 := congrArg Subtype.val z
        rw [← Disc.map_symm_map g s.val, z', map_zero]; rfl
      · rw [← h, ← map_mul, e]
    refine ⟨fun x => ⟨move g.symm _ _ (back x), move g _ _ (forth x)⟩, fun x y hy => ?_⟩
    obtain ⟨r, s, s0, e⟩ := (mem x).1 x.2
    have fix : g c₀.val = c₀.val := g.commutes c
    have h := hv c₀ y ⟨_, IsBounded.map r.2 g⟩ ⟨_, IsBounded.map s.2 g⟩ (by rw [hy, ← forth, ← map_mul, e])
    rw [(order c₀).map fix (f := s) rfl, (order c₀).map fix (f := r) (f' := ⟨_, IsBounded.map r.2 g⟩) rfl,
      ← hv c₀ x r s e] at h
    exact mul_right_cancel₀ (fun z => s0 ((order c₀).eq_zero _ z)) h

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
