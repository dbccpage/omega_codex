import Gln.Reciprocity.FontaineMazur.WittVectors.Fields
import Gln.Reciprocity.FontaineMazur.Local.Transport.Defs
import Gln.Reciprocity.FontaineMazur.Local.Transport.RegularFamilies

noncomputable section

open NumberField Function FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine
open scoped NNReal Matrix

namespace FontaineMazurTheory.Witt

variable {K Ω : Type} [Group K] [TowerGroup K] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {Λ : DepthSpace} {G : Ground Λ}
  [Registers G] (T : Tower K Ω G) {ℓ : ℕ} [Fact ℓ.Prime] {ι κ n : Type} [Finite ι] [Fintype κ] [Fintype n] [DecidableEq n]
  {C A : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)] [∀ k, AddCommGroup (A k)] [∀ k, Finite (A k)]

theorem exists_periods {M : Window.Models} (windows : Window.HasWindows G T.places M) (e : Ω →+* PadicAlgCl ℓ)
    {ρ : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]} (cont : Continuous ρ) (w : ℕ) {Ψ : ι → ℕ → κ → n → Bmax ℓ}
    (period : ∀ i k b, Periods.IsPeriod (fun g => ρ (Periods.restrict e g)) w (Ψ i k b)) (small : ∀ i k b a, IsSmall (Ψ i k b a))
    {S : ℕ → Set (Bmax ℓ)} (finite : ∀ k, (S k).Finite) (hS : ∀ k, ∀ x ∈ S k, IsSmall x)
    {r : ℕ} (hr : 0 < r) (eC : ∀ k, C k ≃+ (κ → ZMod (ℓ ^ (r * k)))) (eA : ∀ k, A k ≃+ (n → ZMod (ℓ ^ (r * k))))
    {ρA : ∀ k, Gal(Ω/ℚ) → A k →+ A k}
    (hρ : ∀ k γ m, eA k (ρA k γ m) = (ρ γ).map (PadicInt.toZModPow (r * k)) *ᵥ eA k m) :
    ∃ (N : ℕ → Level Ω) (y : ι → ∀ k, Pt K → G.points.Point (C k × A k)), T.IsMild ℓ N ∧ (∀ i, T.IsRegularFamily N 1 (y i)) ∧
      ∀ᶠ s in T.generic ℓ, (∀ i 𝔔, T.IsPeriod s ρA 𝔔 (y i)) ∧ ∃ γ : ℕ → Gal(Ω/ℚ), ∀ E : s.Model G,
        ∃ O : Periods.Operators ℓ E fun k => r * k, (∀ k, S k ⊆ O.ring k) ∧ (∀ i k b a, Ψ i k b a ∈ O.ring k) ∧
          ∀ i (j : ℕ → ℕ) (φ : ℕ → Pt K), (∀ k, (φ k).u = j k * Real.log ℓ) →
            E.dim (E.group fun k => y i k (s.point k * φ k)) = E.entropy C ∧
            ∀ c m, (E.pair c m ∈ E.group fun k => y i k (s.point k * φ k)) →
              O.Obeys w (Ψ i) j (fun b => E.proj b (E.map (fun k => (eC k).toAddMonoidHom) c)) fun a =>
                E.proj a (E.map (fun k => (eA k).toAddMonoidHom) (E.map (fun k => ρA k (γ k * T.gal (φ k).sheet)) m)) := by
  obtain ⟨c, witness⟩ := eventually_hasWitness e
  choose N N₁ N₂ W rows sets narrow regular meas cover h using fun k =>
    exists_equations e T windows (witness (r * k)) cont (period · k) (small · k) (finite k) (hS k)
  refine ⟨N, fun i k x => G.points.relabel (ofCoordinates (eC k) (eA k)).toEquiv ((W k x.u).solutionGroupPoint (rows k i (T.gal x.sheet))), ?_,
    fun i => Tower.IsRegularFamily.relabel ⟨1, 2, ?_⟩ _, ?_⟩
  · generalize Fintype.card n * Fintype.card n + 1 = a at narrow
    refine T.isMild_of_exponent Fact.out ((1 + (2 * ((3 + r + ℓ * r) * r) + r * a)) * 2) 2 ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with k one
    refine (narrow k).exponent_le.trans ?_
    rw [degreeBound, Nat.log_pow (Nat.Prime.one_lt Fact.out)]
    push_cast
    linear_combination (2 * (k + 1) + 12 * r * k + 2 * r * a * k : ℝ) * one
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 ^ 20 * ((Fintype.card n + Fintype.card (κ ⊕ n)) * r * ℓ + 1) : ℝ)] with k one large
    exact regular k i _ (by rw [Nat.cast_mul]; linear_combination (k : ℝ) * large + 2 ^ 20 * one)
  filter_upwards [T.generic_subset ℓ sets meas cover] with s sub
  choose τ θ band witness inS mem encodes using fun k => h k _ (s.isBand k) (sub k)
  have : s.scale.Moderate fun k => ZMod (ℓ ^ (r * k)) := s.moderate (r * Real.log ℓ) fun k => by
    rw [Nat.card_zmod, Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_right_comm]
    gcongr
    linarith
  have below : Below s.δ s.u := ⟨s.δ_pos, s.δ_le_half⟩
  have comparable (k) : Real.exp (s.u k - 1 - √(r * k : ℕ)) ≤ s.δ k := by grw [← s.le_δ, ← Nat.le_mul_of_pos_left k hr]
  have mul (k γ γ' m) : ρA k γ (ρA k γ' m) = ρA k (γ * γ') m := (eA k).injective (by simp [hρ, Matrix.map_mul])
  refine ⟨fun i 𝔔 => ⟨fun x _ => isCrudeSubgroup_solutions _ W eC eA _ fun k => (encodes k i _).free, fun x le g _ E c m => ?_⟩, τ, fun E =>
    ⟨operators band below E witness comparable, inS, fun i k => mem k i, fun i j φ hφ =>
      ⟨dim_solutions W eC eA E fun k => (encodes k i _).free, fun c m hm =>
        obeys eC eA band witness (mem · i) (fun k => encodes k i _) (fun k => hρ k _) below comparable E j ?_⟩⟩⟩
  · have key (γ γ' g : ℕ → Gal(Ω/ℚ)) (eq : ∀ k, γ k * g k = γ' k) (m) := map_mem_solutions (c := c) (m := m) (g := fun k => ρA k (g k))
      eC eA band witness (mem · i) (fun k => encodes k i (γ k)) (fun k => hρ k _) (fun k => encodes k i (γ' k))
      (fun k m => by rw [mul, mul_assoc, eq, hρ]) (below.mono le) E
    simp only [Pt.mul_u, Pt.mul_sheet, add_zero, map_mul]
    refine ⟨key _ _ _ (fun _ => rfl) m, fun hm => ?_⟩
    have := key (fun k => T.gal (x k).sheet * T.gal (g k)) _ (fun k => (T.gal (g k))⁻¹) (fun _ => mul_inv_cancel_right ..) _ hm
    rwa [Elements.map_map_eq_self _ fun k a => (eA k).injective (by rw [mul, hρ]; simp)] at this
  · simp only [Pt.mul_u, Pt.mul_sheet, hφ, Pt.central_u, Pt.central_sheet, one_mul] at hm
    exact hm

end FontaineMazurTheory.Witt
