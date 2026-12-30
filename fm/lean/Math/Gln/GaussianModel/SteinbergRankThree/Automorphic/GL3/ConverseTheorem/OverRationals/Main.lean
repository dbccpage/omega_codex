import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.AutomorphicInduction

noncomputable section
namespace AutomorphicGLn.Converse.Rational
open AutomorphicGLn.Statement Filter

variable {Q : RationalCuspForms} {k k₀ : Type} [Field k] [NumberField k] [Field k₀] [NumberField k₀] {χ χ₀ : Q.Form → Q.Form} {p : ℕ}

variable (k) in
def Twists (χ : Q.Form → Q.Form) : Prop :=
  ∀ π, ∀ p : ℕ, p.Prime → ¬p ∣ Q.cond π ∨ quadChar k p ≠ 0 → Q.α (χ π) p = (Q.α π p).map (quadChar k p * ·)

theorem Twists.params (h : Twists k χ) (hp : p.Prime) (ne : quadChar k p ≠ 0) (l : Multiset Q.Form) :
    Q.params (l.map χ) p = (Q.params l p).map (quadChar k p * ·) := by
  simp only [RationalCuspForms.params, Multiset.bind_map, Multiset.map_bind, h _ p hp (.inr ne)]

theorem Twists.ramified_twist_of_unramified (H : Q.RationalCuspFormHypotheses) (h : Twists k χ) (hp : p.Prime) (e : quadChar k p = 0) {π} (un : 0 ∉ Q.α π p) :
    0 ∈ Q.α (χ π) p := by
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (H.card_α π p hp ▸ H.rank_pos π)
  rw [h π p hp (.inl (mt (H.ramified π p hp).2 un)), e]
  exact Multiset.mem_map.2 ⟨z, hz, zero_mul _⟩

theorem exists_half [IsImaginaryQuadratic k] [IsImaginaryQuadratic k₀] (H : Q.RationalCuspFormHypotheses) {d S t Θ Θ₀}
    (ht : ∀ p : ℕ, p.Prime → p ∉ S → Multiset.card (t p) = d) (D : IsDouble Q k d S t Θ) (D₀ : IsDouble Q k₀ d S t Θ₀)
    (h : Twists k χ) (h₀ : Twists k₀ χ₀) {l : ℕ} (hl : l.Prime) (zero : quadChar k l = 0) (ne : quadChar k₀ l ≠ 0)
    (un : 0 ∉ Q.params Θ₀ l) : ∃ π ≤ Θ₀, (π.map Q.rank).sum = d ∧
      ∀ p : ℕ, p.Prime → p ∉ S → ¬p ∣ (NumberField.discr k).natAbs ∧ quadChar k p = 1 → Q.params π p = t p := by
  classical
  have swap : Θ + Θ.map χ₀ = Θ₀ + Θ₀.map χ := params_injective H <| by
    filter_upwards [D.large, D₀.large, eventually_unramified k, eventually_unramified k₀] with p a a₀ b b₀ hp
    simp only [params_add, h.params hp (quadChar_ne_zero hp b), h₀.params hp (quadChar_ne_zero hp b₀), a hp, a₀ hp,
      Multiset.map_add, Multiset.map_map, Function.comp, mul_left_comm (quadChar k p)]
    exact add_add_add_comm ..
  have fixed : Θ.map χ = Θ := params_injective H <| by
    filter_upwards [D.large, eventually_unramified k] with p a b hp
    simp [h.params hp (quadChar_ne_zero hp b), a hp, ← mul_assoc, quadChar_mul_self hp b, add_comm]
  let π := Θ.filter (0 ∉ Q.α · l)
  have un' (σ) (m : σ ∈ Θ₀) : 0 ∉ Q.α σ l := fun z => un (Multiset.mem_bind.2 ⟨σ, m, z⟩)
  have half : π + π.map χ₀ = Θ₀ := by
    have := congrArg (Multiset.filter (0 ∉ Q.α · l)) swap
    rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 un', (Multiset.filter_eq_nil (s := Θ₀.map χ)).2
      (Multiset.forall_mem_map_iff.2 fun σ m => not_not.2 (h.ramified_twist_of_unramified H hl zero (un' σ m))), add_zero, Multiset.filter_map] at this
    rw [← this]
    congr 2
    exact Multiset.filter_congr fun σ _ => by simp [h₀ σ l hl (.inr ne), ne]
  have rank : (π.map Q.rank).sum = d := by
    have := card_params H Θ₀ hl
    rw [D₀.rank, ← half, params_add, h₀.params hl ne, Multiset.card_add, Multiset.card_map, card_params H π hl] at this
    omega
  obtain ⟨rest, e⟩ : ∃ rest, Θ = π + π.map χ + rest := Multiset.le_iff_exists_add.1 <| by
    refine le_of_le_of_eq (add_le_add le_rfl (Multiset.le_filter.2 ⟨?_, ?_⟩)) (Multiset.filter_add_not (0 ∉ Q.α · l) Θ)
    · exact (Multiset.map_le_map (Multiset.filter_le ..)).trans fixed.le
    · exact Multiset.forall_mem_map_iff.2 fun σ m => not_not.2 (h.ramified_twist_of_unramified H hl zero (Multiset.mem_filter.1 m).2)
  refine ⟨π, (Multiset.le_add_right ..).trans half.le, rank, fun p hp hS ⟨a, b⟩ => ?_⟩
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun z => ?_) (by rw [ht p hp hS, card_params H π hp, rank])
  have := congrArg (fun Θ => (Q.params Θ p).count z) e
  simp only [D.split p hp hS a b, params_add, h.params hp (b ▸ one_ne_zero), b, one_mul, Multiset.map_id', Multiset.count_add] at this
  omega

end Rational
open AutomorphicGLn.Statement Filter Rational

theorem rationalTheorem {Q : RationalCuspForms} {F : AllForms} (H : Q.RationalCuspFormHypotheses)
    (B : ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], Q.BaseChange (F k))
    (T : ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], (F k).ConverseTheorem) : Q.ConverseTheorem F := by
  intro d S t ht nice
  obtain ⟨k₀, _, _, _, -⟩ := exists_field 0
  obtain ⟨Θ₀, D₀⟩ := exists_double H (B k₀) (T k₀) ht (nice k₀)
  have fails (π : Multiset Q.Form) : ∀ᶠ x : ℕ in atTop,
      (∀ p ≤ x, p.Prime → p ∉ S → Q.params π p = t p) → ∀ p : ℕ, p.Prime → p ∉ S → Q.params π p = t p := by
    obtain h | ⟨p, h⟩ := forall_or_exists_not fun p : ℕ => p.Prime → p ∉ S → Q.params π p = t p
    exacts [.of_forall fun _ _ => h, (eventually_ge_atTop p).mono fun x le all => (h (all p le)).elim]
  obtain ⟨x, hx⟩ := eventually_atTop.1 ((Θ₀.powerset.finite_toSet.eventually_all.2 fun π _ => fails π).and
    ((eventually_unramified k₀).and (eventually_zero_notMem H Θ₀)))
  obtain ⟨k, _, _, _, split, l, large, hl, zero⟩ := exists_field x
  obtain ⟨Θ, D⟩ := exists_double H (B k) (T k) ht (nice k)
  choose χ h using (B k).twist
  choose χ₀ h₀ using (B k₀).twist
  obtain ⟨-, a, b⟩ := hx l large.le
  obtain ⟨π, le, rank, good⟩ := exists_half H (fun p hp h => (ht p hp h).1) D D₀ h h₀ hl zero (quadChar_ne_zero hl a) (b hl)
  refine ⟨π, rank, fun p hp hS => ?_⟩
  have e := (hx x le_rfl).1 π (Multiset.mem_powerset.2 le) (fun p le hp hS => good p hp hS (split p le hp)) p hp hS
  refine ⟨e, fun σ m dvd => ?_⟩
  simpa using (ht p hp hS).2 0 (e ▸ Multiset.mem_bind.2 ⟨σ, m, (H.ramified σ p hp).2 dvd⟩)

end AutomorphicGLn.Converse
