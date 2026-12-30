import Gln.GaussianModel.RankTwo.Heights.Exponents.NeutralLattices
import Gln.GaussianModel.RankTwo.Heights.Sections.Basic

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Filter Topology

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {X Y : Sys (Fun E)} {C H H' c : ℝ} {u : MainLog} {δ ε η η' : ℝ} {e e' : 𝓛.Q.P → ℝ} {T : Set Site} {α : Type*}

variable (𝓛) in
structure Scalar (H : ℝ) (X : Sys (Fun E)) : Prop where
  isScalar : IsScalar X
  size (i) : 𝓛.HasSize i H X

namespace Scalar

theorem of {Z} (h : 𝓛.Scalar T H Z) : Scalar 𝓛 H (sys (Fun.const E ⊤) (Fun.const E Z)) := by rw [Lax.map_top]; exact ⟨h.isScalar, h.hasSize⟩

theorem const {N} (n : 𝓛.neutral N) (p : 0 < rk N) : Scalar 𝓛 0 (sys (Fun.const E N) ⊥) := ⟨⟨N, ⊥, by simpa, by simp⟩, fun _ => .const n p⟩

protected theorem one : Scalar 𝓛 0 1 := by simpa [Sys.one_def] using const (𝓛 := 𝓛) (Class.top _) (by simp)

theorem mono (h : Scalar 𝓛 H X) (l : H ≤ H') : Scalar 𝓛 H' X := ⟨h.1, fun i => (h.2 i).mono l⟩

protected theorem mul (h : Scalar 𝓛 H X) (k : Scalar 𝓛 H' Y) : Scalar 𝓛 (H + H') (X * Y) := by
  refine ⟨?_, fun i => (h.2 i).mul (k.2 i)⟩
  obtain ⟨N, Z, p, rfl⟩ := h.1; obtain ⟨N', Z', p', rfl⟩ := k.1
  obtain ⟨T, t, _, _⟩ := Sys.exists_sites N Z
  obtain ⟨_, _, U, -, _, _, _, e⟩ := (sys N' Z').exists_off t
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  refine ⟨N ⊓ perm g N', Z ⊔ perm g Z', ?_, ?_⟩
  · rw [excess_mul_of_indep]; simp [p, p']
  · rw [Hom.map_inf, Hom.map_sup, ← sys_mul (S := T) (by sites) (by sites) (by sites) (by sites)]; simp [SitedFieldEmbedding.map_perm]

protected theorem pow (h : Scalar 𝓛 H X) : ∀ n : ℕ, Scalar 𝓛 (n * H) (X ^ n)
  | 0 => by simpa using .one
  | n + 1 => by simpa [add_mul, pow_succ] using (h.pow n).mul h

end Scalar

theorem exists_power (h : 𝓛.Sections C) (t : T.Countable) (p : 0 < c) (e : 0 < ε) : ∃ U Z Γ, Disjoint T U ∧ 𝓛.Scalar U (C * c) Z ∧ 𝓛.neutral Γ ∧ On U Γ ∧
    𝓛.Likely ε fun u => len (lat (𝓛.emb u Γ)) (sub (𝓛.emb u Z) ⊔ ball c) ≤ (1 - rk Z) * ε ∧
      len (ball c) (lat (𝓛.emb u Γ) ⊔ sub (𝓛.emb u Z) ⊔ ball (c + c)) ≤ (1 - rk Z) * ε := by
  obtain ⟨U, Z, Γ, d, z, n, o, power⟩ := h.power t p (ε := ε ^ 2 / (3 * c)) (by positivity)
  have := z.pos
  have a := power.le.likely (η := ε / 3) (fun _ => len_nonneg ..) (mul_pos z.pos e) (le_of_eq (by field_simp))
  have b := (power.ge (θ := c + c) (by positivity)).likely (η := 2 * ε / 3) (fun _ => len_nonneg ..) (mul_pos z.pos e) (le_of_eq (by field_simp; ring))
    (Heights.bdd_len (fun _ => le_rfl) fun _ => le_sup_right)
  exact ⟨U, Z, Γ, d, z, n, o, by simpa only [Legs.embeddedLattice, pow_unit] using (a.and b).of_le (by linarith)⟩

namespace NeutralLattice

def Tight (σ : NeutralLattice 𝓛) (u : MainLog) (e : 𝓛.Q.P → ℝ) (δ η : ℝ) : Prop := ∃ f, Bdd f ∧ 𝓛.Q.w f ≤ η ∧ ∀ z, Exponents.Tight (σ.law u z) (e z) δ (f z)

variable {σ τ : NeutralLattice 𝓛}

theorem Tight.mono (h : σ.Tight u e δ η) (l : η ≤ η') : σ.Tight u e δ η' := h.imp fun _ h => ⟨h.1, h.2.1.trans l, h.2.2⟩

theorem Tight.gap (h : σ.Tight u e δ η) (p : 0 < δ) (z : ∀ z, 0 ≤ e z) {s : 𝓛.Q.P → ℝ} (l : ∀ z, s z ∈ Set.Icc 0 c) (b : Bdd e := by fun_prop) :
    (𝓛.Q.w fun z => |gap (σ.law u z) (s z) - max (s z - e z) 0|) ≤ δ + c * η := by
  obtain ⟨f, _, small, h⟩ := h
  have := Bdd.of_mem l
  have : 0 ≤ c := 𝓛.Q.w.nonempty.elim fun z => (l z).1.trans (l z).2
  grw [← small]
  exact (𝓛.Q.w.mono fun x => (h x).gap p (z x) (max_le (l x).2 this)).trans (by simp)

theorem law_self (h : σ.Γ = σ.N) (u z) : σ.law u z = .dirac 0 := by
  rw [law, h, Exponents.law, ← expLaw_sup_sub, expLaw_self (by simpa using (σ.excess_emb_pos u z).ne')]

theorem exists_prod (σ : α → NeutralLattice 𝓛) (s : Finset α) : ∃ τ : NeutralLattice 𝓛, τ.sys = ∏ a ∈ s, (σ a).sys ∧
    ∀ u (e : α → _) δ η, (∀ a ∈ s, (σ a).Tight u (e a) δ η) → τ.Tight u (fun z => ∑ a ∈ s, e a z) δ (s.card * η) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨scalar (Z := ⊥) Set.countable_empty (Class.top _) (by simp) (by simp) (by simp), by simp [sys, Sys.one_def],
      fun u _ _ _ _ => ⟨fun _ => 0, .const _, by simp, fun z x => ?_⟩⟩
    rw [law_self rfl]; simp
  | cons a s _ ih =>
    obtain ⟨τ, e, ih⟩ := ih
    obtain ⟨ρ, d, e', same, -⟩ := (σ a).exists_off τ.countable
    refine ⟨ρ.mul τ d.symm, by rw [sys_mul, e, e', Finset.prod_cons], fun u e δ η h => ?_⟩
    obtain ⟨⟨f, b, l, k⟩, h⟩ := (Finset.forall_mem_cons ..).1 h
    obtain ⟨g, b', l', k'⟩ := ih u e δ η h
    exact ⟨_, b.add b', by simp only [Weight.map_add, Finset.card_cons]; push_cast; linarith,
      fun z => by simpa only [law_mul, same, Finset.sum_cons] using (k z).conv (k' z)⟩

variable (σ τ) in
def sum (d : Disjoint σ.T τ.T) : NeutralLattice 𝓛 := (σ.mul τ d).withSub (Γ := σ.Γ ⊓ τ.N ⊔ σ.N ⊓ τ.Γ) Set.countable_empty
  (Class.sup _ (Class.inf _ σ.neutral τ.source) (Class.inf _ σ.source τ.neutral)) (sup_le (inf_le_inf_right _ σ.le) (inf_le_inf_left _ τ.le))
  (by have ⟨_, _, _⟩ := σ.on_sites; have ⟨_, _, _⟩ := τ.on_sites; rw [mul_T]; sites)

theorem sys_sum (d : Disjoint σ.T τ.T) : (σ.sum τ d).sys = σ.sys * τ.sys := sys_mul d

variable (σ) in
def cdf (u : MainLog) (z : 𝓛.Q.P) : ℝ → ℝ := Exponents.cdf (𝓛.emb u σ.N) (𝓛.emb u σ.Γ) (σ.B u z)

theorem cdf_sum (d : Disjoint σ.T τ.T) (u z t) : (σ.sum τ d).cdf u z t = 1 - (1 - σ.cdf u z t) * (1 - τ.cdf u z t) := by
  have ⟨_, _, _, b⟩ := σ.on_sites; have ⟨_, _, _, b'⟩ := τ.on_sites; have := b' u z
  simpa [cdf, sum] using cdf_min (by sites) (by sites) (b u z) (by sites) (by sites) (by sites) (σ.emb_le u) (τ.emb_le u)
    (by simpa using red_sup (Class.inf _ σ.neutral τ.source) (Class.inf _ σ.source τ.neutral) u) (σ.excess_emb_pos u z) (τ.excess_emb_pos u z) t

theorem exists_pow (h : 𝓛.Sections C) (σ : NeutralLattice 𝓛) (m : ℕ) (p : 0 < c) (l : c ≤ δ) (e : 0 < ε) : ∃ (τ : NeutralLattice 𝓛) (Z : _), Scalar 𝓛 (C * c) Z ∧
    τ.sys = (σ.sys * Z) ^ m ∧ 𝓛.Likely ε fun u => τ.Tight u (fun z => m * (c - gap (σ.law u z) c)) δ (m * (2 * (c / δ) ^ 2)) := by
  have := p.trans_le l
  obtain ⟨U, Z, Γ, d, z, n, o, power⟩ := exists_power h σ.countable p (ε := min ε (c / 4 * (c / δ) ^ 2)) (by positivity)
  let π := scalar z.countable n o z.on_sites z.rk_lt
  obtain ⟨τ, eq, tight⟩ := exists_prod (fun _ => σ.sum π d) (.range m)
  refine ⟨τ, π.sys, .of z, by simpa [sys_sum (τ := π) d] using eq, (power.of_le (min_le_left ..)).mono fun u ⟨a, b⟩ => ?_⟩
  suffices (σ.sum π d).Tight u (fun z => c - gap (σ.law u z) c) δ (2 * (c / δ) ^ 2) by simpa [mul_sub] using tight u _ _ _ fun _ _ => this
  refine ⟨fun x => (c / δ) ^ 2 + 2 / c * (c + 2 * gap (π.law u x) c - gap (π.law u x) (2 * c)), by fun_prop, 𝓛.Q.w.le_const fun x => ?_, fun x =>
    tight_min (σ.emb_le u) (π.emb_le u) (emb_le _ u) (σ.excess_emb_pos u x) (π.excess_emb_pos u x) (excess_emb_pos _ u x) (cdf_sum d u x) p l⟩
  have g (t) : len (lat (𝓛.emb u Γ)) (sub (𝓛.emb u Z) ⊔ ball t) = (1 - rk Z) * gap (π.law u x) t := by simpa [π, sup_comm] using π.len_eq u x t
  have k := le_len_double (𝓛.emb u Γ) (𝓛.emb u Z) p.le
  have := z.pos
  grw [min_le_right] at a b
  rw [g] at a; rw [g, g, Emb.rk_eq] at k
  grw [show c + 2 * gap (π.law u x) c - gap (π.law u x) (2 * c) ≤ c / 2 * (c / δ) ^ 2 from le_of_mul_le_mul_left (by rw [two_mul c]; linarith) z.pos]
  exact le_of_eq (by field_simp; ring)

end NeutralLattice
end RankTwoForms.Heights.Exponents
