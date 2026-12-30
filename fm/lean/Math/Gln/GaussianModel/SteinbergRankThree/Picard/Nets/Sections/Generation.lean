import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.LocalGeneration
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.GlobalApproximation
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Twists

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H κ : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [MulAction Γ H]
  [IsLamination P Γ H] [LeafAction P Γ] {p : Polarisation P Γ} {ν μ : Line P Γ H} {w : ℝ} [Fintype κ] {q : κ → σ → H → P → Cl} {y : σ → H → P → Cl}

theorem IsSect.of_mem (h : IsSect 0 μ w y) (e : ∀ γ z, ν.factor γ z = μ.factor γ z) (b : ∀ R g, (y · g) ∈ bounded σ w R (ν.ω g)) : IsSect 0 ν w y :=
  ⟨h.1, by simpa [mem_bounded] using b, by simpa only [e] using h.smul⟩

def shadeLine {s : H → P → ℝ≥0} (h : IsShade σ Γ p.ω s) : Line P Γ H where
  __ := Line.polar H p
  ω g z := s g z * p.ω z
  keeps γ g z := by rw [h.smul, mul_left_comm]; exact congrArg _ (p.keeps γ z)
  step R := let ⟨i, _⟩ := σ.𝒰.nonempty_of_mem univ_mem; (h.isMetric.step R).map fun f z => f i z * p.ω z
  nef g := (h.nef g).semiample

namespace IsNet

variable (h : IsNet μ w q) (o : 0 < w)
include h o

variable (p) in
theorem generate_patch (R) : ∃ R', ∀ ν ξ : Line P Γ H, ξ = Fintype.card κ • μ + ν + .polar H p + .polar H p → ∀ Z C, IsCompact C → Z ⊆ C →
    MeasurableSet Z → Bundles.Alone P Γ R' Z → ∀ y : σ → H → P → Cl, IsSect 0 (ξ + μ) w y → ∃ a : κ → σ → H → P → Cl, (∀ c, IsSect 0 ξ w (a c)) ∧
      ∀ g ∈ Z, ((y - ∑ c, a c * q c) · g) ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ • (ξ + μ).ω g) := by
  obtain ⟨R', ge, R'', near⟩ := ((eventually_ge_atTop R).and (exists_near σ H p R)).exists
  refine ⟨R'', fun ν ξ e Z C c s m alone y k => ?_⟩
  have : Nonempty H := (IsLamination.transversal (P := P) (Γ := Γ) (H := H)).dense.nonempty
  have e₁ (g) : μ.ω g ^ Fintype.card κ * (ν + .polar H p + .polar H p).ω g = ξ.ω g := by ext1; simp [e, mul_assoc]
  have e₂ (g) : μ.ω g ^ (Fintype.card κ + 1) * (ν + .polar H p + .polar H p).ω g = (ξ + μ).ω g := by rw [pow_succ, mul_right_comm, e₁]; rfl
  choose A fn b l using fun g => h.local_generate o R' g ((ν + .polar H p + .polar H p).nef g) (k.isFn · g) (e₂ g ▸ k.mem R' g)
  simp only [e₁, e₂] at b l
  obtain ⟨u, st, r⟩ := exists_isStep_of_fine (((k.fine inv_ell_pos R).and ((eventually_all.2 fun c => (h.power c).1.fine inv_ell_pos R).and
    ((ξ.step R').fine.and (μ.step R).fine))).mono fun Z h g m x n => And.intro (h.1 g m x n) <| And.intro (h.2.1 · g m x n) <|
      And.intro (h.2.2.1 x n g m) (h.2.2.2 x n g m)) c
  simp only [funext_iff, Subtype.forall] at r
  choose a sect n using fun j => near _ ξ e Z C c s m alone w o _ (st.map (A · j)) (fun _ => fn _ _)
    fun g m => bounded_mono le_rfl (fun z n => ((r g (s m)).2.2.1 z n).le) (b _ _)
  refine ⟨a, sect, fun g m => mem_bounded.2 ?_⟩
  obtain ⟨r₁, r₂, r₃, r₄⟩ := r g (s m)
  filter_upwards [mem_bounded.1 r₁, mem_bounded.1 (l (u g)), eventually_all.2 fun c => (mem_bounded.1 (r₂ c)).and <| (mem_bounded.1 (b (u g) c)).and <|
    (mem_bounded.1 (n c g m)).and (mem_bounded.1 ((h.power c).1.mem R g))] with i x l k z r
  have r' := region_mono ge r
  specialize l z r'; simp only [Pi.smul_apply, Line.add_ω, r₃ z r', r₄ z r] at l
  convert ultra_sub (ultra_add (x z r) l) (ultra_sum (s := .univ) fun c _ => ultra_add (x := (q c i g z - q c i (u g) z) * A (u g) c i z)
    (y := (a c i g z - A (u g) c i z) * q c i g z) ?_ ?_) using 2
  · simp [mul_sub, mul_comm]
  · exact (nnnorm_mul ..).trans_le ((mul_le_mul' ((k c).1 z r) ((k c).2.1 z r')).trans_eq (by simp [r₃ z r']; ring))
  · exact (nnnorm_mul ..).trans_le ((mul_le_mul' ((k c).2.2.1 z r) ((k c).2.2.2 z r)).trans_eq (by simp; ring))

omit o in
theorem isSect_sub (k : IsSect 0 (ν + μ) w y) {a : κ → σ → H → P → Cl} (s : ∀ c, IsSect 0 ν w (a c)) : IsSect 0 (ν + μ) w (y - ∑ c, a c * q c) :=
  k.sub (.sum fun c _ => by simpa using (s c).mul (h.power c).1)

theorem generate_once {ξ} (e : ξ = Fintype.card κ • μ + ν + 3 • .polar H p) (k : IsSect 0 (ξ + μ) w y) :
    ∃ a : κ → σ → H → P → Cl, (∀ c, IsSect 0 ξ w (a c)) ∧ ∀ R g, ((y - ∑ c, a c * q c) · g) ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ • (ξ + μ).ω g) := by
  lamination_instances P Γ H
  obtain ⟨x⟩ := (IsLamination.transversal (P := P) (Γ := Γ) (H := H)).dense.nonempty
  obtain ⟨W, op, m, c⟩ := exists_isOpen_mem_isCompact_closure x
  obtain ⟨R, col⟩ := exists_colouring (p := p) op ⟨x, m⟩ c
  obtain ⟨R', patch⟩ := h.generate_patch p o R
  obtain ⟨C, peak, alone⟩ := col R'
  refine C.net.shade_induction (σ := σ) (Q := fun s => ∃ a : κ → σ → H → P → Cl, (∀ c, IsSect 0 ξ w (a c)) ∧
    ∀ R g, ((y - ∑ c, a c * q c) · g) ∈ bounded σ w R (s g * (ξ + μ).ω g)) p.ample.isMetric
    (fun s l => ⟨0, fun _ => .zero, fun R g => bounded_mono le_rfl (fun z _ => le_mul_of_one_le_left' (l g z)) (by simpa using k.mem R g)⟩) ?_
    (.least (p.ample.nef _))
  intro j s sh ⟨a, sect, b⟩
  have t : IsShade σ Γ p.ω _ := sh.sup (C.net.isShade p.ample.isMetric j)
  obtain ⟨ζ, eq⟩ : ∃ ζ, ζ = Fintype.card κ • μ + (ν + shadeLine t) + .polar H p + .polar H p := ⟨_, rfl⟩
  have fac (γ z) : ζ.factor γ z = ξ.factor γ z := by simp [e, eq, shadeLine]; ring
  have wt (g z) : ζ.ω g z = (s g z ⊔ C.net.shade j g z) * ξ.ω g z := by simp [e, eq, shadeLine]; ring
  have rest : IsSect 0 (ζ + μ) w _ := (h.isSect_sub k sect).of_mem (by simp [fac]) fun R g => bounded_mono le_rfl (by simp [wt, mul_assoc]) (b R g)
  have sub := (C.subset j).trans subset_closure
  obtain ⟨d, new, small⟩ := patch _ ζ eq _ _ c sub (C.measurable j) (alone j) _ rest
  refine ⟨a + d, fun c => (sect c).add ((new c).of_mem (by simp [fac]) fun R g =>
    bounded_mono le_rfl (fun z _ => (wt g z).trans_le (mul_le_of_le_one_left' (t.le g z))) ((new c).mem R g)), fun R g => mem_bounded.2 ?_⟩
  rw [show y - ∑ c, (a + d) c * q c = y - ∑ c, a c * q c - ∑ c, d c * q c by simp [add_mul, Finset.sum_add_distrib, sub_sub]]
  replace rest := h.isSect_sub rest new
  filter_upwards [rest.small_orbit inv_ell_pos c sub small R g, mem_bounded.1 (rest.mem R g)] with i u v z r
  by_cases l : C.net.shade j g z ≤ (ℓ : ℝ≥0)⁻¹
  · simpa [wt, l.trans (sh.ge g z), mul_assoc] using v z r
  simp only [Net.shade_le, le_rfl, true_and, not_forall, not_le] at l
  obtain ⟨γ, m, l⟩ := l
  exact (u z r γ (mem_smul_set_iff_inv_smul_mem.1 m) (peak j _ ((Colouring.lt_iff ..).1 l))).trans
    (by simp only [Pi.mul_apply, Line.add_ω, wt]; grw [t.le g z, one_mul, sh.ge g z])

theorem generate (k : ν.Wide p) (s : IsSect 0 ((Fintype.card κ + 1) • μ + ν) w y) : ∃ a : κ → σ → H → P → Cl,
    (∀ c, IsSect 0 (Fintype.card κ • μ + ν) w (a c)) ∧ IsSect (.const P Γ H 1) ((Fintype.card κ + 1) • μ + ν) w (y - ∑ c, a c * q c) := by
  obtain ⟨n, pos, ζ, e⟩ : ∃ n > 0, ∃ ζ, (n : ℕ) • ν = ζ + 3 • .polar H p :=
    let ⟨n, o, ζ, e⟩ := k; ⟨3 * n, by omega, 3 • ζ, by rw [mul_smul, e, smul_add]⟩
  obtain ⟨v, v0, rfl⟩ : ∃ v > 0, w = n * v := ⟨w / n, by positivity, by field_simp⟩
  rw [← IsNet.nsmul_iff pos] at h
  rw [succ_nsmul, add_right_comm] at s ⊢
  simp only [← IsSect.nsmul_iff, smul_zero, smul_add _ (_ + _)] at s ⊢
  generalize eq : n • (Fintype.card κ • μ + ν) = ξ at *
  have (j : ℕ) : ∃ a : κ → σ → H → P → Cl, (∀ c, IsSect 0 ξ v (a c)) ∧ IsSect 0 (ξ + j • .const P Γ H (-1) + n • μ) v (y - ∑ c, a c * q c) := by
    induction j with | zero => exact ⟨0, fun _ => .zero, by simpa⟩ | succ j ih => ?_
    obtain ⟨a, x, y⟩ := ih
    obtain ⟨d, new, b⟩ := h.generate_once (p := p) (ν := ζ + j • .const P Γ H (-1)) v0 (by rw [← eq, smul_add, e]; module) y
    refine ⟨a + d, fun c => (x c).add ((new c).of_mem (by simp) fun R g => bounded_mono le_rfl (fun z _ => ?_) ((new c).mem R g)), ?_⟩
    · simpa using mul_le_of_le_one_right' (a := ξ.ω g z) (pow_le_one' inv_ell_lt_one.le j)
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← sub_sub]
    exact (h.isSect_sub y new).of_mem (by simp) fun R g => bounded_mono le_rfl (fun z _ => le_of_eq (by simp; ring)) (b R g)
  refine (this n).imp fun a h => ⟨h.1, ?_⟩
  convert h.2.shift (n • .const P Γ H 1) using 1; simp
  have := ell_pos; ext : 3 <;> simp; field_simp

end IsNet

end SteinbergRankThree.Picard
