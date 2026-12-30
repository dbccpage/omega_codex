import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology MeasureTheory Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  {p : Polarisation P Γ} {W : Set H}

theorem _root_.SteinbergRankThree.Half.IsPeak.eventually_mem {ω : P → ℝ≥0} {C θ} (h : IsPeak ω C θ) {ε : ℝ≥0} (e : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z, ε * ω z < ‖θ z‖₊ → z ∈ region P R := by
  rcases isEmpty_or_nonempty P with _ | ⟨⟨y⟩⟩; · simp
  have n z : 0 < ‖θ z‖₊ := nnnorm_pos.2 (h.ne_zero z)
  have o z : 0 < ω z := (n z).trans_le (h.le z)
  have q : 0 < (‖θ y‖₊ / ω y * ε) ^ C := by have := n y; have := o y; positivity
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_ell).eventually_ge_atTop ((ℓ * height y) ^ C / (‖θ y‖₊ / ω y * ε) ^ C)] with R r z l
  refine mem_region_iff_height.2 (((le_div_iff₀' q).2 (le_trans ?_ (h.decay y z))).trans r)
  gcongr; exact (le_div_iff₀ (o z)).2 l.le

variable [IsLamination P Γ H]

variable (P Γ) in
theorem exists_apart (R) (x : H) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ γ : Γ, ∀ g ∈ U, γ • g ∈ U → ∀ z ∈ region P R, γ • z ∈ region P R → γ = 1 := by
  lamination_instances P Γ H
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds x
  have (γ : Γ) : ∀ᶠ U in (𝓝 x).smallSets, ∀ g ∈ U, γ • g ∈ U → γ = 1 := by
    by_cases e : γ = 1; · simp [e]
    obtain ⟨A, B, a, b, d⟩ := t2_separation_nhds (mt (IsLamination.free (P := P) (g := x)) e)
    exact eventually_smallSets.2 ⟨_, inter_mem ((continuous_const_smul γ).continuousAt a) b, fun U u g m k => (d.notMem_of_mem_left (u m).1 (u k).2).elim⟩
  obtain ⟨U, u, h⟩ := (((IsLamination.proper (P := P) (Γ := Γ) R c).eventually_all.2 fun γ _ => this γ).and
    (eventually_smallSets_subset.2 n)).exists_mem_of_smallSets
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 u, fun γ g a b z k l => ?_⟩
  replace a := interior_subset a; replace b := interior_subset b
  exact h.1 γ ⟨⟨g, h.2 a, h.2 b⟩, z, k, l⟩ g a b

variable (p) in
theorem exists_colouring (o : IsOpen W) (n : W.Nonempty) (b : IsCompact (closure W)) : ∃ R, ∀ R', ∃ C : Colouring p W,
    (∀ c z, (ℓ : ℝ≥0)⁻¹ * p.ω z < ‖C.θ c z‖₊ → z ∈ region P R) ∧
      ∀ c, ∀ γ : Γ, ∀ g ∈ C.Z c, γ • g ∈ C.Z c → ∀ z ∈ region P R', γ • z ∈ region P R' → γ = 1 := by
  lamination_instances P Γ H
  obtain ⟨R₀, co⟩ := IsLamination.cocompact (P := P) (Γ := Γ) o n
  obtain ⟨C, h⟩ := p.ample.2
  obtain ⟨s, pk, e⟩ := h R₀
  obtain ⟨R, r⟩ := (s.eventually_all.2 fun θ m => (pk θ m).eventually_mem (inv_pos.2 ell_pos)).exists
  refine ⟨R, fun R' => ?_⟩
  choose U u x ap using exists_apart P Γ (H := H) (R ⊔ R')
  obtain ⟨t, ht⟩ := b.elim_finite_subcover U u fun g _ => mem_iUnion.2 ⟨g, x g⟩
  obtain ⟨m, ⟨k⟩⟩ := Finite.exists_equiv_fin (t × s)
  refine ⟨⟨m, fun c => U (k.symm c).1 ∩ W, fun c => (k.symm c).2, fun c => ((u _).inter o).measurableSet, fun _ => inter_subset_right, b,
    fun c => ⟨C, pk _ (k.symm c).2.2⟩, fun g z => ?_, fun {c g z γ} a b h l => ?_⟩, fun c => r _ (k.symm c).2.2,
    fun c γ g a b z h l => ap _ γ g a.1 b.1 z (region_mono le_sup_right h) (region_mono le_sup_right l)⟩
  · obtain ⟨γ, a, l⟩ := co g z
    obtain ⟨y, hy, v⟩ := mem_iUnion₂.1 (ht (subset_closure a))
    obtain ⟨θ, hθ, w⟩ := (Finset.le_sup_iff (p.pos _)).1 (e l).ge
    exact ⟨k (⟨y, hy⟩, ⟨θ, hθ⟩), γ, by simpa using ⟨⟨v, a⟩, ((pk θ hθ).le _).antisymm w⟩⟩
  · exact ap _ γ g a.1 b.1 z (region_mono le_sup_left (r _ (k.symm c).2.2 _ h)) (region_mono le_sup_left (r _ (k.symm c).2.2 _ l))

namespace Colouring

variable (C : Colouring p W)

omit [IsLamination P Γ H] in
theorem lt_iff (γ : Γ) (z) (ε : ℝ≥0) (x : Cl) : ε * p.ω z < ‖p.factor γ z * x‖₊ ↔ ε * p.ω (γ⁻¹ • z) < ‖x‖₊ := by
  rw [← p.keeps γ z, nnnorm_mul, mul_left_comm, mul_lt_mul_iff_right₀ (by simp)]

@[reducible] def net : Net P Γ H where
  __ := p
  pos := p.pos
  nef := p.ample.nef _
  isFn_factor := p.isFn
  m := C.m
  α := Γ
  Z c γ := γ • C.Z c
  θ c γ z := p.factor γ z * C.θ c (γ⁻¹ • z)
  measurable c γ := by lamination_instances P Γ H; exact (C.measurable c).const_smul γ
  isFn c γ := (p.isFn γ).mul ((C.peak c).choose_spec.isFn.comp ((IsLamination.leafAction (H := H)).isFn γ⁻¹))
  le c γ z := by rw [← p.keeps γ z, nnnorm_mul]; gcongr; exact (C.peak c).choose_spec.le _
  permutes γ := ⟨.mulLeft γ, fun c a => by simp [mul_smul, p.mul, mul_assoc]⟩
  small c R D ε d e := by
    obtain ⟨R', r, l⟩ := (((C.peak c).choose_spec.eventually_mem e).and (eventually_ge_atTop R)).exists
    filter_upwards [(IsLamination.proper (P := P) (Γ := Γ) R' (d.union C.bounded)).eventually_cofinite_notMem]
    rintro γ n ⟨_, ⟨g, a, rfl⟩, b⟩ z m
    exact not_lt.1 fun h => n ⟨⟨g, .inr (subset_closure (C.subset c a)), .inl b⟩, _, r _ ((lt_iff ..).1 h), by simpa using region_mono l m⟩
  cover g z := by
    obtain ⟨c, γ, a, b⟩ := C.cover g z
    exact ⟨c, γ⁻¹, mem_inv_smul_set_iff.2 a, by simpa [b] using p.keeps γ⁻¹ z⟩
  apart {c a b g z} h k l m := by
    rw [mem_smul_set_iff_inv_smul_mem] at h k; rw [lt_iff] at l m
    exact (inv_mul_eq_one.1 (C.apart h (by simpa [mul_smul] using k) l (by simpa [mul_smul] using m))).symm

@[simp] theorem cocycle_net : C.net.cocycle (σ := σ) = p.cocycle := rfl

@[simp] theorem weight_net : C.net.weight (σ := σ) = p.weight := rfl

end Colouring

variable (p H)

theorem nonempty_colouring : Nonempty (Σ W : Set H, Colouring p W) := by
  lamination_instances P Γ H
  obtain ⟨g, -⟩ := (IsLamination.transversal (P := P) (Γ := Γ) (H := H)).dense
  obtain ⟨W, o, m, b⟩ := exists_isOpen_mem_isCompact_closure g
  obtain ⟨R, h⟩ := exists_colouring p o ⟨g, m⟩ b
  exact ⟨W, (h 0).choose⟩

def Polarisation.net : Net P Γ H := (nonempty_colouring H p).some.2.net

@[simp] theorem Polarisation.cocycle_net : (p.net H).cocycle (σ := σ) = p.cocycle := rfl

@[simp] theorem Polarisation.weight_net : (p.net H).weight (σ := σ) = p.weight := rfl

end SteinbergRankThree.Lam
