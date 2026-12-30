import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.Orthogonal
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Nagata.ExpectedVolume
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.NefAdjoint

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {F : S.Ground} [F.Pointed] {z : ℕ → P} {x y : P} {ζ : Profile G} {t w : ℝ}

theorem exists_fresh (l : F.GroundLe v.toGround) (f : F.frames = v.frames) (i : F.Independent z) (r : ∀ n, v.Rational (z n)) (n) :
    ∃ o : v.Fresh (z n), o.old.Independent (fun k => z (n + k)) ∧ ∀ m < n, o.old.Rational (z m) := by
  have gen {F : S.Ground} {z} (i : F.Independent z) : F.Generic (z 0) := let ⟨_, l, g, _⟩ := i 0; g.anti l
  induction n with
  | zero => exact ⟨⟨F, ‹_›, l, f, gen i, r 0⟩, by simpa, by simp⟩
  | succ n ih =>
    obtain ⟨o, i, old⟩ := ih
    have le := o.old.le_enlarge o.centre.field o.centre.const_le o.centre.rich_field
    have j : (o.old.enlarge _ o.centre.const_le o.centre.rich_field).Independent fun k => z (n + 1 + k) := fun k => by
      obtain ⟨F', l, g, r⟩ := i (1 + k)
      simp only [add_assoc]
      exact ⟨F', ⟨o.old.adjoin_le.2 ⟨l.const, fun T m => r 0 (by omega) T (l.frames m)⟩, l.frames⟩, g, fun m h => r _ (by omega)⟩
    refine ⟨⟨_, le.pointed, ⟨o.old.adjoin_le.2 ⟨o.le.const, fun T m => r n T (o.le.frames m)⟩, o.le.frames⟩, o.frames_eq, (gen j :), r _⟩, j,
      Nat.forall_lt_succ_right.2 ⟨fun m h => (old m h).mono le, fun _ => o.centre.field_K⟩⟩

variable [v.Pointed] (s : tsupport ζ ⊆ interior S.nhd)
include s

theorem Fresh.cl_cell (o : v.Fresh x) (r : o.old.Rational y) : o.incl.towerHom.cl (o.var.cell y ζ) = v.cell y ζ :=
  (o.incl.cl_cell r s (fun ψ => (Scaling.one_app ψ).trans ψ.real_one_smul.symm) (r.mono o.le) s fun T m =>
    ⟨T, o.le.frames m, (one_mul _).symm, fun ψ => by rw [Scaling.one_app]; exact ⟨rfl, rfl⟩⟩).trans (one_smul ..)

theorem Fresh.nef_sub_cell (o : v.Fresh x) {ξ} (n : Nef ξ) (t0 : 0 ≤ t) (w0 : 0 < w) (fits : S.bound * ζ.peak * t ≤ w)
    (big : Timelike (o.incl.towerHom.cl ξ - w • v.H)) (vol : t ^ 2 * ζ.area < ξ ⬝ ξ) (orth : o.incl.towerHom.cl ξ ⬝ v.cell x ζ = 0) :
    Nef (o.incl.towerHom.cl ξ - t • v.cell x ζ) := by
  have r := o.rational
  have small (c : ℝ) : tsupport (c • ζ) ⊆ interior S.nhd := (Nagata.tsupport_smul_le c le_rfl).trans s
  refine nef_sub (small t) (fun E i m m0 => ?_) n big (by simpa [t0]) (by simp [H_dot_cell r s]) (by simp [H_dot_cell r s])
    (by rw [dot_smul, orth, mul_zero]) (by simp [cell_dot_self r s, t0]; ring)
  obtain ⟨T, mem, width⟩ := v.exists_frame (mul_pos m0 w0)
  have p := mul_nonneg m0.le t0
  have l : S.bound * ζ.peak * (m * t) ≤ T.width := by rw [width]; linear_combination m * fits
  have inside : (m • E).Inside ((m * t) • ζ) := by
    obtain ⟨δ, d, h⟩ := Divisor.inside_iff.1 i
    refine Divisor.inside_iff.2 ⟨m * δ, by positivity, fun g q => ?_⟩
    simpa [m0.le, t0, p, mul_add, mul_assoc] using mul_le_mul_of_nonneg_left (h g (by simpa [m0.le, m0.lt] using q)) m0.le
  have a := (v.tower.tendsto_pad mem).const_smul m⁻¹
  rw [show v.tower.level.thin = thin G by simp] at a
  have b := a.prodMk_nhds (a.sub ((tendsto_cell r s mem p l).const_smul m⁻¹))
  simp only [width, mul_smul, ← smul_sub, sub_sub_cancel, inv_smul_smul₀ m0.ne'] at b
  refine b.frequently (Eventually.frequently ?_)
  filter_upwards [o.van_pad mem ⟨v.subset mem, (small _).trans interior_subset, by simp [p]; linarith⟩ inside, rank_cell r s mem p l,
    (o.var.tower.thin_fits (o.frames_eq.ge mem)).filter_mono (show thin G ≤ _ by simp)] with α van rk f
  exact ⟨_, _, ⟨f.finite, rk, van⟩, (smul_inv_smul₀ m0.ne' _).symm, by rw [← smul_sub, sub_sub_cancel, smul_inv_smul₀ m0.ne']⟩

theorem nagata (l : F.GroundLe v.toGround) (f : F.frames = v.frames) (i : F.Independent z) (r : ∀ n, v.Rational (z n)) :
    (∀ m n, v.cell (z m) ζ ⬝ v.cell (z n) ζ = if m = n then -ζ.area else 0) ∧ ∃ C ≥ 0, ∀ (t : ℕ → ℝ) (w : ℝ), 0 ≤ t →
      (∀ n, √(∑ j ∈ range n, t j ^ 2 * ζ.area) + C * t n < w) → ∀ n, Nef (w • v.H - ∑ j ∈ range n, t j • v.cell (z j) ζ) := by
  choose o ind old using exists_fresh l f i r
  have lt {m n} (h : m < n) : v.cell (z m) ζ ⬝ v.cell (z n) ζ = 0 :=
    (o n).cl_cell s (old n m h) ▸ cl_dot_cell (u := (o n).var) s (o n).le rfl (ind n) (fun _ => r _) _ 0
  have orth (m n) : v.cell (z m) ζ ⬝ v.cell (z n) ζ = if m = n then -ζ.area else 0 := by
    obtain h | rfl | h := lt_trichotomy m n
    exacts [by simp [lt h, h.ne], by simp [cell_dot_self (r m) s], by simp [dot_comm _ (v.cell (z n) ζ), lt h, h.ne']]
  have b0 := mul_nonneg S.bound_pos.le ζ.peak_nonneg
  refine ⟨orth, S.bound * ζ.peak + √ζ.area + 1, by positivity, fun t w t0 thin n => ?_⟩
  replace t0 (n) : 0 ≤ t n := t0 n
  induction n with
  | zero => have := t0 0; simpa using v.tower.nef_H.smul (le_trans (by positivity) (thin 0).le)
  | succ n ih =>
    rw [sum_range_succ, ← sub_sub]
    obtain zero | pos := (t0 n).eq_or_lt
    · simpa [← zero]
    let ξ := w • (o n).var.H - ∑ j ∈ range n, t j • (o n).var.cell (z j) ζ
    have e : (o n).incl.towerHom.cl ξ = w • v.H - ∑ j ∈ range n, t j • v.cell (z j) ζ := by
      simp only [ξ, map_sub, map_sum, map_smul]
      exact congr($(by simp) - $(sum_congr rfl fun j h => by rw [(o n).cl_cell s (old n j (mem_range.1 h))]))
    obtain ⟨ρ, r0, mass, thin⟩ : ∃ ρ, 0 ≤ ρ ∧ ρ ^ 2 = ∑ j ∈ range n, t j ^ 2 * ζ.area ∧ ρ + (S.bound * ζ.peak + √ζ.area + 1) * t n < w :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by have := ζ.area_nonneg; positivity), thin n⟩
    have h₁ : v.H ⬝ ∑ j ∈ range n, t j • v.cell (z j) ζ = 0 := by simp [dot_sum, H_dot_cell (r _) s]
    have h₂ : (∑ j ∈ range n, t j • v.cell (z j) ζ) ⬝ ∑ j ∈ range n, t j • v.cell (z j) ζ = -ρ ^ 2 := by
      rw [mass, dot_sum, ← sum_neg_distrib]; exact sum_congr rfl fun j h => by simp [sum_dot, orth, mem_range.1 h]; ring
    have h₃ : (∑ j ∈ range n, t j • v.cell (z j) ζ) ⬝ v.cell (z n) ζ = 0 := by simp [sum_dot, orth]
    generalize ∑ j ∈ range n, t j • v.cell (z j) ζ = D at *
    have a0 := mul_nonneg (Real.sqrt_nonneg ζ.area) pos.le
    have c0 : 0 < (S.bound * ζ.peak + 1) * t n := by positivity
    rw [← e] at ih ⊢
    refine (o n).nef_sub_cell s (Hom.nef_of_adjoint (o n).incl.towerHom ih (by simp)) pos.le c0 (by linarith) (v.tower.timelike_H.of_pos ?_ ?_) ?_
      (by simp [e, h₃, H_dot_cell (r _) s])
    · simp [e, h₁, h₂, dot_comm D v.H]; nlinarith
    · simp [e, h₁]; linarith
    · rw [show ξ ⬝ ξ = (o n).incl.towerHom.cl ξ ⬝ (o n).incl.towerHom.cl ξ by simp, e, ← Real.sq_sqrt ζ.area_nonneg]
      simp only [sub_dot, dot_sub, smul_dot, dot_smul, h₁, h₂, dot_comm D v.H, Stage.H_dot_H]
      nlinarith [mul_nonneg r0 a0, pow_lt_pow_left₀ (show ρ + √ζ.area * t n < w by linarith) (by positivity) two_ne_zero]

end SteinbergRankThree.Surface.Var
