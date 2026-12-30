import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.CommonData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.BoxExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.RoundPart

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Main.Choices.Frame
open Filter Topology
open Grand.Limit (IsConvex Divisors)
open Prime.Interior (Sited twists IsWide term)
open Products.Rough (convex_add convex_smul convex_nsmul convex_of)
open Products.Steps (tick)

variable {G : Given} {C : Choices G} [C.HasGrids] {Q H} (F : C.Frame Q H)

def IsPadded (ν : twists F.frame) : Prop := ∃ (γ : ℕ → ℝ) (κ : twists F.frame), (∀ L, 0 < γ L) ∧ ∀ n, ν.1 n = κ.1 n + γ (F.L n) • Tests.Space.polar H

theorem exists_padded (fast : C.fast ∘ C.place 0 ∈ Deg H) (slow : C.slow ∘ C.place 0 ∈ Deg H) : ∃ ν, F.IsPadded ν := by
  obtain ⟨γ, pos, h⟩ := F.exists_twist (a := ⟨_, fast⟩) (b := ⟨_, slow⟩) ⟨rfl, (Near.Top.plus_legs C).1⟩ ⟨rfl, (Near.Top.plus_legs C).2⟩
  exact (h 0).imp fun ν e => ⟨γ, 0, pos, fun n => Subtype.ext (by simp [e, Tests.Space.polar])⟩

variable {F} {ν : twists F.frame}

theorem dir_eq {i : Fin 2} (n) : (F.frame.dir (![.two, .one] i) n).1 = fun p => Q i (C.place i p) + F.N n * C.farPoints i p + F.N' n * max (C.nearLine i p) 0 := by
  fin_cases i; exacts [(F.two n).trans (add_assoc ..).symm, (F.one n).trans (add_assoc ..).symm]

theorem dir_nonneg {i : Fin 2} (pos : 0 ≤ Q i) (n) : 0 ≤ (F.frame.dir (![.two, .one] i) n).1 := dir_eq n ▸ fun p =>
  add_nonneg (add_nonneg (pos _) (mul_nonneg (F.pos n).1.le ((Near.Top.plus_far C i).2 p))) (mul_nonneg (F.pos n).2.1.le le_sup_right)

theorem IsPadded.add (μ) : F.IsPadded ν → F.IsPadded (μ + ν) | ⟨γ, κ, pos, e⟩ => ⟨γ, μ + κ, pos, fun n => (congrArg (μ.1 n + ·) (e n)).trans (add_assoc ..).symm⟩
theorem IsPadded.smul (h : F.IsPadded ν) : ∀ {k : ℕ}, 0 < k → F.IsPadded (k • ν) | k + 1, _ => succ_nsmul ν k ▸ h.add _

theorem IsPadded.round : F.IsPadded ν → ∃ γ : ℕ → ℝ, (∀ L, 0 < γ L) ∧ ∀ n, IsConvex (ν.1 n - γ (F.L n) • Tests.Space.polar H).1 :=
  .imp fun _ ⟨κ, pos, e⟩ => ⟨pos, fun n => convex_of (κ.2.2 n).1 (sub_eq_of_eq_add (e n))⟩

theorem IsPadded.wide (h : F.IsPadded ν) : IsWide ν := fun n => let ⟨_, pos, k⟩ := h.round; ⟨_, pos _, k n⟩

theorem IsPadded.strict : F.IsPadded ν → ∃ γ : ℕ → ℝ, ∀ n, 0 < γ (F.L n) ∧ γ (F.L n) • H.1 ≤ (ν.1 n).1 :=
  .imp fun _ ⟨κ, pos, e⟩ n => ⟨pos _, (le_add_of_nonneg_left (κ.2.2 n).2).trans (e n).ge⟩

variable {𝔼 : Products.Lat.Stage F.frame} {𝒬 : Prime.Term.Query 𝔼} {I π D₁ D₂ z₁ z₂ β} {x : 𝒬.Spot} (Z : Sited I π D₁ D₂ z₁ z₂ β x) {W : ℕ}

theorem isPlaced (pad : F.IsPadded Z.f.ν) (count : W + I.M ≤ π.count) (room : I.A + 1 + (2 * C.dim + 2 + Prime.Term.labelCount C.dim) ≤ I.q₀) (mesh : π.q = I.q₀ * 2 ^ π.Δ.i)
    (small : I.θ₁ * I.q₀ ≤ 1) : F.IsPlaced Z.place W I.A (I.A * 2 ^ π.Δ.i + Z.f.s) fun n => (I.A * 2 ^ π.Δ.i) • (F.frame.deg (tick .one π.q 1) n + Z.place.e n) where
  twist := ⟨_, _, 0, rfl, Z.same.2.2.2.1, (0 : twists F.frame).2.1, fun n => ⟨IsConvex.zero, add_zero _, by
    rw [Nat.cast_smul_eq_nsmul, smul_smul]; exact .refl (convex_nsmul (convex_add (F.frame.convex_deg ..) (Z.place.tiny.2 n).1 rfl) _)⟩⟩
  room := by
    have short : Z.f.s ≤ 2 ^ π.Δ.i := by
      rw [← Nat.cast_le (α := ℝ)]; grw [(div_le_iff₀ (Nat.cast_pos.2 (zero_le.trans_lt π.fine))).1 Z.steps.2.2, mesh, Nat.cast_mul, ← mul_assoc, small, one_mul]
    grw [short, ← add_one_mul, ← add_mul, room, mesh]
  start j m := (Z.window (j := j + I.A) (by rw [Finset.mem_Icc] at m; omega)).imp fun _ e => by rw [e, add_mul, add_assoc]
  round := ((pad.smul Z.f.pos.2.1).smul (Nat.two_pow_pos π.Δ.i)).round.imp fun _ => .imp_right fun h => .of_forall fun n =>
    convex_add (convex_nsmul (F.frame.convex_deg (tick .one π.q 1) n) (2 ^ π.Δ.i)) (h n) (by rw [Z.same.2.1, smul_add, add_sub_assoc]; rfl)

end FormsAsCovers.Summit.Main.Choices.Frame
