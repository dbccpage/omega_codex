import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.FreeSheafQuotients

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Degrees

open Filter Set Link Prime.StrongRankDescent
open Grand.Limit (Divisors IsConvex)
open Transport (IsAmple)
open Covers (Cvx In)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {u v V : P × ℝ → ℝ} {s t c δ ε : ℝ}

def IsLean (u : P × ℝ → ℝ) (t δ : ℝ) : Prop := ∀ x, u x - u (x.1, 0) ∈ Icc (t * |x.2|) ((t + δ) * |x.2|)

namespace IsLean

omit [Divisors P] in
theorem add (h : IsLean u s δ) (k : IsLean v t ε) : IsLean (u + v) (s + t) (δ + ε) := fun x => by
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (h x) (k x); constructor <;> dsimp <;> linarith

omit [Divisors P] in
theorem smul (h : IsLean u t δ) (z : 0 ≤ c) : IsLean (c • u) (c * t) (c * δ) := fun x => by obtain ⟨_, _⟩ := h x; constructor <;> dsimp <;> nlinarith

omit [Divisors P] in
theorem mono (h : IsLean u t δ) (l : s ≤ t) (k : t + δ ≤ s + ε) : IsLean u s ε := fun x => ⟨by grw [l, (h x).1], by grw [← k, (h x).2]⟩

omit [Divisors P] in
theorem flat (u : P → ℝ) : IsLean (u ∘ Prod.fst) 0 0 := fun _ => by simp

omit [Divisors P] in
theorem ends (t : ℝ) : IsLean (fun x : P × ℝ => t * |x.2|) t 0 := fun _ => by simp

theorem breadth_le {u : Deg H'} (h : IsLean u.1 t δ) : breadth u ≤ 2 * (t + δ) :=
  have := (hasSlopes u).le (HasSlopes.of_eq (w := (t + δ, t + δ)) (u.1 ⟨·, 0⟩) fun _ _ z => by simp [abs_of_pos z, mul_comm] :
    HasSlopes (fun x : P × ℝ => u.1 (x.1, 0) + (t + δ) * |x.2|) _) fun x => sub_le_iff_le_add'.1 (h x).2
  (add_le_add this.1 this.2).trans (two_mul _).ge

theorem isTrim {u : Deg H'} (h : IsLean u.1 t δ) (pos : 0 < t) (l : 2 * δ < ε) : IsTrim ε u := ⟨t, pos, fun x => le_sub_iff_add_le'.1 (h x).1, by linarith [h.breadth_le]⟩

end IsLean

noncomputable def stretch (d : ℕ) : ℝ := Exact.ratioOf (d + 1) * fineRange (d + 1)

theorem one_le_stretch (d) : 1 ≤ stretch d := one_le_mul_of_one_le_of_one_le one_le_ratioOf (one_le_two.trans two_le_fineRange)

theorem stretch_pos (d) : 0 < stretch d := one_pos.trans_le (one_le_stretch d)

variable (X H' V) in
structure Shape (δ : ℝ) where
  (k q Z e : Deg H')
  t : ℚ
  pos : 0 < (t : ℝ) ∧ 0 ≤ δ
  ample : IsAmple (X.line.self.all.rich H') k
  rest : (k - e).1 = V
  nef : Cvx e ∧ Cvx (k - e) ∧ Cvx q ∧ Cvx Z ∧ Cvx ((stretch d)⁻¹ • k - q - Z)
  lean : IsLean k.1 t δ ∧ IsLean e.1 0 δ ∧ IsLean q.1 0 0 ∧ ∃ s ≥ 0, IsLean Z.1 s δ
  cut : IsConvex fun x => k.1 x - t * |x.2|
  eff : ∃ c > (0 : ℝ), c • H'.1 ≤ k.1
  bounded : ∃ C > (0 : ℝ), Z.1 ∈ Icc 0 (C • H'.1)

namespace Shape

variable (S : Shape X H' V δ)

noncomputable def p : Deg H' := (stretch d)⁻¹ • S.k

theorem isAmple (Y : X.line.Over) : IsAmple (Y.all.rich H') S.p := S.ample.smul (inv_pos.2 (stretch_pos d))

theorem ray : ∀ a ∈ [0, 0 + S.q], ∀ b ∈ Icc (0 : ℝ) 1, Cvx (a + b • S.Z) ∧ Cvx (S.p - (a + b • S.Z)) ∧ Cvx (S.k - (a + b • S.Z)) := fun a i b m => by
  obtain ⟨-, -, q, Z, low⟩ := S.nef
  obtain ⟨x, y⟩ : Cvx a ∧ Cvx (S.q - a) := by
    obtain rfl | rfl := List.mem_pair.1 i; exacts [⟨.zero, q.congr⟩, ⟨q.congr, Cvx.zero.congr⟩]
  have this : Cvx ((stretch d)⁻¹ • S.k - (a + b • S.Z)) := ((low.add y).add (Z.smul (sub_nonneg.2 m.2))).congr
  exact ⟨x.add (Z.smul m.1), this, (this.add ((Cvx.of (a := S.k) S.ample.nef).smul (sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_stretch d))))).congr⟩

variable {𝓕 : ℝ → Filter X.line.F} {𝒵 : Set (P × ℝ → ℝ)} {τ : Transport.Test H'} {θ θ' α : ℝ} {ω : ℝ → ℝ} {𝓛 : Set X.line.F}
  (D : Decide₂ 𝓕 S.p 0 S.q S.Z 𝒵 τ ε θ α ω 𝓛 s) (big : X.line.IsBig H') (lt : θ < θ') (mem : θ' ∈ Icc 0 1)

noncomputable abbrev aim : PolarisationComparisonData X.line H' V ε where
  𝓕 := 𝓕; k := S.k; p := S.p; g := 0; q := S.q; Z := S.Z; e := S.e; 𝒵 := 𝒵; τ := τ; θ := θ; θ' := θ'; α := α; s := s; ω := ω; S := 𝓛
  sites := GaussianFoundations.TestsBoundedBy.odd; taken := GaussianFoundations.TestsBoundedBy.even; decides := D; big := big; lt := lt; mem := mem; rest := S.rest; nef := S.nef.1; ample := S.isAmple
  apart := Grand.Variety.disjoint_halves.symm
  eq := (smul_smul ..).trans (smul_inv_smul₀ (stretch_pos d).ne' _)
  inside a i b m := (S.ray a i b m).imp_right And.right
  short a i b m := (In.of (K := 1) (S.ray a i b m).1 (S.ray a i b m).2.1.congr).mono (S.isAmple X.line.self).nef (by simp)

theorem isPlaced {L : ℕ} {ζ} (l : 2 * ((L + 1) * δ) < ζ) : IsPlaced (S.aim D big lt mem) L ζ := by
  refine ⟨S.eff, ⟨S.nef.2.2.2.1, S.bounded⟩, fun u i => ?_⟩
  obtain ⟨⟨k, e, q, s, s0, Z⟩, t0, δ0⟩ := And.intro S.lean S.pos
  suffices Cvx u ∧ Cvx (S.k - u) ∧ ∃ s ≥ 0, IsLean u.1 s δ from this.imp_right <| .imp_right fun ⟨s, z, h⟩ x m =>
    have x0 := one_pos.trans_le m.1; IsLean.isTrim (u := x • S.k + u) ((k.smul x0.le).add h) (by positivity) (by nlinarith only [l, m.2, δ0])
  obtain rfl | ⟨a, i, b, m, rfl⟩ | ⟨t, i, rfl⟩ := i
  · exact ⟨.zero, (Cvx.of (a := S.k) S.ample.nef).congr, 0, le_rfl, (IsLean.flat 0).mono le_rfl (by simpa)⟩
  · have : IsLean a.1 0 0 := by obtain rfl | rfl := List.mem_pair.1 i; exacts [.flat 0, (zero_add S.q).symm ▸ q]
    exact ⟨(S.ray a i b m).1, (S.ray a i b m).2.2, _, mul_nonneg m.1 s0, (this.add (Z.smul m.1)).mono (by simp) (by nlinarith only [m.2, δ0])⟩
  obtain ⟨z, le⟩ := (Exact.plan _).steps_mem t i
  replace le : t ≤ 1 := by linarith only [le, (Exact.plan (d + 1)).le]
  exact ⟨S.nef.1.smul z.le, show Cvx (S.k - t • S.e) from (S.nef.2.1.add (S.nef.1.smul (sub_nonneg.2 le))).congr, 0, le_rfl, (e.smul z.le).mono (by simp) (by nlinarith only [le, δ0])⟩

noncomputable def linePolarisation {h : Deg H} {N : ℕ} {ζ : ℝ} (L : ℕ+) (polar : (H'.1 ⟨·, 0⟩) = H.1) (mid : (S.k.1 ⟨·, 0⟩) = h.1) (flat : h.1 ∘ Prod.fst ∈ Deg H') (ends : (|·.2|) ∈ Deg H')
    (slight : 2 * δ ≤ ζ * L) (long : N * (2 * (S.t + δ)) ≤ L) : SmallSlopeLinePolarisation h S.k N ζ where
  L := L; polar := polar; mid := mid; u := ⟨_, flat⟩; g := (S.t : ℝ) • ⟨_, ends⟩; flat _ := rfl; rest := S.cut
  ends := ⟨S.t, S.pos.1.le, fun _ => rfl⟩
  le x := (congrFun mid x.1).ge.trans (le_sub_comm.1 (S.lean.1 x).1)
  slight := (IsLean.breadth_le (t := 0) (δ := δ) fun x => by obtain ⟨_, _⟩ := S.lean.1 x; constructor <;> simp <;> linarith).trans (by simpa)
  short := by grw [S.lean.1.breadth_le, long]

end Shape

end FormsAsCovers.Summit.Robustness.Degrees
