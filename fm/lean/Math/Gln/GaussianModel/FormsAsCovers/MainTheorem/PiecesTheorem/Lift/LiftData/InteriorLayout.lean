import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.GrowthAndTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.GenericHypotheses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Interior

open Finset Lift Summit.Prime.Strong Rays
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Products.Lat (Stage grid)

local notation "Cvx" => Grand.Limit.IsConvex

variable {P ι ν : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}

theorem isCentre_le {Y : X.Over} {B : Ground} {A : B.Tame tripleUltrafilter} {S : Inner Y H A} {t v o T q K x g p c Ξ δ η} (k : IsCentre S t v o T q K x g p c Ξ δ) (l : δ ≤ η) : IsCentre S t v o T q K x g p c Ξ η :=
  have tight {a b} : Tight S a b δ → Tight S a b η := .imp fun _ => .imp_right fun k => by linarith only [k, l]
  { k with
    ray n m := (k.ray n m).imp (fun k 𝔸 _ e => (k 𝔸 e).trans l) tight
    tight a m n i := (k.tight a m n i).imp tight (le_trans · l)
    spans a m s := by have := k.spans a m s; unfold Spanned at *; linarith only [this, l] }

variable {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {G : Products.Generic.Site W} {q U k T A M o t u K L R N N' M' J' : ℕ} {p₁ p₂ : Products.Lat.Point} {m δ₁ δ₂ θ₁ θ₂ C δ ℓ : ℝ}
  {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {B : Box G q U p₁ p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} {Λ : B.Layout k T A M} {n : ι} {V : View G n} {J : ∀ i, Face V.o (V.odd.ker (1 * B.σ i n)) V.Z}
  {v e g c z Z Φ : Deg H} {Q : Inner (W.Y n) H V.A} {split : V.B.SplitsAt tripleUltrafilter} {p : Q.Poles split} {Θ : Ray X.self H N} {Θ' : Ray X.self H N'}
  [Algebra ℚ (Op V.A.L)] [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {S : Setting p z Z Φ g J'} (holds : Λ.Holds o t u K L R C V J S.x v e g c)
  (faces : ∀ i, S.R i = (J i).inner) (corner : S.corner = F.deg (B.corner Λ.b) n)

variable (B V) in
abbrev Box.Faces := ∀ i, Face V.o (V.odd.ker (1 * B.σ i n)) V.Z

noncomputable abbrev Box.Faces.inner (J : B.Faces V) (i) := (J i).inner

include holds faces corner

theorem Box.Layout.Holds.see (i : Bool) {y x a b l : ℕ} {row step} (le : y ≤ R ∧ a ≤ k ∧ x ≤ i.toNat * T ∧ b ≤ i.toNat * T) (few : l ≤ L) (small : C * (cond i δ₁ δ₂ * V.w) ≤ δ)
    (one : y • v + x • e + c = row) (two : a • v + b • e = step) : S.Sees ⟨o, t, u, K, δ⟩ i (step + g) row step l := by
  obtain ⟨w, Ξ, centre, rows⟩ := holds.sees i le
  rw [one, two, ← faces, ← corner] at centre
  exact ⟨w, Ξ, isCentre_le centre small, fun j le => two ▸ (rows j (le.trans few)).1⟩

theorem Box.Layout.Holds.sees_endpoint_value (i : Bool) {l} (few : l ≤ L) (small : C * (δ₂ * V.w) ≤ δ) :
    S.Sees ⟨o, t, u, K, δ⟩ false g (i.toNat • value n (flat (grid q q 0 0, Λ.top))) g l := by
  obtain ⟨w, Ξ, centre, rows⟩ := holds.ends i
  rw [← faces, ← corner] at centre
  exact ⟨w, Ξ, isCentre_le centre small, fun j le => rows j (le.trans few)⟩

set_option maxHeartbeats 800000 in
theorem Box.Layout.Holds.plan {K₀ k₀ j₀ rim : ℕ} {r : ℕ × ℕ} (same : Transport.Same (X.self.all.axes H) Θ.𝔹 ∧ Transport.Same (X.self.all.axes H) Θ'.𝔹)
    (steps : Θ.𝔹.h = k • v ∧ Θ'.𝔹.h = k • v + e) (big : Transport.IsAmple ((W.Y n).all.rich H) v)
    (ample : Transport.IsAmple ((W.Y n).all.rich H) e) (nef : Cvx (B.ρ n).e.1 ∧ Cvx c.1) (lag : k = k₀ + (d + 2))
    (room : (N + N' + K₀ + (rim + j₀)) * k + r.1 ≤ R ∧ N' + K₀ + r.2 + (k₀ + (2 * d + 3)) ≤ T ∧ d + 2 ≤ L)
    (small : (∀ i, C * (cond i δ₁ δ₂ * V.w) ≤ δ) ∧ 11 * (δ₁ * V.w) ≤ δ) (large : 2 * ((2 * m + 3 * δ₁) * V.w) ≤ ℓ)
    (sees : Sees (Products.GradedSubmodules.quot (G.N n)) Q (fun i => F.deg ((G.add (B.corner Λ.b)).far i) n) (G.unit n · / V.w))
    (dies : ∀ {a b : Deg H} {s δ}, Joins a b (fun _ => s) → QuaternionForms.Mx.rk ((S.R false).act (a + S.corner) (b + S.corner) fun _ => s) -
      QuaternionForms.Mx.rk ((S.R true).act (a + S.corner) (b + S.corner) fun _ => s) ≤ δ → NearlyAnnihilatesKer a b s S.π δ) : BracketHypotheses ⟨o, t, u, K, δ⟩ c Θ Θ' S K₀ k₀ j₀ rim r v e (B.ρ n).e (B.ρ n).s ℓ := by
  obtain ⟨short, long⟩ := steps
  have le {j} (l : j ≤ N + N' + K₀ + (rim + j₀)) : j * k ≤ R := by have := Nat.mul_le_mul_right k l; omega
  have see (i y x a b) {row step} (le) (one two) : ∃ h, S.Sees ⟨o, t, u, K, δ⟩ i h row step (d + 2) :=
    ⟨_, holds.see faces corner i (y := y) (x := x) (a := a) (b := b) le room.2.2 (small.1 i) one two⟩
  have volume (y x) {b} (l : y ≤ R ∧ x ≤ T) (eq : y • v + x • e + c = b) : S.volume true b ≤ ℓ := by
    rw [Setting.volume, faces, corner, ← eq, Fintype.sum_bool]
    linarith only [holds.volume true l.1 l.2, holds.volume false l.1 l.2, large]
  refine ⟨same, ⟨big.nef, ample.nef, nef⟩, fun i j l => ?_, fun y l => ?_, fun j l => ?_, fun j l => ?_, fun s mem => ?_, (B.ρ n).mem, fun s => ?_⟩ <;> try rw [mem_Icc] at l
  · exact see i (j * k) 0 k 0 ⟨le (by omega), by omega⟩ (by rw [short]; module) (by rw [short]; module)
  · have y₀ : y ≤ R := (Nat.le_mul_of_pos_right _ (by omega)).trans (le (j := y) (by omega))
    refine ⟨fun i => see i y 0 k 0 (by omega) (by module) (by rw [short]; module), (holds.size y₀ sees).trans ?_⟩
    linarith only [large, mul_pos B.pos.1 V.pos, mul_pos (B.pos.2.1.1.trans_le B.pos.2.1.2) V.pos]
  · exact see true (j * k) j k 1 ⟨le (by omega), by simp; omega⟩ (by rw [long]; module) (by rw [long]; module)
  · exact volume (j * k) j ⟨le (by omega), by omega⟩ (by rw [long]; module)
  · have size : s.1 ≤ k ∧ s.2 ≤ T ∧ (0 < s.1 ∨ 0 < s.2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      obtain rfl | rfl | rfl | rfl := mem <;> dsimp only <;> omega
    refine ⟨size.2.2.elim (fun p => Transport.IsAmple.add (Robustness.Values.ample_nsmul big p) (nsmul_mem ample.nef _)) fun p =>
      add_comm (s.2 • e) _ ▸ Transport.IsAmple.add (Robustness.Values.ample_nsmul ample p) (nsmul_mem big.nef _), fun y i x j => ?_⟩
    rw [mem_Icc] at i; rw [mem_Iic] at j
    exact ⟨see true y x s.1 s.2 (by simp; omega) rfl rfl, volume y x (by omega) rfl⟩
  rw [short, smul_smul]
  clear see volume
  replace faces : S.R = fun i => (J i).inner := funext faces
  cases S
  dsimp only at faces corner; subst faces corner
  exact le_trans (holds.dies s (le (j := j₀) (by omega)) dies) (by linarith only [small.2])

end FormsAsCovers.Summit.Prime.Interior
