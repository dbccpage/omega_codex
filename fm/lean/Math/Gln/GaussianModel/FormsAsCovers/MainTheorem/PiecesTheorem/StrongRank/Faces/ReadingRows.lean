import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.TwistedRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.InteriorWeights

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Strong
open GaussianFoundations.Laurent QuaternionForms Filter Topology Transport Products
open Fibres.Finer.FibreRefinement (DensityRay Spares)
open Products.Lat (Dir Point)
local notation "Cvx" => Grand.Limit.IsConvex

irreducible_def rowCount (d : ℕ) [NeZero d] : ℕ := (exists_shifted d).choose
irreducible_def rowCost (d : ℕ) [NeZero d] : ℝ := (exists_shifted d).choose_spec.choose

variable {P ι τ : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F}

theorem cost_shiftedRowConstant_pos : 0 < rowCost d := rowCost_def d ▸ (exists_shifted d).choose_spec.choose_spec.1

structure Course (S : Products.Generic.Site W) (Z : W.Sub) (rows : τ → Point) where
  (o p q label : Point)
  (e₀ e lag drift : smalls F)
  pos : S.g.Pos
  slow : S.g .slow = 1 ∧ o .slow = 0 ∧ p .slow = 0 ∧ q .slow = 0
  mem (r : Fin (d + 1)) : ∀ j ∈ Finset.Icc 1 (rowCount d), letI x := o + (d + 2 + r.1) • q + j • p; Products.Generic.IsFamily S.L (S.add x).g (fun _ => Z) ∧ ∃ k, rows k = x

namespace Course

section
variable {S : Products.Generic.Site W} {Z : W.Sub} {rows : τ → Point} (R : Course S Z rows) (n : ι)

abbrev step : Deg H := F.deg R.p n + R.e.1 n
abbrev stride : Deg H := F.deg R.q n + R.e.1 n
abbrev start : Deg H := F.deg R.o n + R.e₀.1 n

def twist : Deg H := F.deg R.label n + R.drift.1 n - R.start n

structure Corner (o z z' : Deg H) (α β : ℕ) : Prop where
  legs : Fibres.Finer.FibreRefinement.IsLeg X z.1 ∧ Fibres.Finer.FibreRefinement.IsLeg X z'.1
  fast : (β + 1) • z = F.deg (S.L.up 1) n
  slow : (α + 1) • z' = F.deg (Dir.slow.by 1) n
  low : Cvx (o - R.lag.1 n).1
  unit : ∃ m φ, (X.val m · φ) = (o - R.lag.1 n + α • z' - F.deg S.g n).1

variable {R n}

theorem Corner.exists_tiny {o z z' : Deg H} {α β : ℕ} {θ : ℝ} (k : R.Corner n o z z' α β)
    (le : Cvx (θ • F.deg 1 n - (R.lag.1 n + R.drift.1 n) : Deg H).1) : ∃ (g : Deg H) (x : ℚ≥0), Cvx g.1 ∧
    Cvx (θ • F.deg 1 n - g).1 ∧ R.start n + o + R.twist n + F.deg (Dir.slow.by x) n = F.deg (S.g + R.label) n + g := by
  obtain ⟨m, φ, unit⟩ := k.unit
  refine ⟨R.lag.1 n + R.drift.1 n + (o - R.lag.1 n + α • z' - F.deg S.g n), α / (α + 1), ((R.lag.2.2 n).1.add (R.drift.2.2 n).1).add
    (unit ▸ Grand.Limit.Divisors.unit_mem (X.unit m φ)), ?_, ?_⟩
  · rw [sub_add_eq_sub_sub, sub_eq_add_neg]; exact le.add ((congrArg (Cvx <| -·) unit).mp (Grand.Limit.Divisors.unit_mem (neg_mem (X.unit m φ))))
  rw [show F.deg (Dir.slow.by (α / (α + 1))) n = (α / (α + 1) : ℝ) • F.deg (Dir.slow.by 1) n by simp only [F.deg_by]; push_cast; module, ← k.slow]
  simp only [twist, F.deg_add]; match_scalars <;> field

end

variable {E : Lat.Stage F} {h : Prime.Ends.Ready E} {ν ν' : Lat.Mult ι} {S : Products.Generic.Site ((h.stage.pow ν').pow ν)} {Z : ((h.stage.pow ν').pow ν).Sub} {rows : τ → Point}
  (R : Course S Z rows)

def Rounds (_ : Course S Z rows) (n : ι) (κ μ η : ℝ) (Q : (((h.stage.pow ν').pow ν).Y n).Cx H) : Prop :=
  Rough.IsTame (F.deg 1 n) κ (μ * ((h.stage.pow ν').pow ν).unit n) Q ∧ S.Rounds rows (fun _ _ => Z) η n Q ∧ ∃ D, KeptOff (V := h.all ν ν' n) (Z n).1 (GaussianFoundations.TestsBoundedBy.odd '' D)

def Gives (n : ι) {g z z' : Deg H} {𝒱 θ c} (ω : DensityRay X 𝒱 g z z' θ c) (σ r η : ℝ) (w o e : Deg H) (y δ : ℝ) : Prop :=
  ∀ ⦃a : Deg H⦄, Cvx (R.start n - a).1 → ω.Gives (V := h.all ν ν' n) (Z n).1 σ (R.step n) w (o + a) (R.start n - a) (R.stride n) e (rowCost d * (r * η)) y δ

set_option maxHeartbeats 1600000 in
theorem eventually_gives {b : Deg H} {𝒯 U} {a κ η : ℝ} (norm : HasNorm X 𝒯 U ∅ b a) (a0 : 0 < a) (base : Cvx b.1 ∧ 0 ≤ b.1)
    (tall : DominatesPolarisation F b fun n => R.step n + (F.deg (S.L.up 1) n + F.deg (Dir.slow.by 1) n)) (has : ∀ n, Cvx ((R.step n).1 - U))
    (far : ∀ n, ∃ t : ℝ, Cvx (t • (F.deg (S.L.up 1) n + F.deg (Dir.slow.by 1) n) - b).1) (κ0 : 0 < κ) (η0 : 0 < η) (μ : ℝ) :
    ∀ᶠ n in F.𝒰, ∀ {o z z' w g : Deg H} {α β : ℕ} {θ 𝒱 𝒯'} {c : ℝ} (ω : DensityRay X 𝒱 (R.step n) z z' θ (c * a)), R.Corner n o z z' α β →
      (∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b) → (∀ i, ω.test i ∈ 𝒯' (Fibres.Finer.FibreRefinement.long (R.step n) 0 z z' ω.u ω.p i)) →
      HasNorm X 𝒯' U ∅ b (c * a) → Grows 𝒯' → (∀ h, 𝒯' h ⊆ (c • ·) '' 𝒯 h) → 0 < c → IsAmple (X.self.all.rich H) (R.step n) → Cvx w.1 → R.step n + w = g →
      ∃ ω : DensityRay X 𝒱 g z z' θ (c * a), (∀ i, ∃ a b : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ a ∧ ω.u i = (α + 1) * 2 ^ b) ∧ ∀ {σ r y δ : ℝ} {e : Deg H} {Q},
        HasNorm X 𝒯' 0 {e.1} b 0 → Cvx e.1 ∧ 0 ≤ e.1 → Spares X b (R.step n) z z' e → 0 < σ → σ * ((h.stage.pow ν').pow ν).unit n / ((α + 1) * (β + 1)) = r → R.Rounds n κ μ η Q →
        (∀ᶠ m in 𝒱, ∀ᶠ j in atTop, |σ * θ m j (Rough.shift (R.start n + o) Q.obj.chi) - y| ≤ δ) → R.Gives n ω σ r η w o e y δ := by
  have all := @(exists_shifted d).choose_spec.choose_spec.2
  rw [← rowCost_def, ← rowCount_def] at all
  filter_upwards [eventually_all.2 fun t : Fin (d + 1) => all S μ (R.o + (d + 2 + t.1) • R.q) R.p norm a0 base.1 κ0 η0 R.pos ⟨R.slow.1, by simp [R.slow]⟩
    (R.lag + R.e₀ + (d + 2 + t.1) • R.e).2 R.e.2 tall (R.mem t)]
  intro n all o z z' w g α β θ 𝒱 𝒯' c ω corner whole mem norm' grows sub c0 am cw sum
  refine (ω.exists_gives (V := h.all ν ν' n) norm' grows base whole mem ⟨corner.legs.1.isConvex, corner.legs.2.isConvex⟩ (by rw [corner.fast, corner.slow]; exact far n) am (has n) cw sum).imp
    fun ω => .imp_right ?_
  rintro gives σ r y δ e Q edge convex spares σ0 ratio ⟨tame, rounds, D, kept⟩ mean part cv
  obtain ⟨_, _, unit⟩ := corner.unit
  have r0 : 0 < r := ratio ▸ div_pos (mul_pos σ0 (((h.stage.pow ν').pow ν).pos n)) (by positivity)
  refine @gives (Z n).1 σ (o + part) (R.start n - part) (R.stride n) e _ y δ _ Q edge convex spares cv ((F.convex_deg _ n).add (R.e.2.2 n).1)
    (mul_pos cost_shiftedRowConstant_pos (mul_pos r0 η0)) (fun {V} _ sites copies t => ?_) (by rwa [sub_add_add_cancel])
  have := all t (V := V) kept copies σ0 ratio (has n) (far n) corner.legs.1 corner.legs.2 corner.fast corner.slow corner.low unit tame rounds
  rw [show o - R.lag.1 n + (F.deg (R.o + (d + 2 + t.1) • R.q) n + (R.lag + R.e₀ + (d + 2 + t.1) • R.e).1 n) =
      R.start n - part + (d + 2 + t.1) • R.stride n + (o + part) by
    simp only [start, stride, F.deg_add, ← Nat.cast_smul_eq_nsmul ℚ≥0 _ R.q, F.deg_smul, NNRat.cast_natCast, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, Pi.add_apply,
      Pi.smul_apply]; module] at this
  refine this.imp fun _ => .imp_right fun all _ _ m p ray whole _ _ top rows => (all ray whole top rows).mono fun i => .imp fun T => .imp_right fun close θ o => ?_
  obtain ⟨τ, mem, e⟩ := sub _ o
  have := mul_le_mul_of_nonneg_left (close (c⁻¹ • θ) (by rwa [smul_comm, ← e, inv_smul_smul₀ c0.ne'])) c0.le
  rwa [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm _ c⁻¹, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 c0), mul_inv_cancel_left₀ c0.ne',
    ← mul_assoc c] at this

end Course
end FormsAsCovers.Summit.Strong
