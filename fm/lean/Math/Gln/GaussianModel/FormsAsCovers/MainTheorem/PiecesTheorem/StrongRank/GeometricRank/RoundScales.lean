import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.FiniteTestTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.LinePolarisation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Robustness.Link Robustness.Link.Wide
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Products.Rough (shift)
open Robustness.Covers (Cvx)
open Robustness.ExactTestTheory (IsLinear)
open StrongRankDescent (root even onLines Scales)

variable {P : Type} [Divisors P] {d N k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {z W : Deg H}
  {t : Generic.Test (X.self.all.axes H)}

variable (X H' W) in
structure Walls where
  above : IsAbove X H H'
  K : Deg H'
  (K₀ B : Deg H)
  mid : K₀.1 = (K.1 ⟨·, 0⟩)
  eq : B.1 = W.1 ⊓ K₀.1

namespace Walls
variable (w : Walls X H' W)

abbrev up : Deg H →ₗ[ℝ] Deg H' := (onLines X).deg w.above.dom

def low (n : ℕ) : Set (Deg H) := {n • w.B, n • w.K₀, n • W}

def high (n : ℕ) : Set (Deg H') := {w.up (n • w.B), n • w.K}

variable (N z) in
structure Fits (n : ℕ) (a : Deg H') (h : Deg H) (p : Deg H') : Prop where
  low : StrongRankDescent.Suits N h (w.low n) {z}
  high : StrongRankDescent.Suits N p (w.high n) ∅
  above : Cvx ((2 : ℝ) • p - w.up h) ∧ Cvx (p - w.up z)
  points : Cvx a ∧ Cvx (p - a) ∧ ∀ p, a.1 (p, 0) = 0

theorem zeroSlices_high (n) : StrongRankDescent.zeroSlices (Subtype.val '' w.high n) = {(n • w.B).1, (n • w.K₀).1} := by
  rw [high, StrongRankDescent.zeroSlices, Set.image_pair, Set.image_pair, Submodule.coe_smul_of_tower n w.K₀, w.mid]; rfl

end Walls

omit [NeZero d] in
theorem ample_of {h : Deg H} {𝒵 𝒱} (s : StrongRankDescent.Suits N h 𝒵 𝒱) : IsAmple (X.self.all.rich H) h := s.ample

theorem small_of {h : Deg H} {𝒵 𝒱} (s : StrongRankDescent.Suits N h 𝒵 𝒱) (le : Generic.reach d ≤ N) : (kindOf X.self.all 𝒵 𝒱).Small (X.self.all.rich H) ((Generic.reach d : ℝ)⁻¹ • h) :=
  ⟨Set.forall_mem_image.2 fun y m => have k := ((s.mono (Generic.reach_pos d) le).kill y m).2; ⟨k.1, k.2⟩, Set.forall_mem_image.2 fun y m => (s.pole y m).1.1⟩

theorem chi_wide {Y : X.Over} {R : Type} [Ring R] [BigLength R] (Q : (Y.wide.axes H).Mod R) :
    ((even Y.flat H).cx ((Into.flat Y H).cx Q)).obj.chi = ((root Y H).cx ((Into.old Y H).cx Q)).obj.chi := by simp only [Into.eulerChar_wideDirectImage]

variable (N k z t) in
structure Rig (w : Walls X H' W) (n : ℕ → ℕ) (a : ℕ → Deg H') (h g : ℕ → Deg H) (p : ℕ → Deg H') (τ : ℕ → Test H') (l₀ l₁ : ℝ) : Prop where
  large : Generic.reach d ≤ N ∧ Generic.reach (d + 1) ≤ N
  pos : 0 < l₀ ∧ 0 < l₁
  fits (i) : w.Fits N z (n i) (a i) (h i) (p i)
  natural (i) : Generic.IsNatural (X.self.all.rich H) (Generic.kind _ z (n i • W)) (h i) t
  bounded {i} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (X.self.all.axes H).Mod R} : (Generic.kind _ z (n i • W)).Has (h i) E →
    |t ((tw _ R (g i)).obj E)| ≤ l₀ * size (h i) E
  wide {i} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Q : (Y.wide.axes H).Mod R} : (kindOf _ (w.low (n i)) {z}).Has (h i) Q →
    t ((tw _ R (g i)).obj ((even Y.flat H).cx ((Into.flat Y H).cx Q))) = t ((tw _ R (g i)).obj ((root Y H).cx ((Into.old Y H).cx Q)))
  nearly (i) : IsNearly X.line (τ i ∘ₗ shift (-((2 * (d + 1) + 3 + k) • p i)))
  linear : IsLinear X.line atTop p (fun i => {(n i • w.K).1}) (fun i => τ i ∘ₗ shift (-((2 * (d + 1) + 3 + k) • p i))) l₁
  slope {i} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Q : (X.line.self.all.axes H').Mod R} : (kindOf _ (w.high (n i)) {w.up z}).Has (p i) Q → τ i Q.obj.chi =
    t ((tw _ R (g i)).obj ((onLines X).cx w.above.dom ((tw _ R (a i)).obj Q))) - t ((tw _ R (g i)).obj ((onLines X).cx w.above.dom ((tw _ R 0).obj Q)))

namespace Rig
variable {w : Walls X H' W} {n : ℕ → ℕ} {a p : ℕ → Deg H'} {h g : ℕ → Deg H} {τ : ℕ → Test H'} {l₀ l₁ : ℝ} (ρ : Rig N k z t w n a h g p τ l₀ l₁) {𝒰 : Ultrafilter ℕ} (late : 𝒰 ≤ atTop (α := ℕ))

variable (𝒰) in
abbrev low : Scales ℕ (X.self.all.rich H) :=
  ⟨𝒰, h, fun i => kindOf _ (w.low (n i)) {z}, fun i _ _ _ _ E => l₀⁻¹ * t ((tw _ _ (g i)).obj E), Frame.moves _ H, fun i => ample_of (ρ.fits i).low,
    fun i => small_of (ρ.fits i).low ρ.large.1, fun i => .smul (inv_pos.2 ρ.pos.1) (by
      rw [kindOf, Set.image_singleton]
      exact natural_twist (ρ.natural i) (ample_of (ρ.fits i).low) (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (.inr (.inr rfl)))) (g i)),
    fun _ pos => .of_forall fun i R _ _ _ E c has _ => le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by
      rw [abs_mul, abs_of_pos (inv_pos.2 ρ.pos.1), inv_mul_le_iff₀ ρ.pos.1]; exact ρ.bounded (has_one has (.inr (.inr rfl)))) c.2) pos.le⟩

abbrev high : Scales ℕ (X.line.self.all.rich H') :=
  ⟨𝒰, p, fun i => kindOf _ (w.high (n i)) ∅, fun i _ _ _ _ E => l₁⁻¹ * (τ i ∘ₗ shift (-((2 * (d + 1) + 3 + k) • p i))) E.obj.chi, Frame.moves _ H', fun i => ample_of (ρ.fits i).high,
    fun i => small_of (ρ.fits i).high ρ.large.2, fun i => 
    ((ρ.nearly i).isNatural ((Set.insert_nonempty ..).image _) (ample_of (ρ.fits i).high)).smul (inv_pos.2 ρ.pos.2), fun {ω ε} modulus pos => by
      obtain ⟨B, B0, le⟩ := ρ.linear
      obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt (mul_pos ρ.pos.2 pos) B
      obtain ⟨θ, thin, o⟩ := ((modulus.small δ δ0).and (Ioc_mem_nhdsGT one_half_pos)).exists
      filter_upwards [thin, late (le θ o)] with i thin le R _ _ _ E c has under
      replace le := le (E := E) ⟨thick_any (ample_of (ρ.fits i).high) has.thick _, Set.forall_mem_image.2 fun y e => has.kill _ ⟨y, .inr (Subtype.ext e), rfl⟩, nofun⟩
      replace under : c * Robustness.Hodge.gaugeOf (p i) θ E ≤ δ := (under θ ⟨o.1.le, o.2.trans one_half_lt_one.le⟩).trans thin
      rw [abs_mul, abs_of_pos (inv_pos.2 ρ.pos.2), mul_left_comm, inv_mul_le_iff₀ ρ.pos.2]
      linarith only [mul_le_mul_of_nonneg_left le c.coe_nonneg, mul_le_mul_of_nonneg_left under B0, tiny]⟩

abbrev lined (Y : X.Over) (x : ℝ) : StrongRankDescent.Lined Y (ρ.low 𝒰) (ρ.high late) N k (x • τ) (x * l₀) (x * l₁) where
  z := z
  B i := n i • w.B
  𝒵₀ i := w.low (n i)
  𝒵₁ i := w.high (n i)
  a := a
  pull := w.above.dom
  filter := rfl
  low := ⟨fun _ => rfl, fun i => (ρ.fits i).low, fun has => congrArg (l₀⁻¹ * ·) (ρ.wide has)⟩
  high := ⟨fun _ => rfl, fun i => (ρ.fits i).high, fun {i _ _ _ _ _} _ => congrArg (fun χ => l₁⁻¹ * (τ i ∘ₗ shift _) χ) (chi_wide _)⟩
  supportCondition i := ⟨.inl rfl, .inl rfl, fun y m => ⟨0, by
    rw [zero_smul, add_zero]
    obtain rfl | rfl | rfl := m
    exacts [le_rfl, nsmul_le_nsmul_right (w.eq.trans_le inf_le_right) _, nsmul_le_nsmul_right (w.eq.trans_le inf_le_left) _]⟩⟩
  middle i := by rintro _ (rfl | rfl); exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr (.inl rfl), congrArg (n i • ·) w.mid⟩]
  above i := (ρ.fits i).above
  points i := (ρ.fits i).points
  hilbert i R _ _ _ Q := (mul_assoc ..).trans (congrArg (x * ·) ((mul_inv_cancel_left₀ ρ.pos.2.ne' _).trans (by simp only [sub_eq_add_neg]; rfl)))
  slope := .of_forall fun i R _ _ _ Q has => (congrArg (x * ·) (ρ.slope has)).trans (by dsimp only; rw [← mul_sub, mul_assoc, mul_inv_cancel_left₀ ρ.pos.1.ne'])

end Rig

end FormsAsCovers.Summit.Prime.Strong
