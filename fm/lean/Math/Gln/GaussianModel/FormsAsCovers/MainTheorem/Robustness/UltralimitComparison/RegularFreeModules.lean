import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FibredModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ProductLattices

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Filter Topology Model.Over
open FormsAsCovers.Blur.True (Polarised)
open Grand.Variety (excess)
open Submodule (span subset_span)
open QuaternionForms (Rk)
open scoped ENNReal
variable {P I K : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {Z : Widths X} {Q : ℕ → P → ℝ} [OpField K] {m : ℝ}
local notation "𝔽" => X.self.Fn

structure Whole.IsRegular (S : Whole X.self.C 𝔽) (Γ : (P → ℝ) → Submodule S.Φᵐᵒᵖ S.U) : Prop where
  maps {D D' s} : s ∈ X.self.secs D → ∀ ξ ∈ Γ D', S.ρ (S.x s) ξ ∈ Γ (D + D')
  odd {D} : IsConvex D → Rk (Γ D) (span _ {u ∈ Γ D | S.CommutesOff ∅ u}) = 0
  onto {L D} : IsConvex L → IsConvex D → Rk (Γ (L + (d • L + D))) (S.times (Γ (d • L + D)) (X.self.secs L)) = 0
  hull {N : Set X.F} : N.Finite → ∀ Λ > 0, excess X.k Λ N ∅ ≤ excess S.Φ Λ (S.x '' (X.self.embed '' N)) ∅

theorem Whole.times_null {S : Whole X.self.C 𝔽} {O O' : Set S.U} (h : Rk (span S.Φᵐᵒᵖ O) (span _ O') = 0) (N) : Rk (S.times O N) (S.times O' N) = 0 := by
  simp only [Whole.times, ← Set.iUnion_image_left, Submodule.span_iUnion₂, Rk.iSup_eq_zero, ← Submodule.map_span]
  exact fun s m => bot_unique ((Rk.anti_right (le_biSup (fun s => (span _ O').map (S.ρ (S.x s))) m)).trans ((Rk.map_le ..).trans h.le))

theorem Whole.IsRegular.generates {S : Whole X.self.C 𝔽} {Γ} (h : S.IsRegular Γ) {L} (c : IsConvex L) (n : ℕ) :
    Rk (Γ (d • L + n • L)) (S.times (Γ (d • L)) (X.self.secs (n • L))) = 0 := by
  induction n with
  | zero => exact Rk.eq_zero fun u m => subset_span ⟨1, by simpa using emb_const_mem_sections (Y := X.self) 1, u, by simpa using m, by simp⟩
  | succ n k =>
    rw [succ_nsmul', add_left_comm]
    refine Rk.zero_trans (h.onto c (nsmul_mem (S := (convex P).Convex) c n)) (Rk.zero_trans (Whole.times_null (O' := Set.image2 _ _ _) ((congrArg (Rk · _) (Submodule.span_eq _)).trans k) _)
      (Rk.eq_zero (Submodule.span_mono ?_)))
    rintro _ ⟨s, a, _, ⟨t, b, u, m, rfl⟩, rfl⟩; exact ⟨_, mul_mem_sections_add a b, u, m, by simp⟩

theorem Inside.sharp_of_regular [NeZero e] {B} {Y : Polarised K Unit e} (E : Inside (X := X) B Y) (h : Z.Holds E.fn Y.tower Q) (gen : Generates Q E.fn) (base : Z.Absorbs B)
    (convex : ∀ j, IsConvex (Q j)) {c : LevelIndexing I} {𝒰} (runs : c.Runs 𝒰) {S : I → Whole X.self.C 𝔽} {Γ : (P → ℝ) → ∀ q, Submodule (S q).Φᵐᵒᵖ (S q).U}
    (reg : ∀ q, (S q).IsRegular (Γ · q)) (pos : 0 < m) (vol : Z.Volumes Q c 𝒰 (fun D q => Rk (Γ D q) ⊥) e (.ofReal m))
    (big : ∀ {a : ℚ} {r : ℝ}, 0 < a → 0 < r → r < m * a ^ e → ∃ j, ∀ᶠ q in 𝒰, .ofReal r < Rk (Γ ((a : ℝ) • Q j) q) ⊥) :
    Sharp E.fn c 𝒰 (fun _ => Rk) (S · |>.act) (c.row Q Γ) (m / Y.tower.v) := by
  obtain ⟨L, size⟩ := vol.lattices (act := (S · |>.act)) (by simp) h.nonneg runs fun m => (reg _).maps (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ m))
  refine E.sharp (O := fun q => {u ∈ Γ (Z.width c q) q | (S q).CommutesOff ∅ u}) h gen base ⟨pos, L, fun _ _ => And.right, fun ε p => ⟨_, half_pos p, ?_⟩, fun {a r} pa pr lt => ?_⟩
    (fun t => (size t).trans (ENNReal.ofReal_mul pos.le).symm) fun q _ => (reg q).hull
  · exact (runs.width_le (Z := Z) (half_pos p)).mono fun q l => Submodule.span_le.2 (Set.image2_subset_iff.2 fun s m u i =>
      L.mono ((add_le_add le_rfl l).trans (by rw [← add_smul, add_halves])) q ((reg q).maps m u i.1))
  refine (big pa pr lt).imp fun j k => (k.and (runs.later fun _ => j)).mono fun q ⟨k, l⟩ => k.trans_le ?_
  obtain ⟨n, small, z⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (d * a : ℝ)).eventually_le_const (Nat.one_div_pos_of_nat (n := c.term q))).and (eventually_gt_atTop 0)).exists
  have key := (reg q).generates (Divisors.smul_mem (c := a / n) (by positivity) (convex j)) n
  rw [← smul_assoc, ← smul_assoc, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), ← mul_div_assoc] at key
  refine (Rk.triangle ..).trans (le_of_eq ((congrArg (· + _) (Rk.zero_trans (Rk.eq_zero (L.mono (le_add_of_nonneg_left (smul_nonneg (by positivity) (h.nonneg j))) q))
    (Rk.zero_trans key (Whole.times_null (Rk.zero_trans (Rk.eq_zero (Submodule.span_le.2 (L.mono ?_ q))) ((reg q).odd (Divisors.smul_mem (by positivity) (Z.convex _)))) _)))).trans
      (zero_add _)))
  exact smul_le_smul small ((h.le j).trans (Z.mono l)) (by positivity) (Z.nonneg _)

end FormsAsCovers.Summit.Robustness.Bridge
