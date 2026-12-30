import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RoundScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Bounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.FinitePlaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Transport
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d N n : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {z W h e : Deg H} {p a : Deg H'} {u v D E : P → ℝ}
  {c δ : ℝ}

theorem eventually_mul_le (c : ℝ) (pos : 0 < δ) : ∀ᶠ x in 𝓝 0, c * x ≤ δ := ((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).eventually_le_const pos

theorem dominates_of (k : (convex P).Dominates D u) (pos : 0 ≤ c) (more : IsConvex fun p => E p - c * D p) : (convex P).Dominates E (c • u) :=
  ⟨(more.add (IsConvex.const_mul k.1 pos)).congr fun _ => by dsimp; ring, (more.add (IsConvex.const_mul k.2 pos)).congr fun _ => by dsimp; ring⟩

theorem convex_of_dominates (k : (convex P).Dominates D u) : IsConvex D := ((IsConvex.add k.1 k.2).const_mul (c := 2⁻¹) (by simp)).congr fun _ => by dsimp; ring

theorem mem_of_dominates (k : (convex P).Dominates D u) (m : D ∈ Deg H) : u ∈ Deg H := Fibres.deg_le (H := ⟨D, convex_of_dominates k⟩) m ⟨1, by simpa only [one_smul] using k⟩

theorem small_nsmul {y : Deg H} (k : (convex P).Dominates D y.1) (pos : 0 ≤ y.1) (N0 : 0 < N) (more : IsConvex fun p => h.1 p - N * n * D p) :
    0 ≤ (n • y).1 ∧ Robustness.Covers.In (N : ℝ)⁻¹ h (n • y) := by
  have := dominates_of (E := (N : ℝ)⁻¹ • h.1) k n.cast_nonneg ((more.const_mul (inv_nonneg.2 N.cast_nonneg)).congr fun _ => by dsimp; field_simp)
  rw [Nat.cast_smul_eq_nsmul] at this
  exact ⟨nsmul_nonneg pos n, this.1, this.2⟩

structure Cone (P : Type) [Divisors P] where
  cone : PointedCone ℝ (P → ℝ)
  nef ⦃u : P → ℝ⦄ : u ∈ cone → IsConvex u
  sup ⦃u v : P → ℝ⦄ : u ∈ cone → v ∈ cone → u ⊔ v ∈ cone

namespace Cone
variable (𝒞 : Cone P)

theorem congr (m : u ∈ 𝒞.1) (e : u = v := by module) : v ∈ 𝒞.1 := e ▸ m

theorem smul (m : u ∈ 𝒞.1) (pos : 0 ≤ c := by positivity) : c • u ∈ 𝒞.1 := PointedCone.smul_mem _ pos m

theorem convexMajorant_mem (m : -u ∈ 𝒞.1) : convexMajorant u ∈ 𝒞.1 := add_mem (𝒞.sup m (zero_mem _)) m

end Cone

theorem ample_above {H : (convex P).Convex} {h : Deg H} (pos : 0 < δ) (k : IsConvex fun p => h.1 p - δ * H.1 p) : IsAmple (X.self.all.rich H) h := ⟨δ, pos, k⟩

namespace Walls
variable (w : Walls X H' W) {Ω : P × ℝ → ℝ} {Λ : ℝ}

set_option maxHeartbeats 800000 in
theorem fits (N0 : 0 < N) (δ0 : 0 < δ) (Λ0 : 0 ≤ Λ) (pos : 0 ≤ W.1 ∧ 0 ≤ w.K.1) (cz : IsConvex z.1 ∧ 0 ≤ z.1) (low : ∀ y ∈ ({w.B, w.K₀, W} : Set _), (convex P).Dominates D y.1)
    (high : (convex _).Dominates Ω w.K.1) (points : ∀ x, a.1 x = Λ * max x.2 0) (nonneg : 0 ≤ h.1 ∧ 0 ≤ p.1) (first : IsConvex fun x => h.1 x - 2 * (δ * H.1 x + z.1 x + N * n * D x))
    (second : IsConvex fun x => p.1 x - (2⁻¹ * h.1 x.1 + δ * H'.1 x + Λ * |x.2| + N * n * Ω x)) : w.Fits N z n a h p := by
  have cD := convex_of_dominates (low _ (.inl rfl))
  have K0 : 0 ≤ w.K₀.1 := w.mid ▸ fun _ => pos.2 _
  have B0 : 0 ≤ w.B.1 := w.eq ▸ le_inf pos.1 K0
  have one (x y t : ℝ) (a : 0 ≤ x := by positivity) (b : 0 ≤ y := by positivity) (c : 0 ≤ t := by positivity) :=
    first.add (((IsConvex.const_mul H.2 a).add (cz.1.const_mul b)).add (cD.const_mul c))
  have two {u : P → ℝ} (k : IsConvex u) (x y t : ℝ) (a : 0 ≤ x := by positivity) (b : 0 ≤ y := by positivity) (c : 0 ≤ t := by positivity) :=
    (second.add ((convex_fst k).const_mul (c := 2⁻¹) (by simp))).add (((IsConvex.const_mul H'.2 a).add (convex_ends.const_mul b)).add ((convex_of_dominates high).const_mul c))
  have all := one (2 * δ) 2 (2 * (N * n))
  replace points (x) : a.1 x = Λ / 2 * (|x.2| + x.2) := by rw [points]; obtain l | l := le_total 0 x.2 <;> simp [l, abs_of_nonneg, abs_of_nonpos]; ring
  refine ⟨⟨ample_above (X := X) δ0 ((one δ 2 (2 * (N * n))).congr fun _ => by ring), nonneg.1,
      fun y m => ?_, Set.forall_mem_singleton.2 ⟨cz, (one (2 * δ) 1 (2 * (N * n))).congr fun x => show _ = h.1 x - z.1 x by ring⟩⟩,
    ⟨ample_above (X := X.line) δ0 ((two all 0 Λ (N * n)).congr fun _ => by dsimp; ring), nonneg.2, Set.forall_mem_insert.2 ⟨map_nsmul w.up n w.B ▸
      small_nsmul (D := D ∘ Prod.fst) ((low _ (.inl rfl)).imp convex_fst convex_fst) (fun x => B0 x.1) N0 ((two (one (2 * δ) 2 0) δ Λ (N * n)).congr fun _ => by dsimp; ring),
      Set.forall_mem_singleton.2 (small_nsmul high pos.2 N0 ((two all δ Λ 0).congr fun _ => by dsimp; ring))⟩, nofun⟩,
    ⟨((two .zero δ Λ (N * n)).const_mul zero_le_two).congr fun x => show _ = 2 * p.1 x - h.1 x.1 by dsimp; ring,
      (two (one (2 * δ) 0 (2 * (N * n))) δ Λ (N * n)).congr fun x => show _ = p.1 x - z.1 x.1 by dsimp; ring⟩,
    ((convex_ends.add (convex_snd 1)).const_mul (c := Λ / 2) (by positivity)).congr fun x => by rw [points, one_mul],
    ((two all δ (Λ / 2) (N * n)).add (convex_snd (-(Λ / 2)))).congr fun x => show _ = p.1 x - a.1 x by rw [points]; dsimp; ring, fun _ => by simp [points]⟩
  have more : IsConvex fun x => h.1 x - N * n * D x := (one (2 * δ) 2 (N * n)).congr fun _ => by ring
  obtain rfl | rfl | rfl := m
  exacts [small_nsmul (low _ (.inl rfl)) B0 N0 more, small_nsmul (low _ (.inr (.inl rfl))) K0 N0 more, small_nsmul (low _ (.inr (.inr rfl))) pos.1 N0 more]

end Walls

theorem width_eq {L : ℕ+} {Λ : ℕ} (eq : (L : ℕ) = 3 * N * Λ) (points : ∀ x, a.1 x = Λ * max x.2 0) : haveI := Divisors.nonempty P
    Robustness.Link.width L (Robustness.Link.slopes a) = (3 * N : ℝ)⁻¹ := by
  have := Divisors.nonempty P
  obtain ⟨N0, Λ0⟩ := CanonicallyOrderedAdd.mul_pos.1 (eq ▸ L.pos)
  rw [Robustness.Link.HasSlopes.eq (w := (0, Λ)) (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t pos => by simp [points, pos.le]; field_simp)), Robustness.Link.width, eq,
    Nat.cast_mul, zero_add, div_mul_cancel_right₀ (by positivity), min_eq_right (Nat.cast_inv_le_one _), max_eq_right (by positivity)]
  simp

end FormsAsCovers.Summit.Prime.Strong
