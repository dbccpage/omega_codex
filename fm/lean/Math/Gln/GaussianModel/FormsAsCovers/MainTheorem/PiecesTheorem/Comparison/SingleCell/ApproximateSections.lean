import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.ConstantSequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.EvenLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SolutionCovering
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Retraction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ScalarJets

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (unit unit_mem)
open Fintype (card)
local notation "I" => ℕ × ℕ × ℕ
variable {F P α β γ ι : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] {u v w θ : ℝ × ℝ} {μ : ℝ} {x z : Up F} {R : T.Trivial L}

def Exchange.HasRatios (S : Exchange Y.C F) (D : ℝ) (u : I → F) : Prop := ∀ δ > 0, ∀ᶠ q in tripleUltrafilter, ∃ (t z : Up F) (g : 𝔖),
  S.IsPoly (δ, δ) t ∧ S.IsPoly (D + δ, D + δ) z ∧ 1 - δ ≤ ‖t‖ ∧ ‖mk₃ (fun _ => g • u q) * t - z‖ ≤ 2 * δ

namespace NearSectionPair

variable {D : ℝ}

set_option maxHeartbeats 800000 in
theorem Trivial.hasRatios (R : T.Trivial L) (even : T.IsEven L) (fixed : ∀ x, x ∈ S.fixedElements T.reserved) (big : 0 < X.vol (T.deg 1)) (pos : 0 ≤ D) {u : I → F}
    (h : Tendsto (T.ι <| u ·) tripleUltrafilter (Y.nearby (T.deg (D, D)))) : S.HasRatios D u := fun δ δ0 => by
  have p : (0 : ℝ × ℝ) ≤ (δ, δ) := ⟨δ0.le, δ0.le⟩; have q : (0 : ℝ × ℝ) ≤ (D + δ, D + δ) := and_self_iff.2 (add_nonneg pos δ0.le)
  obtain ⟨η, η0, near⟩ := eventually_fraction' (Y := Y) (T.isConvex (v := (D, D)) ⟨pos, pos⟩) (T.isConvex p)
    (by rw [show (δ, δ) = δ • (1 : ℝ × ℝ) by ext <;> simp, map_smul, Submodule.coe_smul, X.vol_smul (T.isConvex zero_le_one) δ0.le]; positivity) δ0
  filter_upwards [h.eventually near] with i near
  obtain ⟨τ, m, b, k, large, close⟩ := near _ (T.isConvex (v := (D, D)) ⟨pos, pos⟩) fun p => by simpa using (mul_pos η0 (X.weak_pos p)).le
  have jets {v} (p : 0 ≤ v) {s} (m : s ∈ Y.all.sec (T.deg v)) : letI y : Y.flat.Fn := still T.free (Y.fn s)
      y ∈ Y.wideSec (T.deg v) ∧ Lies T.reservedᶜ y ∧ ∃ z, R.Jets v (Free.act L · · y) z := by
    obtain ⟨t, m, e, off⟩ := exists_moved_sec T.off_free m
    refine ⟨?_, lies_mk₃ fun _ => lies_off T.off_free _, ?_⟩ <;> rw [still_apply, ← e, ← seq_apply]
    exacts [Free.seq_mem (fun _ => m) (T.isConvex p), R.jets_seq p (fun _ => m) (lies_pi.2 fun _ => off)]
  obtain ⟨⟨w, o, t, j⟩, w', o', z, j'⟩ := And.intro (jets p m) (jets q (s := b) (by rwa [← Prod.mk_add_mk, map_add]))
  have le : (δ, δ) ≤ (D + δ, D + δ) := and_self_iff.2 (le_add_of_nonneg_left pos)
  have first := j.square even w o le_rfl
  have more : R.Jets (D + δ, D + δ) (Free.act L · · (still T.free (Y.fn τ))) t := ⟨q, fun v _ p e => j.apply w p (e ▸ add_le_add le_rfl le)⟩
  have sum := norm_sum_le (R := R) even fixed q.1 (s := ![still T.free (Y.fn τ), still T.free (Y.fn b)]) (z := ![t, z]) (Fin.forall_fin_two.2 ⟨more, j'⟩)
    (Fin.forall_fin_two.2 ⟨by simpa using T.sub_mem (v := 0) w ((zero_add _).trans_le le), w'⟩) (Fin.forall_fin_two.2 ⟨o, o'⟩) ![u i, -1]
  obtain ⟨g, e⟩ := exists_move_eq T.free (u i)
  refine ⟨t, z, g, first.poly, (j'.square even w' o' le_rfl).poly, large.trans ((norm_still ..).ge.trans (first.le_norm δ0.le)), ?_⟩
  have val : up T.ι (still T.free (u i)) = still T.free (T.ι (u i)) := by rw [still_apply, still_apply, up_mk, QuaternionForms.map_move T.free T.ι T.ι.map_smul']
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, val, Fintype.card_fin, Nat.cast_ofNat] at sum
  rw [← e]
  exact sum.trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (by rw [← norm_still T.free (_ - Y.fn b), RingHom.map_sub, RingHom.map_mul]) close) zero_le_two)

variable (T) in
set_option maxHeartbeats 800000 in
theorem nearby_of_ratios (pos : 0 ≤ D) {u : I → F} (h : S.HasRatios D u) : Tendsto (T.ι <| u ·) tripleUltrafilter (Y.nearby (T.deg (D, D))) := by
  have cv := T.isConvex (v := (D, D)) ⟨pos, pos⟩
  refine nearby_of_fractions cv fun U m V k ε ε0 => ?_
  obtain ⟨δ, m, k, δ0, le⟩ := ((eventually_mem_nearby (D := 0) Grand.Limit.IsConvex.zero (T.isConvex zero_le_one) m).and ((eventually_mem_nearby cv (T.isConvex zero_le_one) k).and
    (Ioc_mem_nhdsGT (show 0 < ε / 5 by positivity)))).exists
  have eq : δ • (T.deg 1).1 = T.deg (δ, δ) := by rw [show (δ, δ) = δ • (1 : ℝ × ℝ) by ext <;> simp, map_smul]; rfl
  rw [eq, zero_add] at m; rw [eq, ← Submodule.coe_add, ← map_add, Prod.mk_add_mk] at k
  filter_upwards [h δ δ0] with i ⟨t, z, g, a, b, large, close⟩
  have near {v} (p : 0 ≤ v) {z : I → F} (h : S.IsPoly v (mk₃ z)) : Tendsto (fun q => T.ι (g⁻¹ • z q)) tripleUltrafilter (Y.nearby (T.deg v)) := by
    obtain ⟨a, e, t⟩ := (mem_wideSec (T.isConvex p)).1 (FormsAsCovers.Summit.Prime.Yoneda.smul_mem_wideSec (T.isConvex p) g⁻¹ (T.poly_mem p h))
    rw [up_mk, smul_mk₃] at e
    exact nearby_congr t (by simpa only [map_smul] using! mk₃_eq_iff.1 e)
  obtain ⟨⟨t, rfl⟩, z, rfl⟩ := And.intro (mk₃_surjective t) (mk₃_surjective z)
  rw [← RingHom.map_mul, ← RingHom.map_sub] at close
  obtain ⟨q, a, b, large, close⟩ := (((near ⟨δ0.le, δ0.le⟩ a).eventually_mem m).and (((near (and_self_iff.2 (add_nonneg pos δ0.le)) b).eventually_mem k).and
    (((tendsto_mk₃ t).eventually_const_le (u := 1 - 2 * δ) (by linarith only [large, δ0])).and ((tendsto_mk₃ _).eventually_le_const (u := 3 * δ) (close.trans_lt (by linarith only [δ0])))))).exists
  replace large : 1 - 2 * δ ≤ ‖T.ι (g⁻¹ • t q)‖ := by rwa [OpHom.rank_map, Laurent.rank_smul]
  replace close : ‖T.ι (u i) * T.ι (g⁻¹ • t q) - T.ι (g⁻¹ • z q)‖ ≤ 3 * δ := by
    rwa [← map_mul, ← map_sub, OpHom.rank_map, ← inv_smul_smul g (u i), ← smul_mul', ← smul_sub, Laurent.rank_smul]
  generalize T.ι (g⁻¹ • t q) = σ at a large close; generalize T.ι (g⁻¹ • z q) = y at b close
  obtain ⟨r, inverse⟩ := FormsAsCovers.Summit.Far.Line.exists_near_inverse σ
  refine ⟨σ, a, y, b, r, by linarith only [inverse, large, le, δ0], .inl ?_⟩
  have x : ‖(T.ι (u i) * σ - y) * r‖ ≤ _ := (Laurent.rank_mul_le_left ..).trans close; have w : ‖T.ι (u i) * (σ * r - 1)‖ ≤ _ := (Laurent.rank_mul_le_right ..).trans inverse
  rw [show T.ι (u i) - y * r = (T.ι (u i) * σ - y) * r - T.ι (u i) * (σ * r - 1) by noncomm_ring]
  exact (norm_sub_le ..).trans (by linarith only [x, w, large, le])

theorem Trivial.jets_of_ratios (R : T.Trivial L) (even : T.IsEven L) (big : 0 < X.vol (T.deg 1)) (pos : 0 ≤ D) {u : I → F} (h : S.HasRatios D u) (off : Lies T.reservedᶜ u) :
    ∃ z, (R.standard even).Jets D (up T.ι (mk₃ u)) z := by
  have p : (0 : ℝ × ℝ) ≤ (D, D) := ⟨pos, pos⟩
  have m := (mem_wideSec (T.isConvex p)).2 ⟨_, rfl, T.nearby_of_ratios pos h⟩
  have o : Lies T.reservedᶜ (T.ι <| u ·) := lies_pi.2 fun q => T.ι.lies_iff.2 (off.apply q)
  rw [up_mk]; exact (R.jets_near p m (clear_near big p m) o).imp fun _ j => j.standard even m (lies_mk₃ o.apply)

end NearSectionPair

theorem Plane.jets_of {Ω : Type} [OpField Ω] {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {D : ℝ} (pos : 0 ≤ D) (mem : up φ x ∈ W.wide (D, D)) (off : Lies T.reservedᶜ (up φ x))
    (poly : S.IsPoly (D, D) z) (eq : ∀ {n}, D ≤ n → ∀ y, W.κ (n, n) (W.act (n - D, n - D) (n, n) (up φ x) y) = z • W.κ _ y) : W.Jets (D, D) x z := by
  refine ⟨mem, (up φ).lies_iff.1 off, poly, fun {v} p y => ?_⟩
  obtain ⟨n, a, b⟩ := exists_ge_ge (v.1 + D) (v.2 + D)
  have le : v ≤ (n - D, n - D) := ⟨le_sub_iff_add_le.2 a, le_sub_iff_add_le.2 b⟩; have more : v + (D, D) ≤ (n, n) := ⟨a, b⟩
  rw [← W.act_one (add_nonneg p ⟨pos, pos⟩) more, W.act_act (by simpa) (W.one_mem (sub_nonneg.2 more)), ← W.act_one p le y, ← eq ((le_add_of_nonneg_left p.1).trans a),
    W.act_act (W.one_mem (sub_nonneg.2 le)) (by simpa), one_mul, mul_one]

structure Plane.IsLine {Ω : Type} [OpField Ω] {φ : F →ₒ Ω} (W : Plane S φ T.reserved) (Γ : Standard S φ T.reserved) : Prop where
  same {D : ℕ} {u z} : Γ.Jets D (up φ u) z → W.Jets (D, D) u z
  jets (D : ℕ) {u} : S.HasRatios D u → Lies T.reservedᶜ u → ∃ z, Γ.Jets D (up φ (mk₃ u)) z

end FormsAsCovers.Summit.Prime.Yoneda
