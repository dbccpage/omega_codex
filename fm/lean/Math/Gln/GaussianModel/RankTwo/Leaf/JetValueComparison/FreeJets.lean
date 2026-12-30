import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.Origin

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset ValuedField
open Angle (spot mesh)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {H : Heights 𝓛.toFunctions} {w η o : ℝ} {d m : ℕ}
  {O : ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), Origin V}

theorem short_up {ι : Type} [Finite ι] {V : Place 𝓛.toFunctions K} (O : Origin V) (A : Pt → F.Sub ι) (Y o θ) :
    O.short (fun z => up (A z)) (up Y) o θ = O.short A Y o θ := by
  unfold Origin.short Place.length
  congr! 5 with t z
  refine Eq.trans ?_ (len_reindex (Equiv.prodPUnit ι).symm ..)
  change _ = len _ (up (_ ⊔ _))
  rw [up_sup]; simp [up]

theorem le_mul_mean {f : Angle → ℝ} (p : 0 < d) (c : Continuous f) (q : ∀ θ, 0 ≤ f θ) (θ) (l : ∀ r, ‖r‖ ≤ 3 * mesh d → f θ ≤ f (θ + r) + w) :
    f θ ≤ d * mean f + w := by
  have := mul_mean_le (f := (-f ·)) (c := w - f θ) p c.neg θ fun r m => by
    have := single_le_sum (f := fun j : ℕ => f (θ + spot d j + r)) (fun _ _ => q _) (mem_range.2 p)
    simp at this ⊢; linarith [l r m]
  rw [Weight.map_neg] at this; linarith

namespace Aligned
variable (h : Aligned H O)
include h

theorem lack_le (X : Sys 𝓛) {r} (free : ∀ (m : ℕ) θ, ∀ a ∈ Set.Icc (0 : ℝ) m, exc ⊤ (X.jet m θ ⊔ 𝒜.zeros m 0 a) = a * r) (n : 0 < m) (p : 0 < η) :
    ∀ᶠ ε : ℚ in 𝓝[>] 0, ∃ a b, ∀ y : View H, y.O = O y.V → ∀ θ, Stage.lack ⟨y, m, ε, a, b⟩ (m - ε) (X.jet m θ) X.fn θ ≤ η := by
  have n : (0 : ℝ) < m := mod_cast n
  obtain ⟨w, q, l⟩ := exists_pos_mul_lt p (m + 2 : ℝ)
  obtain ⟨d, slow, slow', d₀⟩ := ((X.isFn.eventually_arc q).and ((eventually_dist_add_le_of_norm_le_mesh (X.continuous m) q).and (eventually_gt_atTop 0))).exists
  obtain ⟨v, h, mv⟩ := ((eventually_atTop_of_eventually_stage (h X m n (w / d) (by positivity))).and (eventually_ge_atTop m)).exists
  filter_upwards [h, tendsto_cast (Ioc_mem_nhdsGT (half_pos n))] with ε ⟨a, b, h⟩ e
  have b' : 2 * (ε : ℝ) ≤ m := by linarith [e.2]
  have o : (0 : ℝ) < m - ε := by linarith
  refine ⟨a, b', fun y e θ => ?_⟩
  let x : Stage H := ⟨y, m, ε, a, b'⟩
  let x' : Stage H := ⟨y, v, ε, a, b⟩
  have lift (θ) : x.lack (m - ε) (X.jet m θ) X.fn θ ≤ x'.lack m (X.jet v θ) X.fn (θ + 0) := by
    have i := incl_le 𝒜 mv (X.mulBy_le mv 0 0 θ) (by rw [free v θ m (by simpa), ← free m θ m (by simp)]; exact excess_mono₃ le_rfl le_sup_left)
    have : x.lack (m - ε) (X.jet m θ) X.fn θ ≤ x'.lack (m - ε) (X.jet v θ ⊔ 𝒜.zeros v 0 m) X.fn θ := le_of_mul_le_mul_left
      ((x.grows ..).le (x'.grows ..) (.of_forall fun z _ q e => len_incl_le _ (abs_le_one _ e q) a.le mv (X.off z) i)) a
    refine this.trans <| (x'.lack_sup o).trans <| (add_le_of_nonpos_right (x'.lack_zeros o.le (sub_add_cancel ..).le)).trans <|
      (x'.lack_convex o (sub_le_self _ a.le)).trans ?_
    rw [add_zero, mul_div_left_comm]; exact mul_le_of_le_one_right x'.lack_nonneg ((div_le_one n).2 (by linarith))
  have small := (le_div_iff₀' (Nat.cast_pos.2 d₀)).1 ((mean.mono lift (x.bdd_lack ..) (x'.bdd_lack ..)).trans (h y e))
  refine (le_mul_mean (f := fun θ => x.lack (m - ε) (X.jet m θ) X.fn θ) (w := (m - ε) * w + w) d₀
    (by simpa using x.continuous_lack o (sub_add_cancel ..).le X.isFn (X.isIdeal m) (X.continuous m) 0) (fun _ => x.lack_nonneg) θ fun r k => ?_).trans (by nlinarith)
  rw [← add_assoc, ← x.lack_rotate]
  exact (x.lack_le_add_excess o (sub_add_cancel ..).le (X.isIdeal _ _) (X.isIdeal _ _)).trans <| add_le_add
    (x.lack_le_add o.le (fun _ => X.off _) X.off (slow.mono fun z h => (excess_le_dist₂ ..).trans (h r k)))
    ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (slow' θ r k)))

theorem lack_marked (X : Marked 𝓛) (g) (n : 0 < m) (p : 0 < η) : ∀ᶠ ε : ℚ in 𝓝[>] 0, ∃ a b, ∀ y : View H, y.O = O y.V →
    ∀ θ, Stage.lack ⟨y, m, ε, a, b⟩ (m - ε) (up.symm (X.jets g m θ)) (X.fn g) θ ≤ η :=
  h.lack_le (.of (X.isJets g)) (r := X.r g) (by simpa [← jetRank_up] using X.free g) n p

theorem linked (V : Place 𝓛.toFunctions K) (j : V.Jensen H) : (O V).Linked where
  jets X g m η p := by
    obtain rfl | n := m.eq_zero_or_pos
    · exact eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) θ =>
        (le_abs_self _).trans ((Weight.abs_le_const _ (length_div_le _ _ _ _ _)).trans (by simp; positivity))
    refine (h.lack_marked X g n p).mono fun ε ⟨a, _, h⟩ θ => le_of_eq_of_le ?_ ((div_le_iff₀ a).1 (h ⟨K, V, j, O V⟩ rfl θ))
    rw [← short_up _ (Stage.spread _ _)]; unfold Line.times; simp [Stage.spread, left_eq_up, right_eq_up]
  orders X g Y o y p := by
    obtain rfl | p := p.eq_or_lt
    · exact (short_le _ le_rfl (.of_forall fun _ => excess_le_rk₂ ..)).trans (by simp [Marked.shortOf])
    refine le_of_forall_pos_le_add fun η q => ?_
    obtain ⟨ε, ⟨a, b, h⟩, -, e⟩ := ((h.lack_marked X g (Nat.ceil_pos.2 p) (half_pos q)).and (tendsto_cast (Ioo_mem_nhdsGT (lt_min p (half_pos q))))).exists
    obtain ⟨e, e'⟩ : ε < o ∧ ε < η / 2 := lt_min_iff.1 e
    let x : Stage H := ⟨⟨K, V, j, O V⟩, _, ε, a, b⟩
    let S := Sys.of (X.isJets g)
    have l := Nat.le_ceil o
    have h₁ := x.lack_ideal (A := S.fn) (θ := 0) (sub_pos.2 e) (sub_add_cancel ..).le l (.pow y) (S.isIdeal _ 0)
    have h₂ : x.lack (o - ε) (S.jet _ 0) S.fn 0 ≤ η / 2 := (x.lack_convex (sub_pos.2 e) (sub_le_sub_right l _)).trans <| by
      rw [mul_div_left_comm]; exact (mul_le_of_le_one_right x.lack_nonneg (div_le_one_of_le₀ (by linarith) (by linarith))).trans (h _ rfl 0)
    rw [x.lack_pow y S.off] at h₁
    replace h₁ : (O V).short (X.fn g) Y (o - ε) 0 ≤ η / 2 + X.shortOf Y o g := h₁.trans (add_le_add h₂ le_rfl)
    grw [short_le_short _ (sub_le_self o a.le), h₁]; simp; linarith

end Aligned
end RankTwoForms.Leaf.JetValueComparison
