import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.LimitClassTower

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Volume (vol)
open Toric (points)
variable {K F J E σ : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] [Fintype σ] {D d : ℕ} {Y : Numbers E D} {U : Ultrafilter J}

structure Tower.IsToric (X : Tower K F U σ d) (H : Polar σ d Y) (x : AddChar E F) : Prop where
  scalar (φ : E) : IsScalar (x φ)
  origin {a : σ → ℚ} : 0 ≤ a → ∃ c, ∀ n, ∀ φ ∈ points (H.body n a), c * x φ ∈ X.scalars a
  upper {Q : Val E → ℝ} {S : Finset E} {t : σ → ℚ} {w : ℝ} : IsPolytope Q → ↑S ⊆ points Q → Pos t → (∀ᶠ n in atTop, vol Y (Q + H.body n t) ≤ w) →
    DimLe K U X.κ (fun i => x '' S * X.pad t i) (fun _ => ∅) w
  lower {Q : Val E → ℝ} {S : Finset E} {t : σ → ℚ} {n : ℕ} {u c : ℝ} : IsPolytope Q → points Q ⊆ ↑S + points (H.body n t) → Pos t → 0 < u → u < vol Y Q → c < 1 →
    ∀ᶠ i in U, c ≤ excess K (X.κ i * u) (x '' S * X.pad t i) ∅

theorem Polar.isToric [Serves K F] (H : Polar σ d Y) {B : Bases K F Y U} {Θ : AddChar (σ → ℚ) F} (narrow : Tendsto B.base U B.narrow) (scalar : ∀ t, IsScalar (Θ t)) :
    (H.tower narrow scalar).IsToric H B.x where
  scalar := B.scalar
  origin {a} z := ⟨Θ a, fun n φ m => ⟨φ, ⟨z, n, m⟩, rfl⟩⟩
  upper {Q S t w} q sub p l Λ z ε e := eventually_after <| l.mono fun n l => by
    filter_upwards [(B.stable (q.add (H.isPolytope p.le n))).dimLe Λ z ε e, S.eventually_all.2 fun φ _ => B.mem_grid φ] with j h g
    rw [← (scalar t).excess_eq, image_empty] at h
    refine le_trans (mul_le_mul_of_nonneg_left (excess_mono le_rfl ?_ subset_rfl) z.le) (h.trans (add_le_add l le_rfl))
    simp only [tower, pad, ite_eq_left p]
    rintro _ ⟨_, ⟨φ, i, rfl⟩, _, ⟨s, m, rfl⟩, rfl⟩
    exact ⟨_, B.mul_mem (g φ i) m fun G => add_le_add (sub i G) le_rfl, ((scalar t).commute _).left_comm _⟩
  lower {Q S t k u c} q cover p z l lt := eventually_after <| (eventually_ge_atTop k).mono fun n le => by
    filter_upwards [stable_lower (B.stable q) z l.le lt, S.eventually_all.2 fun φ _ => B.mem_grid φ] with j h g
    rw [← (scalar t).excess_eq, image_empty] at h
    refine h.trans (excess_mono le_rfl ?_ subset_rfl)
    rintro _ ⟨_, ⟨_, ⟨χ, i, rfl⟩, s, m, rfl⟩, rfl⟩
    obtain ⟨φ, x, ψ, y, rfl⟩ := cover i.2
    simp only [tower, pad, ite_eq_left p]
    exact ⟨_, ⟨φ, x, rfl⟩, _, ⟨_, ⟨_, ⟨ψ, ⟨(add_mem_cancel_left (g φ x)).1 i.1, fun G => (y G).trans (H.body_mono p.le le G)⟩, rfl⟩, s, m, rfl⟩, rfl⟩, by
      simp only [AddChar.map_add_eq_mul, mul_assoc, ((scalar t).commute (B.x φ)).left_comm]⟩

def Tower.Test (X : Tower K F U σ d) (x : AddChar E F) (i : J) : Bool × Finset E × (σ → ℚ) × ℚ × ℚ → Prop
  | (true, S, t, Λ, w) => Λ * excess K (X.κ i * Λ) (x '' S * X.pad t i) ∅ ≤ w
  | (false, S, t, Λ, w) => w ≤ excess K (X.κ i * Λ) (x '' S * X.pad t i) ∅

theorem Tower.IsToric.isToric_of_eventually_test {X : Tower K F U σ d} {X' : Tower K F late σ d} {H : Polar σ d Y} {x} (h : X.IsToric H x)
    (k : ∀ b, (∀ᶠ i in U, X.Test x i b) → ∀ᶠ i in late, X'.Test x i b) (e : X'.scalars = X.scalars) : X'.IsToric H x where
  scalar := h.scalar
  origin := e ▸ h.origin
  upper {Q S t w} q sub p l Λ z ε e := by
    obtain ⟨b, wb, lt⟩ := exists_rat_btwn (lt_add_of_pos_right w e)
    obtain ⟨Λ₀, l₀, near⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds ((eventually_gt_nhds z).and
      ((((tendsto_const_nhds (x := Λ)).div tendsto_id z.ne').mul_const (b : ℝ)).eventually_lt_const (u := w + ε) (by simpa [z.ne']))))
    obtain ⟨a, m⟩ := exists_rat_btwn (mem_Iio.1 l₀)
    obtain ⟨a0, small⟩ : (0 : ℝ) < a ∧ Λ / a * b < w + ε := near m
    refine (k (true, S, t, a, b) (by simpa only [add_sub_cancel, Test] using h.upper q sub p l a a0 _ (sub_pos.2 wb))).mono fun i h => le_trans ?_ small.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_pos z a0).le)
    rw [← mul_assoc, div_mul_cancel₀ _ a0.ne']
    exact mul_le_mul_of_nonneg_left (excess_mono (mul_le_mul_of_nonneg_left m.2.le (by simp)) subset_rfl subset_rfl) z.le
  lower {Q S t n u c} q cover p z l lt := by
    obtain ⟨a, ua, l⟩ := exists_rat_btwn l
    obtain ⟨b, cb, lt⟩ := exists_rat_btwn lt
    exact (k (false, S, t, a, b) (h.lower q cover p (z.trans ua) l lt)).mono fun i h =>
      cb.le.trans (le_trans h (excess_mono (mul_le_mul_of_nonneg_left ua.le (by simp)) subset_rfl subset_rfl))

end FormsAsCovers.Blur.True
