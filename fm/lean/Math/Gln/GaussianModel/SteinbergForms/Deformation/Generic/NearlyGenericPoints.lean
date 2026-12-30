import Gln.GaussianModel.SteinbergForms.Deformation.Generic.GenericCorankCost
import Gln.GaussianModel.SteinbergForms.Deformation.Generic.CorankIdentity

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half Function
open SteinbergRankThree (AdicField generic)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α ι : Type} [Fintype α] {B : Bounds} {r : Width} {z z' : Hs₂} {δ t : ℝ}
  {g g' : G} {h h' : LocalGL₂}

namespace Deformation
variable (X : Deformation α K 6 B r) (T : ι → α → K.Sub Unit)

def Close (δ : ℝ) (g : G) (h : LocalGL₂) (z : Hs₂) : Prop := ∀ k, (X.fibre g h z).corank (T k) ∈ Set.Icc (X.least (T k)) (X.least (T k) + δ)

theorem generic_close [Finite ι] (p : r.Pos) (d : 0 < δ) (g h) : ∀ᶠ z in generic Hs₂, z ∈ region Hs₂ 0 → X.Close T δ g h z :=
  (eventually_all.2 fun k => X.eventually_le (T k) p g h d).mono fun _ l m k =>
    have m := region_mono (Nat.zero_le 3) m; ⟨X.least_le _ p g h m, l k m⟩

theorem typical_close [Finite ι] {I : Type*} (𝒰 : Ultrafilter I) {r : I → Width} (p : ∀ i, (r i).Pos) (X : ∀ i, Deformation α K 6 B (r i))
    (T : I → ι → α → K.Sub Unit) (m : z ∈ region Hs₂ 0) (d : 0 < δ) : ∀ᶠ g in Length.typical, ∀ᶠ i in 𝒰, (X i).Close (T i) δ g 1 z :=
  (eventually_all.2 fun k => Length.eventually_typical (𝒰 := 𝒰) (R := 2) (.of_forall fun i => (X i).isLaminationLengthCost_generic (T i k) (p i)) (fun _ => m) d).mono fun g l =>
    (eventually_all.2 l).mono fun i l k => ⟨(X i).least_le _ (p i) g 1 (region_mono (Nat.zero_le 3) m), (X i).cost_rate_colength_eq_corank .. ▸ l k⟩

variable [DecidableEq α] {X} {Y : α → K.Sub Unit} {a : α}

variable (Y a) in
def _root_.SteinbergForms.Deform.jetRankSubspaces : Fin 4 → α → K.Sub Unit := ![update Y a ⊥, update Y a ⊤, ⊥, fun b => if b = a then ⊤ else ⊥]

theorem Close.share_mem (c : X.Close (jetRankSubspaces Y a) δ g h z) (p : r.Pos) (m : z ∈ region Hs₂ 0) : (X.fibre g h z).share K a ∈ Set.Icc (X.share a - δ) (X.share a) := by
  have : (X.fibre g h z).corank (fun b => if b = a then ⊤ else ⊥) ≤ X.least (fun b => if b = a then ⊤ else ⊥) + δ := (c 3).2
  replace m := region_mono (Nat.zero_le 3) m
  exact ⟨by rw [Fibre.share, X.size_eq p g h m, share]; linarith, X.share_le p a g h m⟩

theorem Close.gain_le (c : X.Close (jetRankSubspaces Y a) δ g h z) (c' : X.Close (jetRankSubspaces Y a) δ g' h' z') (p : r.Pos) (m : z ∈ region Hs₂ 0) (m' : z' ∈ region Hs₂ 0)
    (l : t ∈ Set.Icc 0 1) : (X.fibre g h z).gain Y a ⊤ - (X.fibre g h z).share K a * t ≤ (X.fibre g' h' z').gain Y a ⊤ - (X.fibre g' h' z').share K a * t + 3 * δ := by
  have x := c.share_mem p m
  have y := c'.share_mem p m'
  have := And.intro (And.intro (c 0).2 (c 1).1) (And.intro (c' 0).1 (c' 1).2)
  simp only [jetRankSubspaces, Matrix.cons_val] at this
  unfold Fibre.gain; nlinarith [x.1, x.2, y.2, l.1, l.2]

end Deformation

variable [DecidableEq α] (X₁ X₂ : Deformation (Option (Option α)) K 6 B r) (Y : α → K.Sub Unit)

structure Generic (δ : ℝ) (g : G) (z : Hs₂) : Prop where
  left : X₁.Close (jetRankSubspaces (Fibre.marks Y) (some none)) δ g 1 z
  right : X₂.Close (jetRankSubspaces (Fibre.marks Y) (some none)) δ g 1 z
  both (p : r.Pos) : (X₁.tens X₂ p).Close (Fibre.exists_subspace_corank_bound (σ := σ) (Fibre.marks Y) (some none)).choose δ g 1 z

theorem eventually_generic {I : Type*} (𝒰 : Ultrafilter I) {r : I → Width} (p : ∀ i, (r i).Pos) (X₁ X₂ : ∀ i, Deformation (Option (Option α)) K 6 B (r i))
    (Y : I → α → K.Sub Unit) (m : z ∈ region Hs₂ 0) {δ : ℝ} (d : 0 < δ) : ∀ᶠ g in Length.typical, ∀ᶠ i in 𝒰, Generic (X₁ i) (X₂ i) (Y i) δ g z := by
  filter_upwards [Deformation.typical_close 𝒰 p X₁ (fun i => jetRankSubspaces (Fibre.marks (Y i)) (some none)) m d,
    Deformation.typical_close 𝒰 p X₂ (fun i => jetRankSubspaces (Fibre.marks (Y i)) (some none)) m d,
    Deformation.typical_close 𝒰 p (fun i => (X₁ i).tens (X₂ i) (p i)) (fun i => (Fibre.exists_subspace_corank_bound (σ := σ) (Fibre.marks (Y i)) (some none)).choose) m d] with g a b c
  filter_upwards [a, b, c] with i a b c using ⟨a, b, fun _ => c⟩

variable {X₁ X₂ Y} {c₁ c₂ : Theta.Config K (Option α)}

theorem Fibre.Computes.gain_top {p : Fibre σ _} (h : p.Computes c₁) (m : 0 < c₁.mass) : p.gain (marks Y) (some none) ⊤ = c₁.mass * (1 - c₁.reading Y ⊥) := by
  rw [h.gain_eq, mul_sub, Theta.Config.reading, mul_div_cancel₀ _ m.ne']; simp; ring

theorem reading_bot_mem_Icc (m : 0 < c₁.mass) : c₁.reading Y ⊥ ∈ Set.Icc 0 1 :=
  ⟨(exc_nonneg ..).trans (Theta.Config.Fills.excess_le_reading_of_fills (B := ⊥) (by simp [Theta.Config.Fills]) m ⊥),
    (Theta.Config.reading_le_excess_span ..).trans ((excess_le_rk₂ ..).trans (rk_le_one _))⟩

theorem Generic.fill (G : Generic X₁ X₂ Y (δ ^ 2 / 12) g z) (p : r.Pos) (m : z ∈ region Hs₂ 0) (d : δ ∈ Set.Ioc 0 1) (a : (X₁.fibre g 1 z).Computes c₁)
    (b : (X₂.fibre g 1 z).Computes c₂) (f : c₂.Fills Y (c₁.span Y)) (o : 0 < c₁.mass) (g h) : ∀ᶠ z in generic Hs₂, z ∈ region Hs₂ 0 → ∃ M,
      c₁.reading Y ⊥ - 2 * δ / c₁.mass ≤ rk M ∧ X₂.least (update (Fibre.marks Y) (some none) ⊥) - δ ≤ (X₂.fibre g h z).corank (update (Fibre.marks Y) (some none) M) := by
  have e : 0 < δ ^ 2 / 12 := by have := d.1; positivity
  have T := (Fibre.exists_subspace_corank_bound (σ := σ) (Fibre.marks Y) (some none)).choose_spec
  filter_upwards [X₁.generic_close (jetRankSubspaces (Fibre.marks Y) (some none)) p e g h,
    (X₁.tens X₂ p).generic_close (Fibre.exists_subspace_corank_bound (σ := σ) (Fibre.marks Y) (some none)).choose p e g h] with y u v n
  obtain ⟨M, i, j⟩ := (T (X₁.fibre g h y) (X₂.fibre g h y) _ rfl).2 δ d.1.le δ d.1 <| by
    have w := G.both p
    simp only [Deformation.Close, Deformation.tens, Set.mem_Icc] at v w
    linarith [(T _ _ _ rfl).1 _ (a.holds le_rfl) (b.gain_eq_zero f), v n 0, v n 1, v n 2, v n 3, w 0, w 1, w 2, w 3]
  have := (u n).gain_le (t := 1 - rk M) G.left p n m (by simp [rk_le_one, rk_nonneg])
  rw [a.gain_top o, a.share_eq] at this
  exact ⟨M, sub_le_comm.1 ((le_div_iff₀ o).2 (by nlinarith [d.1, d.2])),
    sub_le_comm.1 ((sub_le_sub_right (X₂.least_le _ p g h (region_mono (Nat.zero_le 3) n)) _).trans i)⟩

end SteinbergForms.Deform
