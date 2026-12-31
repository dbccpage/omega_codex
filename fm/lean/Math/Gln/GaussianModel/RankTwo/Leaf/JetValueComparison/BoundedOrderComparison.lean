import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.FunctionsWithJets

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open Angle (spot mesh)

variable {τ : Scale} {F : Lin} [Tensor F] {α : Type} {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {H : Heights 𝓛.toFunctions} {o c η : ℝ} {d : ℕ} {φ ψ : Angle}

theorem arc_eq (s) : arc d s = (spot d s, 0) := rfl

theorem sum_neg (f : Angle → ℝ) : ∑ j ∈ range d, f (-spot d j) = ∑ j ∈ range d, f (spot d j) := by
  rw [← sum_spot_add f 1, ← sum_range_reflect]
  exact sum_congr rfl fun j m => by rw [Nat.sub_sub, Nat.cast_sub (by grind), Angle.spot_sub]; simp [Angle.spot_add]

theorem mean_sum {f : Angle → ℝ} (h : Continuous f) : (mean fun θ => ∑ j ∈ range d, f (θ + spot d j)) = d * mean f := by simp [mean_add h]

theorem mul_mean_le {f : Angle → ℝ} (p : 0 < d) (h : Continuous f) (θ)
    (l : ∀ r, ‖r‖ ≤ 3 * mesh d → ∑ j ∈ range d, f (θ + spot d j + r) ≤ c) : d * mean f ≤ c := by
  have b : Bdd f := (isCompact_univ.exists_bound_of_continuousOn h.continuousOn).imp fun _ => by simp
  refine (mean_sum h).ge.trans (mean.le_const fun φ => ?_)
  obtain ⟨i, -, r, m, e⟩ := Angle.exists_spot p (φ - θ)
  refine le_of_eq_of_le (Eq.trans ?_ (sum_spot_add (fun s => f (θ + s + r)) i)) (l r (by linarith [Angle.mesh_pos d]))
  rw [sub_eq_iff_eq_add.1 e]; congr! 2; abel

theorem mul_mean_le_sum {f : Angle → ℝ} (p : 0 < d) (h : Continuous f) (l : ∀ θ, ∀ r, ‖r‖ ≤ 3 * mesh d → f (θ + r) ≤ f θ + η) (θ) :
    d * mean f ≤ ∑ j ∈ range d, f (θ + spot d j) + d * η := mul_mean_le p h θ fun r m => (sum_le_sum fun _ _ => l _ r m).trans (by simp [sum_add_distrib])

theorem eventually_dist_add_le_of_norm_le_mesh {M : Type*} [PseudoMetricSpace M] {f : Angle → M} (h : Continuous f) (p : 0 < η) :
    ∀ᶠ d in atTop, ∀ θ, ∀ r, ‖r‖ ≤ 3 * mesh d → dist (f (θ + r)) (f θ) ≤ η := by
  obtain ⟨δ, q, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous h) η p
  exact ((Angle.tendsto_mesh.const_mul 3).eventually_lt_const (u := δ) (by simpa)).mono fun d l θ r m => (h (by rw [dist_self_add_left]; exact m.trans_lt l)).le

namespace Sys
variable (X Y : Sys 𝓛)

@[simps] def any (I : Finset α) (X : α → Sys 𝓛) : Sys 𝓛 where
  fn z := I.sup fun j => (X j).fn z
  jet m θ := I.sup fun j => (X j).jet m θ
  size := ∑ j ∈ I, (X j).size
  jets := by
    induction I using Finset.cons_induction with
    | empty => simpa [right_eq_up] using 𝓛.jets_const (Class.bot _ (ι := Unit))
    | cons i I _ h => simpa using Tube.jets_sup (X i).jets h

def excess (ψ : Angle) : ℝ := (rank fun z => X.fn z ⊔ (Y.rot ψ).fn z) - rank (Y.rot ψ).fn

theorem tendsto_excess (ψ) : Tendsto (fun z => exc (X.fn z) (Y.fn (z + (ψ, 0)))) generic (𝓝 (X.excess Y ψ)) := X.isFn.tendsto_excess₂ (Y.rot ψ).isFn

theorem continuous_of_le {f : Angle → ℝ} (h : ∀ φ ψ c, (∀ᶠ z in generic, exc (Y.fn (z + (φ, 0))) (Y.fn (z + (ψ, 0))) ≤ c) → f ψ ≤ f φ + c) :
    Continuous f := Metric.continuous_iff'.2 fun φ η p => (eventually_dist Y.isFn φ (half_pos p)).mono fun ψ l => by
  have := h φ ψ _ (l.mono fun _ => (excess_le_dist₂ ..).trans)
  have := h ψ φ _ (l.mono fun _ => ((excess_le_dist₂ ..).trans_eq (dist_comm ..)).trans)
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

@[fun_prop] theorem continuous_excess : Continuous (X.excess Y) := Y.continuous_of_le fun φ ψ c h =>
  le_of_tendsto_of_tendsto (X.tendsto_excess Y ψ) ((X.tendsto_excess Y φ).add_const c) (h.mono fun _ h => (excess_triangle₄ ..).trans (add_le_add le_rfl h))

@[fun_prop] theorem bdd_excess : Bdd (X.excess Y) := (isCompact_univ.exists_bound_of_continuousOn (X.continuous_excess Y).continuousOn).imp fun _ => by simp

end Sys

namespace Stage
variable (x : Stage H) (X Y Z : Sys 𝓛) (I : Finset α)

def miss (o : ℝ) (X Z : Sys 𝓛) (ψ : Angle) : ℝ := mean fun θ => x.lack o (X.jet x.v θ) Z.fn (θ + ψ)

def cut : ℝ := x.v / 3

theorem cut_pos : 0 < x.cut := div_pos x.v_pos three_pos

theorem cut_le : x.cut + x.ε ≤ x.v := by unfold cut; linarith [x.half, x.pos]

def gap (ψ : Angle) : ℝ := x.miss x.cut X Z ψ / x.cut

theorem miss_le (p : 0 < o) (l : o ≤ x.cut) (ψ) : x.miss o X Z ψ ≤ o * x.gap X Z ψ := (mean.mono fun _ => x.lack_convex p l).trans (by simp [gap, miss])

theorem mean_loss (T : α → Sys 𝓛) (p : 0 < o) (ψ) : (mean fun θ => loss x.O I (fun j => (T j).fn) o (θ + ψ)) ≤ ∑ j ∈ I, (T j).size := by
  refine (JetValueComparison.mean_loss _ I x.jensen (fun j => (T j).isFn) p ψ).trans ?_
  let G : Graded F := ⟨fun b A => 𝓛.Fn A ∧ H.ht A ≤ b, fun _ => ⟨.const _, (H.const _).le⟩, fun h k => ⟨h.1.inf k.1, (H.inf h.1 k.1).trans (add_le_add h.2 k.2)⟩,
    fun f h => ⟨h.1.map f, (H.map f h.1).trans h.2⟩, fun f h => ⟨h.1.comap f, (H.comap f h.1).trans h.2⟩⟩
  convert (G.finsetInf (s := univ) fun (j : I) _ => G.comap (.pull (j, ·)) ⟨(T j).isFn, H.le_size (𝓛.jets_size (T j).jets)⟩).2 using 1
  exacts [congrArg _ (by ext; simp), (sum_coe_sort ..).symm]

theorem miss_all (Z : α → Sys 𝓛) (p : 0 < o) (ψ) : x.miss o X (.all I Z) ψ ≤ ∑ j ∈ I, (x.miss o X (Z j) ψ + (Z j).size) :=
  (mean.mono fun _ => x.lack_inf I p.le (fun j => (Z j).isFn) fun j => (Z j).off).trans (by simpa [miss, sum_add_distrib] using x.mean_loss I Z p ψ)

theorem miss_inf (p : 0 < o) (ψ) : x.miss o X (Y.inf Z) ψ ≤ x.miss o X Y ψ + Y.size + (x.miss o X Z ψ + Z.size) := by
  simpa [miss, Sys.all, Sys.inf] using x.miss_all X univ (cond · Y Z) p ψ

theorem miss_rot (o φ ψ) : x.miss o X (Z.rot φ) ψ = x.miss o X Z (ψ + φ) := by simp only [miss, Sys.rot, lack_rotate, add_assoc]

theorem miss_le_add (p : 0 ≤ o) (h : ∀ᶠ z in generic, exc (Y.fn z) (Z.fn z) ≤ c) (ψ) : x.miss o X Z ψ ≤ x.miss o X Y ψ + o * c :=
  (mean.mono fun _ => x.lack_le_add p Y.off Z.off h).trans (by simp [miss])

theorem le_miss (p : 0 < o) (l : o + x.ε ≤ x.v) (ψ) : o * (rank X.fn - rank Z.fn) ≤ x.miss o X Z ψ + x.ε + X.size := by
  have := mean.const_le (c := o * (1 - rank Z.fn)) fun θ => le_trans (by
    rw [x.lack_pow (Class.top _) Z.off]; simpa using le_short x.O (Y := ⊤) (θ := θ + ψ) Z.isFn p.le)
    (x.lack_ideal (A := Z.fn) (θ := θ + ψ) p le_rfl l (.pow (Class.top _)) (X.isIdeal _ θ))
  have h := (abs_le.1 (X.abs_mean_le (add_pos p x.pos).le l)).2
  rw [Weight.map_add, show (⊤ : F.Sub Unit).pow (Fin x.v) = ⊤ by ext; simp] at this; unfold corank at h; unfold miss
  linarith [mul_nonneg x.pos.le X.isFn.rank_nonneg]

theorem gap_nonneg (ψ) : 0 ≤ x.gap X Z ψ := div_nonneg (mean.nonneg fun _ => x.lack_nonneg) x.cut_pos.le

theorem gap_le_one (ψ) : x.gap X Z ψ ≤ 1 := (div_le_iff₀' x.cut_pos).2 <| mean.le_const fun _ =>
  x.lack_le x.cut_pos.le (.of_forall fun z => (excess_mono₃ le_top le_sup_left).trans (by rw [x.excess_top_zeros, one_mul]))

@[fun_prop] theorem bdd_gap {P : Type} (X Z : P → Sys 𝓛) (ψ : P → Angle) : Bdd fun p => x.gap (X p) (Z p) (ψ p) :=
  .of_mem fun _ => ⟨x.gap_nonneg .., x.gap_le_one ..⟩

theorem gap_rot (φ ψ) : x.gap X (Z.rot φ) ψ = x.gap X Z (ψ + φ) := by simp only [gap, miss_rot]

theorem rot_gap (φ ψ) : x.gap (X.rot φ) Z ψ = x.gap X Z (ψ - φ) := by
  simp only [gap, miss, ← mean_add (x.continuous_lack x.cut_pos x.cut_le Z.isFn (X.isIdeal _) (X.continuous _) (ψ - φ)) φ]; simp

theorem gap_le_add (h : ∀ᶠ z in generic, exc (Y.fn z) (Z.fn z) ≤ c) (ψ) : x.gap X Z ψ ≤ x.gap X Y ψ + c := by
  have := x.cut_pos
  unfold gap; grw [x.miss_le_add X Y Z this.le h]; apply le_of_eq; field_simp

@[fun_prop] theorem continuous_gap : Continuous (x.gap X Z) := Z.continuous_of_le fun φ ψ c h => by simpa [gap_rot] using x.gap_le_add X (Z.rot φ) (Z.rot ψ) h 0

theorem gap_all (Z : α → Sys 𝓛) (ψ) : x.gap X (.all I Z) ψ ≤ ∑ j ∈ I, (x.gap X (Z j) ψ + (Z j).size / x.cut) := by
  simpa only [gap, sum_div, add_div] using div_le_div_of_nonneg_right (x.miss_all X I Z x.cut_pos ψ) x.cut_pos.le

theorem gap_any (X : α → Sys 𝓛) (ψ) : x.gap (.any I X) Z ψ ≤ ∑ j ∈ I, x.gap (X j) Z ψ := by
  simp only [gap, miss, ← sum_div, ← Weight.map_sum, Sys.any_jet]
  refine div_le_div_of_nonneg_right (mean.mono fun θ => ?_) x.cut_pos.le
  induction I using Finset.cons_induction with
  | empty => exact (x.lack_mono bot_le).trans (x.lack_zeros x.cut_pos.le le_rfl)
  | cons i I _ h => grw [sup_cons, sum_cons, x.lack_sup x.cut_pos, h]

end Stage

variable (H)

theorem tendsto_cut : Tendsto Stage.cut (late H) atTop := .atTop_div_const three_pos <| tendsto_natCast_atTop_atTop.comp fun s h =>
  eventually_stage_of_eventually_atTop (p := fun v _ => v ∈ s) (Eventually.mono h fun _ h => .of_forall fun _ => h)

theorem eventually_thin (p : 0 < η) : ∀ᶠ x in late H, x.ε ≤ η :=
  eventually_stage_of_eventually_atTop (p := fun _ ε => ε ≤ η) (.of_forall fun _ => nhdsWithin_le_nhds (eventually_le_nhds p))

theorem eventually_div (c : ℝ) (p : 0 < η) : ∀ᶠ x in late H, c / x.cut ≤ η := ((tendsto_cut H).const_div_atTop c).eventually_le_const p

theorem eventually_gap_le (X Y : Sys 𝓛) (h : ∀ᶠ z in generic, exc (X.fn z) (Y.fn z) ≤ c) (p : 0 < η) :
    ∀ᶠ x in late H, ∀ Z ψ, x.gap X Z ψ ≤ x.gap Y Z ψ + c + η := by
  filter_upwards [eventually_thin H one_pos, eventually_div H (c + (X.size + 2 * Y.size)) p] with x e l Z ψ
  have q := x.cut_pos
  have := mean.mono fun θ => x.lack_ideal (A := Z.fn) (θ := θ + ψ) q le_rfl x.cut_le (X.isIdeal _ θ) (Y.isIdeal _ θ)
  grw [Weight.map_add, X.mean_excess_jet_le Y (add_pos q x.pos).le x.cut_le h] at this
  unfold Stage.gap Stage.miss; field_simp at l ⊢
  linarith [mul_le_mul_of_nonneg_right e ((exc_nonneg ..).trans h.exists.choose_spec)]

end RankTwoForms.Leaf.JetValueComparison
