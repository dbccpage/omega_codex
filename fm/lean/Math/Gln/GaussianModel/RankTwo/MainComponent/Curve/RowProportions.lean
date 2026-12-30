import Gln.GaussianModel.RankTwo.MainComponent.Local.HilbertFunction
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Copies

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale

variable {K : Lin} [Tensor K] [ValuedField K] {P I J Ω : Type} {a b c d k x Θ : ℝ}

abbrev Scale.cell (u : Scale J Ω) (s : Set Ω) : Scale J Ω := { u with mean := u.mean.restrict s }

@[simp] theorem Scale.cell_univ (u : Scale J Ω) : u.cell .univ = u := by ext1 <;> simp [Weight.ext_iff, Weight.restrict_apply]

theorem Scale.LenLe.cell {u : Scale J Ω} {Y Z : J → Ω → K.Mod Unit} (h : u.LenLe Y Z c) (s) : (u.cell s).LenLe Y Z c := fun ε e =>
  (h ε e).mono fun _ h => ⟨h.1, (u.mean.restrict_le s _ h.1.bdd fun _ => len_nonneg ..).trans h.2⟩

theorem Scale.Near.cell {u : Scale J Ω} {Y Z : J → Ω → K.Mod Unit} (h : Y ≼[u] Z) (s) : Y ≼[u.cell s] Z := h.lenLe.cell s

variable {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N : Fam K P I} {Y : I → K.Mod Unit} {R : Run 𝓢.grids 𝒰} {t : R.ColSet} {M Z : R.Mod}

theorem Grids.nonempty {w : Weight P} (G : Grids K w) : ∀ᶠ C in G.filter, Nonempty C.ρ := (G.long 1).mono fun _ h => by by_contra! n; norm_num at h

instance : Nonempty (Run 𝓢.grids 𝒰) := by_contra fun n =>
  (Run.elim (α := fun _ _ => Unit) (p := fun _ _ _ => False) fun R => (n ⟨R⟩).elim).exists.elim fun _ h => h.exists.elim fun _ h => h ()

namespace Surface

theorem Even.lenLe_of_points (e : 𝓢.Even N.familySample) (l : Y ≤ N.lat) (m : Level) (r : R.Row) (s) (mass : ∀ j, (R.C j).γ.mass (t j) ≤ d)
    (h : ∀ᶠ j in R.l, WithinEach (M j) (Z j) ∧ ∀ ω ∈ s, len (M j ω) (Z j ω) ≤ ∑ c ∈ t j, len (Y (R.i j)) ((R.C j).van (N.ker (R.i j)) ω {r j} {c} (m (𝓢.base ω)))) :
    ((R.row N).cell s).LenLe M Z (d * 𝓢.share 𝒰 N Y m) := fun ε p => by
  filter_upwards [h, R.lies Y, R.on_ker N, R.eventually ((((e.tendsto_share l m).const_mul d).eventually_le_const (lt_add_of_pos_right _ p)).mono
    fun i h => (Eventually.of_forall fun _ => h).and (𝓢.grids.law.and 𝓢.plane_pt))] with j ⟨w, h⟩ y o ⟨small, law, plane⟩
  let f (z) := len (Y (R.i j)) (vanish (N.lat (R.i j)) (N.ker (R.i j)) (fun z => m (𝓢.plane z)) z)
  have b : Bdd f := bdd_len _ _ (.vanish (by fun_prop) (l _).within)
  have val (ω c) : len (Y (R.i j)) ((R.C j).van (N.ker (R.i j)) ω {r j} {c} (m (𝓢.base ω))) = (R.C j).μ * f ((R.C j).pt ω (r j) c) := by
    rw [Grid.van_point, Hom.map_sup, ← sup_assoc, sup_right_comm, len_sup_jets (Cone.on_ker ..) y (by sites) (by within [(l (R.i j)).trans (N.lat_le_ball _)]),
      Cone.exc_ker, ← plane ω (r j) c]
    have := len_congr_right (inf_vanish_lat (A := N.ker (R.i j)) (m := fun z => m (𝓢.plane z)) (z := (R.C j).pt ω (r j) c)
      ((l (R.i j)).trans (N.lat_le_sub _)) inf_le_left)
    rw [vanish_ball] at this; rw [← this]; rfl
  simp only [val] at h
  have b' (c) : Bdd fun ω => (R.C j).μ * f ((R.C j).pt ω (r j) c) := (Bdd.const _).mul (b.comp _)
  have := (R.C j).pos; have := e.rank_pos (R.i j)
  refine ⟨w, (Weight.restrict_mono _ h w.bdd (.sum _ b')).trans ((Weight.restrict_le _ s _ (.sum _ b') fun _ => sum_nonneg fun _ _ => mul_nonneg (R.C j).pos.le (len_nonneg ..)).trans ?_)⟩
  rw [← Fam.lenShare_ker (l _).within, ← mul_div_assoc, div_le_iff₀ this] at small
  have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (mass j) (𝓢.w.nonneg (fun _ => len_nonneg ..) b)).trans small) (R.C j).pos.le
  simp only [Weight.map_sum, Weight.const_mul, law _ _ f b, sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (R.C j).γ.pos]
  unfold Axis.mass at this; linarith

namespace Rect
variable (h : 𝓢.Rect 𝒰 N.familySample a b)
include h

theorem tendsto_gauss {i} {Y : K.Mod Unit} (l : Y ≤ N.lat i) (p : 0 ≤ k) :
    Tendsto (fun z => len Y (twist k (N.lat i) ⊔ sub (N.ker i z))) 𝓢.g.ae (𝓝 (𝓢.g.lenShare (vanish (N.lat i) (N.kernel i) fun _ => k) Y)) := by
  obtain ⟨g, s, e⟩ := Samp.exists_perm (N.source i) (N.kernel i)
  obtain ⟨c, t⟩ := h.steady i k p (move g Y) (by rwa [Fam.familySample, s, ← move_lat, move_le_move_iff])
  simp only [Fam.familySample, s, e, ← move_lat, ← move_twist, ← move_sub, ← Hom.map_sup, len_move] at t
  have : 𝓢.g.lenShare (vanish (N.lat i) (N.ker i) fun _ => k) Y = _ := 𝓢.g.eq_of_tendsto t (bdd_len Y (vanish (N.lat i) (N.ker i) fun _ => k))
  rwa [← Fam.lenShare_ker l.within, this, Weight.IsMean.mass_eq, one_mul]

theorem sees_gaussShare (l : Y ≤ N.lat) (p : 0 ≤ k) (q : 0 ≤ Θ) : ∀ᶠ i in 𝒰, ∀ᶠ C in 𝓢.grids.filter, ∀ r s,
    |(𝓢.grids.mean.restrict s fun ω => C.len (Y i) (twist k (N.lat i) ⊔ C.van (N.ker i) ω {r} univ Θ)) -
      𝓢.grids.mean.prob s * Θ * 𝓢.gaussShare 𝒰 N Y k * 𝓢.w (N.familySample i).rank| ≤ (4 * k * (b + 1 + k) + 2) * 𝓢.w (N.familySample i).rank := by
  filter_upwards [h.sees, (((h.tendsto_gaussShare l k).sub_const (𝓢.gaussShare 𝒰 N Y k)).const_mul Θ).abs.eventually_le_const (u := 1) (by simp)] with i sees small
  have pos := h.rank_pos i
  obtain ⟨g, s, e⟩ := Samp.exists_perm (N.source i) (N.kernel i)
  change (N.familySample i).source = _ at s
  change (N.familySample i).kernel = fun z => perm g (N.ker i z) at e
  filter_upwards [sees k p Θ q _ pos (move g (Y i)) (by rw [s, ← move_lat, move_le_move_iff]; exact l i), 𝓢.gauss.law,
    𝓢.grids.len_move g (N.ker i) (Y i) (twist k (lat (N.source i)))] with C sees law copy r u
  let f (z) := len (Y i) (vanish (N.lat i) (N.ker i) (fun _ => k) z)
  let F (ω) := C.len (Y i) (twist k (N.lat i) ⊔ C.van (N.ker i) ω {r} univ Θ)
  let c := Θ * 𝓢.gaussShare 𝒰 N Y k * 𝓢.w (N.familySample i).rank
  have b₁ : Bdd f := bdd_len _ _ (.vanish (by fun_prop) (l _).within)
  have b₂ : Bdd F := (Bdd.const _).mul (bdd_len _ _ ⟨k, fun _ => le_sup_of_le_left ((twist k).mono (l i))⟩)
  have one : (𝓢.grids.mean fun ω => |F ω - Θ * f (𝓢.gauss.pt C ω r)|) ≤ _ := le_of_eq_of_le (by
    simp only [s, e, ← move_lat, ← move_twist, ← move_sub, ← Hom.map_sup, len_move, Grid.len, copy]; rfl) (sees r)
  have two : (𝓢.grids.mean fun ω => |Θ * f (𝓢.gauss.pt C ω r) - c|) ≤ 𝓢.w (N.familySample i).rank := by
    have b : Bdd fun z => |Θ * f z - c| := (((Bdd.const _).mul b₁).sub (.const _)).abs
    rw [law r _ b, 𝓢.g.eq_of_tendsto (f := fun z => |Θ * f z - c|) (((h.tendsto_gauss (l i) p).const_mul Θ).sub_const c).abs b]
    rw [div_sub' pos.ne', ← mul_div_assoc, abs_div, abs_of_pos pos, div_le_one pos] at small
    rw [Weight.IsMean.mass_eq, one_mul]; convert small using 2; ring
  have e : 𝓢.grids.mean.prob u * Θ * 𝓢.gaussShare 𝒰 N Y k * 𝓢.w (N.familySample i).rank = 𝓢.grids.mean.restrict u fun _ => c := by simp [c]; ring
  rw [e]; change |𝓢.grids.mean.restrict u F - _| ≤ _
  have b₃ := b₁.comp (𝓢.gauss.pt C · r)
  clear_value f F c
  grw [Weight.abs_sub_le _ b₂ (.const c), Weight.restrict_le _ u _ (by fun_prop) fun _ => abs_nonneg _,
    𝓢.grids.mean.mono fun ω => abs_sub_le (F ω) (Θ * f (𝓢.gauss.pt C ω r)) c, Weight.map_add]
  linarith

theorem sees_cell (l : Y ≤ N.lat) (p : 0 ≤ k) : ∃ C, ∀ Θ ≥ 0, ∀ (R : Run 𝓢.grids 𝒰) (r : R.Row) s,
    ((R.row N).cell s).LenLe (R.of Y) (tw k (R.of N.lat) ⊔ R.van N (one r) ⊤ Θ) (𝓢.grids.mean.prob s * Θ * 𝓢.gaussShare 𝒰 N Y k + C) ∧
    ((R.row N).cell s).LenGe (R.of Y) (tw k (R.of N.lat) ⊔ R.van N (one r) ⊤ Θ) (𝓢.grids.mean.prob s * Θ * 𝓢.gaussShare 𝒰 N Y k - C) := by
  refine ⟨4 * k * (b + 1 + k) + 2, fun Θ q R r s => ?_⟩
  have e := (R.eventually (h.sees_gaussShare l p q)).mono fun j h => abs_le.1 (h (r j) s)
  refine ⟨.of_eventually (e.mono fun j h => ⟨Run.withinEach (Run.of_mono l) le_sup_right j, (Grid.mean_len_le_iff ..).1 ?_⟩),
    .of_eventually (e.mono fun j h _ => (Grid.le_mean_len_iff ..).1 ?_)⟩
  · exact (sub_le_iff_le_add.1 h.2).trans_eq (by ring)
  · exact (le_sub_iff_add_le.1 h.1).trans_eq' (by ring)

end Rect
end Surface
end RankTwoForms.Component
