import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Basic
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.BoundedMaps
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Denominators

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Maass.Reduction.ValuationRanks.Valuations (diag apply_diag)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Λ ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

namespace Limit

theorem diag_act_le {t : ℝ} {x : Bop K} (h : Deep t x) : (diag ι (Bop.val x)).act (ball 0) ≤ ball t := by
  intro _ k
  obtain ⟨u, m, rfl⟩ := (mem_act _).1 k
  rw [Reduction.ValuationRanks.Valuations.onMap_diag, Reduction.ValuationRanks.Valuations.diag_apply]
  exact mem_ball_iff.2 fun i => Bop.deep_iff.1 h ((mem_act _).2 ⟨_, mem_ball_iff.1 m i, rfl⟩)

omit [SteinbergRankThree.Datum] in
theorem comp_diag {S : Set Site} {A : K.Map ι κ} {x : Bop K} (o : On S A.graph) (p : x.On Sᶜ) :
    A.comp (diag ι (Bop.val x)) = (diag κ (Bop.val x)).comp A := Lin.Map.ext (apply_diag (On.indep o p disjoint_compl_right))

omit [SteinbergRankThree.Datum] in
theorem act_le_range (A : K.Map ι κ) (M : K.Mod ι) : A.act M ≤ sub A.range :=
  span_le_iff.1 (by rw [span_act]; exact Lin.Map.image_mono _ le_top)

end Limit
open Limit

variable (n K Λ) in
structure Jets where
  sites : Set Site
  countable : sites.Countable
  dim : Divisor n → ℕ
  unit : ℝ
  unit_pos : 0 < unit
  proj (D) : K.Map (Fin (dim D)) (Fin (dim D))
  proj_proj (D) : (proj D).comp (proj D) = proj D
  proj_le (D) : (proj D).act (ball 0) ≤ ball 0
  on_proj (D) : On sites (proj D).graph
  rk_proj (D) : rk (proj D).range = unit * Divisor.volume D
  height : Λ → Divisor n →ₗ[ℝ] ℝ
  jet (v : Λ) (D E) : K.Map (Fin (dim D)) (Fin (dim E))
  jet_proj (v D E) : (jet v D E).comp (proj D) = jet v D E
  on_jet (v D E) : On sites (jet v D E).graph
  lattice (v : Λ) (D) : K.Mod (Fin (dim D))
  comm (v D) : lattice v D ≋ lat (proj D).range
  jet_le (v D E) : (jet v D E).act (lattice v D) ≤ ball (-height v D)
  onto (v) {D E} : Divisor.deg E ≤ Divisor.deg D → (jet v D E).act (lattice v D) = twist (-height v D) (lat (jet v E E).range)
  into (v) {D E} : Divisor.deg D ≤ Divisor.deg E → sub (proj D).range ⊓ (jet v D E).submodulePreimage (ball (-height v D)) = lattice v D
  range_le (v D E) : (jet v D E).range ≤ (jet v E E).range
  gauss : Λ
  gauss_lattice (D) : lattice gauss D = lat (proj D).range

namespace Jets
variable (Y : Jets n K Λ) {D E F : Divisor n} {x y : Λ → Bop K}

theorem lattice_le (v D) : Y.lattice v D ≤ sub (Y.proj D).range := Y.into v le_rfl ▸ inf_le_left
theorem bounded (v D) : Y.lattice v D ≲ ball 0 := (Y.comm v D).1.trans (.of_le (lat_le_ball _))

theorem proj_act (D) : (Y.proj D).act (ball 0) = Y.lattice Y.gauss D := by
  rw [Y.gauss_lattice]
  refine (le_inf (act_le_range ..) (Y.proj_le D)).antisymm fun u m => (mem_act _).2 ⟨u, m.2, ?_⟩
  obtain ⟨w, -, rfl⟩ := (mem_act _).1 ((act_sub (Y.proj D) ⊤).ge m.1)
  simpa using congr(sub.onMap $(Y.proj_proj D) w)

structure Carries (x : Λ → Bop K) (D E : Divisor n) (A : K.Map (Fin (Y.dim D)) (Fin (Y.dim E))) : Prop where
  proj : (Y.proj E).comp A = A
  jet (v F) : (Y.jet v E F).comp A = (diag _ (Bop.val (x v))).comp (Y.jet v D F)

theorem eq_zero_of_jet (v) {u} (h : Y.proj D u = u) (z : Y.jet v D D u = 0) : u = 0 := by
  obtain ⟨t, l⟩ := Y.bounded v D
  have : sub ((Y.proj D).range ⊓ (Y.jet v D D).ker) ≤ ball (-t) := by
    refine le_trans ?_ ((twist_le_iff.1 l).trans (by simp))
    grw [← Y.into v le_rfl, Hom.map_inf, ← bot_le (a := ball _), ← Lax.map_bot sub.toLax]
    exact inf_le_inf_left _ (preact_sub ..).ge
  exact mem_bot.1 ((sub_le_ball_iff.1 this).le ⟨Lin.Map.mem_image.2 ⟨u, trivial, h⟩, by simpa⟩)

namespace Carries
variable {Y} {A A' : K.Map (Fin (Y.dim D)) (Fin (Y.dim E))}

theorem proj_apply (h : Y.Carries x D E A) (u) : Y.proj E (A u) = A u := congr($h.proj u)
theorem jet_apply (h : Y.Carries x D E A) (v F u) : Y.jet v E F (A u) = diag _ (Bop.val (x v)) (Y.jet v D F u) := congr($(h.jet v F) u)

theorem eq (h : Y.Carries x D E A) (k : Y.Carries y D E A') (v) (e : x v = y v) : A = A' := Lin.Map.ext fun u =>
  sub_eq_zero.1 (Y.eq_zero_of_jet v (by simp [h.proj_apply, k.proj_apply]) (by simp [h.jet_apply, k.jet_apply, e]))

theorem unique (h : Y.Carries x D E A) (k : Y.Carries x D E A') : A = A' := h.eq k Y.gauss rfl

theorem of_jet (h : ∀ v F, (Y.jet v E F).comp A = (diag _ (Bop.val (x v))).comp (Y.jet v D F)) : Y.Carries x D E ((Y.proj E).comp A) :=
  ⟨by rw [← Lin.Map.comp_assoc, Y.proj_proj], fun v F => by rw [← Lin.Map.comp_assoc, Y.jet_proj, h]⟩

theorem one : Y.Carries 1 D D (Y.proj D) := ⟨Y.proj_proj D, fun v F => by rw [Y.jet_proj]; ext; simp⟩

theorem const {c : Bop K} (o : c.On Y.sitesᶜ) : Y.Carries (fun _ => c) D D ((diag _ (Bop.val c)).comp (Y.proj D)) :=
  ⟨by rw [← Lin.Map.comp_assoc, comp_diag (Y.on_proj D) o, Lin.Map.comp_assoc, Y.proj_proj], fun v F => by
    rw [← Lin.Map.comp_assoc, comp_diag (Y.on_jet ..) o, Lin.Map.comp_assoc, Y.jet_proj]⟩

theorem add (h : Y.Carries x D E A) (k : Y.Carries y D E A') : Y.Carries (x + y) D E (A + A') :=
  ⟨by ext1; simp [h.proj_apply, k.proj_apply], fun v F => by ext1; simp [h.jet_apply, k.jet_apply]⟩

theorem comp {B} (k : Y.Carries y E F B) (h : Y.Carries x D E A) : Y.Carries (y * x) D F (B.comp A) :=
  ⟨by ext1; simp [k.proj_apply], fun v F => by ext1; simp [h.jet_apply, k.jet_apply]⟩

protected theorem perm (h : Y.Carries x D E A) {g : Equiv.Perm Site} (f : ∀ s ∈ Y.sites, g s = s) : Y.Carries (g • x) D E ((perm g).onMap A) := by
  have e {D E} {B : K.Map (Fin D) (Fin E)} (o : On Y.sites B.graph) : (perm g).onMap B = B :=
    Lin.Map.graph_injective (by rw [← Hom.map_graph]; exact On.fixed o f)
  exact ⟨by simpa [e (Y.on_proj _)] using congr((perm g).onMap $h.proj), fun v F => by
    simpa [e (Y.on_jet ..)] using congr((perm g).onMap $(h.jet v F))⟩

theorem comp_proj (h : Y.Carries x D E A) : A.comp (Y.proj D) = A := (h.comp one).eq h Y.gauss (by simp)

theorem act_le (h : Y.Carries x D E A) {v} {t : ℝ} (l : Deep (t + Y.height v D - Y.height v E) (x v)) :
    A.act (Y.lattice v D) ≤ twist t (Y.lattice v E) := by
  rw [← Y.into v (D := E) le_rfl, Hom.map_inf, twist_sub, ← preact_twist]
  refine le_inf (by rw [← h.proj, act_comp]; exact act_le_range ..) (act_le_iff.1 ?_)
  rw [← act_comp, h.jet, act_comp]
  exact (act_le_ball_add (diag_act_le l) (Y.jet_le ..)).trans (by rw [twist_ball]; exact ball_le_ball (by linarith))

theorem exists_inverse {A} (h : Y.Carries x D D A) (e : y * x = 1) : ∃ B, Y.Carries y D D B := by
  have i (v F u) : diag _ (Bop.val (y v)) (Y.jet v D F (A u)) = Y.jet v D F u := by
    rw [h.jet_apply, ← Lin.Map.mul_apply, ← map_mul, ← map_mul, ← Pi.mul_apply, e]; simp
  have k : A.ker ≤ (Y.proj D).ker := fun u m => by
    simpa using Y.eq_zero_of_jet (u := Y.proj D u) Y.gauss congr($(Y.proj_proj D) u) <| by
      rw [← Lin.Map.comp_apply, Y.jet_proj, ← i, show A u = 0 by simpa using m]; simp
  have r : A.range = (Y.proj D).range := eq_of_le_of_rk_le (by rw [← h.proj]; exact (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top))
    (by linarith [A.rk_ker_add_range, (Y.proj D).rk_ker_add_range, rk_mono k])
  obtain ⟨B, b⟩ := SteinbergRankThree.Lam.exists_comp_of_range_le r.ge
  exact ⟨_, of_jet (A := B) fun v F => Lin.Map.ext fun u => by
    rw [Lin.Map.comp_apply, ← i, ← Lin.Map.comp_apply A, b, ← Lin.Map.comp_apply (Y.jet ..), Y.jet_proj]; rfl⟩

theorem act_eq {A} (h : Y.Carries x D D A) {v w} (e : A.act (Y.lattice w D) = Y.lattice w D) (l : Deep 0 (x v)) :
    A.act (Y.lattice v D) = Y.lattice v D := by
  have c := (Y.comm v D).trans (Y.comm w D).symm
  have c' := e ▸ c.act A
  have d : Disjoint (span (Y.lattice v D)) A.ker := by
    have := congr(rk (span $e))
    rw [span_act] at this
    rw [c.span_eq, disjoint_iff]; exact rk_eq_zero.1 (by linarith [A.rk_exact (span (Y.lattice w D))])
  refine (eq_of_le_of_vol_le (by simpa using h.act_le (v := v) (t := 0) (by simpa using l)) ?_).symm
  rw [← vol_add_vol _ (Y.lattice w D) _ c c'.symm, vol_swap (A.act _), ← vol_act' d, e]; simp

end Carries
end Jets
end SteinbergForms.Filling
