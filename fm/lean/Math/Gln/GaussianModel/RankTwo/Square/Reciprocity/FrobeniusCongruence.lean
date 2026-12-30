import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.PlacesOfPeriod
import Gln.GaussianModel.RankTwo.BaseField.Basic

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  {X Y : L.Sub ι}

def shallow : Filter (ℝ × PrimePlace L) := (𝓝[>] 0).curry (Q.hugeFor Θ.field)

theorem eventually_shallow {p : ℝ × PrimePlace L → Prop} (h : ∀ δ > 0, ∀ᶠ x in Q.hugeFor Θ.field, p (δ, x)) : ∀ᶠ y in Q.shallow, p y :=
  eventually_curry_iff.2 (eventually_nhdsWithin_of_forall h)

theorem tendsto_loss_shallow (x : Θ.field X) (y : Θ.field Y) : Tendsto (fun y => Q.loss y.2 y.1 X Y) Q.shallow (𝓝 0) :=
  fun _ m => Q.eventually_shallow fun _ p => Q.tendsto_loss x y p m

namespace Mirror

structure Congruent (X : L.Sub ι) : Prop where
  mem : Θ.field X
  tendsto : Tendsto (fun y => Q.reductionRankModulo y.2 y.1 X (Θ.tr y.2.1.frob X)) Q.shallow (𝓝 0)

theorem swap (x : Θ.field X) : (fun y => Q.reductionRankModulo y.2 y.1 X (Θ.tr y.2.1.frob X)) =ᶠ[Q.shallow] fun y => Q.reductionRankModulo y.2 y.1 (Θ.tr y.2.1.frob X) X :=
  Q.eventually_shallow fun _ p => Q.eventually_unit.mono fun _ u => by simp [Q.reductionRankModulo_swap X _ u p, x]

namespace Congruent
variable {Q}

theorem neutral (n : Neutral X) : Congruent Q X := ⟨Θ.neutral_mem n, by simpa [Θ.tr_neutral _ n] using tendsto_const_nhds⟩

theorem inf (x : Congruent Q X) (y : Congruent Q Y) : Congruent Q (X ⊓ Y) := by
  have m := Class.inf _ x.1 y.1
  refine ⟨m, .congr' (swap Q m).symm <| squeeze_zero (fun _ => Q.reductionRankModulo_nonneg ..) (fun z => ?_) <| by
    simpa using ((x.2.congr' (swap Q x.1)).add (y.2.congr' (swap Q y.1))).add (Q.tendsto_loss_shallow x.1 y.1)⟩
  grw [Q.reductionRankModulo_inf_le, (Θ.tr _).map_inf x.1 y.1]; gcongr <;> simp

theorem map (x : Congruent Q X) (f : Mat ι κ) : Congruent Q (X.map f) :=
  ⟨Class.map _ x.1, squeeze_zero (fun _ => Q.reductionRankModulo_nonneg ..) (fun z => (Θ.tr _).map_map f x.1 ▸ Q.reductionRankModulo_map_le z.2 z.1 X (Θ.tr z.2.1.frob X) f) <| by
    simpa using x.2.add (Q.tendsto_loss_shallow x.1 (Y := ker f) (by in_class))⟩

theorem prod {Y : L.Sub κ} (x : Congruent Q X) (y : Congruent Q Y) : Congruent Q (X.prod Y) :=
  ⟨Class.prod _ x.1 y.1, by simpa [x.1, y.1] using x.2.add y.2⟩

theorem comap (x : Congruent Q X) (f : Mat κ ι) : Congruent Q (X.comap f) := by
  have := (((neutral (X := (⊤ : L.Sub κ)) Neutral.top).prod x).inf (neutral (X := ker (f.comp .fst + .snd)) (by in_class))).map .fst
  rwa [Lin.Sub.map_fst_fibre, top_inf_eq] at this

end Congruent

def congruent : SubField L where
  Mem := Congruent Q
  top := .neutral Neutral.top
  inf := .inf
  map x := x.map _
  comap x := x.comap _
  perm_mem g _ x := ⟨Θ.field.perm_mem g x.1, by simpa only [(Θ.tr _).map_perm g x.1, reductionRankModulo_perm] using x.2⟩
  closed ι _ := isClosed_of_closure_subset fun X h => by
    have m : Θ.field X := closure_minimal (fun _ h => h.1) (Θ.field.closed ι) h
    refine ⟨m, tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (Q.reductionRankModulo_nonneg ..), fun ε e => ?_⟩⟩
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
    filter_upwards [y.2.eventually_lt_const (half_pos e)] with z l
    grw [Q.reductionRankModulo_le_add _ _ _ _ Y (Θ.tr z.2.1.frob Y), (Θ.tr _).exc_apply_apply y.1 m, ← dist_eq_excess_add_excess]; linarith

end Mirror
variable [Q.Taylor]

theorem large_le_field : Q.large ≤ Q.hugeFor Θ.field := Taylor.large_le ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨Θ.cover.galExt⟩⟩

theorem Mirror.congruent_code (t : Posn) : Congruent Q (Θ.A t) := by
  have m : Θ.field (Θ.A t) := (fieldOf_le.1 le_rfl).2 t
  refine ⟨m, tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (Q.reductionRankModulo_nonneg ..), fun ε e => eventually_curry_iff.2 ?_⟩⟩
  obtain ⟨C, cong⟩ := Θ.congruent
  obtain ⟨c, pos, freq⟩ := Orbit.frequently_reductionRankModulo Q
  have small : Tendsto (fun δ => 2 * (C * (c * δ / exp t.1))) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  filter_upwards [small.eventually_lt_const e, self_mem_nhdsWithin] with δ l (p : 0 < δ)
  have lim := (IsFn.const (Q := Q) m).tendsto_taylor (.tr m) p 0
  simp only [zero_add] at lim
  refine lim.eventually_lt_const (lt_of_le_of_lt (le_of_tendsto_of_frequently lim ?_) l)
  refine ((freq (fun p => Θ.A (t + p.frob)) (fun _ => Θ.A t) δ (C * (c * δ / exp t.1)) p ?_).filter_mono Q.large_le_field).mono fun x h => ?_
  · exact (cong (c * δ / exp t.1) (by positivity)).mono fun p h => by simpa using h t 1 le_rfl
  · grw [← h]; simp

theorem tendsto_reductionRankModulo_tr (x : Θ.field X) : Tendsto (fun y => Q.reductionRankModulo y.2 y.1 X (Θ.tr y.2.1.frob X)) Q.shallow (𝓝 0) :=
  ((fieldOf_le (F := Mirror.congruent Q)).2 ⟨fun _ _ _ => .neutral, Mirror.congruent_code Q⟩ x).2

theorem tendsto_loss_tr (x : Θ.field X) (y : Θ.field Y) :
    Tendsto (fun y => Q.loss y.2 y.1 (Θ.tr y.2.1.frob X) (Θ.tr y.2.1.frob Y)) Q.shallow (𝓝 0) := by
  refine squeeze_zero (fun _ => Q.loss_nonneg ..) (fun z => ?_) <| by
    simpa using ((Q.tendsto_reductionRankModulo_tr x).add ((Q.tendsto_reductionRankModulo_tr y).congr' (Mirror.swap Q y))).add (Q.tendsto_loss_shallow x y)
  simp only [loss, (Θ.tr _).exc_apply_apply x y]
  linarith [Q.reductionRankModulo_triangle z.2 z.1 X (Θ.tr z.2.1.frob X) Y, Q.reductionRankModulo_triangle z.2 z.1 (Θ.tr z.2.1.frob X) (Θ.tr z.2.1.frob Y) Y]

end RankTwoForms.Square
