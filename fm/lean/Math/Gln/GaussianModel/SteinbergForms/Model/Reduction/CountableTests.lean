import Gln.GaussianModel.SteinbergForms.Model.Reduction.GeneralPoint
import Gln.GaussianModel.SteinbergForms.Model.Reduction.Continuity
import Gln.GaussianModel.SteinbergForms.Model.Reduction.DeepPoint
import Gln.GaussianModel.SteinbergForms.Theta.Torus.Regular

noncomputable section
namespace SteinbergForms.Reduction
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Abelian Theta Theta.Polarised
open SteinbergRankThree (Deep AdicAction)
open Fintype (card)

namespace Steady
variable {K : Lin} [Tensor K] [Complete K] {X B α β : Type} [TopologicalSpace X]

theorem continuous_value {x : X → Family K B} {p : Theta.Pattern K B} (h : ∀ w > 0, ∀ a : Option (Fin p.n) → _, Steady fun y => (x y w).comap a) {d c}
    (r : ∀ y, p.Regular (x y) d c) : Continuous fun y => p.value (x y) := Metric.continuous_iff'.2 fun y ε e => by
  obtain ⟨n, _, ν, -, δ, q, k⟩ := p.exists_near d (r y).pos e
  exact (eventually_all.2 fun k : Fin n => h _ (add_pos p.degree_pos (p.param_pos k))
    (fun a : Option _ => a.elim (p.probe, ν) fun a => (p.site a, p.order a - p.param k)) y δ q).mono fun z => k (.id K) (r z) (r y)

theorem continuous_count [IsRich K] [Finite α] [Fintype β] {c : β → X → Config K α} (h : ∀ b, Steady (c b)) (p : α → β) (Y) :
    Continuous fun y => ((Config.tensor (c · y)).comap fun a => (p a, a)).count Y := Metric.continuous_iff'.2 fun y ε e => by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (card β)
  filter_upwards [eventually_all.2 fun b => h b y δ d] with z k
  have a := (Config.Below.tensor fun b => (k b).1).comap (fun a => (p a, a)) Y
  have b := (Config.Below.tensor fun b => (k b).2).comap (fun a => (p a, a)) Y
  exact (abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 a, sub_le_iff_le_add'.2 b⟩).trans_lt (by simpa)

end Steady

variable {V ι B J : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Nonempty ι] {A : Torus V ι} [A.Algebraic]

variable (ι) in
theorem exists_regular (C : ℝ) : ∃ c > 0, ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {A : Torus V ι} [A.Algebraic] {y : Polarised A}, y.Round C →
    (∀ [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction σ K] (num), (y.adic K num).Fills (card ι) c) ∧
      ∀ {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (γ), (y.family W γ).Fills (card ι) c := by
  let M := max 1 (4 * (2 * card ι + 1) / liftableJetThickness ι C)
  obtain ⟨c, c0, a, b⟩ := (((Continuous.tendsto (f := fun c => 16 * M * c) (by fun_prop) 0).eventually_le_const (u := 1) (by simp)).and
    ((Continuous.tendsto (f := fun c => (card ι * c) ^ card ι * C) (by fun_prop) 0).eventually_le_const (u := 1) (by simp))).exists_gt
  refine ⟨c, c0, fun {V _ _ A _ y} r => ?_⟩
  have h [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction σ K] (num) : (y.adic K num).Fills (card ι) c :=
    Lifts.adic_fills (M := M) K _ (fun v l => r.lifts v (lt_of_le_of_lt (by gcongr; exact le_max_right ..) l)) (le_max_left ..) c0 a (by grw [r.size_le]; exact b)
  refine ⟨@h, ?_⟩
  intro τ L _ W _ γ
  obtain ⟨_, K, _, _, _, _, ⟨j⟩⟩ := HasAdic.out (W := W)
  have := isRich_of_hasSwaps (HasAdic.swaps W)
  exact (h _).of_map j.toSitedFieldEmbedding c0 fun _ => y.map_family W γ j

variable [SteinbergRankThree.Datum] {τ : Scale} {k L : Lin} [World L] {W : AllFields τ L} [HasAdic W] {𝒱 : Ultrafilter ℕ} (γ : Qbar →+* Qbar)

theorem point_tensor {K : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction (τ.outer 𝒱) K] (D : Deep W 𝒱 K) [Finite J] (y : J → Polarised A) {w : J → ℝ} (h : ∀ b, 0 < w b) :
    ((Config.tensor fun b => (y b).family W γ (w b)).point (deepPoint D)).Equiv (.tensor fun b => (y b).adic K (D.num.comp γ) (w b)) :=
  by rw [← Config.tensor_point]; exact .tensor fun b => point_family D (y b) γ (h b)

theorem count_le_adic {K : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction (τ.outer 𝒱) K] (D : Deep W 𝒱 K) (U : Test k J B) (Y) (a : J → B → V) (y : J → Polarised A) :
    (U.config fun l => ((y l).family W γ).comap (a l)).count Y ≤ (U.config fun l => ((y l).adic K (D.num.comp γ)).comap (a l)).count fun b => deepPoint D (Y b) :=
  (Config.count_le_point _ (deepPoint D) Y).trans_eq (point_tensor γ D (fun b => y (U.label b)) U.degree_pos (fun b => (U.factor b, a (U.label (U.factor b)) (U.site b), U.order b)) _)

variable (A) [Countable V] {I : Type*} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, IsRich (K i)] [∀ i, AdicAction (τ.outer 𝒱) (K i)] (D : ∀ i, Deep W 𝒱 (K i))

theorem eventually_counts {M : Type*} [TopologicalSpace M] [TopologicalSpace.SeparableSpace M] {f : M → L.Sub Unit} (c : Continuous f) :
    ∀ᶠ i in general fun i => deepPoint (D i), ∀ (U : Test k J B) (Y : Fin U.m → M) (a : J → B → V) (y : J → Polarised A),
      ((U.config fun l => ((y l).adic (K i) ((D i).num.comp γ)).comap (a l)).count fun b => deepPoint (D i) (f (Y b))) =
        (U.config fun l => ((y l).family W γ).comap (a l)).count fun b => f (Y b) := by
  suffices ∀ᶠ i in general fun i => deepPoint (D i), ∀ (n m : ℕ) (p : Fin m → Fin n) (a : Fin m → V) (Y : Fin m → M) (x : (Fin n → Polarised A × Set.Ioi (0 : ℝ)) × (Fin m → ℝ)),
      (((Config.tensor fun b => (x.1 b).1.adic (K i) ((D i).num.comp γ) (x.1 b).2).comap fun b => (p b, a b, x.2 b)).count fun b => deepPoint (D i) (f (Y b))) =
        ((Config.tensor fun b => (x.1 b).1.family W γ (x.1 b).2).comap fun b => (p b, a b, x.2 b)).count fun b => f (Y b) from
    this.mono fun i h U Y a y => h _ _ U.factor (fun b => a (U.label (U.factor b)) (U.site b)) Y (fun b => (y (U.label b), ⟨_, U.degree_pos b⟩), U.order)
  have := isRich_of_hasSwaps (HasAdic.swaps W)
  refine eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun p => eventually_countable_forall.2 fun a =>
    eventually_forall (fun i => ?_) fun Y => eventually_forall (fun i => isClosed_eq ?_ ?_) fun x => ?_
  · rw [Set.ofPred_forall]
    have := (deepPoint (D i)).continuous.comp c
    exact isClosed_iInter fun x => isClosed_eq ((Config.continuous_count _).comp (continuous_pi fun b => this.comp (continuous_apply b))) (by fun_prop)
  · exact Steady.continuous_count (fun b => steady_adic (X := (Fin n → Polarised A × Set.Ioi (0 : ℝ)) × _) (y := (·.1 b |>.1)) (w := (·.1 b |>.2)) (K i) _ a
      (by fun_prop) (by fun_prop) continuous_snd fun x => (x.1 b).2.2) p _
  · exact Steady.continuous_count (fun b => steady_family (X := (Fin n → Polarised A × Set.Ioi (0 : ℝ)) × _) (y := (·.1 b |>.1)) (w := (·.1 b |>.2)) a W γ
      (by fun_prop) (by fun_prop) continuous_snd fun x => (x.1 b).2.2) p _
  exact (eventually_count _ ((Config.tensor fun b => (x.1 b).1.family W γ (x.1 b).2).comap fun b => (p b, a b, x.2 b)) fun b => f (Y b)).mono fun i =>
    (point_tensor γ (D i) (x.1 · |>.1) (fun b => (x.1 b).2.2) (fun b => (p b, a b, x.2 b)) _).symm.trans

theorem eventually_values [Tensor k] (C : ℝ) (p : Theta.Pattern k B) {j : SitedFieldEmbedding k L} {j' : ∀ i, SitedFieldEmbedding k (K i)} (e : ∀ i (X : k.Sub Unit), deepPoint (D i) (j X) = j' i X) :
    ∀ᶠ i in general fun i => deepPoint (D i), ∀ (a : B → V) (y : Polarised A), y.Round C →
      deepPoint (D i) ((p.map j).value ((y.family W γ).comap a)) = (p.map (j' i)).value ((y.adic (K i) ((D i).num.comp γ)).comap a) := by
  suffices ∀ p : Theta.Pattern k V, ∀ᶠ i in general fun i => deepPoint (D i), ∀ y : {y : Polarised A | y.Round C},
      deepPoint (D i) ((p.map j).value (y.1.family W γ)) = (p.map (j' i)).value (y.1.adic (K i) ((D i).num.comp γ)) from
    (eventually_countable_forall.2 fun a : (Fin p.n → V) × V => this { p with site := a.1, probe := a.2 }).mono fun i h a y r => by
      rw [← Theta.Pattern.value_push, ← Theta.Pattern.value_push]; exact h (fun b => a (p.site b), a p.probe) ⟨y, r⟩
  obtain ⟨c, -, r⟩ := exists_regular ι C
  refine fun p => eventually_forall (fun i => isClosed_eq
    ((deepPoint (D i)).continuous.comp (Steady.continuous_value (fun _ h a => steady_family (a · |>.1) W γ continuous_subtype_val continuous_const
      (continuous_const (y := (a · |>.2))) fun _ => h) fun y => ((r y.2).2 W γ).regular _))
    (Steady.continuous_value (fun _ h a => steady_adic _ _ (a · |>.1) continuous_subtype_val continuous_const
      (continuous_const (y := (a · |>.2))) fun _ => h) fun y => ((r y.2).1 _).regular _)) fun y => ?_
  filter_upwards [eventually_value _ e (((r y.2).2 W γ).regular (p.map j)) fun i => (((r y.2).1 _).regular _).congr fun _ h => (point_family (D i) y.1 γ h).symm] with i h
  exact h.trans (Theta.Pattern.value_congr _ fun _ => point_family (D i) y.1 γ)

end SteinbergForms.Reduction
