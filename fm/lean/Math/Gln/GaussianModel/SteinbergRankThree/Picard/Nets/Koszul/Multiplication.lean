import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.LeafPointFunctions
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.StepMixtures
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sites

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Topology MeasureTheory Set IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  {α : Type*} {L : Cuts K P H} {Z W : Set H} {s : L.Fun} {R : ℕ} {t u : ℝ} {f f' : σ → H → P → Cl} {θ : σ → P → Cl}

namespace Lam.Cuts

variable (L f)

def approx (s : L.Fun) (π : SimpleFunc H H) : L.Fun := L.mix π fun g => L.mul (f · g) s

@[irreducible] def times : L.End := Classical.epsilon fun Φ : L.End => ∀ s, Tendsto (L.approx f s) (steps H) (𝓝 (Φ s))

variable {L f}

theorem times_eq {Φ : L.End} (h : ∀ s, Tendsto (L.approx f s) (steps H) (𝓝 (Φ s))) : L.times f = Φ := by
  unfold times
  exact LinearMap.ext fun s => tendsto_nhds_unique (Classical.epsilon_spec (p := fun Φ : L.End => ∀ s, Tendsto (L.approx f s) _ (𝓝 (Φ s))) ⟨Φ, h⟩ s) (h s)

theorem times_const (θ : σ → P → Cl) : L.times (fun i _ => θ i) = L.only univ * L.mul θ := times_eq fun s => by unfold approx; simp

@[simp] theorem times_one : L.times 1 = L.only univ := (times_const fun _ => 1).trans (by simp)

@[simp] theorem times_zero : L.times 0 = 0 := (times_const fun _ => 0).trans (by simp)

end Lam.Cuts

namespace Picard.IsTimes

variable [OpensMeasurableSpace H] (h : IsTimes f) (k : IsTimes f')
include h

variable (L) in
theorem steps_near (c : IsCompact (closure W)) (R t u) :
    ∀ᶠ π : SimpleFunc H H in steps H, ∀ s ∈ L.ball (R + 1) t, ∀ g ∈ W, L.mul (f · g) s - L.mul (f · (π g)) s ∈ L.ball R u := by
  filter_upwards [steps_fine (h.step R (u - t)) c] with π l s b g m
  rw [← LinearMap.sub_apply, ← Jets.mul_sub' (h.isMult _) (h.isMult _), ← add_sub_cancel t u]
  exact Jets.Bdd.mul_of_le b ((h.isMult _).sub (h.isMult _)) (l g m)

theorem steps_near_apply (c : IsCompact (closure W)) (s : L.Fun) (R u) :
    ∀ᶠ π : SimpleFunc H H in steps H, ∀ g ∈ W, L.mul (f · g) s - L.mul (f · (π g)) s ∈ L.ball R u :=
  let ⟨t, b⟩ := s.exists_bdd (R + 1)
  (h.steps_near L c R t u).mono fun _ h => h s b

theorem approx_sub_mix {π : SimpleFunc H α} {x} (l : ∀ g ∈ L.window, L.mul (f · g) s - x (π g) ∈ L.ball R t) :
    ∀ᶠ π' in steps H, L.approx f s π' - L.mix π x ∈ L.ball R t :=
  (h.steps_near_apply L.bounded s R t).mono fun _ k => mix_sub_mem (fun Z _ => only_mem_ball Z) fun g m => by
    simpa only [sub_sub_sub_cancel_left] using sub_mem (l g m) (k g m)

theorem tendsto_approx (s : L.Fun) : Tendsto (L.approx f s) (steps H) (𝓝 (L.times f s)) := by
  have c (s : L.Fun) : ∃ y, Tendsto (L.approx f s) (steps H) (𝓝 y) := by
    refine cauchy_map_iff_exists_tendsto.1 ((IsUniformAddGroup.cauchy_map_iff_tendsto _ _).2 ⟨inferInstance, Jets.tendsto_zero.2 fun R t => ?_⟩)
    obtain ⟨π, l⟩ := (h.steps_near_apply L.bounded s R t).exists
    have := h.approx_sub_mix (x := fun g => L.mul (f · g) s) l
    exact (this.prod_mk this).mono fun _ h => by simpa only [sub_sub_sub_cancel_right] using sub_mem h.1 h.2
  choose Φ c using c
  rw [times_eq (Φ := ⟨⟨Φ, fun s t => tendsto_nhds_unique (c _) (((c s).add (c t)).congr (by simp [approx, mix_add]))⟩,
    fun a s => tendsto_nhds_unique (c _) (((c s).const_smul a).congr (by simp [approx, mix, Finset.smul_sum]))⟩) c]
  exact c s

theorem times_sub_mix {π : SimpleFunc H α} {x} (l : ∀ g ∈ L.window, L.mul (f · g) s - x (π g) ∈ L.ball R t) :
    L.times f s - L.mix π x ∈ L.ball R t := Cuts.isClosed_ball.mem_of_tendsto ((h.tendsto_approx s).sub_const _) (h.approx_sub_mix l)

variable (L) in
theorem times_sub_approx (R t u) : ∀ᶠ π in steps H, ∀ s ∈ L.ball (R + 1) t, L.times f s - L.approx f s π ∈ L.ball R u :=
  (h.steps_near L L.bounded R t u).mono fun _ l s b => h.times_sub_mix (l s b)

theorem continuous_times : Continuous (L.times f) := by
  refine continuous_of_tendsto_nhds_zero _ (Jets.tendsto_zero.2 fun R t => ?_)
  obtain ⟨π, l⟩ := (h.times_sub_approx L R 0 t).exists
  have c : Continuous (L.approx f · π) := continuous_finsetSum _ fun g _ => (continuous_only _).comp (Jets.continuous_mul (h.isMult g))
  filter_upwards [L.ball_mem_nhds (R + 1) 0, Jets.tendsto_zero.1 (c.tendsto' 0 0 (by simp [approx])) R t] with s a b
  simpa only [sub_add_cancel] using add_mem (l s a) b

theorem commute_times_of {Φ : L.End} (c : Continuous Φ) (o : ∀ Z, MeasurableSet Z → Commute (L.only Z) Φ) (m : ∀ g, Commute (L.mul (f · g)) Φ) :
    Commute (L.times f) Φ :=
  LinearMap.ext fun s => tendsto_nhds_unique (h.tendsto_approx _) (((c.tendsto _).comp (h.tendsto_approx s)).congr fun _ =>
    (map_mix o).trans (mix_congr fun _ _ => congr($((m _).eq) s).symm))

theorem commute_times_only (m : MeasurableSet Z) : Commute (L.times f) (L.only Z) :=
  h.commute_times_of (continuous_only _) (fun _ n => by rw [commute_iff_eq, ← only_inter n m, ← only_inter m n, inter_comm])
    fun g => (commute_only_app _ (h.isMult g).isOper).symm

theorem commute_times_app {A} (o : IsOper A) (e : ∀ g, ∀ᶠ i in σ.𝒰, ∀ φ, IsFn ⊥ φ → A i (f i g * φ) = f i g * A i φ) :
    Commute (L.times f) (L.app A) := by
  refine h.commute_times_of (Jets.continuous_app o) (fun Z _ => commute_only_app Z o) fun g => ?_
  have m := (h.isMult g).isOper
  exact (Jets.app_comp m o).symm.trans ((Jets.app_congr (o.comp m) (m.comp o) (e g)).symm.trans (Jets.app_comp o m))

theorem commute_times_mul (m : IsMult θ) : Commute (L.times f) (L.mul θ) := h.commute_times_app m.isOper (by simp [mul_left_comm])

theorem only_univ_times (s) : L.only univ (L.times f s) = L.times f s :=
  tendsto_nhds_unique (((continuous_only _).tendsto _).comp (h.tendsto_approx s)) ((h.tendsto_approx s).congr fun _ => only_univ_mix.symm)

theorem on_times {S : Set Site} (a : L.sites ⊆ S) (b : ↑L.chart.sites ⊆ S) (o : ∀ z, (s z).On S) (z) : (L.times f s z).On S := by
  refine ((Bop.isClosed_on S).preimage (Jets.continuous_eval z)).mem_of_tendsto (h.tendsto_approx s) (.of_forall fun π => ?_)
  simp only [approx, mix, mem_preimage, Jets.coe_sum, Finset.sum_apply, only_apply]
  exact Bop.On.sum fun g _ => ((L.on_cut _).mono a).mul (Jets.on_app (h.isMult g).isOper b o z)

theorem le_times {ρ τ : σ → H → P → ℝ≥0} (b : L.Le s ρ) (w : IsWeight ρ)
    (l : ∀ R g, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i g z‖₊ * ρ i g z ≤ τ i g z) : L.Le (L.times f s) τ := by
  refine ⟨h.only_univ_times s, b.out.imp fun 𝕜 b R Z ρ₀ m le => ?_⟩
  let A : AddSubgroup L.Fun :=
    { carrier := {y | L.In (fun i => Sec 𝕜 (region P R) (ρ₀ i)) (L.only Z y)}
      zero_mem' := by rw [mem_ofPred, map_zero]; exact Spanned.zero
      add_mem' a b := by rw [mem_ofPred, map_add]; exact Spanned.add a b
      neg_mem' a := by rw [mem_ofPred, map_neg]; exact Spanned.neg a }
  have c : IsClosed (A : Set L.Fun) := Spanned.isClosed.preimage (Jets.continuous_coe.comp (continuous_only Z))
  rw [← coe_only]; refine c.mem_of_tendsto (h.tendsto_approx s) ?_
  filter_upwards [steps_mem (m.inter L.isOpen_window.measurableSet), steps_fine (w.step R).fine L.bounded] with π mem eq
  refine mix_mem (A := A) fun g _ => ?_
  change L.In _ _; rw [only_only m (π.measurableSet_fiber _), coe_only]
  refine b.mul w (h.isMult _) (.of_forall fun _ => (h.isFn _ _).mono bot_le) R _ _ (m.inter (π.measurableSet_fiber _)) ?_
  filter_upwards [le, l R (π g)]
  rintro i le l x ⟨⟨a, e : π x = _⟩, b⟩ z r
  rw [show ρ i x z = ρ i (π x) z from congr($(eq x b) i ⟨z, r⟩), e]
  exact (l z r).trans (le _ (e ▸ (mem x).2 ⟨a, b⟩) z r)

include k

theorem times_add : L.times (f + f') = L.times f + L.times f' :=
  times_eq fun s => ((h.tendsto_approx s).add (k.tendsto_approx s)).congr fun _ => by
    simp only [approx, Pi.add_apply, Jets.mul_add' (h.isMult _) (k.isMult _), LinearMap.add_apply, mix_add]

theorem times_sub : L.times (f - f') = L.times f - L.times f' :=
  times_eq fun s => ((h.tendsto_approx s).sub (k.tendsto_approx s)).congr fun _ => by
    simp only [approx, Pi.sub_apply, Jets.mul_sub' (h.isMult _) (k.isMult _), LinearMap.sub_apply, mix_sub]

theorem times_mul : L.times (f * f') = L.times f * L.times f' := by
  refine times_eq fun s => ?_
  have e (π) : L.approx f (L.approx f' s π) π = L.approx (f * f') s π := by
    simp only [approx, map_mix (Φ := L.mul _) fun Z _ => commute_only_app Z (h.isMult _).isOper, mix_mix]
    simp only [Pi.mul_apply, Jets.mul_mul (h.isMult _) (k.isMult _), Module.End.mul_apply]
  have : Tendsto (fun π => L.times f (L.approx f' s π) - L.approx (f * f') s π) (steps H) (𝓝 0) := Jets.tendsto_zero.2 fun R u => by
    obtain ⟨t, b⟩ := (L.times f' s).exists_bdd (R + 1)
    filter_upwards [h.times_sub_approx L R t u, Jets.tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 (k.tendsto_approx s)) (R + 1) t] with π l m
    exact e π ▸ l _ (by simpa only [sub_add_cancel] using add_mem m (Jets.mem_ball.2 b))
  simpa using ((h.continuous_times.tendsto _).comp (k.tendsto_approx s)).sub this

theorem commute_times : Commute (L.times f) (L.times f') := by rw [commute_iff_eq, ← h.times_mul k, ← k.times_mul h, mul_comm]

theorem times_eq_of_null (n : ∀ g, IsNull fun i z => f i g z - f' i g z) : L.times f = L.times f' :=
  times_eq fun s => (k.tendsto_approx s).congr fun _ => mix_congr fun _ _ => by rw [Jets.mul_eq_of_null (h.isMult _) (k.isMult _) (n _)]

end Picard.IsTimes

theorem Lam.Cuts.times_sum [OpensMeasurableSpace H] {F : Finset α} {f : α → σ → H → P → Cl} (h : ∀ a ∈ F, Picard.IsTimes (f a)) :
    L.times (∑ a ∈ F, f a) = ∑ a ∈ F, L.times (f a) := by
  refine times_eq fun s => ?_
  rw [LinearMap.sum_apply]; refine (tendsto_finsetSum F fun a m => (h a m).tendsto_approx s).congr fun π => ?_
  simp only [approx, mix, Jets.mul, Finset.sum_apply, Finset.sum_mul, Jets.app_sum fun a m => ((h a m).isMult _).isOper, LinearMap.sum_apply, map_sum]
  exact Finset.sum_comm

end SteinbergRankThree
