import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SubmoduleLimits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FormAction

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Leaf
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {a b x y : I → Bop K} {s t θ ε : ℝ}

theorem limited [Countable I] (h : ∀ᶠ i in 𝒰, Deep t (a i)) : Limited 𝒰 a := by
  choose S c o using fun i => (a i).exists_on
  exact ⟨⟨_, Set.countable_iUnion c, fun i => (o i).mono (Set.subset_iUnion S i)⟩, _, h⟩

theorem lattice_mul (a b : Bop K) : (a * b).lattice = (Bop.val a).act b.lattice := by simp [Bop.lattice]

theorem le_of_depths {M N : K.Mod Unit} (w : M ≲ ball 0) (h : ∀ θ : ℕ, ∀ ε > 0, len M (N ⊔ ball θ) ≤ ε) : M ≤ N := le_of_forall_le_sup_ball (w := w) fun s =>
  ((len_eq_zero (by within)).1 ((le_of_forall_gt_imp_ge_of_dense (h ⌈s⌉₊)).antisymm (len_nonneg ..))).trans (sup_le_sup_left (ball_le_ball (Nat.le_ceil s)) _)

def thins (𝒰 : Ultrafilter I) : Filter (I → Bop K) where
  sets := {s | ∃ x, Thin 𝒰.1 x ∧ ∀ y, (∀ᶠ i in 𝒰, (y i).lattice ≤ (x i).lattice) → y ∈ s}
  univ_sets := ⟨1, .one, by simp⟩
  sets_of_superset := fun ⟨x, t, h⟩ l => ⟨x, t, fun y k => l (h y k)⟩
  inter_sets := by
    rintro _ _ ⟨x, s, h⟩ ⟨y, t, k⟩
    choose z e using fun i => Bop.exists_lattice ((x i).lattice ⊓ (y i).lattice) (inf_le_left.trans_within ((x i).lattice_within_ball 0))
    refine ⟨z, fun ε p => ?_, fun u l => ⟨h u (l.mono fun i l => (e i ▸ l).trans inf_le_left), k u (l.mono fun i l => (e i ▸ l).trans inf_le_right)⟩⟩
    filter_upwards [s _ (half_pos p), t _ (half_pos p)] with i s t
    obtain ⟨u, v, a, b, c⟩ := s.exists_mul_eq t
    have l := (le_inf (Bop.lattice_mul_le _ a.norm_le) (c ▸ Bop.lattice_mul_le _ b)).trans (e i).ge
    exact ⟨deep_zero_iff.1 (Bop.deep_iff.2 ((e i).trans_le (inf_le_left.trans (Bop.deep_iff.1 (deep_zero_iff.2 s.norm_le))))), (s.mul a).within.trans_le l,
      (len_mono_right _ l (s.mul a).within).trans (add_halves ε ▸ (s.mul a).len_le)⟩

theorem exists_thin {P : (I → Bop K) → Prop} (h : ∀ᶠ x : I → Bop K in thins 𝒰, P x) : ∃ x, Thin 𝒰.1 x ∧ P x := h.imp fun x h => ⟨h.1, h.2 x (by simp)⟩

theorem eventually_thins [Grows 𝒰.1] {P : I → Bop K → Prop} (mul : ∀ i x y, P i x → ‖y‖ ≤ 1 → P i (x * y)) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ x, Shrinks x ε ∧ P i x) :
    ∀ᶠ x in thins 𝒰, ∀ᶠ i in 𝒰, P i (x i) := by
  obtain ⟨N, top, h⟩ := exists_slow fun k => h (1 / (k + 1)) (by positivity)
  obtain ⟨x, h⟩ := h.choice
  refine ⟨x, fun ε p => ?_, fun y l => ?_⟩
  · filter_upwards [h, (tendsto_one_div_add_atTop_nhds_zero_nat.comp top).eventually_le_const p] with _ h using h.1.mono
  · exact h.mp (l.mono fun i l h => let ⟨u, n, e⟩ := Bop.lattice_le_iff.1 l; e ▸ mul i _ u h.2 n)

variable (V : ValuedPow 𝒰 1 K) [v : IsScaled V]

theorem deep_lim (h : ∀ᶠ i in 𝒰, Deep t (a i)) : Deep t (limitBoundedOperator V a) := norm_limitBoundedOperator_le V h

@[simp] theorem lim_power (t) : limitBoundedOperator V (fun _ => (Bop.power K t).1) = (Bop.power V.K t).1 := Tends.limitBoundedOperator_eq (by simpa using Tends.scalarMap (ι := Unit) v.1 t)

theorem len_lim_le (l : Limited 𝒰 a) (h : ∀ᶠ i in 𝒰, (a i).len θ ≤ t) : (limitBoundedOperator V a).len θ ≤ t := le_of_tendsto (tendsto_len_limitBoundedOperator V θ l) h

theorem deep_lim_of_small (l : Limited 𝒰 a) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, Small (t - ε) ε (a i)) : Deep t (limitBoundedOperator V a) := by
  obtain ⟨s, d⟩ := l.exists_le
  have this (θ) (lt : θ < t) : Deep θ (limitBoundedOperator V a) := Bop.len_eq_zero_iff.1 <| (Bop.len_nonneg ..).antisymm' <| ge_of_tendsto (x := 𝓝[>] 0)
    (((continuous_const_mul (θ - min s θ)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds) <| mem_of_superset (Ioc_mem_nhdsGT (sub_pos.2 lt)) fun ε p =>
      len_lim_le V l (d.mp ((h ε p.1).mono fun _ h d => (h.mono (le_sub_comm.1 p.2) le_rfl).len_le (d.mono inf_le_left) inf_le_right))
  exact ge_of_tendsto (x := 𝓝[<] t) ((Real.continuous_const_rpow (by simp)).comp continuous_neg).continuousWithinAt (eventually_nhdsWithin_of_forall this)

theorem le_count_lim (l : Limited 𝒰 a) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, θ ≤ (a i).count t + ε) : θ ≤ (limitBoundedOperator V a).count t :=
  ge_of_tendsto (tendsto_rk_lead _ t) <| eventually_nhdsWithin_of_forall fun s (o : t < s) => le_of_forall_pos_le_add fun ε p => sub_le_iff_le_add.1 <|
    le_of_mul_le_mul_left ((ge_of_tendsto ((tendsto_len_limitBoundedOperator V s l).sub (tendsto_len_limitBoundedOperator V t l)) ((h ε p).mono fun i h =>
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 h) (sub_pos.2 o).le).trans ((a i).len_sub_len_mem o.le).1)).trans ((limitBoundedOperator V a).len_sub_len_mem o.le).2) (sub_pos.2 o)

variable [Countable I]

theorem len_shrinks (d : ∀ᶠ i in 𝒰, Deep 0 (a i)) (h : ∀ᶠ i in 𝒰, Shrinks (x i) ε) (p : 0 ≤ θ) :
    len (limitBoundedOperator V a).lattice ((limitBoundedOperator V a * limitBoundedOperator V x).lattice ⊔ ball θ) ≤ ε := by
  have k := h.mono fun _ h => deep_zero_iff.2 h.norm_le
  have : θ - ε ≤ (limitBoundedOperator V x).len θ := ge_of_tendsto (tendsto_len_limitBoundedOperator V θ (limited k)) (h.mono fun _ h =>
    sub_le_comm.1 (((deep_zero_iff.2 h.norm_le).colen p).ge.trans ((len_mono_right _ le_sup_left h.within).trans h.len_le)))
  have int := Bop.deep_iff.1 (deep_lim V d)
  have short := ((deep_lim V k).colen p).trans_le (sub_le_comm.1 this)
  generalize limitBoundedOperator V a = c at int ⊢; generalize limitBoundedOperator V x = u at short ⊢
  have w : ball 0 ≲ u.lattice ⊔ ball θ := by within
  refine (len_mono_right ((Bop.val c).act (ball 0)) ?_ (w.act (Bop.val c))).trans ((len_act_le (a := Bop.val c) _ _ w).trans short)
  rw [act_sup, lattice_mul]; exact sup_le_sup_left (by simpa [Bop.lattice, ← act_twist] using (twist θ).mono int) _

theorem Thin.lattice (h : Thin 𝒰.1 x) : (limitBoundedOperator V x).lattice = ball 0 := (Bop.deep_iff.1 (deep_lim V h.deep)).antisymm <| le_of_depths (by within) fun θ ε p => by
  simpa using len_shrinks V (a := fun _ => 1) (.of_forall fun _ => .one) (h ε p) θ.cast_nonneg

theorem Thin.lattice_mul (h : Thin 𝒰.1 x) (c : Bop V.K) : (c * limitBoundedOperator V x).lattice = c.lattice := by rw [Stokes.lattice_mul, h.lattice V]; rfl

theorem lattice_lim_le {M} (d : ∀ᶠ i in 𝒰, Deep 0 (a i)) (h : ∀ θ : ℕ, ∀ ε > 0, ∃ b x : I → Bop K, (limitBoundedOperator V b).lattice ≤ M ∧
    ∀ᶠ i in 𝒰, Deep t (b i) ∧ Shrinks (x i) ε ∧ Small θ ε (a i * x i - b i)) (p : t ≤ 0) : (limitBoundedOperator V a).lattice ≤ M := le_of_depths (Bop.lattice_within_ball ..) fun θ δ o => by
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt o (1 + (θ - t))
  obtain ⟨b, x, l, h⟩ := h θ ε e
  have la := limited d; have lb := limited (h.mono fun _ h => h.1); have lx := limited (h.mono fun _ h => deep_zero_iff.2 h.2.1.norm_le)
  have near := len_lim_le V (by fun_prop) (d.mp (h.mono fun _ h d =>
    h.2.2.len_le ((d.mul (deep_zero_iff.2 h.2.1.norm_le)).sub h.1) (p.trans θ.cast_nonneg)))
  rw [limitBoundedOperator_sub V, limitBoundedOperator_mul V] at near
  have := len_shrinks V d (h.mono fun _ h => h.2.1) θ.cast_nonneg
  generalize limitBoundedOperator V a * limitBoundedOperator V x = c at near this
  have := (limitBoundedOperator V a).lattice_within_ball 0; have := c.lattice_within_ball 0; have := (c - limitBoundedOperator V b).lattice_within_ball 0
  refine (len_mono_right _ (sup_le_sup_right l _)).trans ?_
  have := (limitBoundedOperator V b).lattice_within_ball 0
  set M := (limitBoundedOperator V b).lattice
  have k : c.lattice ≤ (c - limitBoundedOperator V b).lattice ⊔ M := by
    simpa [Bop.lattice, M] using act_add_le (Bop.val (c - limitBoundedOperator V b)) (Bop.val (limitBoundedOperator V b)) (ball 0)
  have t := len_triangle (limitBoundedOperator V a).lattice (c.lattice ⊔ ball θ) (M ⊔ ball θ)
  have u := len_mono_left k (M ⊔ ball θ)
  rw [len_sup_of_le le_sup_right] at t; rw [len_sup_of_le le_sup_left] at u
  unfold Bop.len at near
  linarith [len_mono_right (c - limitBoundedOperator V b).lattice (le_sup_right (a := M) (b := ball θ))]

variable [Grows 𝒰.1]

omit [Countable I] in
theorem eventually_deep (l : Limited 𝒰 a) (h : Deep t (limitBoundedOperator V a)) : ∀ᶠ x in thins 𝒰, ∀ᶠ i in 𝒰, Deep t (a i * x i) :=
  eventually_thins (P := fun i x => Deep t (a i * x)) (fun _ _ _ d l => (d.mul (deep_zero_iff.2 l) (by simp)).of_eq (mul_assoc ..)) fun _ p =>
    ((tendsto_len_limitBoundedOperator V t l).eventually_le_const (h.len.trans_lt p)).mono fun i l => (exists_shrinks_deep (a i) t).imp fun _ => .imp_left (·.mono l)

theorem eventually_lift {c : Bop V.K} (h : Deep 0 c) : ∀ᶠ x in thins 𝒰, Thin 𝒰.1 x → ∃ u, (∀ᶠ i in 𝒰, Deep 0 (u i)) ∧ limitBoundedOperator V u = c * limitBoundedOperator V x := by
  obtain ⟨u, l, rfl⟩ := exists_limitBoundedOperator V c
  exact (eventually_deep V l h).mono fun x d t => ⟨_, d, limitBoundedOperator_mul V l (limited t.deep)⟩

end SteinbergForms.Filling.Stokes
