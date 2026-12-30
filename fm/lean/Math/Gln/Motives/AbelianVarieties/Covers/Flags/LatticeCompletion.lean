import Gln.Motives.AbelianVarieties.Flags.LovaszExtension
import Gln.Motives.AbelianVarieties.Flags.LatticeValuations
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter

universe u v
variable {V : Type u} [Lattice V] [BoundedOrder V] (v : Val V)

structure Completes where
  L : Type u
  [rankLat : CompleteLattice L]
  [rankLatRk : GaussianFoundations.RankLattice L]
  [rankLatCs : CompleteSpace L]
  of : BoundedLatticeHom V L
  len_of (x : V) : GaussianFoundations.rk (of x) = v x - v ⊥
  dense : DenseRange of

private theorem completes_of_metric {W : Type u} [Lattice W] [BoundedOrder W] [r : GaussianFoundations.RankLattice W] [o : MetricSpace W]
    [k : CompleteSpace W] (e : ∀ x y : W, dist x y = GaussianFoundations.rk (x ⊔ y) - GaussianFoundations.rk (x ⊓ y)) (i : BoundedLatticeHom V W)
    (len : ∀ x, GaussianFoundations.rk (i x) = v x - v ⊥) (d : DenseRange i) : Nonempty (Completes v) := by
  obtain rfl : o = GaussianFoundations.RankLattice.metric := MetricSpace.ext (Dist.ext (funext₂ fun x y => (e x y).trans (GaussianFoundations.dist_eq_rk x y).symm))
  exact ⟨@Completes.mk V _ _ v W (completeLattice W) r k i len d⟩

open UniformSpace in
private theorem completes_of_dist [PseudoMetricSpace V] (hd : ∀ x y : V, dist x y = v.d1 x y) :
    Nonempty (Completes v) := by
  have two {g : V → V → V} (l : ∀ x y z w, v.d1 (g x y) (g z w) ≤ v.d1 x z + v.d1 y w) : UniformContinuous₂ g :=
    (LipschitzWith.of_dist_le' (K := 2) fun p q => by
      have := l p.1 p.2 q.1 q.2
      rw [← hd, ← hd, ← hd] at this
      rw [Prod.dist_eq, two_mul]
      exact this.trans (add_le_add (le_max_left _ _) (le_max_right _ _))).uniformContinuous
  obtain ⟨j, cj, ej⟩ : ∃ j : Completion V × Completion V → Completion V, Continuous j ∧ ∀ x y : V, j (x, y) = ↑(x ⊔ y) :=
    ⟨fun p => Completion.map₂ (· ⊔ ·) p.1 p.2, Completion.continuous_map₂ continuous_fst continuous_snd,
      fun x y => Completion.map₂_coe_coe _ _ _ (two v.d1_sup_le)⟩
  obtain ⟨m, cm, em⟩ : ∃ m : Completion V × Completion V → Completion V, Continuous m ∧ ∀ x y : V, m (x, y) = ↑(x ⊓ y) :=
    ⟨fun p => Completion.map₂ (· ⊓ ·) p.1 p.2, Completion.continuous_map₂ continuous_fst continuous_snd,
      fun x y => Completion.map₂_coe_coe _ _ _ (two v.d1_inf_le)⟩
  obtain ⟨r, cr, er⟩ : ∃ r : Completion V → ℝ, Continuous r ∧ ∀ x : V, r x = v x :=
    ⟨Completion.extension v.eval, Completion.continuous_extension, Completion.extension_coe
      (LipschitzWith.mk_one fun x y => (v.abs_sub_le_d1 x y).trans (hd x y).ge).uniformContinuous⟩
  have law (x y z : Completion V) : (j (x, y) = j (y, x) ∧ j (j (x, y), z) = j (x, j (y, z)) ∧ j (x, m (x, y)) = x) ∧
      (m (x, y) = m (y, x) ∧ m (m (x, y), z) = m (x, m (y, z)) ∧ m (x, j (x, y)) = x) ∧
      (j (↑(⊥ : V), x) = x ∧ j (x, ↑(⊤ : V)) = ↑(⊤ : V)) ∧
      r (j (x, y)) + r (m (x, y)) = r x + r y ∧ dist x y = r (j (x, y)) - r (m (x, y)) := by
    refine Completion.induction_on₃ x y z ?_ fun x y z => ?_
    · repeat' apply IsClosed.and
      all_goals exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp only [ej, em, er, Completion.dist_eq, hd, v.d1_eq_sub, sup_assoc, inf_assoc, sup_inf_self, inf_sup_self, bot_sup_eq,
        sup_top_eq, sup_comm y x, inf_comm y x, true_and, and_true]
      exact (add_comm _ _).trans (v.add x y)
  let _ : Lattice (Completion V) := @Lattice.mk' _ ⟨fun x y => j (x, y)⟩ ⟨fun x y => m (x, y)⟩ (fun x y => (law x y x).1.1)
    (fun x y z => (law x y z).1.2.1) (fun x y => (law x y x).2.1.1) (fun x y z => (law x y z).2.1.2.1)
    (fun x y => (law x y x).1.2.2) fun x y => (law x y x).2.1.2.2
  let _ : BoundedOrder (Completion V) :=
    { bot := ↑(⊥ : V), top := ↑(⊤ : V), bot_le x := (law x x x).2.2.1.1, le_top x := (law x x x).2.2.1.2 }
  have dr (x y : Completion V) : dist x y = r (x ⊔ y) - r (x ⊓ y) := (law x y x).2.2.2.2
  have ar (x y : Completion V) : r (x ⊔ y) + r (x ⊓ y) = r x + r y := (law x y x).2.2.2.1
  let _ : GaussianFoundations.RankLattice (Completion V) :=
    { rk x := r x - v ⊥
      rk_bot := sub_eq_zero.2 (er ⊥)
      rk_sup_add_inf x y := by linarith [ar x y]
      rk_strictMono x y l := by
        have p := (dist_pos.2 l.ne).trans_eq (dr x y)
        rw [sup_eq_right.2 l.le, inf_eq_left.2 l.le] at p
        exact sub_lt_sub_right (sub_pos.1 p) _ }
  exact completes_of_metric v (fun x y => (dr x y).trans (sub_sub_sub_cancel_right _ _ _).symm)
    ⟨⟨⟨(↑), fun x y => (ej x y).symm⟩, fun x y => (em x y).symm⟩, rfl, rfl⟩ (fun x => congrArg (· - v ⊥) (er x)) Completion.denseRange_coe

theorem nonempty_completes : Nonempty (Completes v) :=
  @completes_of_dist V _ _ v { dist := v.d1, dist_self := v.d1_self, dist_comm := v.d1_comm, dist_triangle := v.d1_triangle } fun _ _ => rfl

def Compl : Type u := (nonempty_completes v).some.L

namespace Compl
instance instCompleteLattice : CompleteLattice (Compl v) := (nonempty_completes v).some.rankLat
instance : GaussianFoundations.RankLattice (Compl v) := (nonempty_completes v).some.rankLatRk
instance instCompleteSpace : CompleteSpace (Compl v) := (nonempty_completes v).some.rankLatCs

def of : BoundedLatticeHom V (Compl v) := (nonempty_completes v).some.of
@[simp] theorem len_of (x : V) : GaussianFoundations.rk (of v x) = v x - v ⊥ := (nonempty_completes v).some.len_of x
theorem dense : DenseRange (of v) := (nonempty_completes v).some.dense

@[simp] theorem total_eq : GaussianFoundations.rk (⊤ : Compl v) = v ⊤ - v ⊥ := by
  rw [← len_of, TopHomClass.map_top]
@[simp] theorem gap_of (x y : V) : GaussianFoundations.exc (of v x) (of v y) = v.gap x y := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← InfHomClass.map_inf, len_of, len_of, sub_sub_sub_cancel_right, v.gap_eq]
@[simp] theorem dist_of (x y : V) : dist (of v x) (of v y) = v.d1 x y := by
  rw [GaussianFoundations.dist_eq_excess_add_excess, gap_of, gap_of, v.d1_eq]

variable {L : Type v} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {f : V → L} {c : ℝ}

def lift (f : V → L) : Compl v → L := Classical.epsilon fun g => Continuous g ∧ ∀ x, g (of v x) = f x

variable {v}
private theorem lift_spec (h : ∀ x y, GaussianFoundations.exc (f x) (f y) ≤ c * v.gap x y) :
    Continuous (lift v f) ∧ ∀ x, lift v f (of v x) = f x := by
  refine Classical.epsilon_spec (p := fun g : Compl v → L => Continuous g ∧ ∀ x, g (of v x) = f x) ?_
  let _ : PseudoMetricSpace V := .induced (of v) inferInstance
  have i : IsUniformInducing (of v) := (Isometry.of_dist_eq (f := of v) fun _ _ => rfl).isUniformInducing
  have u : UniformContinuous f := (LipschitzWith.of_dist_le' (K := c) fun x y => by
    rw [show dist x y = v.d1 x y from dist_of v x y, v.d1_eq, mul_add]
    exact add_le_add (h x y) (h y x)).uniformContinuous
  exact ⟨_, (uniformContinuous_uniformly_extend i (dense v) u).continuous, uniformly_extend_of_ind i (dense v) u⟩

theorem lift_of (h : ∀ x y, GaussianFoundations.exc (f x) (f y) ≤ c * v.gap x y) (x : V) : lift v f (of v x) = f x :=
  (lift_spec h).2 x
theorem gap_le_of_len (hf : Monotone f) (h : ∀ x, GaussianFoundations.rk (f x) = c * (v x - v ⊥)) (x y : V) :
    GaussianFoundations.exc (f x) (f y) ≤ c * v.gap x y := by
  have l := GaussianFoundations.rk_mono (hf.map_inf_le x y)
  rw [h] at l
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, h x, v.gap_eq]
  linarith
theorem grade_lift (hf : Monotone f) (h : ∀ x, GaussianFoundations.rk (f x) = 1 * (v x - v ⊥)) (h1 : f ⊤ = ⊤) :
    ∃ e : GaussianFoundations.Flag.Map (Compl v) L, e.IsSpec ∧ ⇑e = lift v f := by
  obtain ⟨k, e⟩ := lift_spec (gap_le_of_len hf h)
  have r (X : Compl v) : GaussianFoundations.rk (lift v f X) = GaussianFoundations.rk X :=
    (dense v).induction_on X (isClosed_eq (by fun_prop) (by fun_prop)) fun x => by rw [e, h, len_of, one_mul]
  have m (X Y : Compl v) : lift v f (X ⊓ Y) ≤ lift v f Y :=
    (dense v).induction_on₂ (p := fun X Y => lift v f (X ⊓ Y) ≤ lift v f Y) (isClosed_le (by fun_prop) (by fun_prop))
      (fun x y => by rw [← InfHomClass.map_inf, e, e]; exact hf inf_le_right) X Y
  exact ⟨.ofRk _ (fun X Y l => by simpa only [inf_eq_left.2 l] using m X Y) (by rw [← TopHomClass.map_top (of v), e, h1]) r, ⟨r⟩, rfl⟩
theorem embed_lift (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (h : ∀ x, GaussianFoundations.rk (f x) = 1 * (v x - v ⊥))
    (h1 : f ⊤ = ⊤) : ∃ e : GaussianFoundations.Flag.Map (Compl v) L, e.IsEmb ∧ ⇑e = lift v f := by
  have mono : Monotone f := .of_map_inf hf
  obtain ⟨g, s, e⟩ := grade_lift mono h h1
  refine ⟨g, ⟨s, (dense v).induction_on₂ (p := fun X Y => g (X ⊓ Y) = g X ⊓ g Y) (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => ?_⟩, e⟩
  simp only [e, ← InfHomClass.map_inf, lift_of (gap_le_of_len mono h), hf]

theorem exists_steps {y : GaussianFoundations.Flag (Compl v)} {a b : ℝ} (hy : SimpleOn (Set.range (of v)) y) (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b))
    (hab : a ≤ b) : ∃ g : ℝ → V, FiniteCoverTheory.Flags.Steps a b g ∧ (Set.range g).Finite ∧ ∀ t, y t = of v (g t) := by
  classical
  have : Nonempty V := ⟨⊥⟩
  have fin : (Set.range y).Finite := hy.simple
  let k (Z : Compl v) : V := (fin.toFinset.filter (Z ≤ ·)).inf (Function.invFun (of v))
  have mono : Monotone k := fun _ _ l => Finset.inf_mono (Finset.monotone_filter_right _ fun _ _ p => l.trans p)
  have sec (t : ℝ) : of v (k (y t)) = y t := by
    rw [map_finset_inf]
    refine le_antisymm ((Finset.inf_le (b := y t) (by simp)).trans (Function.invFun_eq (hy.mem t)).le) (Finset.le_inf fun X p => ?_)
    obtain ⟨⟨s, rfl⟩, l⟩ : X ∈ Set.range y ∧ y t ≤ X := by simpa using p
    exact l.trans (Function.invFun_eq (hy.mem s)).ge
  refine ⟨fun t => if t < a then ⊤ else if t ≤ b then k (y t) else ⊥, ⟨fun s t l => ?_, fun t p => by simp [p],
    fun t p => by simp [p.not_ge, (hab.trans p.le).not_gt]⟩, (((fin.image k).insert ⊥).insert ⊤).subset ?_, fun t => ?_⟩
  · split_ifs
    any_goals first | exact le_top | exact bot_le | exact mono (y.step_le l)
    all_goals linarith
  · rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, ⟨t, rfl⟩, rfl⟩), .inr (.inl rfl)]
  · dsimp only
    split_ifs with p q
    exacts [(InCap.cut_top h p.le).trans (TopHomClass.map_top _).symm, (sec t).symm, (InCap.cut_bot h (not_le.1 q)).trans (BotHomClass.map_bot _).symm]

end Compl
end Cover
