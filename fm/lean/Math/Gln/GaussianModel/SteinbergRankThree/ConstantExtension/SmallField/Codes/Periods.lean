import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Codes.MeanDistance
import Gln.GaussianModel.Foundations.Integers.ExtensionPlaces
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Main

noncomputable section
namespace SteinbergRankThree.Constants.Small.Codes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory Set

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'}
  {𝔽 : SmallField N} {ι : Type} [Finite ι] {X : L.Sub ι} {S V : Set Z}

def Tame (𝔽 : SmallField N) (X : L.Sub ι) : Prop := 𝔽.field X ∧ ∀ z, Bdl (N.act z X)

theorem Tame.act (h : Tame 𝔽 X) (u) : Tame 𝔽 (N.act u X) := ⟨𝔽.act_mem u h.1, fun z => N.act.mul_apply u z (𝔽.le h.1) ▸ h.2 _⟩

theorem Tame.continuous (h : Tame 𝔽 X) (j : PartialFieldEmb 𝔽.field L') : Continuous fun u => j (N.act u X) :=
  j.continuous (𝔽.act_mem · h.1) (N.act.continuous (𝔽.le h.1))

def Faithful (𝔽 : SmallField N) : Prop := ∀ u, Z.pos u = 0 ∧ u ≠ 1 → ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι), Tame 𝔽 X ∧ N.act u X ≠ X

variable (N) in
theorem eventually_faithful [Integers.Large L] : ∀ᶠ 𝔽 : SmallField N in atTop, Faithful 𝔽 := by
  refine (HereditarilyLindelofSpace.isLindelof {u | Z.pos u = 0 ∧ u ≠ 1}).induction_on
    (p := fun s => ∀ᶠ 𝔽 : SmallField N in atTop, ∀ u ∈ s, ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι), Tame 𝔽 X ∧ N.act u X ≠ X)
    (fun _ _ l h => h.mono fun _ h u m => h u (l m)) (fun _ c h => ((eventually_countable_ball c).2 h).mono fun _ h u ⟨s, m, k⟩ => h s m u k) fun u h => ?_
  obtain ⟨ι, _, X, x, ne⟩ : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι), N.field X ∧ N.act u X ≠ X := by simpa using mt (N.faithful u h.1) h.2
  obtain ⟨Y, y, d, _, b⟩ := Twist.exists_finiteHeight N x (half_pos (dist_pos.2 ne))
  obtain ⟨T, n, -, p, o⟩ := RankTwoForms.exists_merge (fun _ : Unit => Y) countable_empty (notMem_empty (Classical.arbitrary _))
  refine ⟨{w | N.act w Y ≠ Y}, mem_nhdsWithin_of_mem_nhds ((N.act.continuous y).continuousAt.eventually_ne fun e => ?_),
    (SmallField.eventually_mem (N.act.turn_mem n y) (toFinite _) (o ())).mono fun 𝔽 m w k => ⟨ι, ‹_›, turn T Y, ⟨m, fun z => ?_⟩, ?_⟩⟩
  · have := (N.act u).dist_eq x y
    rw [e] at this; linarith [dist_triangle_right (N.act u X) X Y]
  all_goals rw [N.act.apply_turn _ n y]
  exacts [Bdl.turn n.1 (b z).1, (turnEmb p).isometry.injective.ne k]

variable [Sheaves L'] [Places L'] {j : PartialFieldEmb 𝔽.field L'} {f : Z' →ₜ* Z}

variable (j) in
def periods (v : L'.Place) : Subgroup Z where
  carrier := {u | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Tame 𝔽 X → val v (j (N.act u X)) = val v (j X)}
  one_mem' _ _ _ m := by rw [N.act.one_apply (𝔽.le m.1)]
  mul_mem' h h' _ _ X m := by rw [N.act.mul_apply _ _ (𝔽.le m.1), h' _ _ (m.act _), h _ _ m]
  inv_mem' {u} h _ _ X m := by rw [← h _ _ (m.act u⁻¹), N.act.apply_apply _ _ (𝔽.le m.1), inv_mul_cancel, N.act.one_apply (𝔽.le m.1)]

theorem likely_inertia [Integers.Large L'] (e : Extends 𝔽 N' j f) (faithful : Faithful 𝔽) (n : V ∈ 𝓝 1) :
    ∀ᶠ x in likely Θ'.primes, ∀ u ∈ periods j x.2, Z.pos u = 0 → u ∈ V := by
  refine ((Z.isCompact_ker.diff (isOpen_interior (s := V))).induction_on 
    (p := fun s => ∀ᶠ x : PrimePlace L' in likely Θ'.primes, ∀ u ∈ s, u ∈ Z.ker → u ∉ periods j x.2)
    (by simp) (fun _ _ l h => h.mono fun _ h u m => h u (l m)) (fun _ _ h k => (h.and k).mono fun _ h u m => m.elim (h.1 u) (h.2 u)) fun u h => ?_).mono
      fun x h u m z => interior_subset (by_contra fun k => h u ⟨Z.mem_ker.2 z, k⟩ (Z.mem_ker.2 z) m)
  obtain ⟨ι, _, X, x, ne⟩ := faithful u ⟨Z.mem_ker.1 h.1, fun k => h.2 (k ▸ mem_interior_iff_mem_nhds.2 n)⟩
  obtain ⟨δ, d, l⟩ := exists_between (dist_pos.2 (mt (j.eq_iff (𝔽.act_mem u x.1) x.1).1 ne))
  refine ⟨{w | δ < dist (j (N.act w X)) (j X)}, mem_nhdsWithin_of_mem_nhds ((((x.continuous j).dist continuous_const).tendsto u).eventually_const_lt l), ?_⟩
  filter_upwards [eventually_forall_dist Z.isCompact_ker (x.continuous j) (fun w => N'.unramified (e.mem (𝔽.act_mem w x.1)) (e.mem x.1)) d] with v h w l z k
  exact lt_asymm l (by simpa only [k ι X x, dist_self, zero_add] using h w z)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {D' : PrimeDivisors L' Nat.Primes} {p : Nat.Primes} (e : Extends 𝔽 N' j f)
include e

theorem measure_exists_le (carries : Carries j (D.div p) (D'.div p)) (s : IsCompact S) (x : Tame 𝔽 X) :
    placesOver D' p {v | ¬∃ u ∈ S, val v (j (N.act u X)) = val v (j X)} ≤ 2 * placesOver D p {v | ¬∃ u ∈ S, u ∈ N.act.periods v} := by
  have const ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ := e.const (X := X)
  let g (u : Z) (y : AnyPoint 𝔽.field) := exc (y.val X) (y.val (N.act u X)) / rk X
  have t u : Test (g u) := (rk_nonneg X).eq_or_lt.elim (fun z => by simpa [g, ← z] using! Test.zero)
    (.of_excess₂ x.1 (x.act u).1 (N.act.one_apply (𝔽.le x.1) ▸ x.2 1) (x.2 u))
  have mono : Monotone fun m : ℕ => {v | ∀ u ∈ S, 1 < m * g u (.place const v)} := fun _ _ l v h u m =>
    (h u m).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) ((t u).mem _).1)
  refine (measure_mono fun v h => ?_).trans (mono.measure_iUnion.trans_le (iSup_le fun m => ?_))
  · obtain ⟨δ, d, l⟩ := s.exists_forall_le' (f := fun u => exc (val v (j X)) (val v (j (N.act u X))) / rk X) (a := 0)
      (by have := (val v).continuous.comp (x.continuous j); exact Continuous.continuousOn (by fun_prop)) fun u m => by
        have r : rk (val v (j X)) = rk X := by rw [Spec.rk_eq, PartialRankEmbedding.rk_eq _ x.1]
        have := (exc_nonneg (val v (j X)) (val v (j (N.act u X)))).lt_of_ne' fun z => h ⟨u, m, (eq_of_le_of_rk_le (excess_eq_zero₂.1 z)
          (by rw [r, Spec.rk_eq, PartialRankEmbedding.rk_eq _ (x.act u).1, PartialRankEmbedding.rk_eq _ (𝔽.le x.1)])).symm⟩
        exact div_pos this (this.trans_le (by rw [excess_eq_rank_sub_rank_inf₂, r]; exact sub_le_self _ (rk_nonneg _)))
    obtain ⟨m, k⟩ := exists_nat_gt (1 / δ)
    exact mem_iUnion.2 ⟨m, fun u n => ((div_lt_iff₀ d).1 k).trans_le (mul_le_mul_of_nonneg_left (l u n) m.cast_nonneg)⟩
  have c := N.act.continuous (𝔽.le x.1)
  obtain ⟨net, sub, cover⟩ := s.elim_nhds_subcover (fun u => {w | m * (exc (N.act w X) (N.act u X) / rk X) < 1}) fun u _ =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  refine le_trans (measure_mono ?_) ((measure_le const 𝔽.packings carries t net m).trans (mul_le_mul_right (measure_mono ?_) _))
  · exact fun v h u m => h u (sub u m)
  intro v h ⟨w, k, per⟩
  obtain ⟨u, n, l⟩ := mem_iUnion₂.1 (cover k)
  refine (h u n).not_gt (lt_of_le_of_lt (show m * (exc (val v X) (val v (N.act u X)) / rk X) ≤ _ from ?_) l)
  rw [← per ι X (𝔽.le x.1)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((val v).excess_spec_le ..) (rk_nonneg X)) m.cast_nonneg

theorem measure_periods_le (carries : Carries j (D.div p) (D'.div p)) (s : IsCompact S) :
    placesOver D' p {v | ¬∃ u ∈ S, u ∈ periods j v} ≤ 2 * placesOver D p {v | ¬∃ u ∈ S, u ∈ N.act.periods v} := by
  let I := Σ' (ι : Type) (_ : Finite ι) (B : L.Sub ι), Tame 𝔽 B
  let P (v : L'.Place) : I → Set Z := fun ⟨_, _, B, _⟩ => {u | val v (j (N.act u B)) = val v (j B)}
  have : Nonempty I := ⟨Unit, inferInstance, ⊤, by simp [Tame]⟩
  have dir (a b : I) : ∃ k, ∀ v, P v k ⊆ P v a ∩ P v b := by
    obtain ⟨ι, _, B, x⟩ := a
    obtain ⟨κ, _, C, y⟩ := b
    have eq u : N.act u (B.prod C) = (N.act u B).prod (N.act u C) := PHom.map_prod _ (𝔽.le x.1) (𝔽.le y.1)
    refine ⟨⟨_, inferInstance, _, 𝔽.field.prod x.1 y.1, fun u => eq u ▸ Bdl.prod (x.2 u) (y.2 u)⟩, fun v u (h : _ = _) => ?_⟩
    rw [← dist_eq_zero, eq, PHom.map_prod _ x.1 y.1, PHom.map_prod _ (x.act u).1 (y.act u).1, Lax.map_prod, Lax.map_prod, dist_prod,
      add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg] at h
    exact h.imp dist_eq_zero.1 dist_eq_zero.1
  refine (measure_mono fun v h => ?_).trans (placesOver_iUnion_le D' p (U := fun i => {v | ¬∃ u ∈ S, u ∈ P v i})
    (fun ⟨_, _, _, x⟩ => (isClosed_exists_val s (x.continuous j) _).isOpen_compl)
    (fun a b => (dir a b).imp fun k l => ⟨fun v => mt (.imp fun u => .imp_right fun m => (l v m).1), fun v => mt (.imp fun u => .imp_right fun m => (l v m).2)⟩)
    fun ⟨_, _, _, x⟩ => measure_exists_le e carries s x)
  obtain ⟨i, l⟩ := s.elim_directed_cover (fun i => (P v i)ᶜ) (fun ⟨_, _, _, x⟩ => isOpen_ne_fun ((val v).continuous.comp (x.continuous j)) continuous_const)
    (fun u m => by_contra fun k => h ⟨u, m, fun ι _ X x => by_contra fun n => k (mem_iUnion.2 ⟨⟨ι, ‹_›, X, x⟩, n⟩)⟩)
    fun a b => (dir a b).imp fun k l => ⟨fun u => mt fun m => (l v m).1, fun u => mt fun m => (l v m).2⟩
  exact mem_iUnion.2 ⟨i, fun ⟨u, m, k⟩ => l m k⟩

theorem likely_periods [Integers.Large L] [Integers.Large L'] (faithful : Faithful 𝔽)
    (carries : ∀ᶠ p in cofinite, Carries j (Θ.primes.div p) (Θ'.primes.div p)) {C : Nat.Primes → Set Z} (closed : ∀ p, IsClosed (C p))
    (old : ∀ᶠ x in likely Θ.primes, ∀ w ∈ N.act.periods x.2, Z.pos w = Real.log x.1 → w ∈ C x.1) (n : V ∈ 𝓝 1) :
    ∀ᶠ x in likely Θ'.primes, ∃ w ∈ C x.1, ∀ n : ℕ, ∀ u ∈ N'.act.periods x.2, Z'.pos u = n * Real.log x.1 → ∀ k : ℤ, ((w ^ n)⁻¹ * f u) ^ k ∈ V := by
  let S (p : Nat.Primes) := {w | Z.pos w = Real.log p} ∩ C p
  replace old : ∀ᶠ x in likely Θ.primes, ∃ w ∈ S x.1, w ∈ N.act.periods x.2 := by
    filter_upwards [old, N.exists_period] with x h ⟨w, m, l⟩ using ⟨w, ⟨l, h w m l⟩, m⟩
  have new : ∀ᶠ x in likely Θ'.primes, ∃ w ∈ S x.1, w ∈ periods j x.2 := by
    rw [likely_iff] at old ⊢
    have := ENNReal.Tendsto.const_mul (a := 2) old (by simp)
    rw [mul_zero] at this
    exact tendsto_nhds_bot_mono this (carries.mono fun p h =>
      measure_periods_le (S := S p) e h ((Z.isProperMap_pos.isCompact_preimage (isCompact_singleton (x := Real.log p))).inter_right (closed p)))
  filter_upwards [new, likely_inertia e faithful n] with x ⟨w, ⟨(l : _ = _), c⟩, m⟩ h
  refine ⟨w, c, fun n u per pos k => h _ (zpow_mem (mul_mem (inv_mem (pow_mem m n)) ?_) k) (by simp [e.pos, pos, l])⟩
  intro ι _ X t
  rw [← e.act u t.1]; exact per ι _ (e.mem t.1)

end SteinbergRankThree.Constants.Small.Codes
