import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Saturation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Action
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.OddSites

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open GaussianFoundations.TestsBoundedBy (even odd)

local notation "I" => ℕ × ℕ × ℕ

theorem exists_continuous_left {f : ℝ → ℝ} (h : ∀ t, Tendsto f (𝓝[>] t) (𝓝 (f t))) {δ : ℝ} (p : 0 < δ) : ∃ t ∈ Ioo 0 δ, ContinuousAt f t := by
  let S (n : ℕ) := {t | ¬∀ᶠ s in 𝓝 t, dist (f s) (f t) < 1 / (n + 1)}
  have few n : (S n).Countable := (countable_setOfPred_isolated_right_within (s := S n)).mono fun t m => And.intro m <| by
    obtain ⟨u, l, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 (h t) _ (half_pos (Nat.one_div_pos_of_nat (n := n))))
    refine empty_mem_iff_bot.1 (mem_nhdsWithin.2 ⟨Iio u, isOpen_Iio, l, fun s ⟨a, bad, b⟩ => bad (mem_of_superset (Ioo_mem_nhds b a) fun x k => ?_)⟩)
    exact (dist_triangle_right _ _ (f t)).trans_lt ((add_lt_add (sub k) (sub ⟨b, a⟩)).trans_eq (add_halves _))
  obtain ⟨t, good, m⟩ := ((countable_iUnion few).dense_compl ℝ).exists_between p
  exact ⟨t, m, Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun n _ => not_not.1 fun k => good (mem_iUnion_of_mem n k)⟩

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b : Deg H} {s : Y.Ring} {ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

variable (M) in
structure Shown where
  n : Deg H → ℕ
  R : Matrices Y.all Y.C n
  ι (a : Deg H) : M.obj a →ₗ[Y.Cᵐᵒᵖ] Fin (n a) → Y.C
  of : R.IsMatrixModel M ι
  even (a : Deg H) (c v) : ι a (Over.mul M a a (Y.const c) v) = ev (UltraPower.mk late c) • ι a v
  odd (a : Deg H) (i j) : Lies (range odd) (R.act a a 1 i j)
  steady : IsSteady M ((convex P).polar H)
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M

theorem nonempty_shown {E : Y.Sheaf H} {f : E.M ⟶ M} (t : E.IsTidy f) : Nonempty (Shown M) := by
  have steady := t.steady (h := 𝐡) H.2
  choose n ι h using steady.plain.isOver
  obtain ⟨R, of⟩ := exists_matrices (h · |>.1)
  choose F o shows using fun a => IsEven.exists_odd (ρ := fun c => Over.mul M a a (Y.const c)) (h a) (UltraPower.mk_surjective late)
  have left a : F a * R.act a a 1 = R.act a a 1 := ((of.shows a).ext (B := 1) (by simp [(shows a).fix])).trans (one_mul _)
  have right a : R.act a a 1 * F a = F a := ((shows a).ext (B := 1) (by simp [(of.shows a).fix])).trans (one_mul _)
  refine ⟨n, ⟨fun a b s => R.act a b s * F a, fun m k => by rw [R.add m k, Matrix.add_mul], fun {a b c s t} m k => ?_⟩, ι,
    ⟨fun a => by simpa only [right] using shows a, fun m v => by rw [← mulVec_mulVec, (shows _).fix, of.comm m]⟩, (h · |>.2),
    fun a i j => by simpa only [right] using (Lies.apply (x := fun i j => F a i j) (o a) i).apply j, steady, t.thick⟩
  rw [← R.mul m k, ← R.one_mul m]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (F b), left]

namespace Shown
variable (A : Shown M)

theorem injective (a) : Function.Injective (A.ι a) := have := A.steady.plain.space a
  LinearMap.ker_eq_bot.1 (bot_unique (saturated_bot (A.of.shows a).ker))

theorem isOdd_iff {v} : IsOdd M v ↔ ∀ i c, Commute (ev c) (A.ι a v i) := by
  rw [forall_comm, (UltraPower.mk_surjective late).forall]
  exact forall_congr' fun c => by rw [← (A.injective a).eq_iff, A.even, map_smul]; exact funext_iff

theorem exists_columns (a) : ∃ g : Fin (A.n a) → M.obj a, (∀ j, IsOdd M (g j)) ∧
    ∀ {b s}, s ∈ Y.all.sec ↑(b - a) → ∀ i j, A.R.act a b s i j = A.ι b (Over.mul M a b s (g j)) i := by
  have := A.steady.plain.space a
  choose g e using fun j => saturated_range (A.ι a) (A.of.shows a).dense (show (A.R.act a a 1 · j) ∈ Mx.img (A.R.act a a 1) from
    ⟨Pi.single j 1, mulVec_single_one (A.R.act a a 1) j⟩)
  exact ⟨g, fun j => A.isOdd_iff.2 fun i c => e j ▸ ((lies_ev c).apart (A.odd a i j) disjoint_halves).commute,
    fun m i j => by rw [← A.of.comm m, e]; exact congr($(A.R.mul_one m) i j).symm⟩

theorem lies_mul {S} {v : M.obj a} (h : IsOdd M v) (m : s ∈ Y.all.sec ↑(b - a)) (o : Lies S s) (i) :
    Lies (range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' S) (A.ι b (Over.mul M a b s v) i) := by
  obtain ⟨S, sub, few, o⟩ := o.exists_countable
  refine (Transport.Seeds.lies_of_commute few fun c k => ?_).mono (by gcongr)
  obtain ⟨c, rfl, far⟩ := UltraPower.exists_mk_apart late (Apart.symm ⟨_, o, k⟩)
  have comm : Y.const c * s = s * Y.const c := funext fun n => ((emb _ _).apart ((far.apply n).symm.apply n).symm).commute
  refine congrFun (?_ : op (ev (UltraPower.mk late c)) • A.ι b _ = ev (UltraPower.mk late c) • A.ι b _) i
  rw [← A.even, mul_mul m (const_mem_sub ..), comm, ← mul_mul (const_mem_sub ..) m, h c, map_smul, map_smul]

theorem lies_act {S} (m : s ∈ Y.all.sec ↑(b - a)) (o : Lies S s) (i j) : Lies (range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' S) (A.R.act a b s i j) :=
  let ⟨_, h, e⟩ := A.exists_columns a; e m i j ▸ A.lies_mul (h j) m o i

theorem rk_one (a) : Mx.rk (A.R.act a a 1) = dim M a := (A.of.reach (Y.all.one_mem_sub a)).symm.trans reach_one

include A

theorem finite (a) : RamanujanBound.elen (M.obj a) ≠ ⊤ := (A.steady.plain.isOver a).finite

theorem inverts : Inverts fun _ => A.R := fun a δ τ m u => by
  refine Tendsto.congr (f₁ := fun q => loss M (lower a (δ.1 q)) a (τ q)) (fun q => ?_) (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)
  · rw [loss_eq (A.finite _) (A.finite _), A.of.reach (m q), rk_one, rk_one]
  obtain ⟨θ, z, k⟩ := A.thick a ε p
  filter_upwards [k, δ.2.2.eventually_le_const z, (tendsto_mk₃ (Y.fn <| τ ·)).eventually_const_le ((sub_lt_self 1 z).trans_eq (isUnit_iff_rank.1 u).symm)] with q k x y
  exact (Real.dist_0_eq_abs _).trans_le ((abs_of_nonneg (loss_nonneg ..)).trans_le (k _ ⟨δ.2.1 q, x⟩ _ (by simpa using! m q) y))

theorem eventually_lower (a) (p : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, |dim M (lower a θ) - dim M a| ≤ ε ∧ Kernels M (lower a θ) (θ • 𝐡) ε := by
  obtain ⟨δ, z, k⟩ := A.thick a ε p
  filter_upwards [Ioc_mem_nhdsGT z] with θ m
  have key s n (u : IsUnit s) := k.exists.choose_spec θ m s n ((sub_le_self 1 z.le).trans (isUnit_iff_rank.1 (u.map Y.fn)).ge)
  simp only [loss_eq (A.finite _) (A.finite _)] at key
  have l s := reach_le_left (b := a) (s := s) (A.finite (lower a θ)); have r s := reach_le_right (a := lower a θ) (s := s) (A.finite a)
  obtain ⟨s, n, u⟩ := Y.exists_central (Divisors.smul_mem m.1.le H.2)
  exact ⟨abs_sub_le_iff.2 ⟨by linarith [key s n u, r s], by linarith [key s n u, l s]⟩, fun s n u => by rw [sub_add_cancel]; linarith [key s n u, r s]⟩

theorem frequently_steady (a) : ∃ᶠ θ in 𝓝[>] 0, IsSteady M (lower a θ) := (nhdsGT_basis 0).frequently_iff.2 fun δ p => by
  refine (exists_continuous_left (f := (dim M <| lower a ·)) (fun t => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_) p).imp fun t h =>
    ⟨h.1, A.steady.plain, A.steady.kernels, (h.2.tendsto.comp (((continuous_sub_left t).tendsto' 0 t (sub_zero t)).mono_left nhdsWithin_le_nhds)).congr
      fun u => congrArg (dim M) (by unfold Model.Over.lower; module)⟩
  obtain ⟨u, z, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (A.eventually_lower (lower a t) p)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t z)] with s m
  have := (@sub (s - t) ⟨sub_pos.2 m.1, sub_lt_iff_lt_add'.2 m.2⟩).1
  rwa [show lower (lower a t) (s - t) = lower a s by unfold Model.Over.lower; module] at this

end Shown
end FormsAsCovers.Summit.Near
