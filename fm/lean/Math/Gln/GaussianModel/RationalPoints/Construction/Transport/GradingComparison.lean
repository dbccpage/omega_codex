import Gln.GaussianModel.RationalPoints.Construction.Transport.TestSpaceBundles
import Gln.GaussianModel.RationalPoints.Construction.Transport.ChainSections
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.Degeneration
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.Existence

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter SlopeInstability Plane Topology Lin.Sub
open Finset (range univ)
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} {D s T : ℝ}
  {K K₀ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₀] [Module k K₀.M] [Linear k K₀] {N : ℕ → ℕ+} {ℓ : ℕ} [NeZero ℓ] {Q : Herm (Fin 2)}
  {ξ : LineBundle (Torus k)} {i : Fin 2}

structure Apart (V : GaussianMixingBounds.Sheaf k e) (q : V.I → M k) : Prop where
  hi : V.hi.fibre q ≤ univ.sup fun a => (V.H a).1.fibre q ⊓ (V.R.C a).pow _
  lo : V.lo.fibre q ≤ univ.sup fun a => V.lo.fibre q ⊓ (V.R.C a).pow _
  le (j) : (summand V j).1.fibre q ≤ (V.split (j + 1)).1.fibre q

omit [CharZero k] in
theorem general_apart (V : GaussianMixingBounds.Sheaf k e) : ∀ᶠ q in general _, Apart V q := by
  have key {X : (Fam (V.I → M k) L).Sub V.ι} {Y : V.σ → _} (l : X ≤ univ.sup fun a => Y a ⊓ Fam.fixed k V.ι V.I (V.R.C a)) :
      ∀ᶠ q in general _, X.fibre q ≤ univ.sup fun a => (Y a).fibre q ⊓ (V.R.C a).pow _ := by
    filter_upwards [Fam.le_iff.1 l, Fam.fibre_finsetSup univ fun a => Y a ⊓ Fam.fixed k V.ι V.I (V.R.C a),
      eventually_all.2 fun a => (Fam.fibre_inf (Y a) (Fam.fixed k V.ι V.I (V.R.C a))).and (Fam.fibre_const _ ((V.R.C a).pow V.ι))] with q l s e
    exact l.trans (s.trans (Finset.sup_congr rfl fun a _ => (e a).1.trans (congrArg _ (e a).2))).le
  have fixed {X Y : L.Sub Unit} (l : X ≤ Y) : Fam.fixed k V.ι V.I X ≤ Fam.fixed k V.ι V.I Y := Lax.mono _ fun x m => mem_pow.2 fun i => l (mem_pow.1 m i)
  filter_upwards [key (X := V.hi) (Y := fun a => (V.H a).1) (V.hi_eq.ge.trans (Finset.sup_mono_fun fun a _ =>
      le_inf (le_sup_left.trans (V.val_H a).ge) (inf_le_left.trans (fixed inf_le_right)))),
    key (X := V.lo) (Y := fun _ => V.lo) (V.lo_eq.ge.trans (Finset.sup_mono_fun fun a m => le_inf (Finset.sup_le_iff.1 V.lo_eq.le a m)
      (sup_le (inf_le_left.trans (fixed (inf_le_right.trans (V.R.le a)))) (inf_le_left.trans (fixed inf_le_right))))),
    eventually_all.2 fun j => Fam.le_iff.1 (le_sup_left.trans (summand_sup V j).1.le : summand V j ≤ _)] with q using Apart.mk

namespace Scene
variable {S : Scene k e D}

structure Splits.General (h : S.Splits) : Prop where
  pieces : S.General
  summands : h.scene.General
  apart (n m) (w : S.layout.Offset n) (t) : ∀ s ∈ (tors k : Set _) ∪ poles k, Apart (S.seat n m).ω.toSheaf (place (S.seat n m).A (S.seat n m).point (along w t s))

theorem exists_general (W : GaussianMixingBounds.Flats k e) : ∃ (S : Scene k e W.D) (h : S.Splits), h.General := by
  obtain ⟨S, h, g⟩ := exists_scene W (fun X u p => X.General (u ^ 2) (fun a => ShiftEquivariantMap.ofMatrix e.ideal (.of fun i j => X.A i j / u) (whole e a)) p ∧
    ∀ w : Torus k, (∀ j, w j ∈ tors k) → ∀ t, ∀ s ∈ (tors k : Set _) ∪ poles k, Apart X.S (move (X.A.mulVec t) s (place X.A p w))) fun X u =>
      (X.eventually_general _ (by positivity)).and <| general_place X.A (P := fun q => ∀ t, ∀ s ∈ (tors k : Set _) ∪ poles k, Apart X.S (move (X.A.mulVec t) s q)) <|
        eventually_countable_forall.2 fun t => (eventually_countable_ball (countable_tors.union countable_poles)).2 fun s _ =>
          (Morphism.general (by fun_prop) (move_surjective _ s)).eventually (general_apart X.S)
  have eq n m : (.of fun i j => (S.seat n m).A i j / S.unit n) = (S.seat n m).L := by ext; simp [PackedEnsembleMember.A_eq]
  exact ⟨S, h, fun n m => by simpa only [eq, PackedEnsembleMember.General] using (g n m).1.1, fun n m => by simpa only [eq, PackedEnsembleMember.General] using (g n m).2.1,
    fun n m w => by simpa only [place_along] using (g n m).1.2 w (offset_mem w)⟩

variable (S s Q i) in
def width (n) (m : S.M n) (j : ℕ) : ℝ := 2 * (Q i i).re + ((S.seat n m).chern j).2.1 (axis i) / s ^ 2

variable (S s Q i) in
theorem width_mem (n m j) (pos : 0 < s) : (s * S.unit n) ^ 2 * (2 * (Q i i).re) + centringDegree ((S.unit n ^ 2 : ℝ) • (S.seat n m).centre.2).1 (axis i) +
    (S.seat n m).setting.slope j (axis i) - (s * S.unit n) ^ 2 * S.width s Q i n m j ∈ Set.Icc (-16) 0 := by
  have a := centringDegree_add_le (axis i) ((S.unit n ^ 2 : ℝ) • (S.seat n m).centre.2).2
  have b := le_centringDegree_add (axis i) ((S.unit n ^ 2 : ℝ) • (S.seat n m).centre.2).2
  rw [show (axis i 0 : ℝ) ^ 2 + axis i 1 ^ 2 = 1 by fin_cases i <;> simp [axis], mul_one] at b
  convert Set.mem_Icc.2 ⟨b, a⟩ using 1
  rw [PackedEnsembleMember.slope_eq, width]; change _ = _ + (S.unit n ^ 2 : ℝ) * (S.seat n m).centre.2.1 (axis i); field_simp; ring

variable {Λ : S.stages.Limit (hyperfilter ℕ) k K} (scale : S.layout.Scale N s) (q : ξ.HasMatrix Q)
include scale q

theorem General.rk_testSpace_le (h : S.General) : ∃ a : ℕ → ℝ, Tendsto a (hyperfilter ℕ) (𝓝 (rk (S.testSpace N ℓ ξ Λ i))) ∧
    ∀ᶠ n in hyperfilter ℕ, a n ≤ ℓ ^ 2 * S.layout.sum n fun j => S.layout.size n j * max (S.width s Q i n j.1 j.2) 0 := by
  obtain ⟨X, x, v⟩ := (S.isGreatest_testSpace (N := N) (ℓ := ℓ) (ξ := ξ) Λ i).1
  obtain ⟨δ, small, few⟩ := h.exists_stage_fibres_few (axis i)
  refine ⟨_, sub_zero (rk (S.testSpace N ℓ ξ Λ i)) ▸ ((S.limit Λ).tendsto x).sub (small.tendsto 0 (ℓ ^ 2 / s ^ 2)), ?_⟩
  filter_upwards [scale.reach (knots k ℓ), scale.eq, v] with n r eq v
  simp only [Layout.sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub, mul_left_comm (ℓ ^ 2 : ℝ)]
  refine S.layout.sum_mono fun j => ?_
  have pos := scale.pos
  have size : 0 ≤ S.layout.size n j := Chain.rank_nonneg ..
  rw [sub_le_iff_le_add, div_le_iff₀ (by simp)]
  refine ((v j).exc_le_sq_mul (r := Nat.card (S.layout.Offset n) / N n ^ 2 * (S.layout.size n j * (N n ^ 2 * max (S.width s Q i n j.1 j.2) 0) + δ n j)) fun b _ v =>
    (((few n j).2 _ _ (deg_centringLineBundle _ _)).pushed (axis_one i) r (AddSubgroup.inclusion_injective _) v).trans ?_).trans_eq (by rw [eq]; field_simp; ring)
  rw [mul_max_of_nonneg (S.width ..) 0 (sq_nonneg _), mul_zero, deg_slice q]
  gcongr _ * (_ * max ?_ _ + _)
  rw [eq, Int.cast_mul, Int.cast_ofNat]; linarith [(S.width_mem s Q i n j.1 j.2 pos).2]

variable (ℓ i) in
theorem General.exists_steps (h : S.General) : ∃ (X : ∀ n m, (S.seat n m).Sub (Mesh k ℓ)) (Y : S.layout.Family (Mesh k ℓ)) (P : _) (a : ℕ → ℝ),
    (∀ n m, ((S.seat n m).setting.fibres (S.seat n m).point 0 (S.seat n m).chain.n 1).Has (On S.base ⊓ (S.seat n m).ω.vars.SubsheafClass) (·.2) (X n m)) ∧
    (∀ᶠ n in hyperfilter ℕ, ∀ m, ((S.seat n m).setting.fibres (S.seat n m).point 0 (S.seat n m).chain.n (S.seat n m).outer).Rows i (N n) ξ (X n m)) ∧
    (∀ n j, Y n j ≤ X n j.1 ⊓ S.layout.top n j ⊔ S.layout.bot n j) ∧ (S.limit Λ).To Y P ∧ P ≤ S.testSpace N ℓ ξ Λ i ∧ Tendsto a (hyperfilter ℕ) (𝓝 (rk P)) ∧
    ∀ᶠ n in hyperfilter ℕ, ℓ ^ 2 * S.layout.sum n (fun j => S.layout.size n j * min (S.width s Q i n j.1 j.2) (ℓ ^ 2)) ≤ a n := by
  classical
  obtain ⟨θ, loss⟩ := S.exists_loss (singleton (axis i))
  obtain ⟨ε, tiny⟩ := S.exists_tiny
  choose! U mono v large using fun n m (r : Reach (S.unit n * S.unit n) (N n) (knots k ℓ)) =>
    ((h n m).graded (axis i) (θ n) (ε n)).rows (twist := (S.seat n m).outer) r q (deg_centringLineBundle _ _)
  let F n m j := (S.seat n m).setting.fibres (S.seat n m).point 0 j 1
  let X n m j := if Reach (S.unit n * S.unit n) (N n) (knots k ℓ) then U n m j else (F n m j).bot (·.2)
  have step n m {a b} (l : a ≤ b) : (F n m a).top (fun p : Mesh k ℓ × S.layout.Offset n => p.2) ≤ (F n m b).top (·.2) :=
    fun x y => Lin.Sub.mem_pi.2 fun p => ((S.seat n m).fair p.2).mono l (Lin.Sub.mem_pi.1 y p)
  have mem n m j : (On S.base ⊓ (S.seat n m).ω.vars.SubsheafClass) ((F n m j).top fun p : Mesh k ℓ × S.layout.Offset n => p.2) :=
    Class.pi _ fun p => ⟨((S.seat n m).fair p.2).on j, (((S.seat n m).fair p.2).fin j 0).1⟩
  have has n m j : (F n m j).Has (On S.base ⊓ (S.seat n m).ω.vars.SubsheafClass) (·.2) (X n m j) := by
    unfold X; split
    exacts [(v n m ‹_› j).1, ⟨mem n m 0, le_rfl, step n m j.zero_le⟩]
  obtain ⟨P, p⟩ := (S.limit Λ).exists_lim (X := fun n j => X n j.1 (j.2 + 1) ⊔ S.layout.bot n j) fun n j =>
    ⟨Class.sup _ (has ..).1 (mem n j.1 j.2), le_sup_right, sup_le (has ..).3 (step n j.1 (Nat.le_succ _))⟩
  have zero := ((((loss (axis i) (by simp)).const 1000).add tiny).add ((S.tends_size.mul S.tendsto_inv).const 16)).const (ℓ ^ 2 / s ^ 2)
  have lim := ((S.limit Λ).tendsto p).add zero
  simp only [zero_mul, mul_zero, add_zero] at lim
  refine ⟨fun n m => X n m (S.seat n m).chain.n, _, P, _, fun _ _ => has .., (scale.reach (knots k ℓ)).mono fun n r m => by simpa only [X, r, ite_true] using! (v n m r _).2,
    fun n j => sup_le_sup_right (le_inf ?_ (has ..).3) _, p, (S.isGreatest_testSpace Λ i).2 ⟨_, p, (scale.reach (knots k ℓ)).mono fun n r j => ?_⟩, lim, ?_⟩
  · simp only [X]; split
    exacts [mono n j.1 ‹_› j.2.2, le_rfl]
  · exact .sup ((v n j.1 r (j.2 + 1)).2.linear 1 (fun w t s m x => ⟨@(h n j.1).mono w (offset_mem w) t s m _ _ (Nat.zero_le _) x, id⟩)
      fun y m => ⟨y, by simpa only [X, r, ite_true] using m, fun _ => rfl⟩) (S.outer.fibres n j).rows_lo
  filter_upwards [scale.reach (knots k ℓ), scale.eq] with n r eq
  have pos := scale.pos
  rw [S.sum_pieces n fun m j => (S.seat n m).chain.rank j * min (S.width s Q i n m j) (ℓ ^ 2)]
  have drop {κ : Type} [Finite κ] (X Y : L.Sub κ) : exc (X ⊔ Y) Y = exc X Y := by simp [exc]
  simp only [drop]
  erw [S.sum_pieces n fun m j => exc (X n m (j + 1)) ((F n m j).top (·.2)) / Nat.card (S.layout.Offset n)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [mul_left_comm, ← mul_add, ← Finset.sum_div]
  gcongr _ * ?_
  simp only [X, r, ite_true]
  refine le_trans ?_ (add_le_add_left (div_le_div_of_nonneg_right (large n m r) (by simp)) _)
  have low j : (s * S.unit n) ^ 2 * min (S.width s Q i n m j) (ℓ ^ 2) - 16 ≤ min ((s * S.unit n) ^ 2 * (2 * (Q i i).re) +
      centringDegree ((S.unit n ^ 2 : ℝ) • (S.seat n m).centre.2).1 (axis i) + (S.seat n m).setting.slope j (axis i)) (ℓ ^ 2 * (s * S.unit n) ^ 2) :=
    le_min (by grw [min_le_left]; linarith [(S.width_mem s Q i n m j pos).1]) (by grw [min_le_right]; linarith)
  rw [eq]
  have total := Finset.sum_le_sum (s := range (S.seat n m).chain.n) fun j _ => mul_le_mul_of_nonneg_left (low j) ((S.seat n m).chain.rank_nonneg j)
  refine le_trans ?_ (add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right total _) (by positivity)) (by positivity)) (by simp)) _)
  simp only [mul_sub (Chain.rank ..), Finset.sum_sub_distrib, mul_left_comm (Chain.rank ..), ← Finset.mul_sum, ← Finset.sum_mul, Chain.sum_rank, Setting.size]
  have : (Nat.card (S.layout.Offset n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  apply le_of_eq; field_simp; ring

theorem Splits.General.excess_testSpace_grading_le {h : S.Splits} (g : h.General) {Λ₀ : h.scene.stages.Limit (hyperfilter ℕ) k K₀} {gr : Lax K₀ K}
    (grades : ∀ {X : h.scene.stages.Family (Mesh k ℓ)} {Y}, Λ₀.To X Y → Λ.To (h.degeneration.gr X) (gr Y))
    (tail : ∀ᶠ n in hyperfilter ℕ, S.layout.sum n (fun j => S.layout.size n j * (max (S.width s Q i n j.1 j.2) 0 - min (S.width s Q i n j.1 j.2) (ℓ ^ 2))) ≤ T) :
    exc (S.testSpace N ℓ ξ Λ i) (gr (h.scene.testSpace N ℓ ξ Λ₀ i)) ≤ ℓ ^ 2 * T := by
  classical
  obtain ⟨a, lim, high⟩ := g.pieces.rk_testSpace_le (ℓ := ℓ) (Λ := Λ) (i := i) scale q
  obtain ⟨X, Y, P, b, has, v, le, p, tested, lim', low⟩ := g.pieces.exists_steps (Λ := Λ) ℓ i scale q
  refine (excess_mono₃ le_rfl (?_ : P ≤ _)).trans ((excess_of_ge₂ tested).trans_le (le_of_tendsto (lim.sub lim') ?_))
  swap
  · filter_upwards [high, low, tail] with n high low tail
    grw [← tail, high, ← low]; simp only [Layout.sum, mul_sub, Finset.sum_sub_distrib, le_rfl]
  choose π proj using fun n m => exists_projects k (S.seat n m).ω.R.direct
  have first n m : ((S.seat n m).chain 0).1 = (S.seat n m).ω.lo := by
    rw [Chain.bot]; exact (S.seat n m).ω.sheaf.val_bot
  have last n m : ((S.seat n m).chain (S.seat n m).chain.n).1 = (S.seat n m).ω.hi := by rw [(S.seat n m).chain.eq_top le_rfl]; rfl
  have parts n m {x} (mem : x ∈ X n m) p := (proj n m).mem_and_sum (fun i => x (p, i))
    ((along_zero (ω := p.2.1) (t := 0) ▸ g.apart n m p.2 0 0 (.inl (zero_mem _))).hi (last n m ▸ Lin.Sub.mem_pi.1 ((has n m).3 mem) p))
  let U n m a := component (S.seat n m).ω.R.C a (X n m)
  have mem n m a : (On S.base ⊓ (S.seat n m).ω.vars.SubsheafClass) (U n m a) :=
    have c b : (On S.base ⊓ (S.seat n m).ω.vars.SubsheafClass) ((S.seat n m).ω.R.C b) := ⟨(S.seat n m).on_C b, Vars.sh_of_coef ((S.seat n m).ω.R.coef b)⟩
    Class.inf _ (Class.sup _ (has n m).1 (Class.finsetSup _ fun b _ => Class.pow _ (c b))) (Class.pow _ (c a))
  have inside n m a : U n m a ≤ pi fun p => ((S.seat n m).ω.H a).1.fibre (place (S.seat n m).A (S.seat n m).point p.2) := fun y u =>
    let ⟨x, u, e⟩ := (proj n m).exists_eq u; Lin.Sub.mem_pi.2 fun p => by simpa only [e] using! ((parts n m u p).1 a).1
  obtain ⟨P₀, p₀⟩ := (h.scene.limit Λ₀).exists_lim (X := fun n j => U n j.1 ((Fintype.equivFin _).symm j.2) ⊔ h.scene.layout.bot n j) fun n j =>
    ⟨Class.sup _ (mem ..) (Class.pi _ fun _ => (h.scene.sub ..).1), le_sup_right,
      sup_le (fun x u => Lin.Sub.mem_pi.2 fun p => (le_sup_left.trans ((h.seat n j.1).parted j.2 p.2).sup.le) (Lin.Sub.mem_pi.1 (inside _ _ _ u) p))
        fun x u => Lin.Sub.mem_pi.2 fun p => (h.scene.sub ..).2 (Lin.Sub.mem_pi.1 u p)⟩
  refine le_trans (p.2.le (grades p₀.2) fun n j => ?_) (gr.mono ((h.scene.isGreatest_testSpace Λ₀ i).2 ⟨_, p₀, v.mono fun n v j => ?_⟩))
  swap
  · refine .sup ((v j.1).linear (π n j.1 _) (fun w t s mem x => ?_) fun _ => (proj n j.1).exists_eq) (h.scene.outer.fibres n j).rows_lo
    have apart := g.apart n j.1 w t s mem
    refine ⟨fun u => (g.summands n j.1).mono w (offset_mem w) t s mem (Nat.zero_le _) ?_,
      fun u => apart.le j.2 (((proj n j.1).mem_and_sum x (apart.hi (last n j.1 ▸ u))).1 _).1⟩
    simpa only [Chain.bot, (S.seat n j.1).ω.sheaf.val_bot] using!
      (((proj n j.1).mem_and_sum x (apart.lo (first n j.1 ▸ u))).1 _).1
  have on : On S.base (S.layout.top (F := Mesh k ℓ) n j) := Class.pi _ fun p => ((S.seat n j.1).fair p.2).on _
  refine (PackedEnsembleMember.packed_mono (le n j)).trans ?_
  rw [PackedEnsembleMember.packed_sup (Class.inf _ (has n j.1).1.1 on) (S.on_bot n j), PackedEnsembleMember.packed_inf, S.packed_bot]
  refine sup_le_sup_right (inf_le_inf (le_sup_of_le_left ?_) (PackedEnsembleMember.packed_step ..).le) _
  have whole : X n j.1 ≤ univ.sup (U n j.1) := fun x u => by
    have total (p : _ × _) := (parts n j.1 u p.1).2 p.2
    convert sum_mem fun a m => Finset.le_sup (f := U n j.1) m
      (Projects.mem_component (π := π n j.1) u (fun a => mem_pow.2 fun p => mem_pow.1 ((parts n j.1 u p.1).1 a).2 p.2) total)
    ext p; simp [total]
  refine (PackedEnsembleMember.packed_mono whole).trans (Finset.sup_induction (p := fun X : (S.seat n j.1).Sub (Mesh k ℓ) => On S.base X ∧ (S.seat n j.1).packed X ≤ _)
    ⟨Class.bot _, (rk_eq_zero.1 (by simp [PackedEnsembleMember.rk_packed])).trans_le bot_le⟩
    (fun _ a _ b => ⟨Class.sup _ a.1 b.1, (PackedEnsembleMember.packed_sup a.1 b.1).trans_le (sup_le a.2 b.2)⟩) fun a _ => ⟨(mem ..).1, ?_⟩).2
  obtain ⟨l, rfl⟩ := (Fintype.equivFin _).symm.surjective a
  exact Finset.le_sup_of_le (b := ⟨j.1, l⟩) (by simp) (le_inf (PackedEnsembleMember.packed_mono le_sup_left)
    ((PackedEnsembleMember.packed_mono (inside _ _ _)).trans ((S.seat n j.1).packed_pi fun w => (summand _ l).1.fibre (place _ _ w)).le))

end Scene
end GaussianFoundations.Points.Construction.Transport
