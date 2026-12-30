import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.DeepFormulas
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FibreData
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ReadingHeights

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [m.AtLeastTwo] [F : Fence W]
  {D : Divisor (m + 1)} {X : Region L} {c : Fin 2 → Rim} {g : Geometry X.A c} {s : ℕ → SmallCircleFamily g} {w w' B θ : ℝ}
open ValuedField
open Lin.Sub (inter le_inter_iff)

def Geometry.heights (g : Geometry A c) (lo hi : Fin 2 → ℝ) (p : Fin 2 × Bool) : ℝ := cond p.2 (g.H.mulVec hi p.1 + lo p.1) (g.H.mulVec hi p.1)

@[simp] theorem Geometry.hi_heights (g : Geometry A c) (lo hi) : g.hi (g.heights lo hi) = hi := by
  simp only [Geometry.hi, heights, cond, Matrix.mulVec_mulVec, mul_eq_one_comm.1 g.inverse.1, Matrix.one_mulVec]

@[simp] theorem Geometry.lo_heights (g : Geometry A c) (lo hi) : Geometry.lo (g.heights lo hi) = lo := by ext; simp [Geometry.lo, heights]

namespace Spiked
variable (P : Spiked X s w) (pole : D ∈ poles W)

include pole in
theorem fill {u x : Fin 2 × Bool → ℝ} {δ : Fin 2 → ℝ} {η : ℝ} (e : 0 < η) (h : ∀ k, δ k ∈ Ioo 0 w ∧ δ k < D.deg k) (k : ∀ p, x p ∈ Ioo 0 w ∧ x p < g.mass u p) :
    ∃ S, P.Within W D 0 S ∧ (∀ p, Deep (u p) (P.π p * P.lim S) ∧ P.unit * ((δ 0 * δ 1) ^ m * x p) ≤ (P.π p * P.lim S).count (u p + 3 * η)) ∧
      P.unit * ((δ 0 * δ 1) ^ m * ∑ p, x p) ≤ (P.lim S).count (‖u‖ + 3 * η) := by
  have M (k) : (0 : ℝ) < (s k).M := Nat.cast_pos.2 (s k).pos
  let kind (k) : Rim → Fin 2 × Bool := (Function.uncurry (s k).rim).extend Prod.fst default
  have eq (k p j) : kind k ((s k).rim p j) = p := (s k).smallCircle_injective.extend_apply _ _ (p, j)
  obtain ⟨S, within, H⟩ := P.exists_fill pole (β := (s · |>.charge u)) (b := fun _ => ∑ i, g.hi u i * g.const i) (u := fun k => u ∘ kind k)
    (d' := fun k => Sum.elim δ fun c => x (kind k c) / (s k).M) (fun n c l => ((s n).charge_support u l.ne).resolve_left fun i => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 i
      exact l.not_gt ((div_pos ((k _).1.1.trans (k _).2) (M n)).trans_eq ((s n).mass_smallCircle_eq_div u a.1 a.2).symm))
    (fun n => Sum.rec (h · |>.1) fun _ => ⟨div_pos (k _).1.1 (M n), div_lt_div_of_pos_right (k _).1.2 (M n)⟩) (fun _ j => (h j).2)
    (fun n => Finset.forall_mem_map.2 fun ⟨p, j⟩ _ => by simpa [eq, SmallCircleFamily.mass_smallCircle_eq_div] using div_lt_div_of_pos_right (k p).2 (M n))
    (fun n => Finset.forall_mem_map.2 fun ⟨p, j⟩ _ y h => ((s n).weight_on_smallCircle u (i := p.1) (p := p.2) (j := j) h).trans (by simp [eq])) e
    ((SmallCircleFamily.eventually_abs_weight_le_near_edges u e).mono fun _ h n y i => (abs_le.1 (h (s n) y i)).1)
  refine ⟨S, within, fun p => ⟨(H _ _).1 fun n => Finset.forall_mem_map.2 fun j _ => by erw [Function.comp_apply, eq n p j], (H _ _).2 (fun n => Finset.forall_mem_map.2 fun j _ => by erw [Function.comp_apply, eq n p j]) _ fun n => ?_⟩,
    ((H (fun _ => univ) ‖u‖).2 (fun _ _ _ => (le_abs_self _).trans (norm_le_pi_norm u _)) _ fun n => ?_).trans ((deep_lim _ (.of_forall (P.deep_part _))).count_mul_left _ (by simp))⟩
  all_goals have := M n; rw [SmallCircleFamily.smallCircles, Finset.sum_map, Fintype.sum_prod_type (α₂ := Fin _)]
  · classical
    change _ ≤ ∑ a, ∑ j, ((s n).kind p : Set Rim).indicator _ ((s n).rim a j)
    simp [indicator, Rim.volume, eq]; field_simp; rfl
  · rw [Finset.mul_sum]; gcongr; simp [Rim.volume, eq]; field_simp; rfl

theorem full (pos : 0 < w) : P.Full := by
  obtain ⟨N, big⟩ := exists_nat_gt w
  have rank : P.total.rank = P.unit * ((w * w) ^ m * (4 * w)) := by
    obtain ⟨R, -, a, b⟩ := P.apart
    have := Finset.sum_congr (s₁ := .univ) rfl fun j _ => P.rank 0 j
    simp only [fun j => (b 0 j).rank_mul a disjoint_compl_left, ← Finset.sum_mul, P.sum_rank, one_mul, ← Finset.mul_sum] at this
    rw [this, (P.list 0).sum_share (·.volume m _)]; have := (s 0).pos; simp [SmallCircleFamily.smallCircles, Rim.volume, FineListLimitData.unit]; field_simp; simp
  refine ⟨N, ‖g.heights (fun _ => w) fun _ => w + w‖ + 3 * 1, fun ε e => ?_⟩
  obtain ⟨x, i, l⟩ := (Eventually.and (Ioo_mem_nhdsLT pos) ((show Continuous fun w => P.unit * ((w * w) ^ m * (4 * w)) + ε by
    fun_prop).continuousWithinAt.eventually_const_le (lt_add_of_pos_right _ e))).exists
  exact (P.fill (u := g.heights (fun _ => w) fun _ => w + w) (x := fun _ => x) (δ := fun _ => x) (border_smul_mem N) one_pos (fun _ => ⟨i, by simp; nlinarith [i.2, m.cast_nonneg (α := ℝ)]⟩)
    fun p => ⟨i, by simpa [Geometry.mass] using i.2⟩).imp fun S h => ⟨h.1, by grw [← h.2.2, rank, l]; simp⟩

variable (deg : ∀ k, D.deg k < w)
include deg

theorem le_rk_fib (β : BaseWeightSlopes w') (l : w' < w) (p) : P.unit * (β.hi p - β.lo p) * D.volume ≤ rk (fib (P.window pole p (g.heights β.lo β.hi))) := by
  obtain no | ample := em' D.Ample
  · simpa [Divisor.volume_eq_zero no] using rk_nonneg _
  refine le_of_tendsto_of_tendsto (((show Continuous fun η => P.unit * (((D.deg 0 - η) * (D.deg 1 - η)) ^ m * (β.hi p - β.lo p - 3 * η)) by fun_prop).tendsto' 0 _
    (by simp [Divisor.volume, (ample _).le]; ring)).mono_left nhdsWithin_le_nhds) (lead_zero (P.window pole p (g.heights β.lo β.hi)) ▸ tendsto_rk_lead _ 0) ?_
  filter_upwards [eventually_all.2 fun k => Ioo_mem_nhdsGT (ample k), eventually_all.2 fun i => Ioo_mem_nhdsGT (div_pos (sub_pos.2 (β.mem i).2.1) three_pos)] with η a b
  have := (a 0).1
  obtain ⟨S, within, h, -⟩ := P.fill pole (u := g.heights (β.lo · + 2 * η) β.hi) (x := fun p => cond p.2 η (β.hi p.1 - β.lo p.1 - 3 * η)) (δ := (D.deg · - η)) (η := η / 3)
    (by positivity) (fun k => by have := (a k).2; grind) fun ⟨i, q⟩ => by have := (b i).2; have := β.mem i; cases q <;> simp [Geometry.mass] <;> grind
  refine (h (p, false)).2.trans (rk_mono ?_)
  rw [window, lead_twist, lattice_mul]
  exact lead_mono (by simp only [Geometry.heights, cond]; linarith) (act_mono _ ((P.le_above pole).2 ⟨P.le_frame pole within, fun ⟨i, q⟩ => (h _).1.mono (by
    cases q <;> simp [Geometry.heights, this.le])⟩))

theorem window_eq_bot (β : BaseWeightSlopes w') (l : w' < w) (thick : ∀ q, g.mass (g.heights β.lo β.hi) q < w) (p) (no : ¬D.Ample) : P.window pole p (g.heights β.lo β.hi) = ⊥ := by
  have b := P.window_le pole p (g.heights β.lo β.hi)
  refine le_bot_iff.1 (le_of_forall_le_sup_ball fun θ => le_sup_of_le_right (le_trans (le_of_len (within_ball b _) ?_) (ball_le_ball (le_max_left θ 1))))
  simpa [Divisor.volume_eq_zero no] using P.len_window pole deg (by linarith [β.mem p]) (p := p) (θ := max θ 1) {g.heights β.lo β.hi} id (by simp [thick]) (β.mem p).2.1.le (by simp)

theorem isOver (β : BaseWeightSlopes w') (l : w' < w) (thick : ∀ q, g.mass (g.heights β.lo β.hi) q < w) {p} (z : β.lo p = 0) :
    P.Over (s · |>.kind (p, false)) (pw (c p).depth / 2) W D (β.hi p) (P.window pole p (g.heights β.lo β.hi)) := ⟨pole, by simpa [z] using P.le_rk_fib pole deg β l p,
    fun h => P.move_window pole h .., fun Q => by
  obtain no | ample := em' D.Ample
  · exact ⟨0, by simp [P.window_eq_bot pole deg β l thick p no], .of_forall fun _ => ⟨by simp, fun _ _ => ⟨.zero, .zero⟩⟩⟩
  obtain ⟨S, top, within, sharp, obeys⟩ := P.exists_sharp pole pole le_rfl (fun k => (ample k).le) deg Q (finite_singleton (g.heights β.lo β.hi)) (by simp [thick])
  obtain ⟨v, d, e, le⟩ := P.exists_multiple pole top (obeys _ rfl)
    (R := fun i v => (op v • S i).IsBoundedByPow univ (g.core W (Q i)) fun z => pw (low z D + (s i.1).weight (g.heights β.lo β.hi) z.base))
  obtain ⟨x, y⟩ := profile within sharp pole d le p (-g.heights β.lo β.hi (p, false))
  refine ⟨_, y.trans (by rw [e]; rfl), ?_⟩
  filter_upwards [x.sharp 0, le] with i ⟨cut, sec⟩ le
  refine ⟨cut, fun r k => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, (s i.1).rim (p, false) j = r := (Finset.mem_map.1 k).imp fun _ => And.right
  intro Y
  have lt {z} (h : z ∈ Y) := h.2.trans_lt (half_lt_self (negPower_pos _))
  have sub : Y ⊆ g.core W (Q i) := fun _ h => ⟨h.1, ((s i.1).near (lt h)).1⟩
  exact ⟨sec.mono sub (by simp), (le.onto sub).shift (.power _) fun y h => by simp [(s i.1).weight_disc _ (lt h), Geometry.mass, z]; linarith⟩⟩

end Spiked

open Classical in
variable (W) in
def cutoff : Divisor (m + 1) →+ Divisor (m + 1) := Finsupp.filterAddHom fun l => (l.side, l.form) ∈ W

omit F [m.AtLeastTwo] in
variable (W) in
theorem cutoff_mem (D) : cutoff W D ∈ poles W := by classical exact fun _ h => (Finset.mem_filter.1 h).2

omit F [m.AtLeastTwo] in
theorem cutoff_eq (h : D ∈ poles W) : cutoff W D = D := by classical exact (Finsupp.filter_eq_self_iff ..).2 fun _ k => h (Finsupp.mem_support_iff.2 k)

namespace FineListLimitData
variable {V : ℕ → Finset Rim} {d : ℕ → Leaf.Side → ℝ} (P : FineListLimitData X V d) (full : P.Full)

def value : X.B →+* Bop P.pow.K := (P.exists_value full).choose
@[simp] theorem value_incl (a) : P.value full (X.incl a) = P.values a := (P.exists_value full).choose_spec a

theorem commute_value (s b) : Commute (limitBoundedOperator P.pow (P.part s)) (P.value full b) := by
  obtain ⟨u, i, q, -, e⟩ := Region.isFrac_top b
  refine ((Region.isUnit_incl i).map (P.value full)).mul_left_injective (show _ * _ * _ = _ * _ * _ from ?_)
  rw [mul_assoc, ← map_mul, e, value_incl, P.commute_part, mul_assoc, value_incl, P.commute_part, ← mul_assoc, ← P.value_incl full u, ← map_mul, e, value_incl]

theorem keeps {M : Divisor (m + 1) → P.pow.K.Mod Unit} (b : ∀ D, M D ≤ ball 0)
    (h : ∀ {D D' E} {a : X.forms}, X.AnnulusValuationGe a.1 (low ·.2 E) → E ∈ poles (coords m) → E + D ≤ D' → (Bop.val (P.values a)).act (M D) ≤ M D') :
    X.ring.Keeps (P.value full) M := by
  intro D D' a k
  obtain rfl | ⟨E, pole, l, u, i, q, j, e⟩ := Region.exists_toric k; · simp
  have unit := (Region.isUnit_incl i).map (P.value full)
  rw [value_incl] at unit
  have le := h (D := D) (i.2.1.mono fun _ => by simp) (zero_mem _) (zero_add D).le
  have := b D
  have onto : M D ≤ (Bop.val (P.values u)).act (M D) := le_of_forall_le_sup_ball fun θ => le_of_len (by within) (by
    have x := len_act (a := Bop.val (P.values u)) (Function.LeftInverse.injective (g := Bop.val unit.unit⁻¹.1) fun x => congr(Bop.val $unit.val_inv_mul x)) (M D) (ball θ)
    rw [show (Bop.val (P.values u)).act (ball θ) = ball θ by simpa [Bop.lattice, ← act_twist] using congrArg (twist θ ·) (P.lattice_values full i)] at x
    linarith [len_eq_of_le_left le (ball θ)])
  refine (act_mono _ onto).trans (le_trans (le_of_eq ?_) (h j.2 pole (le_sub_iff_add_le.1 l)))
  simp [← P.value_incl full q, ← e]

end FineListLimitData

namespace Spiked
variable (P : Spiked X s w) (pos : 0 < w) (W w')

def reading : AnnulusSectionReading X.ring g.H w' where
  K := P.pow.K
  value := P.value (P.full pos)
  value_power t := (P.value_incl ..).trans ((congrArg _ (funext fun i => by simp [FineListLimitData.diag, Region.const, Stage.mix_const, P.sum_block])).trans (lim_power P.pow t))
  π i := P.π (i, false)
  commute _ := P.commute_value _ _
  T β D := P.above (cutoff_mem W D) (g.heights β.lo β.hi)
  bounded _ _ := P.above_bounded ..
  keeps β := P.keeps _ (fun _ => inf_le_left.trans (P.frame_le _)) fun {D D' E a} h e l => by
    have e' := e
    replace e := poles_mono F.subset e
    refine le_inf ((act_mono _ inf_le_left).trans (P.act_frame h e _ _ ?_)) (le_inter_iff.2 fun p => act_le_iff.1 ?_)
    · classical rw [← cutoff_eq e, ← map_add]; exact fun x => by simp only [cutoff, Finsupp.filterAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.filter_apply]; split; exacts [l x, le_rfl]
    rw [← ValuedField.act_mul, ← map_mul, π, P.commute_part, map_mul, ValuedField.act_mul]
    refine (act_mono _ (act_le_iff.2 (le_inter_iff.1 (inf_le_right : P.above (cutoff_mem W D) (g.heights β.lo β.hi) ≤ _) p))).trans ?_
    simpa [Bop.lattice, ← act_twist] using (twist _).mono (Bop.deep_iff.1 (P.deep_values h fun _ i => (low_eq_zero i.2 e').ge))

variable {W w'} in
theorem cut_eq {β γ : BaseWeightSlopes w'} {t} (p : 0 ≤ t) (a : g.H.mulVec γ.hi = g.H.mulVec β.hi + t) (b : γ.lo = β.lo - t) :
    (P.reading W w' pos).cut β t = (P.reading W w' pos).T γ := funext fun D => eq_of_forall_le_iff fun M : P.pow.K.Mod Unit => by
  change M ≤ P.above _ _ ⊓ (inter fun i => (Bop.val (P.π (i, false))).submodulePreimage _) ↔ M ≤ P.above _ _
  simp only [above, le_inf_iff, le_inter_iff, Prod.forall, Bool.forall_bool, Geometry.heights, cond, a, b, Pi.add_apply, Pi.sub_apply, add_add_sub_cancel]
  exact ⟨fun h => ⟨h.1.1, fun i => ⟨h.2 i, (h.1.2 i).2⟩⟩, fun h => ⟨⟨h.1, fun i =>
    ⟨act_le_iff.1 ((act_le_iff.2 (h.2 i).1).trans (ball_le_ball (le_add_of_nonneg_right (p i)))), (h.2 i).2⟩⟩, fun i => (h.2 i).1⟩⟩

end Spiked
end SteinbergForms.Filling.Stokes
