import Gln.GaussianModel.RankTwo.Heights.Sizes.FunctionField
import Gln.GaussianModel.RankTwo.Heights.Sizes.MeanHeight
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry
import Gln.GaussianModel.RankTwo.Points.Values.CountableTests
import Gln.GaussianModel.RankTwo.Points.RandomPoints.LiouvilleInequality.SmallPoints

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Square Filter Topology Real
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {Θ : Integers.Theta L} {I : Type} {𝒰 : Ultrafilter I} {t : I → LogLeg} (Y : Coordinate W) (σ : SmallNumbers W)

def onSide (i : Fin 2) (m : Member) : Member := ![m, m.mirror] i

@[simp] theorem onSide_g (i m) : (onSide i m).g = m.g := by fin_cases i <;> rfl

@[simp] theorem sizeIn_onSide (i m) : (onSide i m).sizeIn 0 = m.sizeIn i := by
  fin_cases i <;> simp [onSide, Member.sizeIn, Member.skew, log_div, (m.pos _).ne', abs_sub_comm]

def atDir (y : LogLeg) (z : G × Qbar) : Member → L.Sub Unit := Y.member ⟨z.1, .exp y, 1, z.2⟩

theorem atDir_add (x y z m) : atDir Y (LogLeg.ofMain x + y) z m = atDir Y y z (m * ratio x) := by
  simp [atDir, Rules.member, Member.problem, ratio, Leg.exp_add, mul_assoc]

instance (y : I → LogLeg) (z : I → G × Qbar) (m) : HasLim fun n => atDir Y (y n) (z n) m := .of_on Y.countable fun _ => Y.on _

theorem tendsto_rk_block {α β κ : Type} [Finite α] [Finite κ] (A : I → β → L.Sub Unit) [∀ x, HasLim (A · x)] (p : α → _) (x) (f : Mat _ κ)
    (B : β → (FieldUltrapower 𝒰 L).Sub Unit) (e : ∀ x, ulim 𝒰 (A · x) = B x) : Tendsto (fun n => rk ((blockOf (A n) p x).map f)) 𝒰 (𝓝 (rk ((blockOf B p x).map f))) := by
  simpa only [e, ultralimit_map₂, ultralimit_sigma, ultralimit_perm] using tendsto_rk_ultralimit (K := fun _ => L) 𝒰 fun n => (Lin.Sub.sigma fun a => perm (p a) (A n (x a))).map f

theorem eventually_dist_atDir (m) {ε : ℝ} (e : 0 < ε) : ∀ᶠ u in 𝓝 m, ∀ P, dist (Y.member P u) (Y.member P m) ≤ ε := by
  have c : Continuous fun u => Y.C * (u * m⁻¹).move := by
    have c : Continuous fun u : Member => (u.g, u.leg) := continuous_induced_dom
    have k i := (((continuous_apply i).comp c.snd).mul_const (m.leg i)⁻¹).norm'
    exact ((Lattices.continuous_move.comp (c.fst.mul_const m.g⁻¹)).add ((k 0).add (k 1))).const_mul _
  filter_upwards [(c.tendsto m).eventually_le_const (u := ε ^ 2) (by simp [Member.move]; positivity)] with u h P
  have a := Lattices.move_nonneg (u * m⁻¹).g
  have b i := norm_nonneg' ((u * m⁻¹).leg i)
  have := Y.dist_near (.close (P := m.problem P) (v := (u * m⁻¹).g) (h := (u * m⁻¹).move) (a := (u * m⁻¹).leg 0) (b := (u * m⁻¹).leg 1)
    (by unfold Member.move; linarith [b 1]) (by unfold Member.move; linarith [b 0]) (by unfold Member.move; linarith [b 0, b 1]))
  refine (abs_le_of_sq_le_sq' (le_trans (this.trans_eq' ?_) h) e.le).2
  simp [dist_comm, atDir, Rules.member, Member.problem, Problem.scale, Problem.translate, mul_assoc]

theorem exists_mean_ht_le : ∃ C ≥ 0, ∀ m x, ∀ᶠ P : ℕ in atTop, ∀ y : LogLeg, y.1 - x - log P ∈ Set.Ioc 0 2 →
    (σ.points P fun z => ht (atDir Y y z m)) ≤ C * size m.g * m.sizeIn 0 * (1 + |x|) * exp y.1 := by
  obtain ⟨C, p, h⟩ := RandomLegLoss.exists_mean_ht_le σ Y.toRules
  refine ⟨C, p.le, fun m x => ?_⟩
  filter_upwards [h (m * ratio (x, 0)), eventually_gt_atTop 0] with P h o y k
  have a : (P : ℝ) ≤ exp (y.1 - x) := (log_le_iff_le_exp (mod_cast o)).1 (sub_nonneg.1 k.1.le)
  have b : RandomLegLoss.legSize 0 (m * ratio (x, 0)) ≤ m.sizeIn 0 * (exp x * (1 + |x|)) * size m.g := by
    convert! mul_le_mul_of_nonneg_right (m.sizeIn_mul_le (ratio (x, 0)) 0) (size_pos (m * ratio (x, 0)).g).le using 3 <;> simp [Member.sizeIn, Member.skew]
  have := m.sizeIn_pos 0; have := size_pos m.g
  refine le_trans (Weight.congr _ fun z => ?_).le ((h (y - (x, 0) - (log P, 0)) (Set.Ioc_subset_Icc_self k)).trans ?_)
  · rw [Leg.real, ← Leg.exp_add, ← atDir, ← atDir_add, sub_add_cancel]; exact congrArg (ht <| atDir Y · z m) (add_sub_cancel ..).symm
  grw [b, a, exp_sub]; exact le_of_eq (by field)

theorem exists_orderLaw : ∃ ν : Weight ℤ, ν.IsMean ∧ (∀ k, 0 < ν.prob {k}) ∧ ∃ C ≥ 0, ∀ f c, Bdd f → (∀ k : ℤ, f k ≤ c * (1 + |-k * log 2|)) → ν f ≤ C * c := by
  obtain ⟨q, pos, a, h, -⟩ := posSumOfEncodable one_pos ℤ
  let p (k : ℤ) := q k / (1 + |-k * log 2|)
  have o k : 0 < p k := div_pos (pos k) (by positivity)
  have s {f} : Bdd f → Summable fun k => p k * f k := fun ⟨C, b⟩ => (h.summable.mul_right C).of_norm_bounded fun k => by
    rw [norm_mul, norm_of_nonneg (o k).le]; exact mul_le_mul (div_le_self (pos k).le (le_add_of_nonneg_right (abs_nonneg _))) (b k) (norm_nonneg _) (pos k).le
  obtain ⟨w, e⟩ := Weight.exists_extension (fun f => (HasSum (fun k => p k * f k) ·)) (s (.const 1)).hasSum (fun a b => by simpa [mul_add] using a.add b)
    (fun c a => by simpa [mul_left_comm] using a.mul_left c) (by intro f a; intros; exact HasSum.nonneg (fun k => mul_nonneg (o k).le (‹∀ k, 0 ≤ f k› k)) ‹_›)
  have atom k : 0 < w.prob {k} := by rw [Weight.prob, e (Set.indicator {k} fun _ => 1) _ (hasSum_single k fun _ n => by simp [n])]; simpa using o k
  have m := (atom 0).trans_le (w.prob_le_mass _)
  refine ⟨w.normalize, w.isMean_normalize m, fun k => by rw [Weight.prob, w.normalize_apply]; exact div_pos (atom k) m, a / w.mass,
    div_nonneg (h.nonneg (pos · |>.le)) m.le, fun f c b l => ?_⟩
  rw [w.normalize_apply, e _ _ (s b).hasSum, div_mul_eq_mul_div]; gcongr
  exact hasSum_le (fun k => (mul_le_mul_of_nonneg_left (l k) (o k).le).trans_eq (by unfold p; field)) (s b).hasSum (h.mul_right c)

@[irreducible] def orderLaw : Weight ℤ := exists_orderLaw.choose

instance : orderLaw.IsMean := by unfold orderLaw; exact exists_orderLaw.choose_spec.1

theorem orderLaw_pos (k) : 0 < orderLaw.prob {k} := by unfold orderLaw; exact exists_orderLaw.choose_spec.2.1 k

variable [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

def SizesDef1 : Prop := ∀ (T : Test) (c : ℝ), ∀ ε > 0, ∀ᶠ P : ℕ in atTop, ∀ y : LogLeg, |y.1 - log P| ≤ c → ((σ.points P).pow T.n fun z =>
  |rk ((T.block (fun g => Y.member (.ofPoint g (.exp y) 1)) fun k => atDir Y y (z k)).map T.mat) - T.generic S|) ≤ ε

variable {Y S} [HasCopies L] [Sheaves L] [Places L] (Q : Square Θ) (j : SitedFieldEmbedding S.const.lin (IteratedFunctionField Θ)) (h : Tendsto (fun n => posn (t n)) 𝒰 Posn.atTop)

abbrev smallSample (Y : Coordinate W) (e : S.sites = Y.sites) (i) : Sample S ((IteratedFunctionField.atSide Q i h).comp j) where
  P := I → G × Qbar
  value z m := ulim 𝒰 fun n => atDir Y (t n) (z n) (onSide i m)
  on_value _ _ := on_ultralimit (.of_forall fun _ => e ▸ Y.on _)
  rk_value _ _ := rk_ultralimit_eq (by simp only [atDir, Rules.member, Y.rk_val, tendsto_const_nhds])

variable [Q.Crossings] [H : Q.HasMembers Y] {R : S.Realises Y} {j σ} (g : IteratedFunctionField.IsGround R j)
include g

theorem IteratedFunctionField.IsGround.atSide_value (x m) : IteratedFunctionField.atSide Q 0 h (j (S.const.toLin (S.value x m))) = ulim 𝒰 fun n => Y.member (.ofPoint x (.exp (t n)) 1) m := by
  simp only [g.value x, IteratedFunctionField.atSide_germ (H.isFn x m), IteratedFunctionField.side_fn Q]

theorem IteratedFunctionField.IsGround.atSide_one {t : I → Posn} (h : Tendsto t 𝒰 Posn.atTop) :
    (IteratedFunctionField.atSide Q 1 h).comp j = ((IteratedFunctionField.atSide Q 0 h).comp j).comp (Symmetry.mirror S).const := SitedFieldEmbedding.ext fun ι _ X => by
  have e {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : S.const X) : (Symmetry.mirror S).const (S.const.toLin X) = S.const.toLin (S.mirror X) :=
    S.const.incl.eq_iff.1 (by simp [SubField.incl_toLin c, SubField.incl_toLin (S.const_mirror c)])
  have := R.ext_const (((IteratedFunctionField.atSide Q 1 h).comp j).compPartialFieldEmb S.const.toLin) ((((IteratedFunctionField.atSide Q 0 h).comp j).comp (Symmetry.mirror S).const).compPartialFieldEmb S.const.toLin)
    (fun X b => ?_) (fun x m c => ?_) (S.const.incl_mem X)
  · simpa using this
  · simp [e (R.base_le b), R.mirror_base b, g.base b, IteratedFunctionField.atSide_neutral Q _ h (R.neutral b)]
  · simp [e (S.const_value x m), g.value ⟨_, _⟩, IteratedFunctionField.atSide_germ (H.isFn ..), side]
    erw [← HasMembers.mirror_fn Y ⟨x, c⟩ m Q, Square.mirror_mirror (H.isFn _ m).mem]

theorem IteratedFunctionField.IsGround.tendsto_test (T : Test) (z : I → Fin T.n → G × Qbar) :
    Tendsto (fun n => rk ((T.block (fun g => Y.member (.ofPoint g (.exp (t n)) 1)) fun k => atDir Y (t n) (z n k)).map T.mat)) 𝒰
      (𝓝 (rk (((smallSample Q j h Y R.sites_eq 0).block T fun k n => z n k).map T.mat))) := by
  let A n (x : (G ⊕ Fin T.n) × Member) := Sum.elim (fun g => Y.member (.ofPoint g (.exp (t n)) 1)) (fun k => atDir Y (t n) (z n k)) x.1 x.2
  have (x : _) : HasLim (A · x) := .of_on Y.countable fun _ => by obtain ⟨_ | _, _⟩ := x <;> exact Y.on _
  refine tendsto_rk_block A T.p T.x T.mat (fun x => Sum.elim (fun g m => (IteratedFunctionField.atSide Q 0 h).comp j (S.const.toLin (S.value g m)))
    (fun k => (smallSample Q j h Y R.sites_eq 0).value (z · k)) x.1 x.2) ?_
  rintro ⟨x | k, m⟩ <;> simp [A, g.atSide_value Q h, onSide, -posn_apply]

theorem IteratedFunctionField.IsGround.type_small (k : SizesDef1 Y σ S) (i) {P : I → ℕ} {c : ℝ} (top : Tendsto P 𝒰 atTop) (b : ∀ᶠ n in 𝒰, |(t n).1 - log (P n)| ≤ c) :
    TendsToType (Weight.ulim 𝒰 fun n => σ.points (P n)).ae (fun _ => (Fun.const (FieldUltrapower 𝒰 L)).invOn) (smallSample Q j h Y R.sites_eq i).value
      fun m => fnOver S ((IteratedFunctionField.atSide Q i h).comp j) (S.member m) := by
  have zero := (smallSample Q j h Y R.sites_eq 0).type_eq_of_countable_tests (w := .ulim 𝒰 fun n => σ.points (P n))
    (fun m ε e => (eventually_dist_atDir Y m e).mono fun u d => .of_forall fun z => le_of_tendsto' (tendsto_dist_ultralimit ..) fun _ => d ..) fun T _ => ?_
  · revert i; refine Fin.forall_fin_two.2 ⟨zero, ?_⟩
    rw [congrArg (fun f m => fnOver S f (S.member m)) (g.atSide_one Q h)]; exact Sample.type_twist zero (.mirror S)
  have l := ((Weight.isLimit_ultralimit 𝒰 fun n => σ.points (P n)).pow T.n).tendsto
    (f := fun n z => |rk ((T.block (fun g => Y.member (.ofPoint g (.exp (t n)) 1)) fun k => atDir Y (t n) (z k)).map T.mat) - T.generic S|)
    fun z => ((g.tendsto_test Q h T z).sub_const _).abs
  exact (tendsto_ae_iff).2 (tendsto_nhds_unique l ((tendsto_zero_iff_le fun _ => Weight.nonneg _ fun _ => abs_nonneg _).2 fun ε e =>
    ((top.eventually (k T c ε e)).and b).mono fun _ h => h.1 _ h.2))

end RankTwoForms.Heights
