import Gln.GaussianModel.RankTwo.Heights.Sizes.FarLegEmbedding
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Definable

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Square Lin.Sub Filter Topology ValuedField
open GaussianFoundations.Motives (Qbar)

variable {I ι κ : Type} [Finite ι] [Finite κ] {L K Ω : Lin}

theorem dist_lim_relImage [Tensor L] {𝒰 : Ultrafilter I} {t} (V : ValuedLimit 𝒰 (fun _ => L) t) (R : I → L.Sub (ι ⊕ κ)) (X : I → L.Sub ι) [HasLim R] [HasLim X] :
    dist (V.lim fun n => (R n).relImage (X n)) ((V.lim R).relImage (V.lim X)) ≤ 2 * (rk ((V.lim X).comap .fst ⊓ V.lim R) - rk ((ulim 𝒰 X).comap .fst ⊓ ulim 𝒰 R)) +
      (rk ((ulim 𝒰 R).relImage (ulim 𝒰 X)) - rk ((V.lim R).relImage (V.lim X))) := by
  have a := V.lim_inf_le (fun n => (X n).comap .fst) R
  rw [V.lim_comap_fst] at a
  have b := (excess_mono₃ le_rfl (V.map_lim_le (fun n => (X n).comap .fst ⊓ R n) .snd)).trans ((excess_map_le₃ ..).trans_eq (excess_of_ge₂ a))
  rw [dist_comm, dist_eq_two_mul_excess]
  simp only [V.rk_lim, relImage, ultralimit_map₂, ultralimit_inf, ultralimit_comap] at b ⊢; linarith

def Formula.graph {E : Lin} {β : Type} (e : Formula E ι β) : Formula E ((Σ _ : e.α, Unit) ⊕ ι) β := ⟨e.p, e.m, (relOfMat .fst).relSymm ⊓ e.R.comap .snd⟩

theorem Formula.eval_graph {E : Lin} [Tensor E] [Tensor K] {β : Type} (e : Formula E ι β) (f : SitedFieldEmbedding E K) (v) :
    e.graph.eval f v = (blockOf v e.p e.m).comap .fst ⊓ f e.R := by
  change (f ((relOfMat .fst).relSymm ⊓ e.R.comap .snd)).relImage (blockOf v e.p e.m) = _
  generalize blockOf v e.p e.m = X
  ext; simp [Lin.Sub.Rel, relSymm, relOfMat, sub_eq_zero]; grind

theorem Formula.tendsto_dist_lim {E : Lin} [Tensor E] [Tensor L] {𝒰 : Ultrafilter I} {t} (V : ValuedLimit 𝒰 (fun _ => L) t) {P β : Type} {l : Filter P}
    (e : Formula E ι β) (f : SitedFieldEmbedding E (FieldUltrapower 𝒰 L)) (f' : SitedFieldEmbedding E V.K) (R : I → L.Sub _) [HasLim R] (v : P → I → β → L.Sub Unit) [∀ z b, HasLim (v z · b)]
    (a : f e.R = ulim 𝒰 R) (b : f' e.R = V.lim R) (h : ∀ {κ : Type} [Finite κ] (e : Formula E κ β), ∃ r,
      Tendsto (fun z => rk (e.eval f fun b => ulim 𝒰 (v z · b))) l (𝓝 r) ∧ Tendsto (fun z => rk (e.eval f' fun b => V.lim (v z · b))) l (𝓝 r)) :
    Tendsto (fun z => dist (V.lim fun n => (R n).relImage (blockOf (v z n) e.p e.m)) (e.eval f' fun b => V.lim (v z · b))) l (𝓝 0) := by
  obtain ⟨⟨r, x, y⟩, r', x', y'⟩ := And.intro (h e) (h e.graph)
  have z := ((y'.sub x').const_mul 2).add (x.sub y)
  simp only [sub_self, mul_zero, add_zero, eval_graph] at z
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) z
  have := dist_lim_relImage V R fun n => .sigma fun a => perm (e.p a) (v z n (e.m a))
  rw [ultralimit_sigma, V.lim_sigma, ← a, ← b] at this
  simp only [ultralimit_perm, V.lim_perm] at this
  exact this

structure IsTest₂ [Ranked K] (Φ : K.Sub ι → K.Sub ι → ℝ) : Prop where
  mem (X Y) : Φ X Y ∈ Set.Icc 0 (Nat.card ι : ℝ)
  le (X Y X' Y') : Φ X Y ≤ Φ X' Y' + (dist X X' + dist Y Y')

theorem isTest2_rankModulo [Ranked K] : IsTest₂ (exc (α := K.Sub ι)) := ⟨fun _ _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_card _)⟩, fun X Y X' Y' => by
  linarith [excess_triangle₄ X X' Y, excess_triangle₄ X' Y' Y, excess_le_dist₂ X X', excess_le_dist₂ Y' Y, dist_comm Y Y']⟩

theorem isTest₂_excMod [Tensor K] [ValuedField K] {θ} (p : 0 < θ) : IsTest₂ (excMod (K := K) (ι := ι) θ) :=
  ⟨fun X Y => ⟨excMod_nonneg X Y p.le, (excMod_le_rk X Y p).trans (rk_le_card _)⟩, fun X Y X' Y' => by
    linarith [excMod_triangle X X' Y p, excMod_triangle X' Y' Y p, reducedExcess_le_excess X X' p, reducedExcess_le_excess Y' Y p, excess_le_dist₂ X X', excess_le_dist₂ Y' Y, dist_comm Y Y']⟩

namespace IsTest₂
variable [Ranked K] {P : Type} {n : ℕ}

theorem bdd {Φ : K.Sub ι → _} (h : IsTest₂ Φ) (X Y : P → _) : Bdd fun z => Φ (X z) (Y z) := .of_mem fun _ => h.mem ..

theorem dist_mean_le {Φ : K.Sub (Fin n × ι) → _} (h : IsTest₂ Φ) (w : Weight P) [w.IsMean] (A B : P → K.Sub ι) (Z Z') :
    dist (w.pow n fun z => Φ (.pi fun k => A (z k)) Z) (w.pow n fun z => Φ (.pi fun k => B (z k)) Z') ≤ n * (w fun z => dist (A z) (B z)) + dist Z Z' := by
  refine (Weight.abs_sub_le _ (h.bdd ..) (h.bdd ..)).trans ((Weight.mono _ (g := fun z => ∑ k, dist (A (z k)) (B (z k)) + dist Z Z') (fun z => ?_)
    ((h.bdd ..).sub (h.bdd ..)).abs).trans_eq (by simp [w.pow_eval fun z => dist (A z) (B z)]))
  rw [← dist_pi, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨h.le .., by rw [dist_comm, dist_comm Z]; exact h.le ..⟩

end IsTest₂

variable {τ : Scale} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {F : Far W} {c θ : ℝ} {x : MainLog} (Q : Square Θ)
  (Y : Coordinate W) (i : Fin 2)

def valueAt (X : (IteratedFunctionField Θ).Sub ι) (y : LogLeg) : L.Sub ι := side Θ i (IteratedFunctionField.exists_germ Q X).choose (posn y)

instance (X : (IteratedFunctionField Θ).Sub ι) (y : I → LogLeg) : HasLim fun n => valueAt Q i X (y n) := ((IteratedFunctionField.exists_germ Q X).choose_spec.1.side i).hasLim _

theorem atSide_eq {𝒰 : Ultrafilter I} {y : I → LogLeg} (top : Tendsto (fun n => posn (y n)) 𝒰 Posn.atTop) (X : (IteratedFunctionField Θ).Sub ι) : IteratedFunctionField.atSide Q i top X = ulim 𝒰 fun n => valueAt Q i X (y n) :=
  have ⟨a, e⟩ := (IteratedFunctionField.exists_germ Q X).choose_spec; (congrArg _ e.symm).trans (IteratedFunctionField.atSide_germ a)

abbrev Formula.valueAtDirection (e : Formula (IteratedFunctionField Θ) ι Member) (y : LogLeg) (z : G × Qbar) : L.Sub ι :=
  (valueAt Q i e.R y).relImage (blockOf (fun m => atDir Y y z (onSide i m)) e.p e.m)

theorem Formula.ultralimit_inWorld_eq_eval (e : Formula (IteratedFunctionField Θ) ι Member) {𝒰 : Ultrafilter I} {y : I → LogLeg} (top : Tendsto (fun n => posn (y n)) 𝒰 Posn.atTop) (z : I → _) :
    (ulim 𝒰 fun n => e.valueAtDirection Q Y i (y n) (z n)) = e.eval (IteratedFunctionField.atSide Q i top) fun m => ulim 𝒰 fun n => atDir Y (y n) (z n) (onSide i m) := by
  simp only [eval, valueAtDirection, atSide_eq, relImage, blockOf, ultralimit_map₂, ultralimit_inf, ultralimit_comap, ultralimit_sigma, ultralimit_perm]

variable {Q} [Q.Crossings] [Q.Taylor] (u : F.HasUnit Q c)

abbrev Formula.atFar (e : Formula (IteratedFunctionField Θ) ι Member) (x : MainLog) (z : F.Pt) : F.K.Sub ι := e.eval (farEmb u i x) fun m => F.value Y.toRules z (onSide i m * ratio x)

variable (F) in
abbrev ofSmall (z : F.Pt) : F.Pt := fun n => fromLine (F.p n) (z n).1 (z n).2

theorem definable_value (m) : F.limit.Definable fun z => F.value Y.toRules z m :=
  ValuedLimit.IsLim.definable ⟨fun n z => Y.member (far (F.p n) z) m, _, Y.countable, fun _ _ => Y.on _, rfl⟩

theorem Formula.definable (e : Formula (IteratedFunctionField Θ) ι Member) (x) : F.limit.Definable (e.atFar Y i u x) :=
  (ValuedLimit.Definable.block (A := fun z m => F.value Y.toRules z (onSide i m * ratio x)) (fun _ => definable_value Y _) e.p e.m).image _

theorem value_ofSmall {y : F.I → LogLeg} (t : Tendsto (fun n => y n - (F.p n).leg.log) F.𝒰 (𝓝 (LogLeg.ofMain x))) (z m) :
    F.value Y.toRules (ofSmall F z) (m * ratio x) = F.limit.lim fun n => atDir Y (y n) (z n) m := by
  refine .trans ?_ (congrFun (Far.member_asymptotic Y.toRules (F.isFar_exp t).asymptotic_fst (F.isFar_exp t).asymptotic_snd (B := (z · |>.1))
    (B' := (z · |>.1)) (by simp) (z · |>.2)) m)
  simp [F.value_fromLine, Far.member, Rules.member, Member.problem, ratio, mul_assoc, -far_B, -far_s, -far_w, -far_α]

variable (Θ) in
structure Trial where
  {ι : Type}
  [finite : Finite ι]
  {n : ℕ}
  e : Formula (IteratedFunctionField Θ) ι Member
  Z : (IteratedFunctionField Θ).Sub (Fin n × ι)

attribute [instance] Trial.finite

namespace Trial
variable (T : Trial Θ)

def mean (Φ : F.K.Sub (Fin T.n × T.ι) → F.K.Sub (Fin T.n × T.ι) → ℝ) (x : MainLog) : ℝ :=
  F.w.pow T.n fun z => Φ (.pi fun k => T.e.atFar Y i u x (z k)) (farEmb u i x T.Z)

variable (Q) in
def meanTestAtDirection (σ : SmallNumbers W) (Φ : L.Sub (Fin T.n × T.ι) → L.Sub (Fin T.n × T.ι) → ℝ) (P : ℕ) (y : LogLeg) : ℝ :=
  (σ.points P).pow T.n fun z => Φ (.pi fun k => T.e.valueAtDirection Q Y i y (z k)) (valueAt Q i T.Z y)

theorem continuous_mean {Φ} (h : IsTest₂ Φ) : Continuous (T.mean Y i u Φ) := continuous_iff_continuousAt.2 fun x => by
  have d {ι : Type} [Finite ι] (X : (IteratedFunctionField Θ).Sub ι) := tendsto_iff_dist_tendsto_zero.1 ((continuous_farEmb u i X).tendsto x)
  have := Fintype.ofFinite T.e.α
  have k m : Tendsto (fun y => F.w fun z => dist (F.value Y.toRules z (m * ratio y)) (F.value Y.toRules z (m * ratio x))) (𝓝 x) (𝓝 0) := by
    refine (tendsto_zero_iff_le fun _ => F.w.nonneg fun _ => dist_nonneg).2 fun ε e => ?_
    filter_upwards [((continuous_mul_ratio m).tendsto x).eventually (eventually_dist_atDir Y _ e)] with y h
    exact F.w.le_const fun z => F.limit.dist_lim_le (.of_forall fun _ => h ..)
  have t := (((d T.e.R).add (tendsto_finsetSum .univ fun a _ => k (onSide i (T.e.m a)))).const_mul (T.n : ℝ)).add (d T.Z)
  simp only [Finset.sum_const_zero, add_zero, mul_zero] at t
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun y => (h.dist_mean_le F.w (T.e.atFar Y i u y) (T.e.atFar Y i u x) ..).trans ?_) t)
  gcongr
  exact (F.w.mono fun _ => T.e.dist_le ..).trans_eq (by simp)

end Trial

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y} [Q.HasMembers Y] {R : S.Realises Y} (s : Setup Θ R) {y : F.I → LogLeg}

variable (F) in
structure Setup.IsUsual : Prop where
  good : ∃ f, F.IsGood R f
  like : F.Like (F.value Y.toRules) (F.small s.σ fun n => dyadicBase (F.p n))

namespace Setup.IsUsual
variable {s} (h : s.IsUsual F) (t : Tendsto (fun n => y n - (F.p n).leg.log) F.𝒰 (𝓝 (LogLeg.ofMain x)))
include h t

theorem tendsto_dist (e : Formula (IteratedFunctionField Θ) ι Member) : Tendsto (fun z => dist (F.limit.lim fun n => e.valueAtDirection Q Y i (y n) (z n)) (e.atFar Y i u x (ofSmall F z)))
    (Weight.ulim F.𝒰 fun n => s.σ.points (dyadicBase (F.p n))).ae (𝓝 0) := by
  have top := tendsto_toLogPosition₂ (y := y) (l := F.𝒰) (by simpa using t.fst_nhds.add_atTop (tendsto_legOf F))
  have a := s.isGround.type_small Q top s.sizesCondition i (P := fun n => dyadicBase (F.p n)) (c := |x.1| + 1 + 1) (tendsto_dyadicBase.comp F.tendsto)
    ((t.fst_nhds.abs.eventually_le_const (lt_add_one _)).mono fun n l => (abs_sub_le ..).trans (add_le_add l
      ((abs_of_pos (log_dyadicBase _).1).trans_le (log_dyadicBase _).2)))
  simp only [Formula.atFar, value_ofSmall Y t]
  refine e.tendsto_dist_lim F.limit (IteratedFunctionField.atSide Q i top) (farEmb u i x) (fun n => valueAt Q i e.R (y n)) (fun (z : F.Pt) n m => atDir Y (y n) (z n) (onSide i m))
    (atSide_eq ..) (by rw [farEmb_eq u top t, atSide_eq]; rfl) fun e => ⟨rk (e.generic S s.j), ?_, (tendsto_ae_iff).2 ?_⟩
  · simpa only [Emb.rk_eq] using a.tendsto_rk (e.tracks (smallSample Q s.j top Y R.sites_eq i) _)
  have b := (s.isGeneric u h.good i x).type.tendsto_rk (e.tracks (s.farSample u i x) _)
  rw [Emb.rk_eq] at b
  simp only [← value_ofSmall Y t]
  exact (h.like.apply (fun v => |rk (e.eval (farEmb u i x) fun m => v (onSide i m * ratio x)) - rk (e.generic S s.j)|)
    ((e.definable Y i u x).measurable_rk.sub_const _).abs).trans ((tendsto_ae_iff).1 b)

theorem tendsto_inWorld_mean (T : Trial Θ) {Φ} {φ : F.I → L.Sub (Fin T.n × T.ι) → L.Sub (Fin T.n × T.ι) → ℝ} (k : IsTest₂ Φ)
    (m : ∀ {A : (F.I → Fin T.n → G × Qbar) → _} (Z), F.limit.Definable A → Measurable fun z => Φ (A z) Z)
    (l : ∀ (X Z : F.I → L.Sub (Fin T.n × T.ι)) [HasLim X] [HasLim Z], Tendsto (fun n => φ n (X n) (Z n)) F.𝒰 (𝓝 (Φ (F.limit.lim X) (F.limit.lim Z)))) :
    Tendsto (fun n => T.meanTestAtDirection Q Y i s.σ (φ n) (dyadicBase (F.p n)) (y n)) F.𝒰 (𝓝 (T.mean Y i u Φ x)) := by
  have top := tendsto_toLogPosition₂ (y := y) (l := F.𝒰) (by simpa using t.fst_nhds.add_atTop (tendsto_legOf F))
  let w := Weight.ulim F.𝒰 fun n => s.σ.points (dyadicBase (F.p n))
  let A (z : F.Pt) := F.limit.lim fun n => T.e.valueAtDirection Q Y i (y n) (z n)
  have a := k.dist_mean_le w A (fun z => T.e.atFar Y i u x (ofSmall F z)) (farEmb u i x T.Z) (farEmb u i x T.Z)
  rw [w.eq_of_tendsto (h.tendsto_dist i u t T.e), dist_self, mul_zero, mul_zero, add_zero, dist_le_zero] at a
  have b := h.like.pow (fun v => Φ (.pi fun k => T.e.eval (farEmb u i x) fun m => v k (onSide i m * ratio x)) (farEmb u i x T.Z))
    (m _ (.finsetInf (fun k => ((T.e.definable Y i u x).comp fun _ (z : Fin T.n → _) => z k).comap _) _)) (k.bdd ..)
  rw [Far.small, Weight.map_pow] at b
  rw [show T.mean Y i u Φ x = _ from (a.trans b).symm]
  refine ((Weight.isLimit_ultralimit F.𝒰 fun n => s.σ.points (dyadicBase (F.p n))).pow T.n).tendsto
    (F := fun z => Φ (.pi fun k => A (z · k)) (farEmb u i x T.Z)) (fun z => ?_) (k.bdd ..)
  rw [farEmb_eq u top t, atSide_eq, ← F.limit.lim_pi fun n k => T.e.valueAtDirection Q Y i (y n) (z n k)]
  exact l ..

theorem tendsto_reduced (T : Trial Θ) {d : F.I → ℝ} (k : Tendsto d F.𝒰 (𝓝 θ)) (p : 0 < θ) :
    Tendsto (fun n => T.meanTestAtDirection Q Y i s.σ ((testAt (power W (F.p n) 1) (F.v n)).exc (d n)) (dyadicBase (F.p n)) (y n)) F.𝒰 (𝓝 (T.mean Y i u (excMod θ) x)) :=
  h.tendsto_inWorld_mean i u t T (φ := fun n => (testAt (power W (F.p n) 1) (F.v n)).exc (d n)) (isTest₂_excMod p) (fun Z a => a.measurable_excMod (.const Z) p)
    fun X Z _ _ => tendsto_testAt_rankModulo X Z k p

end Setup.IsUsual
end RankTwoForms.Heights
