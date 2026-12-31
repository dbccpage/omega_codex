import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section

namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K]

@[fun_prop] theorem bdd_rank' {P : Type} (a : P → Bop K) : Bdd fun y => (a y).rank := .of_mem fun _ => ⟨rank_nonneg _, rank_le_one _⟩

@[fun_prop] theorem bdd_count' {P : Type} (t : P → ℝ) (a : P → Bop K) : Bdd fun y => (a y).count (t y) :=
  .of_mem fun _ => ⟨count_nonneg .., (count_le_rank ..).trans (rank_le_one _)⟩

theorem count_mul_le_add (s t) (a b : Bop K) : (a * b).count (s + t) ≤ a.count s + b.count t := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨θ, l, c, d, r⟩ := exists_small_of_count (lt_add_of_pos_right (a.count s) p)
  have := (((small_count t b).mul_left d le_rfl).add (small_of_rank ((rank_mul_le_left c b).trans r))).count_le (t := s + t)
  rw [← add_mul, sub_add_cancel] at this; linarith

theorem count_add_count_le (s t) (a b : Bop K) : a.count s + b.count t ≤ 1 + (a * b).count (s + t) := by
  obtain ⟨c, d, p, -, r, -⟩ := b.exists_right_inverse t
  have := count_le_add s a (a * b * c)
  grw [d.count_mul_right (t := s + t) (a * b), count_le_rank s (_ - _), mul_assoc, ← mul_one_sub, rank_mul_le_right, rank_one_sub p.idem] at this
  linarith

theorem exists_near_inverse (a : Bop K) {ε : ℝ} (e : 0 < ε) : ∃ b, (1 - a * b).rank ≤ 1 - a.rank + ε := by
  obtain ⟨t, l⟩ := ((ValuedField.tendsto_lead_atTop a.lattice).eventually_const_lt (sub_lt_self _ e)).exists
  obtain ⟨b, -, p, -, r, -⟩ := a.exists_right_inverse t
  rw [span_lattice] at l
  exact ⟨b, by rw [rank_one_sub p.idem, r]; unfold count rank; linarith⟩

end SteinbergRankThree.Bop

namespace SteinbergForms.Cover
open GaussianFoundations Maass RankTwoForms Filter Topology
open SteinbergRankThree (Bop)

variable {P : Type} (𝒰 : Ultrafilter ℕ) (w : ℕ → Weight P) [∀ i, (w i).IsMean]

theorem exists_null [u : Unbounded (𝒰 : Filter ℕ)] : ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Bdd ε ∧ ultrafilterLimitMean 𝒰 ε = 0 :=
  have ⟨N, t⟩ := u.out
  ⟨fun i => 1 / (N i + 1), fun _ => by positivity, .of_mem (a := 0) (b := 1) fun _ => ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩,
    ultrafilterLimitMean_eq (tendsto_one_div_add_atTop_nhds_zero_nat.comp t)⟩

def joint : Weight (ℕ × P) := (ultrafilterLimitMean 𝒰).bind (fun i => (w i).map (i, ·)) (by simpa using .const 1)

instance : (joint 𝒰 w).IsMean := by unfold joint; infer_instance

theorem joint_apply (f) : joint 𝒰 w f = ultrafilterLimitMean 𝒰 fun i => w i fun y => f (i, y) := rfl

theorem tendsto_joint (f : ℕ × P → ℝ) (a : Bdd f := by fun_prop) : Tendsto (fun i => w i fun y => f (i, y)) 𝒰 (𝓝 (joint 𝒰 w f)) :=
  tendsto_ultrafilterLimitMean 𝒰 _ (a.imp fun _ h i => (w i).abs_le_const fun _ => h _)

theorem joint_le {f : ℕ × P → ℝ} {g : ℕ → ℝ} (h : ∀ᶠ i in 𝒰, (w i fun y => f (i, y)) ≤ g i) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) :
    joint 𝒰 w f ≤ ultrafilterLimitMean 𝒰 g := (ultrafilterLimitMean 𝒰).mono_ae (by rwa [ae_ultrafilterLimitMean]) (a.imp fun _ h i => (w i).abs_le_const fun _ => h _) b

@[simp] theorem joint_fst (f : ℕ → ℝ) : joint 𝒰 w (f ·.1) = ultrafilterLimitMean 𝒰 f := by simp [joint_apply]

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K]

def meanRank (a : ℕ → P → Bop K) : ℝ := joint 𝒰 w fun p => (a p.1 p.2).rank

variable (K) in
def nulls : TwoSidedIdeal (ℕ → P → Bop K) := .mk' {a | meanRank 𝒰 w a ≤ 0} (by simp [meanRank])
  (fun h k => ((joint 𝒰 w).mono fun _ => Bop.rank_add_le ..).trans (by rw [Weight.map_add]; exact add_nonpos h k)) (by simp [meanRank])
  (((joint 𝒰 w).mono fun _ => Bop.rank_mul_le_right ..).trans) (((joint 𝒰 w).mono fun _ => Bop.rank_mul_le_left ..).trans)

variable (K) in
def Rand : Type := (nulls 𝒰 w K).ringCon.Quotient

namespace Rand
variable {𝒰 w} {a b : ℕ → P → Bop K} {x y : Rand 𝒰 w K} {s t : ℕ → ℝ}

instance instRing : Ring (Rand 𝒰 w K) := inferInstanceAs (Ring (nulls 𝒰 w K).ringCon.Quotient)

variable (𝒰 w) in
def mk : (ℕ → P → Bop K) →+* Rand 𝒰 w K := (nulls 𝒰 w K).ringCon.mk'

theorem mk_surjective : Function.Surjective (mk (K := K) 𝒰 w) := Quotient.mk''_surjective

@[induction_eliminator] theorem ind {p : Rand 𝒰 w K → Prop} (mk : ∀ a, p (mk 𝒰 w a)) : ∀ x, p x := mk_surjective.forall.2 mk

theorem mk_eq : mk 𝒰 w a = mk 𝒰 w b ↔ meanRank 𝒰 w (a - b) ≤ 0 :=
  (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff ..).trans (TwoSidedIdeal.mem_mk' ..))

def out (x : Rand 𝒰 w K) : ℕ → P → Bop K := (mk_surjective x).choose

@[simp] theorem mk_out (x : Rand 𝒰 w K) : mk 𝒰 w x.out = x := (mk_surjective x).choose_spec

theorem mean_out (f : ℕ × P → Bop K → ℝ) (h : ∀ p a b, f p a ≤ f p b + (a - b).rank) (b : ∀ a : _ → _, Bdd fun p => f p (a p)) :
    (joint 𝒰 w fun p => f p ((mk 𝒰 w a).out p.1 p.2)) = joint 𝒰 w fun p => f p (a p.1 p.2) := by
  have {a c} (e : mk 𝒰 w a = mk 𝒰 w c) : (joint 𝒰 w fun p => f p (a p.1 p.2)) ≤ joint 𝒰 w fun p => f p (c p.1 p.2) :=
    ((joint 𝒰 w).mono (fun p => h p _ (c p.1 p.2)) (b _) ((b _).add (by fun_prop))).trans (by simpa [meanRank] using mk_eq.1 e)
  exact (this (mk_out _)).antisymm (this (mk_out _).symm)

instance : Norm (Rand 𝒰 w K) := ⟨fun x => meanRank 𝒰 w x.out⟩

theorem norm_mk (a : ℕ → P → Bop K) : ‖mk 𝒰 w a‖ = joint 𝒰 w fun p => (a p.1 p.2).rank :=
  mean_out (fun _ a => a.rank) (fun _ a b => by simpa using Bop.rank_add_le b (a - b)) Bop.bdd_rank'

instance : NormedAddCommGroup (Rand 𝒰 w K) :=
  let N : AddGroupNorm (Rand 𝒰 w K) := {
    toFun := norm
    map_zero' := by simpa using norm_mk (𝒰 := 𝒰) (w := w) (K := K) 0
    add_le' x y := by
      induction x; induction y
      simp only [← map_add, norm_mk, ← Weight.map_add]; exact Weight.mono _ fun _ => Bop.rank_add_le ..
    neg' x := by induction x; simp only [← map_neg, norm_mk, Pi.neg_apply, Bop.rank_neg]
    eq_zero_of_map_eq_zero' x h := by simpa using (mk_eq (𝒰 := 𝒰) (w := w) (a := x.out) (b := 0)).2 (by rw [sub_zero]; exact h.le) }
  { toNorm := inferInstance, toAddCommGroup := inferInstance, toMetricSpace := N.toNormedAddCommGroup.toMetricSpace, dist_eq := N.toNormedAddCommGroup.dist_eq }

instance : NormOneClass (Rand 𝒰 w K) := ⟨by simpa using norm_mk (𝒰 := 𝒰) (w := w) (K := K) 1⟩

variable (x y)

theorem norm_mul_le_left : ‖x * y‖ ≤ ‖x‖ := by
  induction x; induction y; simp only [← map_mul, norm_mk]; exact Weight.mono _ fun _ => Bop.rank_mul_le_left ..

theorem norm_mul_le_right : ‖x * y‖ ≤ ‖y‖ := by
  induction x; induction y; simp only [← map_mul, norm_mk]; exact Weight.mono _ fun _ => Bop.rank_mul_le_right ..

theorem norm_le_one : ‖x‖ ≤ 1 := by simpa using norm_mul_le_left 1 x

theorem sylvester : ‖x‖ + ‖y‖ ≤ 1 + ‖x * y‖ := by
  induction x with | _ a => induction y with | _ b =>
  have := (joint 𝒰 w).mono fun p => Bop.le_rank_mul (a p.1 p.2) (b p.1 p.2)
  simp [-map_mul, ← map_mul, norm_mk] at this ⊢; linarith

variable {x} in
theorem isUnit_iff_norm [Unbounded (𝒰 : Filter ℕ)] : IsUnit x ↔ 1 ≤ ‖x‖ := by
  refine ⟨fun ⟨u, e⟩ => by simpa [← e] using norm_mul_le_left x u⁻¹.1, fun h => ?_⟩
  obtain ⟨y, e⟩ : ∃ y, x * y = 1 := by
    induction x with | _ a =>
    obtain ⟨ε, p, bd, z⟩ := exists_null 𝒰
    choose b l using fun i y => (a i y).exists_near_inverse (p i)
    have := (joint 𝒰 w).mono (fun p => l p.1 p.2) (by fun_prop) (.add (by fun_prop) (bd.comp _))
    refine ⟨mk 𝒰 w b, ?_⟩
    rw [← map_mul, eq_comm, ← map_one (mk 𝒰 w), mk_eq]
    exact this.trans (by simpa [z, norm_mk] using h)
  have := sylvester x (y * x - 1)
  rw [mul_sub, ← mul_assoc, e, one_mul, mul_one, sub_self, norm_zero] at this
  exact ⟨⟨x, y, e, sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))⟩, rfl⟩

def count (t : ℕ → ℝ) (x : Rand 𝒰 w K) : ℝ := joint 𝒰 w fun p => (x.out p.1 p.2).count (t p.1)

theorem count_mk : (mk 𝒰 w a).count t = joint 𝒰 w fun p => (a p.1 p.2).count (t p.1) :=
  mean_out (fun p a => a.count (t p.1)) (fun _ a b => by grw [Bop.count_le_add _ a b, Bop.count_le_rank _ (a - b)]) (Bop.bdd_count' _)

theorem count_nonneg : 0 ≤ x.count t := Weight.nonneg _ fun _ => Bop.count_nonneg ..

theorem count_le_norm : x.count t ≤ ‖x‖ := Weight.mono _ fun _ => Bop.count_le_rank ..

theorem count_mono (l : ∀ᶠ i in 𝒰, s i ≤ t i) : x.count s ≤ x.count t :=
  Weight.mono_ae _ <| Weight.ae_bind _ <| by
    rw [ae_ultrafilterLimitMean]; exact l.mono fun i l => by rw [Weight.ae_map, eventually_map]; exact .of_forall fun _ => Bop.count_mono _ l

@[simp] theorem count_neg : (-x).count t = x.count t := by induction x; simp [-map_neg, ← map_neg, count_mk]

theorem count_add_le : (x + y).count t ≤ x.count t + y.count t := by
  induction x; induction y
  simp only [← map_add, count_mk, ← Weight.map_add]; exact Weight.mono _ fun _ => Bop.count_add_le ..

theorem count_mul_le : (x * y).count (s + t) ≤ x.count s + y.count t := by
  induction x; induction y
  simp only [← map_mul, count_mk, ← Weight.map_add]; exact Weight.mono _ fun _ => Bop.count_mul_le_add ..

theorem le_count_mul : x.count s + y.count t ≤ 1 + (x * y).count (s + t) := by
  induction x with | _ a => induction y with | _ b =>
  simpa [-map_mul, ← map_mul, count_mk] using (joint 𝒰 w).mono fun p => Bop.count_add_count_le (s p.1) (t p.1) (a p.1 p.2) (b p.1 p.2)

theorem count_eq_zero (h : ∀ᶠ i in 𝒰, ∀ᶠ y in (w i).ae, (a i y).Deep (t i)) (l : ∀ᶠ i in 𝒰, s i < t i) : (mk 𝒰 w a).count s = 0 := by
  rw [count_mk, Weight.congr_ae (g := fun _ => 0)]; · simp
  refine Weight.ae_bind _ ?_
  rw [ae_ultrafilterLimitMean]
  filter_upwards [h, l] with i h l
  rw [Weight.ae_map, eventually_map]
  exact h.mono fun _ h => ((h.small le_rfl).count_le l).antisymm (Bop.count_nonneg ..)

theorem exists_deep : ∃ a, (∀ i y, Bop.Deep (t i) (a i y)) ∧ ‖x - mk 𝒰 w a‖ ≤ x.count t := by
  induction x with | _ a =>
  choose b d r using fun i y => Bop.small_count (t i) (a i y)
  exact ⟨a - b, d, by rw [map_sub, sub_sub_cancel, norm_mk, count_mk]; exact Weight.mono _ fun _ => r ..⟩

end Rand
end SteinbergForms.Cover
