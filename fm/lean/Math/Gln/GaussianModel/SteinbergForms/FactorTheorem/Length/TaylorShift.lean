import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.MotionLength
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.LabelledFunctions
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteGrid

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Matrix
open SteinbergForms.Deform (IsInt expand)
open MvPowerSeries (coeff)
open scoped NNReal Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P : Type} [Leaf P] (J : Jets K P) {𝕜 : Coef} {β η : ℝ} {Y : Set P} {z : P} {C : ℕ}

theorem coeff_taylor_coeff {f : P → Cl} (h : IsFn 𝕜 f) (z d e) :
    coeff e (taylor z fun y => coeff d (taylor y f)) = (∏ v, (d v + e v).choose (d v) : ℕ) * coeff (d + e) (taylor z f) := by
  obtain ⟨⟨R, m⟩, n, b⟩ := And.intro (exists_region z) h.exists_bound
  have l := Half.inv_pow_mul_height_lt m (by omega : R < R + 2)
  have := cauchy_of_sums (r := (ℓ : ℝ≥0)⁻¹ ^ (R + 2)) (B := 0)
    (F := fun e => coeff e (taylor z fun y => coeff d (taylor y f)) - (∏ v, (d v + e v).choose (d v) : ℕ) * coeff (d + e) (taylor z f)) (fun x k => by
      obtain ⟨y, p, q⟩ := exists_mem_disc l k
      have a := ((add_right_injective d).hasSum_iff fun a n => by
        obtain ⟨v, l⟩ := not_forall.1 fun l : d ≤ a => n ⟨_, add_tsub_cancel_of_le l⟩
        rw [SteinbergRankThree.Hermite.coeff_monomialAt, Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Nat.choose_eq_zero_of_lt (not_le.1 l)]), mul_zero]).2
        (SteinbergRankThree.Hermite.hasSum_coeff h (fun y m => NNReal.coe_le_coe.2 (b R y m)) m p d)
      refine ⟨_, (((h.coeff_taylor d).hasSum_taylor l p).sub a).congr_fun fun e => (sub_mul ..).trans ?_, by simp⟩
      simp [SteinbergRankThree.Hermite.coeff_monomialAt, q, Finset.prod_mul_distrib]; ring) e
  rw [nonpos_iff_eq_zero, mul_eq_zero_iff_right (by have := one_pos.trans one_lt_ell; positivity), nnnorm_eq_zero] at this
  exact sub_eq_zero.1 this

variable {J} in
theorem exists_jets_int (s : J.Fun) (R : ℕ) (θ : ℝ) : ∃ (S : Finset P) (𝕜 : Coef) (g : S → ∀ i, J.Idx i → P → Cl) (c : S → Bop K), (∀ k i v, IsFn 𝕜 (g k i v)) ∧
    (∀ k i u v, (jetsOf J (g k) · i u v) ∈ Integral 𝕜 (region P R)) ∧ ∀ z ∈ region P R, ‖s z - ∑ k, ordOp K J.chart (jetsOf J (g k) z) * c k‖ ≤ (ℓ : ℝ) ^ (-θ) := by
  obtain ⟨S, 𝕜, g, c, mg, h⟩ := exists_jetsOf s R θ
  let t : ℝ := Fintype.card (Var P) * (R + 1)
  have fn (k i v) : IsFn 𝕜 fun z => ellPow t i * g k i v z := (isFn_const (zpow_mem (natCast_mem ..) _)).mul (mg k i v).1
  have e (k z i) : jetsOf J (fun i v z => ellPow t i * g k i v z) z i = ellPow t i • jetsOf J (g k) z i := by ext; simp [jetsOf, Jets.jet, (mg ..).1.taylor_const_mul]
  have int (k i u v) : (jetsOf J (fun i v z => ellPow t i * g k i v z) · i u v) ∈ Integral 𝕜 (region P R) := ⟨(fn k i v).coeff_taylor _, fun z m => by
    dsimp only; rw [e, Matrix.smul_apply, nnnorm_smul, jetsOf, of_apply]
    grw [nnnorm_le_pi_nnnorm (J.jet i z (g k i v)), J.jet_le (B := 1) (Integral_anti (region_mono R.le_succ) (mg k i v)) m]
    rw [size, ellPow, show t * σ.N i = (Fintype.card (Var P) * (R + 1) * σ.N i : ℕ) by simp [t], Int.floor_natCast, zpow_natCast, NNReal.rpow_natCast]
    simp [ell_pos.ne']⟩
  refine ⟨S, 𝕜, _, fun k => scalarOp K (fun i => (ellPow t i)⁻¹) * c k, fn, int, fun z m => le_of_eq_of_le ?_ (h z m)⟩
  obtain ⟨𝕜', l, hz⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z)).exists
  congr! 3 with k
  rw [← (commute_scalarOp _ _).left_comm, ← mul_assoc, ← ordOp_smul _ (by fun_prop)
    (IsInt.ordinary ⟨𝕜', .of_forall fun i u v => ⟨((int k i u v).1.mono l).apply_mem hz, (int k i u v).2 z m⟩⟩)]
  simp only [e, inv_smul_smul₀ (show ellPow t _ ≠ 0 from zpow_ne_zero _ l_ne)]

abbrev lowPart (β : ℝ) (i : σ) : Matrix (J.Idx i) (J.Idx i) Cl := diagonal fun u => if (J.deg i u).degree < β * σ.N i then 1 else 0

theorem entries_lowPart (𝕜 : Coef) (β i) : Entries 𝕜.int (lowPart J β i) := .diagonal fun _ => by split <;> simp

theorem isInt_lowPart (β) : IsInt (lowPart J β) := ⟨⊥, .of_forall (entries_lowPart J _ β)⟩

theorem rank_lowPart_sub_le_inv {k : ℕ} (pk : 0 < k) (p : 0 < η) (l : η < β) (le : β + 2 * k * η ≤ 1) :
    (ordOp K J.chart (lowPart J β) - ordOp K J.chart (lowPart J (β - η))).rank ≤ (k : ℝ)⁻¹ := by
  classical
  let s (i) : Finset (J.Idx i) := {u | (β - η) * σ.N i ≤ (J.deg i u).degree ∧ (J.deg i u).degree < β * σ.N i}
  have t : Tendsto (fun i => (ordOp K J.chart fun _ => 1).rank * ((s i).card / Fintype.card (J.Idx i))) σ.𝒰
      (𝓝 (ordOp K J.chart fun i => diagonal fun u => if u ∈ s i then 1 else 0).rank) := by
    convert (adic K ⊥).tendsto_coords J.chart s using 3 with i
    · rw [adic_top]; rfl
    · rw [adic_op]; simp only [Adic.coords, diagonal_map (map_zero _)]; simp [Bop.rank, apply_ite Subtype.val]
  rw [← ordOp_sub _ (isInt_lowPart ..).ordinary (isInt_lowPart ..).ordinary]
  refine le_trans (le_of_eq ?_) (le_of_tendsto t ?_)
  · simp only [diagonal_sub]; congr! 5 with i u
    have : (β - η) * σ.N i ≤ β * σ.N i := by gcongr; linarith
    simp only [s, Finset.mem_filter_univ]; clear * - this; grind
  filter_upwards [((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop p).eventually_ge_atTop 1] with i (big : 1 ≤ η * σ.N i)
  obtain e | ⟨u, m⟩ := (s i).eq_empty_or_nonempty
  · simp [e]
  have mem (u : s i) := (Finset.mem_filter_univ _).1 u.2
  obtain ⟨v, -⟩ := Finsupp.ne_iff.1 fun e : J.deg i u = 0 => (mem ⟨u, m⟩).1.not_gt (by simpa [e, l] using σ.N_pos i)
  choose f e using fun x : s i × Fin k => J.exists_deg i (d := J.deg i x.1 + .single v (x.2 * ⌈η * σ.N i⌉₊)) (by
    rw [map_add, Finsupp.degree_single]; rify
    grw [(Nat.ceil_lt_add_one (by positivity)).le, x.2.2.le]; nlinarith [(mem x.1).2, (σ.N i).cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)])
  have ord {x y} (h : f x = f y) : x.2 ≤ y.2 := not_lt.1 fun l : y.2.1 + 1 ≤ x.2.1 => by
    have h := congr(((J.deg i $h).degree : ℝ))
    simp only [e, map_add, Finsupp.degree_single] at h; push_cast at h; rify at l
    nlinarith [mem x.1, mem y.1, Nat.le_ceil (η * σ.N i)]
  have c := Fintype.card_le_of_injective f fun x y h => have k := (ord h).antisymm (ord h.symm); Prod.ext (by simpa [e, k] using congr(J.deg i $h)) k
  rw [J.chart_one, Bop.rank_one, one_mul]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) ((le_inv_mul_iff₀' (by positivity)).2 (mod_cast by simpa using c))

open Classical in
def shift (C : ℕ) (i : σ) : Matrix (J.Idx i) (J.Idx i) (MvPowerSeries (Var P) ℤ) :=
  of fun u w d => if J.deg i w = J.deg i u + d then ((ℓ ^ C) ^ d.degree * ∏ v, (J.deg i u v + d v).choose (J.deg i u v) : ℕ) else 0

open Classical in
theorem coeff_shift (C i u w d) : coeff d (shift J C i u w) =
    if J.deg i w = J.deg i u + d then (((ℓ ^ C) ^ d.degree * ∏ v, (J.deg i u v + d v).choose (J.deg i u v) : ℕ) : ℤ) else 0 := rfl

theorem isUnit_shift (C i) : IsUnit (shift J C i) := by
  rw [isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, show MvPowerSeries.constantCoeff.mapMatrix (shift J C i) = 1 from
    Matrix.ext fun u w => (coeff_shift J C i u w 0).trans (by simp [one_apply, eq_comm])]; simp

variable {V n n' : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Fintype (n' i)] [∀ i, DecidableEq (n' i)]

variable (P n) in
def intMats : Submonoid (∀ i, Matrix (n i) (n i) (MvPowerSeries (Var P) Cl)) where
  carrier := {A | ∀ᶠ 𝕜 in atTop, ∀ i, Bd 𝕜 1 (A i)}
  one_mem' := .of_forall fun _ _ u v => by rw [Pi.one_apply, one_apply]; split; exacts [SeriesBound₂.monomial .one 0, Sizes.zero zero_le_one]
  mul_mem' a b := (Eventually.and a b).mono fun _ h i => Sizes.mono (Sizes.mul (h.1 i) (h.2 i)) le_rfl (by simp)

def kron : intMats P n × intMats P n' →* intMats P fun i => n i × n' i where
  toFun A := ⟨fun i => A.1.1 i ⊗ₖ A.2.1 i, (Eventually.and A.1.2 A.2.2).mono fun _ h i u v => (SeriesBound₂.mul (h.1 i u.1 v.1) (h.2 i u.2 v.2)).mono (by simp)⟩
  map_one' := Subtype.ext (funext fun _ => one_kronecker_one)
  map_mul' _ _ := Subtype.ext (funext fun _ => mul_kronecker_mul ..)

theorem const_mem {g : ∀ i, Matrix (n i) (n i) Cl} (h : ∀ᶠ 𝕜 : Coef in atTop, ∀ i, Entries 𝕜.int (g i)) : (fun i => (g i).map MvPowerSeries.C) ∈ intMats P n :=
  h.mono fun _ h i u v => SeriesBound₂.monomial (r := 1) (h i u v) 0

namespace Thin
variable (Λ : Thin (Var P) η V)

theorem isInt_mat (A : intMats P n) : IsInt (Λ.mat A.1) := (Λ.bound.and A.2).exists.imp fun _ h => h.1.mono fun i b u v => b 1 _ (h.2 i u.2 v.2) u.1 v.1

theorem mat_const (g : ∀ i, Matrix (n i) (n i) Cl) : Λ.mat (fun i => (g i).map MvPowerSeries.C) = fun i => (1 : Matrix (V i) (V i) Cl) ⊗ₖ g i := by
  ext; simp [mat, MvPowerSeries.c_eq_algebraMap, algebraMap_matrix_apply, one_apply]

def op {R : Chart fun i => V i × n i} (o : ordOp K R (fun _ => 1) = 1) : intMats P n →* Bop K where
  toFun A := ordOp K R (Λ.mat A.1)
  map_one' := .trans (congrArg _ (by simpa [Pi.one_def] using Λ.mat_const (n := n) fun _ => 1)) o
  map_mul' A B := (congrArg _ (Λ.mat_mul ..)).trans (ordOp_mul _ (Λ.isInt_mat A).ordinary (Λ.isInt_mat B).ordinary)

theorem mat_congr (A : ∀ i, Matrix (n i) (n i) (MvPowerSeries (Var P) Cl)) {B B' : ∀ i, Matrix (n' i) (n' i) (MvPowerSeries (Var P) Cl)} (R)
    (h : ∀ i u v, ∀ d : Var P →₀ ℕ, d.degree < η * σ.N i → coeff d (B i u v) = coeff d (B' i u v)) :
    ordOp K R (Λ.mat fun i => A i ⊗ₖ B i) = ordOp K R (Λ.mat fun i => A i ⊗ₖ B' i) := ordOp_congr _ <| Λ.null.mono fun i z => by
  have e (u v) := sub_eq_zero.1 ((map_sub ..).symm.trans (z (B i u v - B' i u v) fun d l => sub_eq_zero.2 (h i u v d l)))
  ext; simp [mat, e]

theorem exists_shift (le : β + η ≤ 1) (deep : Deep C Y z) {R : Chart V} {T : Chart n} (d₁ : Disjoint R.sites T.sites) (d₂ : Disjoint T.sites J.chart.sites)
    (d : Disjoint R.sites (T.tens J.chart d₂).sites) (oR : ordOp K R (fun _ => 1) = 1) (oT : ordOp K T (fun _ => 1) = 1) :
    ∃ W : (Bop K)ˣ, ‖W.1‖ ≤ 1 ∧ ‖W⁻¹.1‖ ≤ 1 ∧ W.1.On (R.tens _ d).sites ∧
      ordOp K J.chart (lowPart J (β - η)) * W * ordOp K J.chart (lowPart J β) = ordOp K J.chart (lowPart J (β - η)) * W ∧
      ∀ {𝕜} (G : P → ∀ i, Matrix (n i) (n i) Cl), (∀ i u v, (G · i u v) ∈ Integral 𝕜 Y) → Commute W.1 (ordOp K (R.tens T d₁) (actOn (Λ.at C z) G)) ∧
        ordOp K (R.tens _ d) (actOn (Λ.at C z) fun y i => G y i ⊗ₖ 1) = ordOp K (R.tens T d₁) (actOn (Λ.at C z) G) ∧
        ∀ {𝕜} g, (∀ i v, IsFn 𝕜 (g i v)) → (∀ i u v, ‖jetsOf J g z i u v‖₊ ≤ 1) → ordOp K (R.tens _ d) (actOn (Λ.at C z) fun y i => G y i ⊗ₖ (lowPart J β i * jetsOf J g y i)) =
          ordOp K J.chart (lowPart J β) * (W * (ordOp K (R.tens T d₁) (actOn (Λ.at C z) G) * ordOp K J.chart (jetsOf J g z))) := by
  have oT' : ordOp K (T.tens J.chart d₂) (fun _ => 1) = 1 := by simpa [J.chart_one] using ordOp_right d₂ oT .one
  let O := (Λ.op (K := K) (R := R.tens _ d) (by simpa [oT'] using ordOp_right d oR .one)).comp kron
  have eO (A B) : O (A, B) = ordOp K (R.tens _ d) (Λ.mat fun i => A.1 i ⊗ₖ B.1 i) := rfl
  have const {g} (h) : O (1, ⟨_, const_mem (g := g) h⟩) = ordOp K J.chart g := by
    have o := IsInt.ordinary (a := g) (h.exists.imp fun _ => .of_forall)
    rw [← ordOp_right d₂ oT o, ← ordOp_right d oR ((Ordinary.one (ι := n)).kronecker o), ← Λ.mat_const, eO]
    refine congrArg _ (congrArg _ (funext fun i => Matrix.ext fun u v => ?_)); by_cases e : u.1 = v.1 <;> simp [e, one_apply]
  let φ : (∀ i, Matrix (J.Idx i) (J.Idx i) (MvPowerSeries (Var P) ℤ)) →* intMats P J.Idx :=
    (MonoidHom.piMap fun _ => (MvPowerSeries.map (Int.castRingHom Cl)).mapMatrix.toMonoidHom).codRestrict _ fun A => .of_forall fun 𝕜 i u v d => intCast_mem 𝕜.int (A i u v d)
  obtain ⟨S, eS⟩ := Pi.isUnit_iff.2 (isUnit_shift J C)
  have cS (i u v d) : coeff d ((φ S).1 i u v) = (coeff d (shift J C i u v) : ℤ) := eS ▸ rfl
  let E (β) : intMats P J.Idx := ⟨_, const_mem (.of_forall (entries_lowPart J · β))⟩
  have cE (β i) : (E β).1 i = diagonal fun u => if (J.deg i u).degree < β * σ.N i then 1 else 0 := by simp [E, diagonal_map]
  have oE (β : ℝ) : O (1, E β) = ordOp K J.chart (lowPart J β) := const (.of_forall (entries_lowPart J · β))
  have nO (A) : ‖O A‖ ≤ 1 := (Λ.isInt_mat (kron A)).norm_le _
  clear_value O φ E
  refine ⟨S.map (O.comp ((MonoidHom.inr ..).comp φ)), nO _, nO _, (congrArg _ (eO 1 (φ S))).mpr (on_ordOp ..), ?_, fun {𝕜} G int => ?_⟩
  all_goals simp only [Units.coe_map, MonoidHom.comp_apply, MonoidHom.inr_apply]
  · simp only [← oE, ← map_mul, Prod.mk_mul_mk, mul_one]; rw [eO, eO]
    refine Λ.mat_congr _ _ fun i u v e l => ?_
    simp only [Submonoid.coe_mul, Pi.mul_apply, cE, mul_diagonal, diagonal_mul]
    split_ifs with a b <;> simp only [mul_one, one_mul, zero_mul, mul_zero]
    rw [cS, coeff_shift, ite_eq_right fun h => b (by rw [h, map_add, Nat.cast_add]; linarith)]; simp
  let A : intMats P n := ⟨fun i => expand C z (G · i), ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z)).mono fun _ h i u v =>
    deep.bound (r := 1) ((int i u v).1.mono h.1) h.2 (int i u v).2⟩
  have eA : O (A, 1) = ordOp K (R.tens T d₁) (actOn (Λ.at C z) G) := by
    have d' : Disjoint (R.tens T d₁).sites J.chart.sites := by simp at d; simp [d, d₂]
    rw [eO, ← ordOp_tens_assoc R T J.chart d₁ d', ← ordOp_kronecker_one (R := R.tens T d₁) (ordOp_eq_one.1 J.chart_one) d' (deep.isInt Λ int).ordinary]
    refine congrArg _ (funext fun i => Matrix.ext fun u v => ?_); by_cases e : u.2 = v.2 <;> simp [e, one_apply, mat, actOn, A, Deform.expand, Thin.at]
  have prod {𝕜} {B : P → ∀ i, Matrix (J.Idx i) (J.Idx i) Cl} (h : ∀ i u v, IsFn 𝕜 (B · i u v)) :
      (actOn (Λ.at C z) fun y i => G y i ⊗ₖ B y i) = Λ.mat fun i => A.1 i ⊗ₖ expand C z (B · i) := by
    ext i u v; simp [mat, actOn, A, Deform.expand, Thin.at, (((int i u.2.1 v.2.1).1.hasTaylor z).mul ((h i u.2.2 v.2.2).hasTaylor z)).eq]
  rw [← eA]
  refine ⟨(Commute.prod (.one_left _) (.one_right _)).map O, ?_, fun {𝕜} g fn l => ?_⟩
  · rw [prod (𝕜 := ⊥) (B := fun _ _ => 1) fun i u v => isFn_const (Entries.one u v), eO]
    exact Λ.mat_congr _ _ fun i u v e _ => (coeff_seriesAt ..).trans (by
      classical by_cases h : u = v <;> by_cases k : e = 0 <;> simp [h, k, one_apply, MvPowerSeries.coeff_one])
  rw [prod (𝕜 := 𝕜) fun i u v => by simp only [diagonal_mul]; exact (isFn_const (by split <;> simp)).mul ((fn i v).coeff_taylor _), ← oE,
    ← const (g := jetsOf J g z) (((eventually_ge_atTop 𝕜).and (Coef.eventually_has z)).mono fun _ h i u v => ⟨((fn i v).mono h.1).coeff_mem h.2 _, l i u v⟩)]
  simp only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]; rw [eO]
  refine Λ.mat_congr _ _ fun i u v e l => (coeff_seriesAt ..).trans ?_
  simp only [Submonoid.coe_mul, Pi.mul_apply, cE, diagonal_mul]
  split_ifs with a
  swap; simp
  obtain ⟨w, ew⟩ := J.exists_deg i (d := J.deg i u + e) (by rify; rw [map_add, Nat.cast_add]; nlinarith [(σ.N i).cast_nonneg (α := ℝ)])
  simp [mul_apply, cS, coeff_shift, jetsOf, Jets.jet, coeff_taylor_coeff (fn i v), ← ew, mul_assoc]

end Thin
end SteinbergForms.Length
