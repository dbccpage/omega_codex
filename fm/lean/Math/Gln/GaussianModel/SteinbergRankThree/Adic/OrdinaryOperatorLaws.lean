import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperator
import Gln.GaussianModel.SteinbergRankThree.Adic.Rank
import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Topology Matrix
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {ι κ μ : σ → Type} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (R : Chart ι) (R' : Chart κ)
  {a b : ∀ i, Matrix (ι i) (ι i) Cl} {r t : ℝ} {c d : σ → Cl}

theorem ordOp_of_not (h : ¬Ordinary a) : ordOp K R a = 0 := Bop.ext (ordMap_of_not R h)

theorem ordOp_congr (e : ∀ᶠ i in σ.𝒰, a i = b i) : ordOp K R a = ordOp K R b := Bop.ext (ordMap_congr R e)

theorem ordOp_null (n : NullMatrix a) : ordOp K R a = 0 := Bop.ext (ordMap_null R n)

@[simp] theorem ordOp_zero : ordOp K R (fun _ => 0) = 0 := ordOp_null R .zero

theorem ordOp_add (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordOp K R fun i => a i + b i) = ordOp K R a + ordOp K R b :=
  Bop.ext (ordMap_add R h k)

theorem ordOp_sub (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) : (ordOp K R fun i => a i - b i) = ordOp K R a - ordOp K R b :=
  Bop.ext (ordMap_sub R h k)

@[simp] theorem ordOp_neg : (ordOp K R fun i => -a i) = -ordOp K R a := Bop.ext (ordMap_neg R)

theorem ordOp_sum {α : Type*} {s : Finset α} {a : α → ∀ i, Matrix (ι i) (ι i) Cl} (h : ∀ j ∈ s, Ordinary (a j) := by intros; fun_prop) :
    (ordOp K R fun i => ∑ j ∈ s, a j i) = ∑ j ∈ s, ordOp K R (a j) := Bop.ext (by simpa using ordMap_sum R h)

theorem ordOp_congr_null (n : NullMatrix fun i => a i - b i) (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    ordOp K R a = ordOp K R b := Bop.ext (ordMap_congr_null R n h k)

theorem ordOp_mul [∀ i, Fintype (ι i)] (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordOp K R fun i => a i * b i) = ordOp K R a * ordOp K R b := Bop.ext (ordMap_mul R h k)

@[simp] theorem ordOp_one_mul [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a) : ordOp K R (fun _ => 1) * ordOp K R a = ordOp K R a := Bop.ext (ordMap_one_mul R a)

@[simp] theorem ordOp_mul_one [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a) : ordOp K R a * ordOp K R (fun _ => 1) = ordOp K R a := Bop.ext (ordMap_mul_one R a)

@[simp] theorem ordOp_unit : ordOp K (.unit σ) (fun _ => 1) = 1 := Bop.ext ordMap_unit

variable {R} in
theorem ordOp_eq_one : ordOp K R a = 1 ↔ ordMap K R a = 1 := Bop.ext_iff

theorem on_ordOp (a) : (ordOp K R a).On R.sites := on_ordMap R a

@[simp] theorem perm_ordOp (g : Equiv.Perm Site) (a) : g • ordOp K R a = ordOp K (R.move g) a := Bop.ext (perm_ordMap R g a)

theorem commute_ordOp (d : Disjoint R.sites R'.sites) (a b) : Commute (ordOp K R a) (ordOp K R' b) := Bop.ext (commute_ordMap R R' d a b)

theorem Bop.On.commute_ordOp {S} {x : Bop K} (h : x.On S) (d : Disjoint S R.sites) (a) : Commute x (ordOp K R a) := h.commute (on_ordOp R a) d

theorem ordOp_kronecker (d) {b : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordOp K (R.tens R' d) fun i => a i ⊗ₖ b i) = ordOp K R a * ordOp K R' b := Bop.ext (ordMap_kronecker R R' d h k)

theorem ordOp_reindex (e : ∀ i, κ i ≃ ι i) (a : ∀ i, Matrix (ι i) (ι i) Cl) :
    (ordOp K (R.comap fun i => (e i).toEmbedding) fun i => (a i).submatrix (e i) (e i)) = ordOp K R a := Bop.ext (ordMap_reindex R e a)

theorem ordOp_tens_comm (d) (a : ∀ i, Matrix (ι i × κ i) (ι i × κ i) Cl) :
    (ordOp K (R'.tens R (.symm d)) fun i => (a i).submatrix .swap .swap) = ordOp K (R.tens R' d) a := Bop.ext (ordMap_tens_comm R R' d a)

theorem ordOp_tens_assoc (R'' : Chart μ) (d₁ d₂ d₃ d₄) (a : ∀ i, Matrix (ι i × κ i × μ i) (ι i × κ i × μ i) Cl) :
    (ordOp K ((R.tens R' d₁).tens R'' d₂) fun i => (a i).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)) = ordOp K (R.tens (R'.tens R'' d₃) d₄) a :=
  Bop.ext (ordMap_tens_assoc ..)

theorem ordOp_comap [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] (e : ∀ i, κ i ↪ ι i) {a : ∀ i, Matrix (κ i) (κ i) Cl} (h : Ordinary a := by fun_prop) :
    ordOp K (R.comap e) a = ordOp K R fun i => (Adic.incl Cl (e i) * a i * (Adic.incl Cl (e i))ᵀ :) := Bop.ext (ordMap_comap R e h)

theorem ordOp_fst [∀ i, DecidableEq (κ i)] (R : Chart fun i => ι i × κ i) (h : Ordinary a := by fun_prop) :
    ordOp K R.fst a = ordOp K R fun i => a i ⊗ₖ 1 := Bop.ext (ordMap_fst R h)

variable {R R'} in
theorem ordOp_kronecker_one [∀ i, DecidableEq (κ i)] (o : ordMap K R' (fun _ => 1) = 1) (d) (h : Ordinary a := by fun_prop) :
    (ordOp K (R.tens R' d) fun i => a i ⊗ₖ 1) = ordOp K R a := Bop.ext (ordMap_kronecker_one o d h)

variable {R R'} in
theorem ordOp_one_kronecker [∀ i, DecidableEq (κ i)] (o : ordMap K R' (fun _ => 1) = 1) (d) (h : Ordinary a := by fun_prop) :
    (ordOp K (R'.tens R d) fun i => 1 ⊗ₖ a i) = ordOp K R a := Bop.ext (ordMap_one_kronecker o d h)

theorem rank_ordOp [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (h : Ordinary a := by fun_prop) :
    (ordOp K R a).rank = (ordOp K R fun _ => 1).rank * ordRank a := rk_ordMap R h

theorem rank_ordOp_le [∀ i, Fintype (ι i)] (a) : (ordOp K R a).rank ≤ ordRank a := by
  classical
  by_cases h : Ordinary a
  exacts [(rank_ordOp R h).trans_le (mul_le_of_le_one_left (ordRank_nonneg a) (Bop.rank_le_one _)), by simp [ordOp_of_not R h, ordRank_nonneg]]

variable {R} in
theorem rank_ordOp_of_one [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (o : ordMap K R (fun _ => 1) = 1) (h : Ordinary a := by fun_prop) :
    (ordOp K R a).rank = ordRank a := rk_ordMap_of_one o h

theorem norm_ordOp_le_of_forall (p : 0 ≤ r) (h : ∀ s > r, ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ s ^ σ.N i) : ‖ordOp K R a‖ ≤ r := by
  by_cases o : Ordinary a; swap; · simpa [ordOp_of_not R o]
  refine Bop.norm_le_of_forall p fun t l => ?_
  rw [val_ordOp, ordMap_eq R o]; exact AdicField.act_le R o (by simpa only [Real.rpow_mul_natCast (Nat.cast_nonneg _)] using h _ l)

theorem norm_ordOp_le_of_mul (p : 0 ≤ r) (C : ℝ) (h : ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ C * r ^ σ.N i) : ‖ordOp K R a‖ ≤ r := 
  norm_ordOp_le_of_forall R p fun s l => by
    filter_upwards [h, σ.tendsto_N.eventually ((isLittleO_pow_pow_of_lt_left p l).const_mul_left C).eventuallyLE] with i h k u v
    exact (h u v).trans ((le_abs_self _).trans (k.trans_eq (abs_of_pos (pow_pos (p.trans_lt l) _))))

theorem norm_ordOp_le (p : 0 ≤ r) (h : ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ r ^ σ.N i) : ‖ordOp K R a‖ ≤ r := norm_ordOp_le_of_mul R p 1 (by simpa)

theorem norm_ordOp_le_one {C : ℝ} (h : ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ C) : ‖ordOp K R a‖ ≤ 1 := norm_ordOp_le_of_mul R zero_le_one C (by simpa)

theorem exists_swap_charts [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {R R' : Chart ι} (o : ordMap K R (fun _ => 1) = 1) (o' : ordMap K R' (fun _ => 1) = 1)
    (d : Disjoint R.sites R'.sites) : ∃ s : Bop K, s.On (R.sites ∪ R'.sites) ∧ ‖s‖ ≤ 1 ∧ s * s = 1 ∧ ∀ a, s * ordOp K R a = ordOp K R' a * s := by
  let e i := Equiv.prodComm (ι i) (ι i)
  refine ⟨ordOp K (R.tens R' d) fun i => submatrix 1 (e i) (Equiv.refl _), by simpa using on_ordOp (K := K) (R.tens R' d) _,
    norm_ordOp_le_one (C := 1) _ (.of_forall fun i u v => ?_), ?_, fun a => ?_⟩
  · rw [submatrix_apply, one_apply]; split_ifs <;> simp
  · rw [← ordOp_mul _, ← ordOp_eq_one.2 (chart_one_tens o o' d)]; simp only [one_submatrix_mul]; rfl
  by_cases h : Ordinary a; swap; · simp [ordOp_of_not _ h]
  rw [← ordOp_kronecker_one o' d, ← ordOp_one_kronecker o d, ← ordOp_mul _, ← ordOp_mul _]
  simp only [one_submatrix_mul, mul_submatrix_one]; congr; ext; exact mul_comm ..

variable (K) in
def scalarOp (c : σ → Cl) : Bop K := ordOp K (.unit σ) fun i => c i • 1

@[simp] theorem on_scalarOp (S) (c : σ → Cl) : (scalarOp K c).On S := (on_ordOp ..).mono (by simp)

theorem commute_scalarOp (c : σ → Cl) (x : Bop K) : Commute (scalarOp K c) x := (on_scalarOp _ c).central x

@[simp] theorem perm_scalarOp (g : Equiv.Perm Site) (c : σ → Cl) : g • scalarOp K c = scalarOp K c := (on_scalarOp ∅ c).fixed (by simp)

theorem scalarOp_congr (e : ∀ᶠ i in σ.𝒰, c i = d i) : scalarOp K c = scalarOp K d := ordOp_congr _ (e.mono fun _ e => by rw [e])

@[simp] theorem scalarOp_zero : scalarOp K (fun _ => 0) = 0 := by simp [scalarOp]

@[simp] theorem scalarOp_one : scalarOp K (fun _ => 1) = 1 := by simp [scalarOp]

theorem scalarOp_add (h : OrdScalar c := by fun_prop) (k : OrdScalar d := by fun_prop) : (scalarOp K fun i => c i + d i) = scalarOp K c + scalarOp K d := by
  simp only [scalarOp, add_smul]; exact ordOp_add _

theorem ordOp_smul (k : OrdScalar c := by fun_prop) (h : Ordinary a := by fun_prop) : (ordOp K R fun i => c i • a i) = scalarOp K c * ordOp K R a := by
  rw [scalarOp, ← ordOp_kronecker _ R (by simp)]
  refine Bop.ext ((ordMap_of_links (R' := (Chart.unit σ).tens R (by simp)) (fun _ => .punitProd _) (fun i u v x y => ?_) _).symm.trans
    (ordMap_congr _ (.of_forall fun i => by ext; simp)))
  rw [Chart.links_tens]; simp [Chart.Links, Chart.unit]

theorem scalarOp_mul (h : OrdScalar c := by fun_prop) (k : OrdScalar d := by fun_prop) : (scalarOp K fun i => c i * d i) = scalarOp K c * scalarOp K d := by
  rw [scalarOp]; simp only [mul_smul]; exact ordOp_smul _

instance : Algebra Cl (Bop K) := RingHom.toAlgebra'
  ⟨⟨⟨fun c => scalarOp K fun _ => c, scalarOp_one⟩, fun _ _ => scalarOp_mul⟩, scalarOp_zero, fun _ _ => scalarOp_add⟩ fun _ => commute_scalarOp _

theorem scalarOp_const (c : Cl) : scalarOp K (fun _ => c) = algebraMap Cl _ c := rfl

@[simp] theorem ordOp_const_smul (c : Cl) (a : ∀ i, Matrix (ι i) (ι i) Cl) : (ordOp K R fun i => c • a i) = c • ordOp K R a := by
  obtain rfl | z := eq_or_ne c 0; · simp
  by_cases h : Ordinary a
  exacts [ordOp_smul R, by rw [ordOp_of_not R h, ordOp_of_not R fun k => h (by simpa [z] using k.smul (.const c⁻¹)), smul_zero]]

theorem Bop.On.smul {S} {x : Bop K} (h : x.On S) (c : Cl) : (c • x).On S := (on_scalarOp ..).mul h

instance : SMulCommClass (Equiv.Perm Site) Cl (Bop K) := ⟨fun g c x => by simp [Algebra.smul_def, ← scalarOp_const]⟩

theorem Bop.norm_smul_le (c : Cl) (x : Bop K) : ‖c • x‖ ≤ ‖x‖ := 
  (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_ordOp_le_one (C := ‖c‖) _ (by simp)))

theorem Bop.norm_smul {c : Cl} (z : c ≠ 0) (x : Bop K) : ‖c • x‖ = ‖x‖ := (norm_smul_le c x).antisymm (by simpa [z] using norm_smul_le c⁻¹ (c • x))

theorem norm_scalarOp_mul (c : σ → Cl) (x : Bop K) : ‖scalarOp K c * x‖ = ‖scalarOp K c‖ * ‖x‖ := (on_scalarOp ∅ c).norm_mul (on_univ _) (by simp)

theorem OrdScalar.inv (h : OrdScalar c) (l : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ‖(c i)⁻¹‖ ≤ Real.exp (C * σ.N i)) : OrdScalar fun i => (c i)⁻¹ :=
  ⟨l, h.coef.imp fun _ h => h.mono fun _ => inv_mem⟩

theorem scalarOp_mul_inv (z : ∀ᶠ i in σ.𝒰, c i ≠ 0) (h : OrdScalar c := by fun_prop) (k : OrdScalar fun i => (c i)⁻¹ := by fun_prop) :
    (scalarOp K c * scalarOp K fun i => (c i)⁻¹) = 1 := by rw [← scalarOp_mul, scalarOp_congr (z.mono fun _ => mul_inv_cancel₀), scalarOp_one]

theorem scalarOp_inv (n : scalarOp K c ≠ 0) : (OrdScalar fun i => (c i)⁻¹) ∧ (scalarOp K c * scalarOp K fun i => (c i)⁻¹) = 1 := by
  have h : OrdScalar c := OrdScalar.iff_ordinary.2 ((of_not_not (mt (ordOp_of_not _) n)).congr (.of_forall fun _ => by ext; simp))
  obtain ⟨C, l⟩ : ∃ C, ∀ᶠ i in σ.𝒰, Real.exp (C * σ.N i) < ‖c i‖ := by simpa [nullMatrix_iff] using mt (ordOp_null _) n
  have k := h.inv ⟨-C, l.mono fun i l => by grw [norm_inv, neg_mul, Real.exp_neg, l]⟩
  exact ⟨k, scalarOp_mul_inv (l.mono fun _ l => norm_pos_iff.1 ((Real.exp_pos _).trans l))⟩

theorem norm_scalarOp (z : ∀ᶠ i in σ.𝒰, c i ≠ 0) (l : Tendsto (fun i => Real.logb ℓ ‖c i‖ / σ.N i) σ.𝒰 (𝓝 (-t))) (h : OrdScalar c := by fun_prop) :
    ‖scalarOp K c‖ = (ℓ : ℝ) ^ (-t) := by
  have key {c : σ → Cl} {t : ℝ} (z : ∀ᶠ i in σ.𝒰, c i ≠ 0) (l : Tendsto (fun i => Real.logb ℓ ‖c i‖ / σ.N i) σ.𝒰 (𝓝 (-t))) (s) (p : s > (ℓ : ℝ) ^ (-t)) :
      ∀ᶠ i in σ.𝒰, ∀ u v, ‖(c i • 1 : Matrix Unit Unit Cl) u v‖ ≤ s ^ σ.N i := by
    obtain ⟨s, rfl⟩ := Bop.exists_rpow (lt_of_le_of_lt (by positivity) p)
    filter_upwards [z, l.eventually_le_const ((Real.rpow_lt_rpow_left_iff Bop.one_lt).1 p)] with i z l
    rw [div_le_iff₀ (mod_cast σ.N_pos i), Real.logb_le_iff_le_rpow Bop.one_lt (norm_pos_iff.2 z), Real.rpow_mul_natCast (by simp)] at l; simpa using l
  have k := key (c := fun i => (c i)⁻¹) (t := -t) (by simpa using z) (by simpa [neg_div] using l.neg)
  have o : OrdScalar fun i => (c i)⁻¹ := h.inv (by simpa [Adic.Bounded] using bounded_iff_pow.2 ⟨_, by positivity, k _ (lt_add_one _)⟩)
  have := norm_mul_le_of_le (le_refl ‖scalarOp K c‖) (show ‖scalarOp K fun i => (c i)⁻¹‖ ≤ _ from norm_ordOp_le_of_forall _ (by positivity) k)
  rw [scalarOp_mul_inv z, norm_one, Real.rpow_neg (by simp) (-t), le_mul_inv_iff₀ (Real.rpow_pos_of_pos (one_pos.trans Bop.one_lt) _), one_mul] at this
  exact this.antisymm' (norm_ordOp_le_of_forall _ (by positivity) (key z l))

theorem tendsto_ellPow (t : ℝ) : Tendsto (fun i : σ => Real.logb ℓ ‖ellPow t i‖ / σ.N i) σ.𝒰 (𝓝 (-t)) := by
  have := (tendsto_bdd_div_atTop_nhds_zero (.of_forall fun i => Int.fract_nonneg (t * σ.N i)) (.of_forall fun _ => (Int.fract_lt_one _).le) σ.tendsto_cast).sub_const t
  convert this using 2 with i; swap; · simp
  have := σ.N_pos i
  rw [ellPow, norm_zpow, norm_ell, _root_.inv_zpow, Real.logb_inv, ← Real.rpow_intCast, Real.logb_rpow (one_pos.trans Bop.one_lt) Bop.one_lt.ne', Int.fract]
  field_simp; ring

@[simp] theorem norm_scalarOp_ellPow (t : ℝ) : ‖scalarOp K (ellPow t)‖ = (ℓ : ℝ) ^ (-t) := norm_scalarOp (by simp) (tendsto_ellPow t)

@[simp] theorem norm_scalarOp_ellPow_inv (t : ℝ) : ‖scalarOp K fun i => (ellPow t i)⁻¹‖ = (ℓ : ℝ) ^ t := by
  rw [norm_scalarOp (t := -t) (by simp) (by simpa [neg_div] using (tendsto_ellPow (σ := σ) t).neg), neg_neg]

theorem act_diag_scalarOp {α : Type} [Finite α] (e : ‖scalarOp K c‖ = (ℓ : ℝ) ^ (-t)) (M : K.Mod α) :
    (Reduction.ValuationRanks.Valuations.diag α (scalarOp K c).val).act M = twist t M := by
  have i := (scalarOp_inv (norm_pos_iff.1 (e ▸ Real.rpow_pos_of_pos (one_pos.trans Bop.one_lt) _))).2
  have n := congr(‖$i‖)
  rw [norm_scalarOp_mul, e, norm_one] at n
  refine ((on_scalarOp ∅ c).act_diag_le (by simp) e.le).antisymm (twist_le_iff.2 ?_)
  grw [← act_twist, ← (on_scalarOp ∅ _).act_diag_le (by simp) ((eq_inv_of_mul_eq_one_right n).trans (Real.rpow_neg (by simp) _).symm).le,
    ← act_mul, ← map_mul, ← map_mul, i]; simp

theorem act_scalarOp (e : ‖scalarOp K c‖ = (ℓ : ℝ) ^ (-t)) (M : K.Mod Unit) : (scalarOp K c).val.act M = twist t M := by
  simpa using act_diag_scalarOp e M

@[simp] theorem act_ellPow (t : ℝ) (M : K.Mod Unit) : (scalarOp K (ellPow t)).val.act M = twist t M := act_scalarOp (by simp) M

theorem exists_ordOp_eq_of_norm_lt [∀ i, Fintype (ι i)] (l : ‖ordOp K R a‖ < r) :
    ∃ b, Ordinary b ∧ (∀ᶠ i in σ.𝒰, ∀ u v, ‖b i u v‖ ≤ r ^ σ.N i) ∧ ordOp K R b = ordOp K R a := by
  classical
  have pos := (norm_nonneg _).trans_lt l
  by_cases h : Ordinary a; swap; · exact ⟨_, .zero, .of_forall (by simp [pos.le]), by simp [ordOp_of_not R h]⟩
  obtain ⟨t, rfl⟩ := Bop.exists_rpow pos
  obtain ⟨p, b, _, _, e⟩ : ∃ p b : ∀ i, Matrix (ι i) (ι i) Cl, Ordinary p ∧ Ordinary b ∧ ∀ᶠ i in σ.𝒰, p i * p i = p i ∧
      (∀ u v, ‖(ellPow (-t) i • a i * p i) u v‖ ≤ 1) ∧ (∀ u v, ‖b i u v‖ ≤ 1) ∧ p i + b i * ellPow (-t) i • a i = 1 := by
    obtain ⟨𝕜, m, -, e⟩ := (h.smul (.ellPow (-t))).eventually_lift.exists
    choose Y p b k u v w using fun i => Adic.exists_threshold (m i)
    refine ⟨_, _, .of_bounded (Adic.bounded_proj k), .of_bounded (.of_le_one v), e.mono fun i e => ?_⟩
    simp only [e, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), w, (k i).mul_eq (k i) le_rfl]; exact ⟨trivial, u i, v i, Matrix.map_one _ (map_zero _) (map_one _)⟩
  have small : ‖ordOp K R fun i => 1 - p i‖ < 1 := by
    grw [← ordOp_congr R (e.mono fun _ e => eq_sub_of_add_eq' e.2.2.2), ordOp_mul R, norm_mul_le, norm_ordOp_le_one R (e.mono fun _ e => e.2.2.1)]
    rwa [one_mul, ordOp_smul R, norm_scalarOp_mul, norm_scalarOp_ellPow, Real.rpow_neg (by simp), inv_mul_lt_one₀ pos]
  have := norm_mul_le (ordOp K R fun i => 1 - p i) (ordOp K R fun i => 1 - p i)
  rw [← ordOp_mul R, ordOp_congr R (e.mono fun _ e => (IsIdempotentElem.one_sub e.1).eq)] at this
  have z : (ordOp K R fun i => 1 - p i) = 0 := norm_le_zero_iff.1 (by nlinarith)
  rw [ordOp_sub R, sub_eq_zero] at z
  refine ⟨fun i => a i * p i, by fun_prop, e.mono fun i e u v => ?_, by rw [ordOp_mul R, ← z, ordOp_mul_one]⟩
  have := e.2.1 u v
  rw [Matrix.smul_mul, Matrix.smul_apply, norm_smul, ellPow, norm_zpow, norm_ell, _root_.inv_zpow, inv_mul_le_one₀ (zpow_pos (one_pos.trans Bop.one_lt) _)] at this
  grw [this, ← Real.rpow_mul_natCast (by simp), ← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (Int.floor_le _)

end SteinbergRankThree
