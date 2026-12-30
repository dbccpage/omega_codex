import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.EulerProduct.Satake
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ThetaSeries.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Euler

open NumberField GaussianFoundations.Ideles Filter Topology ComplexConjugate
open MeasureTheory hiding integral
open Statement (Eigenform Splitting)

theorem prod_conj_eq {α : Fin 3 → ℂ} (h : IsUnitary α) : (∀ i, α i ≠ 0) ∧ ∀ X, ∏ i, (1 - conj (α i) * X) = ∏ i, (1 - (α i)⁻¹ * X) := by
  have z (i) : α i ≠ 0 := fun z => by simpa [Finset.prod_eq_zero (Finset.mem_univ i) z] using h.1
  have a := h.2
  have b := congrArg conj a
  have c := Complex.inv_eq_conj h.1
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, map_add, map_mul, map_inv₀, Complex.conj_conj] at a b c ⊢
  have k {a b c : ℂ} (_ : a ≠ 0) (_ : b ≠ 0) (_ : c ≠ 0) : a * b + a * c + b * c = a * b * c * (a⁻¹ + b⁻¹ + c⁻¹) := by field_simp; ring
  have p := @k (conj (α 0)) (conj (α 1)) (conj (α 2)) (by simp [z]) (by simp [z]) (by simp [z])
  have q := k (inv_ne_zero (z 0)) (inv_ne_zero (z 1)) (inv_ne_zero (z 2))
  rw [← b, ← c] at p
  simp only [inv_inv] at q
  exact ⟨z, fun X => by linear_combination X ^ 2 * (p - q) - X * a + X ^ 3 * c⟩

variable [Datum] {v : Place E} {f : Eigenform E D} {χ : Global} {s : ℂ}

def factor (f : Eigenform E D) (χ : Global) (s : ℂ) (v : Place E) : ℂ := ∏ i, (1 - f.α v i * value χ v * (pnorm v : ℂ) ^ (-s))

def Cuts (v : Place E) (c : ℂ) (H : AdelicAlgebraˣ → ℂ) : Prop := Integrable H → ∫ g : AdelicAlgebraˣ, (if ‖ev v (reducedNorm₂ g.1)‖ = 1 then H g else 0) = c * ∫ g, H g

def quasi (χ : Global) (s : ℂ) : AdelicAlgebraˣ →* ℂ where
  toFun g := χ (det g : Idele E) * (size g : ℂ) ^ s
  map_one' := by simp
  map_mul' a b := by simp [Complex.mul_cpow_ofReal_nonneg (size_pos a).le (size_pos b).le, mul_mul_mul_comm]

theorem quasi_apply (g) : quasi χ s g = χ (det g : Idele E) * (size g : ℂ) ^ s := rfl

theorem quasi_gl (z : depth v ((Local.prime v).comp χ) = 0) (ι : Splitting v D) {m} {n : ℕ} (e : ‖(Units.val m).det‖ = ‖pi v‖ ^ n) :
    quasi χ s (gl ι m) = (value χ v * (pnorm v : ℂ) ^ (-s)) ^ n := by
  have := depth_eq_zero.1 z (m.det / Units.mk0 (pi v) pi_ne_zero ^ n) (by simp [e, -norm_pi])
  rw [map_div, div_eq_one, map_pow, comp_eq, comp_eq] at this
  rw [quasi_apply, size, MonoidHom.comp_apply, det_gl, this, inorm_atFin, Matrix.GeneralLinearGroup.val_det_apply, e, value, ite_eq_left z, mul_pow]
  congr 1
  rw [norm_pi, inv_pow, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by positivity), ← Complex.cpow_neg]
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem reducedNorm_mul_gl_of_ne {w} (n : w ≠ v) (ι : Splitting v D) (g : AdelicAlgebraˣ) (m) : ev w (reducedNorm₂ (g * gl ι m).1) = ev w (reducedNorm₂ g.1) := by
  rw [Units.val_mul, map_mul, map_mul, ← val_det (gl ι m), det_gl, ev_atFin_ne n, mul_one]

abbrev glAt (ι : Splitting v D) : AdelicAlgebraˣ →* GL (Fin 3) (v.adicCompletion E) := Units.map (mat ι).toMonoidHom

@[simp] theorem glAt_gl (ι : Splitting v D) (m) : glAt ι (gl ι m) = m := Units.ext (mat_gl ι m)

theorem exists_outside (z : depth v ((Local.prime v).comp χ) = 0) (h) : ∃ o : AdelicAlgebraˣ → ℂ, (∀ g m, o (g * gl (f.ι v h) m) = o g) ∧
    ∀ g : AdelicAlgebraˣ, mat (f.ι v h) g ∈ whole _ → outside f χ g = o g := by
  refine ⟨fun g => outside f χ (g * gl (f.ι v h) (glAt (f.ι v h) g)⁻¹).1, fun g m => congrArg (outside f χ ·.1 : AdelicAlgebraˣ → ℂ) ?_, fun g a => ?_⟩
  · simp only [map_mul, glAt_gl, map_inv]; group
  have : (g * gl (f.ι v h) (glAt (f.ι v h) g)⁻¹).1 ∈ order f ↔ g.1 ∈ order f := by
    rw [mem_order, mem_order]
    refine forall₂_congr fun w _ => ?_
    rw [Units.val_mul, map_mul]
    obtain rfl | n := eq_or_ne w v
    · rw [mat_gl]; exact iff_of_true ((congrArg (· ∈ whole _) (glAt _ g).mul_inv).mpr (one_mem _)) a
    · rw [mat_gl_ne _ _ n, mul_one]
  by_cases b : g.1 ∈ order f
  · refine (outside_eq b).trans (.symm ((outside_eq (this.2 b)).trans (Finset.prod_congr rfl fun w m => ?_)))
    rw [reducedNorm_mul_gl_of_ne (by rintro rfl; exact (mem_ramified.1 m).1 z)]
  · exact (outside_eq_zero b).trans (outside_eq_zero (mt this.1 b)).symm

theorem cuts_ramified (z : depth v ((Local.prime v).comp χ) ≠ 0) (h : v ∉ f.S) {H : AdelicAlgebraˣ → ℂ} (e : ∀ g : AdelicAlgebraˣ, outside f χ g = 0 → H g = 0) :
    Cuts v 1 H := fun _ => by
  rw [one_mul]; congr 1; ext g
  refine ite_eq_left_iff.2 fun n => (e g ?_).symm
  by_cases b : g.1 ∈ order f
  · exact (outside_eq b).trans (Finset.prod_eq_zero (mem_ramified.2 ⟨z, h⟩) (dirichlet_eq_zero z n))
  · exact outside_eq_zero b

variable [HasTheta]

section
variable (h : v ∉ f.S) (x : AdelicAlgebraˣ) {y : AdelicAlgebraˣ} (e : mat (f.ι v h) y = 1) {u : AdelicAlgebraˣ → ℂ} (i : ∀ g m, u (g * gl (f.ι v h) m) = u g)
include e i

theorem cuts_direct : Cuts v (factor f χ s v)
    fun g => u g * (conj (outside f χ g) * (f.φ (x * g * y : AdelicAlgebraˣ) * χ (det g)) * (size g : ℂ) ^ (s + 1)) := by
  have := HasTheta.right
  obtain z | z := ne_or_eq (depth v ((Local.prime v).comp χ)) 0
  · rw [show factor f χ s v = 1 by simp [factor, value, z]]; exact cuts_ramified z h fun g e => by simp [e]
  obtain ⟨o, j, p⟩ := exists_outside z h
  have S := ((satake f h).translate x (commute_gl _ e)).mul (u := fun g => u g * conj (o g) * quasi χ (s + 1) g)
    (z := value χ v * (pnorm v : ℂ) ^ (-(s + 1))) fun g m n d => by rw [i, j, map_mul, quasi_gl z _ d]; ring
  intro int
  convert S.integral (glAt (f.ι v h)) (glAt_gl _) (isOpen_whole.preimage ((continuous_mat _).comp Units.continuous_val)).measurableSet int
    fun g => ?_ using 2
  · simp
  · have n : (pnorm v : ℂ) ≠ 0 := mod_cast (one_lt_pnorm v).ne_bot
    exact Finset.prod_congr rfl fun _ _ => by rw [neg_add, Complex.cpow_add _ _ n, Complex.cpow_neg_one]; field_simp
  · split_ifs with a
    · rw [p g a, quasi_apply]; ring
    · simp [outside_eq_zero fun m => a (mem_order.1 m v h)]

theorem cuts_dual : Cuts v (conj (factor f χ (conj s) v))
    fun g => u g * (outside f χ g * (f.φ (x * g⁻¹ * y : AdelicAlgebraˣ) * χ (det g⁻¹)) * (size g : ℂ) ^ (s + 1)) := by
  have := HasTheta.right
  have := HasTheta.inv
  obtain z | z := ne_or_eq (depth v ((Local.prime v).comp χ)) 0
  · rw [show conj (factor f χ _ v) = 1 by simp [factor, value, z]]; exact cuts_ramified z h fun g e => by simp [e]
  obtain ⟨o, j, p⟩ := exists_outside z h
  obtain ⟨ne, un⟩ := prod_conj_eq (HasTheta.unitary f v h)
  have left (g : AdelicAlgebraˣ) (m) : gl (f.ι v h) m * g = g * gl (f.ι v h) ((glAt (f.ι v h) g)⁻¹ * (m * glAt (f.ι v h) g)) := Units.ext <| by
    rw [Units.val_mul, Units.val_mul, gl_mul, mul_gl, mul_sub_one, sub_one_mul]
    congr 3; exact ((glAt _ g).mul_inv_cancel_left _).symm
  have S := (((satake f h).translate x (commute_gl _ e)).flip ne).mul (u := fun g => u g⁻¹ * o g⁻¹ * quasi χ (-(s + 1)) g)
    (z := (value χ v * (pnorm v : ℂ) ^ (s + 1))⁻¹) fun g m n d => by
      have := quasi_gl (s := -(s + 1)) z (f.ι v h) (m := (flip m)⁻¹) (n := n) (by simpa [det_flip] using d)
      rw [map_inv, map_inv, inv_eq_iff_eq_inv, neg_neg, ← inv_pow] at this
      rw [MonoidHom.comp_apply, mul_inv_rev g, ← map_inv, left, i, j, map_mul, this]; ring
  intro int
  rw [← integral_inv_eq_self, ← integral_inv_eq_self fun g => u g * _]
  convert S.integral (flip.comp (glAt (f.ι v h))) (by simp) (by
    simp only [MonoidHom.comp_apply, flip_mem_whole]
    exact (isOpen_whole.preimage ((continuous_mat _).comp Units.continuous_coe_inv)).measurableSet) int.comp_inv fun g => ?_ using 2
  · ext g
    refine if_congr ?_ rfl rfl
    rw [← val_det, map_inv, ev_inv]; simp [det_flip]
  · have n : (pnorm v : ℂ) ≠ 0 := mod_cast (one_lt_pnorm v).ne_bot
    simp only [factor, map_prod, map_sub, map_one, mul_assoc, map_mul, un]
    refine Finset.prod_congr rfl fun _ _ => ?_
    rw [← map_neg, ← Complex.conj_natCast, ← Complex.conj_cpow _ _ (by simp [Real.pi_ne_zero.symm]), ← Complex.inv_eq_conj (z := value χ v) (by simp [value, z])]
    simp only [Complex.conj_natCast, Complex.cpow_add _ _ n, Complex.cpow_neg, Complex.cpow_one]; field_simp
  · split_ifs with a <;> rw [MonoidHom.comp_apply, flip_mem_whole] at a
    · rw [p g⁻¹ a, quasi_apply, inv_inv, map_inv size, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (size_pos g).le, Complex.cpow_neg]; ring
    · simp [outside_eq_zero (x := g⁻¹.1) fun m => a (mem_order.1 m v h)]

end

omit [HasTheta] in
theorem reduces {Φ} (i : Inside f Φ) {H : AdelicAlgebraˣ → ℂ} {P : {v // v ∉ f.S} → ℂ} {c} (p : HasProd P c⁻¹) (z : c ≠ 0)
    (o : ∀ g : AdelicAlgebraˣ, g.1 ∉ order f → H g = 0)
    (cut : ∀ v h (u : AdelicAlgebraˣ → ℂ), (∀ g m, u (g * gl (f.ι v h) m) = u g) → Cuts v (P ⟨v, h⟩) fun g => u g * H g) :
    Reduces f c fun g => Φ g * H g := fun int => by
  classical
  have : Countable (Place E) := Set.countable_univ_iff.1 <|
    (Automorphic.summable_pnorm (F := E) one_lt_two).countable_support.mono fun v _ => inv_ne_zero (Real.rpow_pos_of_pos (pnorm_pos v) _).ne'
  let U (T : Finset {v // v ∉ f.S}) := {g : AdelicAlgebraˣ | ∀ v ∈ T, ‖ev v.1 (reducedNorm₂ g.1)‖ = 1}
  have m (T) : MeasurableSet (U T) := by
    simp only [U, Set.ofPred_forall]
    exact (isClosed_biInter fun v _ => isClosed_eq (by fun_prop) continuous_const).measurableSet
  have e (T) : ∫ g in U T, Φ g * H g = (∏ v ∈ T, P v) * ∫ g : AdelicAlgebraˣ, Φ g * H g := by
    induction T using Finset.induction with
    | empty => simp [U]
    | insert v T n ih =>
      have k := funext fun g => Set.indicator_mul_left (i := g) (U T) (fun g => Φ g) H
      rw [Finset.prod_insert n, mul_assoc, ← ih, ← integral_indicator (m _), ← integral_indicator (m _), k]
      refine .trans ?_ (cut v v.2 _ (fun g a => ?_) (k ▸ int.indicator (m T)))
      · simp only [Set.indicator_apply, U, Set.mem_ofPred_eq, Finset.forall_mem_insert, ite_and, ite_mul, zero_mul]
      · have : g * gl (f.ι v v.2) a ∈ U T ↔ g ∈ U T := forall₂_congr fun w t => by rw [reducedNorm_mul_gl_of_ne (Subtype.coe_ne_coe.2 (ne_of_mem_of_not_mem t n))]
        simp only [Set.indicator_apply, this, Units.val_mul, mul_gl, i _ _ _ _]
  have := tendsto_setIntegral_of_antitone m (fun _ _ l _ h v t => h v (Finset.mem_of_subset l t)) ⟨∅, int.integrableOn⟩
  simp only [e] at this
  refine (inv_mul_eq_iff_eq_mul₀ z).1 ((tendsto_nhds_unique (Tendsto.mul_const _ p) this).trans ?_)
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (.iInter m) (fun g a => Set.mem_iInter.2 fun _ v _ => (mem_core.1 a).2 v v.2) fun g a => ?_
  rw [o g fun b => a.2 (mem_core.2 ⟨b, fun v h => Set.mem_iInter.1 a.1 {⟨v, h⟩} ⟨v, h⟩ (by simp)⟩), mul_zero]

theorem exists_hasProd (f : Eigenform E D) (χ) (l : 5 < s.re) : ∃ c ≠ 0, HasProd (fun v : {v // v ∉ f.S} => factor f χ s v) c := by
  have b (i) (v : {v // v ∉ f.S}) : ‖-(f.α v i * value χ v * (pnorm v.1 : ℂ) ^ (-s))‖ ≤ (pnorm v.1 : ℝ) ^ (-(s.re - 3)) := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm _).le, neg_sub, sub_eq_add_neg, Real.rpow_add (pnorm_pos _)]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (mod_cast HasTheta.le f v v.2 i)) (by positivity)
    unfold value; split <;> simp
  have t (i) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (b i)
    (((Automorphic.summable_pnorm (F := E) (σ := s.re - 3) (by linarith)).congr fun v => (Real.rpow_neg (pnorm_pos v).le _).symm).subtype _)
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun i _ => tprod_one_add_ne_zero_of_summable (fun v z => ?_) (t i),
    hasProd_prod (s := .univ) fun i _ => (multipliable_one_add_of_summable (t i)).hasProd⟩
  have := (b i v).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_pnorm' _) (by linarith))
  simp [eq_neg_of_add_eq_zero_right z] at this

instance : HasEuler := by
  have k (f χ) {s : ℂ} (l : 5 < s.re) : product f χ s ≠ 0 ∧ HasProd (fun v : {v // v ∉ f.S} => factor f χ s v) (product f χ s)⁻¹ ∧
      HasProd (fun v : {v // v ∉ f.S} => (factor f χ s v)⁻¹) (product f χ s) := by
    obtain ⟨c, z, p⟩ := exists_hasProd f χ l
    have q : HasProd (fun v : {v // v ∉ f.S} => (factor f χ s v)⁻¹) c⁻¹ := (Tendsto.inv₀ p z).congr (by simp)
    rw [show product f χ s = c⁻¹ by simpa [product, factor] using q.tprod_eq, inv_inv]; exact ⟨inv_ne_zero z, p, q⟩
  refine ⟨fun f χ s l => by simpa [factor] using (k f χ l).2.2, fun f χ s l => (k f χ l).1, fun {f Φ} χ s x y l i e => ?_, fun {f Φ} χ s x y l i e => ?_⟩
  · have := reduces i (k f χ l).2.1 (k f χ l).1 (cut := fun v h _ => cuts_direct h x (e v h)) fun g n => by simp [outside_eq_zero n]
    convert this using 2; ring
  · obtain ⟨z, p, -⟩ := k f χ (s := conj s) l
    have p : HasProd (fun v : {v // v ∉ f.S} => conj (factor f χ (conj s) v)) _ := p.map conj Complex.continuous_conj
    rw [map_inv₀] at p
    have := reduces i p (by simpa using z) (cut := fun v h _ => cuts_dual h x (e v h)) fun g n => by simp [outside_eq_zero n]
    convert this using 2; ring

end SteinbergRankThree.Analysis.Standard.Euler
