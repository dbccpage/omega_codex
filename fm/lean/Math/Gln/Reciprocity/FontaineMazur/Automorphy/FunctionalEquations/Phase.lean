import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.LocalTerms
import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real Polynomial

namespace FontaineMazurTheory.Automorphy.Completion.Equations

open Character Character.Euler
open BaseChangeAndInduction.SupportCharacterSeparation (Ent IsEulerProductFarRight ent_evq_of_eval_zero_eq_one)
open AutomorphicRepresentationsGL (evq)

def phase (f : ℂ → ℂ) (t : ℝ) : ℝ := (logDeriv f (1 / 2 + t * I)).re

variable {f g Q : ℂ → ℂ} {θ θ' : ℝ → ℝ}

theorem eventually_ne_zero (hf : Ent f) (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, f s ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf.mer.1 z trivial)).1 (hf.mer.2 z)

theorem ae_ne_zero (hf : Ent f) : ∀ᵐ t : ℝ, f (1 / 2 + t * I) ≠ 0 := ae_line fun z _ => eventually_ne_zero hf z

theorem phase_mul (hf : Ent f) (hg : Ent g) : ∀ᵐ t, phase (fun s => f s * g s) t = phase f t + phase g t :=
  ((ae_ne_zero hf).and (ae_ne_zero hg)).mono fun _ h => congrArg re (logDeriv_mul _ h.1 h.2 (hf.1 _) (hg.1 _))

theorem phase_prod {ι : Type} (S : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i, Ent (f i)) :
    ∀ᵐ t, phase (fun s => ∏ i ∈ S, f i s) t = ∑ i ∈ S, phase (f i) t :=
  (S.eventually_all.2 fun i _ => ae_ne_zero (hf i)).mono fun _ h => (congrArg re (CompatibilityTheory.logDeriv_prod h fun i _ => (hf i).1 _)).trans (re_sum ..)

theorem phase_one_sub (f : ℂ → ℂ) (t : ℝ) : phase (fun s => f (1 - s)) t = -phase f (-t) := by
  simp only [phase, logDeriv_apply, deriv_comp_const_sub, neg_div, neg_re,
    show 1 - (1 / 2 + t * I) = 1 / 2 + (-t : ℝ) * I by push_cast; ring]

theorem phase_conj (f : ℂ → ℂ) (t : ℝ) : phase (conj ∘ f ∘ conj) t = phase f (-t) := by
  simp only [phase, logDeriv_apply, deriv_conj_conj, Function.comp_apply, ← map_div₀, conj_re,
    show conj (1 / 2 + t * I) = 1 / 2 + (-t : ℝ) * I by simp [map_ofNat]]

theorem ent_conj (hf : Ent f) : Ent (conj ∘ f ∘ conj) :=
  ⟨fun s => by simpa using (hf.1 (conj s)).conj_conj, fun e => hf.2 (funext fun s => by simpa using congrFun e (conj s))⟩

theorem phase_monomial {c : ℂ} (hc : c ≠ 0) {q : ℝ} (hq : 0 < q) (k : ℤ) :
    (Ent fun s => c * (q : ℂ) ^ (-(k * s))) ∧ ∀ t, phase (fun s => c * (q : ℂ) ^ (-(k * s))) t = -(k * Real.log q) := by
  have ne : (q : ℂ) ≠ 0 := mod_cast hq.ne'
  have d (s : ℂ) : HasDerivAt (fun s : ℂ => c * (q : ℂ) ^ (-(k * s))) (c * (q : ℂ) ^ (-(k * s)) * (-(k * Real.log q) : ℝ)) s :=
    ((((hasDerivAt_id' s).const_mul (k : ℂ)).fun_neg.const_cpow (.inl ne)).const_mul c).congr_deriv (by push_cast [ofReal_log hq.le]; ring)
  exact ⟨⟨fun s => (d s).differentiableAt, fun e => hc (by simpa using congrFun e 0)⟩, fun t => by
    rw [phase, logDeriv_apply, (d _).deriv, mul_div_cancel_left₀ _ (by simp [hc, ne]), ofReal_re]⟩

theorem eventually_nhds_of_far {P : ℂ → Prop} (h : ∀ᶠ s in comap re atTop, P s) : ∀ᶠ z in comap re atTop, 1 < z.re ∧ ∀ᶠ s in 𝓝 z, P s := by
  obtain ⟨x, hx, far⟩ := ((atTop_basis' (1 : ℝ)).comap re).eventually_iff.1 h
  exact (tendsto_comap.eventually_gt_atTop x).mono fun z hz => ⟨hx.trans_lt hz, ((continuous_re.tendsto z).eventually_const_le hz).mono far⟩

local instance instNeBotComplexComapRealReAtTop : (comap re atTop).NeBot := atTop_neBot.comap_of_surj re_surjective

theorem eulerPhase_congr {b : ℕ → ℕ → ℂ} (h : EulerPhase b θ) (eq : ∀ᵐ t, θ t = θ' t) : EulerPhase b θ' :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ k => ⟨k.1, k.2.1, (k.2.2.and eq).mono fun _ e => by simp only [e.1, e.2]⟩⟩

theorem eulerPhase_of_quotient {b : ℕ → ℕ → ℂ} {C : ℝ} (hb : SumsLE b C) (hf : Differentiable ℂ f) (hQ : Ent Q)
    (eq : ∀ᶠ s in comap re atTop, f s = Q s * eulerProduct b s) : EulerPhase b fun t => phase f t - phase Q t := by
  refine ⟨⟨C, hb⟩, hb.converges one_lt_two le_rfl,
    fun s => if Q s = 0 then laplace (atoms b) s else logDeriv f s - logDeriv Q s + dirichlet (atoms b) 2,
    fun z => (((meromorphic_logDeriv hf z).sub (meromorphic_logDeriv hQ.1 z)).add (.const _ z)).congr
      ((eventually_ne_zero hQ z).mono fun s h => (if_neg h).symm), ?_, (ae_ne_zero hQ).mono fun t h => congrArg re (if_neg h)⟩
  filter_upwards [eventually_nhds_of_far eq] with s ⟨hs, near⟩
  refine ite_eq_left_iff.2 fun ne => ?_
  have : eulerProduct b s ≠ 0 := exp_ne_zero _
  rw [logDeriv_apply, logDeriv_apply, (((hQ.1 s).hasDerivAt.fun_mul (hb.hasDerivAt hs)).congr_of_eventuallyEq near).deriv, near.self_of_nhds]
  field_simp; ring

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {P : Place E → ℂ[X]} {Z : System E} {S : Finset (Place E)} {R : ℕ}

theorem residueCard_eq_pow_residueDegree₄ (v : Place E) : SymplecticTransfer.qv v = v.residueChar ^ residueDegree v := by rw [← Nat.cast_pow, pow_residueDegree]; rfl

theorem residueCard_cpow (v : Place E) (s : ℂ) : (SymplecticTransfer.qv v : ℂ) ^ s = exp (Real.log (SymplecticTransfer.qv v) * s) := by
  rw [cpow_def_of_ne_zero (mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'), ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le]

theorem log_residueCard_pos (v : Place E) : 0 < Real.log (SymplecticTransfer.qv v) :=
  Real.log_pos (residueCard_eq_pow_residueDegree₄ v ▸ one_lt_pow₀ (mod_cast v.residueChar_prime.one_lt) (residueDegree_pos v).ne')

theorem conj_eval_residueCard_cpow (v : Place E) (P : ℂ[X]) (s : ℂ) : conj (evq v P s) = evq v (P.map (starRingEnd ℂ)) (conj s) := by
  simp [evq, ← Polynomial.eval_map_apply, residueCard_cpow, ← exp_conj]

theorem phase_mem_periodic {T : Set ℕ} {v : Place E} (hv : v.residueChar ∈ T) (P : ℂ[X]) : phase (evq v P) ∈ periodic T := by
  refine Submodule.subset_span ⟨_, hv, v.residueChar_prime, fun t => ?_⟩
  have ne : (Real.log v.residueChar : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos (mod_cast v.residueChar_prime.one_lt)).ne'
  have same (s : ℂ) : evq v P (s + (2 * π / Real.log v.residueChar : ℝ) * I) = evq v P s := by
    simp only [evq, residueCard_cpow]
    congr 1
    refine exp_eq_exp_iff_exists_int.2 ⟨-residueDegree v, ?_⟩
    rw [residueCard_eq_pow_residueDegree₄, Real.log_pow]
    generalize Real.log v.residueChar = l at ne
    push_cast; field_simp; ring
  rw [phase, ofReal_add, add_mul, ← add_assoc, logDeriv_apply, ← deriv_comp_add_const]
  simp only [same]; rfl

def HasRoots (P : ℂ[X]) (Y : Multiset ℂ) : Prop := ∀ x, P.eval x = (Y.map (1 - · * x)).prod

theorem exists_hasRoots {P : ℂ[X]} (one : P.eval 0 = 1) : ∃ Y, Y.card ≤ P.natDegree ∧ HasRoots P Y := by
  refine ⟨P.roots.map (·⁻¹), by simpa using P.card_roots', fun x => ?_⟩
  have eq := (IsAlgClosed.splits P).eval_eq_prod_roots
  refine .trans ?_ ((congrArg (· * _) one).trans (one_mul _))
  simp only [eq, mul_assoc, Multiset.map_map, ← Multiset.prod_map_mul]
  congr 2
  refine Multiset.map_congr rfl fun z hz => ?_
  have : z ≠ 0 := by rintro rfl; simp [one] at hz
  simp only [Function.comp_apply]; field_simp; ring

variable (P Z S) in
structure LeavesOut : Prop where
  bounded : ∃ R, IsBounded R Z
  zero : ∀ v ∈ S, Z v = 0
  roots : ∀ v ∉ S, HasRoots (P v) (Z v)

theorem LeavesOut.eventually_eq (h : LeavesOut P Z S) (one : ∀ v, (P v).eval 0 = 1) (l : RankinSelbergTheory.HasEulerProductFarRight P Q f) :
    ∀ᶠ s in comap re atTop, f s * ∏ v ∈ S, evq v (P v) s = Q s * eulerProduct (fieldSums Z) s := by
  classical
  obtain ⟨x, l⟩ := l
  obtain ⟨R, hZ⟩ := h.bounded
  have ne (v : Place E) : ∀ᶠ s in comap re atTop, evq v (P v) s ≠ 0 := by
    refine (((P v).continuous.tendsto 0).comp ?_).eventually_ne (by simp [one])
    simpa [residueCard_cpow, tendsto_exp_nhds_zero_iff] using (tendsto_comap (f := re)).const_mul_atTop (log_residueCard_pos v)
  filter_upwards [tendsto_comap.eventually_gt_atTop x, tendsto_comap.eventually_gt_atTop 1, S.eventually_all.2 fun v _ => ne v] with s hx hs ne
  obtain ⟨a, prod, eq⟩ := l s hx
  have finite := hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := S) (f := fun v => if v ∈ S then evq v (P v) s else 1) fun v h => if_neg h
  rw [Finset.prod_ite_of_true fun _ h => h] at finite
  rw [eq, mul_assoc, (prod.mul finite).unique ((hasProd_fieldSums hZ.1 hZ.2 hs).congr_fun fun v => ?_)]
  split_ifs with hv
  · rw [h.zero v hv]; exact inv_mul_cancel₀ (ne v hv)
  · rw [mul_one, h.roots v hv, Multiset.prod_map_inv]; rfl

theorem LeavesOut.eulerPhase (h : LeavesOut P Z S) (one : ∀ v, (P v).eval 0 = 1) {a b : ℂ → ℂ} (ha : Ent a) (hb : Ent b) (hQ : Ent Q)
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (l : RankinSelbergTheory.HasEulerProductFarRight P Q f)
    (l' : RankinSelbergTheory.HasEulerProductFarRight (fun v => (P v).map (starRingEnd ℂ)) (fun s => Q (1 - s)) g) (fe : ∀ s, f s * b s = a s * g (1 - s)) :
    EulerPhase (fieldSums Z) fun t => (phase a t - phase b t) / 2 + ∑ v ∈ S, phase (evq v (P v)) t := by
  have far := h.eventually_eq one l
  have local' (v : Place E) := ent_evq_of_eval_zero_eq_one (v := v) (one v)
  have prod := Ent.prod S fun v _ => local' v
  have hf : Ent f := ⟨df, by
    rintro rfl
    obtain ⟨z, -, near⟩ := (eventually_nhds_of_far far).exists
    obtain ⟨s, ne, eq⟩ := ((eventually_ne_zero hQ z).and (eventually_nhdsWithin_of_eventually_nhds near)).exists
    simp [eulerProduct, ne] at eq⟩
  have hg : Ent g := ⟨dg, by rintro rfl; exact (hf.mul hb).2 (funext fun s => by simp [fe])⟩
  have hQ' := ent_conj (hQ.refl 1)
  have mirror : IsEulerProductFarRight (fun v => evq v (P v)) (conj ∘ (fun s => Q (1 - s)) ∘ conj) (conj ∘ g ∘ conj) := l'.imp fun x k s hs => by
    obtain ⟨y, prod, eq⟩ := k (conj s) hs
    refine ⟨conj y, (prod.map (starRingEnd ℂ) continuous_conj).congr_fun fun v => ?_, by simp [eq]⟩
    change _ = conj (evq v _ _)⁻¹
    simp [← conj_eval_residueCard_cpow]
  have same := IsEulerProductFarRight.cmp (S := ∅) (A := fun v => evq v (P v)) l mirror local' local' df (ent_conj hg).1 hQ.1 hQ'.1 fun _ _ => rfl
  simp only [Finset.prod_empty, mul_one] at same
  refine eulerPhase_congr (eulerPhase_of_quotient h.1.choose_spec.sumsLE (hf.mul prod).1 hQ far) ?_
  filter_upwards [phase_mul hf prod, phase_prod S local', phase_mul hf hb, phase_mul ha (hg.refl 1), phase_mul hf hQ',
    phase_mul (ent_conj hg) hQ] with t h1 h2 h3 h4 h5 h6
  simp only [fe, same, phase_conj, phase_one_sub, neg_neg] at h3 h4 h5 h6
  linarith

theorem re_eq_of_obeysRiemann (one : ∀ v, (P v).eval 0 = 1) (df : Differentiable ℂ f) (dQ : Differentiable ℂ Q) (l : RankinSelbergTheory.HasEulerProductFarRight P Q f)
    (rh : ObeysRiemann Z) (roots : ∀ᶠ v in cofinite, HasRoots (P v) (Z v)) {v : Place E} {s : ℂ} (pos : 0 < s.re) (ne : Q s ≠ 0)
    (zero : evq v (P v) s = 0) : s.re = 1 / 2 := by
  classical
  obtain ⟨R, Y, m, hY, eq, continues⟩ := rh
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 ((eventually_cofinite_ne v).and (roots.and eq))).exists_finset
  replace hS (w) (hw : w ∉ S) : w ≠ v ∧ HasRoots (P w) (Z w) ∧ Y w = Z w := by_contra fun no => hw ((hS w).2 no)
  have bounded : IsBounded R fun w => if w ∈ S then 0 else Y w := by
    constructor <;> intro w <;> split_ifs
    exacts [R.zero_le, hY.1 w, by simp, hY.2 w]
  obtain ⟨Λ, dΛ, zeros, val⟩ := continues.congr (S.image (·.residueChar)) ⟨_, hY.sumsLE⟩ ⟨_, bounded.sumsLE⟩ fun p hp _ j _ =>
    congrFun (fieldSums_congr fun w e => (if_neg fun hw => hp (Finset.mem_image.2 ⟨w, hw, e⟩)).symm) j
  have far := LeavesOut.eventually_eq (S := S) ⟨⟨R, bounded⟩, fun w hw => if_pos hw, fun w hw => by simp [hw, hS w hw]⟩ one l
  obtain ⟨z, hz, near⟩ := (eventually_nhds_of_far (far.and (tendsto_comap.eventually_gt_atTop 1))).exists
  have prod := (Ent.prod S fun v _ => ent_evq_of_eval_zero_eq_one (v := v) (one v)).1
  have key := ((dQ.differentiableOn.mul dΛ).analyticOnNhd (isOpen_lt continuous_const continuous_re)).eqOn_of_preconnected_of_eventuallyEq
    (g := fun s => (s - 1) ^ m * (f s * ∏ v ∈ S, evq v (P v) s)) (fun s _ => (Differentiable.mul (by fun_prop) (df.mul prod)).analyticAt s)
    (convex_halfSpace_re_gt 0).isPreconnected (one_pos.trans hz) (near.mono fun s k => by simp only [Pi.mul_apply, k.1, val s k.2]; ring) pos
  have vanish : ∏ v ∈ S, evq v (P v) s = 0 := Finset.prod_eq_zero (by_contra fun no => (hS v no).1 rfl) zero
  exact zeros s pos (by simpa [vanish, ne] using key)

end FontaineMazurTheory.Automorphy.Completion.Equations
