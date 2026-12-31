import Gln.GaussianModel.RankTwo.GenericSurface.Degree.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Points.Line.JetConditions
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.SplitPrime

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp
open GaussianFoundations Maass Planes Filter Topology Polynomial Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {R : (τ → Qbar) → Prop} [PolyClosed R] (Q : Width τ) [Q.Linear] {κ : Type} [Finite κ] (d e : ℝ) (n : ℕ) (z : Frac)

def wholeOp (i : τ) (f : Qbar[X]) : Qbar[X] := (C (intEmb z.den ^ Q.len d i) * f.comp (C (n : Qbar) * X + C (z : Qbar))) %ₘ X ^ Q.len e i

def evalOp (i : τ) (f : Qbar[X]) : Qbar[X] := wholeOp Q d e n z i (f %ₘ X ^ Q.len d i)

def scaleOp (a c : Qbar) (i : τ) (f : Qbar[X]) : Qbar[X] := C (a ^ Q.len d i) * f.comp (C c * X + C 0)

variable {Q d e n z} {v θ : ℝ}

theorem isOper_wholeOp (k : Powers R (intEmb z.den)) (h : Powers R z) : IsOper R (wholeOp Q d e n z) :=
  (IsOper.cut _).comp ((IsOper.mul (.const (k (Q.short_len d)))).comp (.affine (.nat n) h))

theorem isOper_evalOp : IsOper Adm (evalOp Q d e n z) := (isOper_wholeOp (.adm _) (.adm _)).comp (.cut _)

theorem isOper_scaleOp {a c} (h : Powers R a) (k : Powers R c) : IsOper R (scaleOp Q d a c) := (IsOper.mul (.const (h (Q.short_len d)))).comp (.affine k .zero)

omit [Q.Linear] in
theorem coeff_comp_affine (f : Qbar[X]) (a c m) : (f.comp (C a * X + C c)).coeff m = (taylor c f).coeff m * a ^ m := by
  rw [← comp_C_mul_X_coeff, taylor_apply, comp_assoc]; simp

omit [Q.Linear] in
theorem coeff_evalOp (i j m) : (evalOp Q d e n z i (X ^ j)).coeff m =
    intEmb (if m < Q.len e i ∧ j < Q.len d i then z.den ^ (Q.len d i - (j - m)) * z.num ^ (j - m) * j.choose m * n ^ m else 0) := by
  rw [evalOp, wholeOp, coeff_modByMonic_X_pow]
  by_cases! l : j < Q.len d i
  · rw [cut_eq_self (by simpa), coeff_C_mul, coeff_comp_affine, taylor_X_pow, coeff_X_add_C_pow]
    nth_rw 1 [← pow_sub_mul_pow _ ((Nat.sub_le j m).trans l.le)]
    simp only [l, and_true]; split <;> [skip; simp]
    simp only [map_mul, map_pow, map_natCast, ← z.emb_mul]; ring
  · simp [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow (X : Qbar[X]) l), l.not_gt]

theorem degree_jet_le {a c b : Qbar} {m : ℕ} (f : Qbar[X]) : ((C b * f.comp (C a * X + C c)) %ₘ X ^ m).degree ≤ f.degree :=
  degree_modByMonic_le_left.trans ((smul_eq_C_mul (p := f.comp _) b ▸ degree_smul_le ..).trans (Acts.degree_affine_le ..))

omit [Q.Linear] in
theorem scaleOp_jet {a b : Qbar} (x : a ≠ 0) (y : b ≠ 0) (c i) (f : Qbar[X]) :
    scaleOp Q d a⁻¹ b⁻¹ i ((C (a ^ Q.len d i) * f.comp (C b * X + C c)) %ₘ X ^ Q.len e i) = taylor c f %ₘ X ^ Q.len e i := by
  ext m
  simp only [scaleOp, coeff_C_mul, coeff_comp_affine, taylor_zero, coeff_modByMonic_X_pow, inv_pow]
  split <;> [field_simp; simp]

variable {L : Lin} [World L] {W : AllFields τ L} (Φ : Frame W Q) {V : L.Div} {p : SplitPrime}

theorem jet_eq_scaleOp (o : n ≠ 0) {x} (m : x ∈ Φ.polys κ d) :
    Φ.jet κ z e x = Φ.oper κ κ (scaleOp Q d (intEmb z.den)⁻¹ (n : Qbar)⁻¹) (Φ.oper κ κ (evalOp Q d e n z) x) := by
  conv_lhs => rw [← Φ.mem_polys.1 m, Acts.cut_eq, Acts.jet, Φ.oper_rem_X_pow (.jet (.adm _) _)]
  rw [Φ.oper_oper (isOper_scaleOp (.adm _) (.adm _)) isOper_evalOp fun _ _ => (degree_jet_le _).trans degree_modByMonic_le_left]
  simp only [evalOp, wholeOp, scaleOp_jet z.emb_ne (Nat.cast_ne_zero.2 o)]

theorem isOper_evalOp_at [h : Fact (W.infty ⊓ V = 0)] : IsOper (W.Integral V) (evalOp Q d e n z) := .of_monomials isOper_evalOp.linear fun _ s =>
  have a := (isOper_evalOp (Q := Q) (d := d) (e := e) (n := n) (z := z)).poly (.X_pow s)
  ⟨a.short, fun m => AllFields.integral_of_isIntegral h.1 (a.coeffs m) (.of_forall fun _ => by rw [coeff_evalOp]; exact (NumberField.RingOfIntegers.isIntegral _).map intEmb.toIntAlgHom)⟩

theorem mor_evalOp {A B : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hv : 0 ≤ v) (o : n ≠ 0) (a : ‖toArch z.den‖ ≤ A) (b : ‖toArch z.val‖ ≤ B) (l : 1 ≤ B) :
    ((Φ.oper κ κ (evalOp Q d e n z)).comp (Φ.cut κ v)).Mor 0 fun _ => (Q.scale * (d * A.log + v * (2 * B).log + e * Real.log n)) • W.infty := by
  refine Φ.mor_oper isOper_evalOp fun j s m => ?_
  simp only [coeff_evalOp]
  have A1 : 1 ≤ A := ((z.one_le (Classical.arbitrary _)).trans (ArchOf.norm_apply_le ..)).trans a
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero o)
  have r {t} (h : 0 ≤ t) c := Tendsto.mul_const c (Q.ratio_N (Q.ratio_len h))
  refine .of_house datum.emb (y := fun _ => algebraMap FldInt Fld _) fun c k => ?_
  filter_upwards [s, (((r hd A.log).add (r hv (2 * B).log)).add (r he (Real.log n))).eventually_le_const (lt_of_eq_of_lt (by ring) k)] with i s k
  refine ⟨NumberField.RingOfIntegers.isIntegral_coe _, (house_le_norm _).trans (ArchOf.norm_le_iff.2 fun u => ?_)⟩
  replace a := (ArchOf.norm_apply_le _ u).trans a
  replace b := (ArchOf.norm_apply_le _ u).trans b
  split_ifs with h; swap; simp [Real.exp_nonneg]
  simp only [Width.N_val, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (Nat.cast_pos.2 (τ.N_pos i) : (0 : ℝ) < _)] at k
  refine le_trans ?_ (Real.exp_le_exp.2 k)
  simp (disch := positivity) only [Real.exp_add, Real.exp_nat_mul, Real.exp_log]
  simp only [map_mul, map_pow, map_natCast, ← z.mul_den, ArchOf.mul_apply, ArchOf.pow_apply, ArchOf.natCast_apply, norm_mul, norm_pow, Complex.norm_natCast]
  rw [mul_comm ‖toArch z.val u‖, mul_pow, ← mul_assoc, pow_sub_mul_pow _ ((Nat.sub_le ..).trans h.2.le), mul_comm 2 B, mul_pow, ← mul_assoc]
  gcongr ?_ ^ _ * ?_ * ?_ * ?_
  · exact (pow_le_pow_left₀ (norm_nonneg _) b _).trans (pow_le_pow_right₀ l ((Nat.sub_le ..).trans s))
  · exact_mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos s)
  · exact pow_le_pow_right₀ n1 h.1.le

theorem evalOp_rem {L : Lin} [Ranked L] {𝒜 : Acts Q R L} (kills : 𝒜.Kills fun i => ((p : ℕ) : Qbar) ^ Q.len θ i) (op : ∀ d, IsOper R (evalOp Q d e n z))
    (den : Powers R (intEmb z.den)) (cases : ∃ y, Powers R y ∧ (intEmb z.den = p.1 * y ∨ ∃ j : Fin p.1, (z : Qbar) = (j : ℕ) + p.1 * y))
    (h : 0 < θ) (dvd : p.1 ∣ n) (l : p.1 * θ ≤ v) (k : v + θ < d) {x} (m : x ∈ 𝒜.polys κ v) :
    𝒜.oper κ κ (evalOp Q d e n z) (𝒜.rem κ (Q.equation (range p) (fun j => j) fun _ => θ) x) = 𝒜.oper κ κ (evalOp Q d e n z) x := by
  have q : IsMonic R Q (Q.equation (range p) (fun j => j) fun _ => θ) (p.1 * θ) := by
    simpa using IsMonic.equation (Q := Q) (s := range p) (fun j _ => Powers.nat (R := R) j) fun _ _ => h.le
  have m' := 𝒜.polys_mono l (𝒜.rem_mem_polys q x)
  have r := Q.ratio_len (q.nonneg.trans l)
  have fit := Q.le_len (Q.ratio_add r (Q.ratio_len h.le)) k
  obtain ⟨t, y, eq | ⟨j, eq⟩⟩ := cases
  · suffices ∀ y ∈ 𝒜.polys κ v, 𝒜.oper κ κ (evalOp Q d e n z) y = 0 by rw [this _ m, this _ m']
    have u := (IsOper.mul (.const (RingClosed.mul (y (Q.short_len θ)) (den
      ((Q.short_len d).mono (.of_forall fun i => Nat.sub_le _ (Q.len v i + Q.len θ i))))))).comp (op v)
    refine fun y m => (𝒜.oper_congr_on (op d) ((IsOper.mul (.const kills.1)).comp u) m r (fit.mono fun i l f b => ?_)).trans
      (funext fun j => by rw [𝒜.oper_C_mul kills.1 u, kills.2]; rfl)
    obtain ⟨t, w⟩ := Nat.exists_eq_add_of_le l
    rw [evalOp, evalOp, cut_eq_self b, cut_eq_self (b.trans_le (mod_cast by omega))]
    simp only [wholeOp, ← smul_eq_C_mul, smul_modByMonic, smul_smul, w, Nat.add_sub_cancel_left, eq]
    congr 1; ring
  have int : Powers R z := by rw [eq]; exact (Powers.nat _).add ((Powers.nat _).mul y)
  have whole {y} (m : y ∈ 𝒜.polys κ v) : 𝒜.oper κ κ (evalOp Q d e n z) y = 𝒜.oper κ κ (wholeOp Q d e n z) y :=
    𝒜.oper_congr_on (op d) (isOper_wholeOp den int) m r (fit.mono fun i l f b => by rw [evalOp, cut_eq_self (b.trans_le (mod_cast by omega))])
  let w : powerRing R := ⟨C (n : Qbar) * X + C (z : Qbar), add_mem (mul_mem (Powers.nat n).mem X_mem_powerRing) int.mem⟩
  obtain ⟨g, b⟩ : (p.1 : powerRing R) ∣ ∏ j ∈ range p, (w - (j : powerRing R)) := by
    obtain ⟨c, nc⟩ := dvd
    refine .trans ⟨⟨C (c : Qbar) * X + C _, add_mem (mul_mem (Powers.nat c).mem X_mem_powerRing) y.mem⟩, Subtype.ext ?_⟩ (dvd_prod_of_mem _ (mem_range.2 j.2))
    have := congrArg C eq
    simp only [C_add, C_mul, map_natCast] at this
    push_cast [w, nc, map_natCast, C_mul]; linear_combination this
  replace b := congrArg Subtype.val b
  push_cast [w] at b
  rw [whole m, whole m', 𝒜.oper_rem (isOper_wholeOp den int) q]
  refine congr($(𝒜.oper_eq_of_kills (κ := κ) (κ' := κ) (T := wholeOp Q d e n z) kills ((isOper_wholeOp den int).comp q.rem) ((IsOper.cut (Q.len e)).comp ((IsOper.mul ((Planes.IsPoly.const
    (den (Q.short_len d))).mul (.pow g.2 (Q.short_len θ)))).comp ((IsOper.affine (.nat n) int).comp q.quo))) (.of_forall fun i f => ?_)) x).symm
  rw [wholeOp, wholeOp, ← smul_eq_C_mul (p := _ %ₘ _), ← smul_modByMonic, ← add_modByMonic, smul_eq_C_mul]
  conv_rhs => rw [← modByMonic_add_div f (Q.equation (range p) (fun j => j) (fun _ => θ) i), add_comp, mul_comp]
  rw [show (Q.equation (range p) (fun j => j) (fun _ => θ) i).comp _ = (p.1 * g.1) ^ Q.len θ i by rw [← b, ← prod_pow]; simp [Width.equation, Width.root, Polynomial.prod_comp]]
  congr 1; simp only [C_pow, map_natCast]; ring

end RankTwoForms.Integers.Orbits.Sharp
