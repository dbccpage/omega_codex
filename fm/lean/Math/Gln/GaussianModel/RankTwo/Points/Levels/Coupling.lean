import Gln.GaussianModel.RankTwo.Points.Levels.StandardColumn
import Gln.GaussianModel.RankTwo.Points.Levels.Frobenius

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Lattices Planes Filter Topology MeasureTheory Real Finset
open GaussianFoundations.Motives (Qbar)
open Weight (IsFinite)
open scoped MatrixGroups

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {n : ℕ} {θ ε : ℝ}

class SmallExcess : Prop where
  out (m : Member) {ε : ℝ} : 0 < ε → ∀ᶠ θ in atTop, ∀ᶠ t in atTop, (primeSum t fun p => crossLaw p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) ≤ ε

theorem exists_error [h : SmallExcess Y] (m : Member) (o : 0 < θ) (e : 0 < ε) : ∃ err : RayPrime → G → ℝ, (Bdd fun z : _ × _ => err z.1 z.2) ∧
    (∀ᶠ t in atTop, (primeSum t fun p => crossLaw p (err p)) ≤ ε) ∧ ∀ᶠ J in atTop, ∀ᶠ p : RayPrime in cofinite, ∀ l y x γ, Meets p J γ y x →
      distAt (power W p θ) (Y.member (far p (crossing p l y x)) m) (Y.member (.ofPoint (basis l * ofInt γ) p.leg 1) m) ≤ err p (crossBasis p l y x) := by
  obtain ⟨r, hr, tiny⟩ := exists_pos_mul_lt e (36 * fldDeg + 2)
  obtain ⟨θ', small, le⟩ := ((h.out m (mul_pos hr hr)).and (eventually_ge_atTop θ)).exists
  have o' := o.trans_le le
  refine ⟨fun p B => 2 * (2 * r + localEx Y p θ' (m.problem ⟨B, p.leg, 1, 0⟩) / r), by fun_prop, small.mono fun t h => ?_, ?_⟩
  · simp only [Weight.const_mul, Weight.map_add, Weight.div_const, Weight.const, Weight.IsMean.mass_eq]
    grw [h, mass_primeSum, mul_div_cancel_right₀ _ hr.ne']; linarith
  have thin := half_pos (div_pos (mul_pos hr hr) Y.C_pos)
  filter_upwards [eventually_congruent W θ' (m.scale 0) thin (m.leg 1 * 1), eventually_gt_atTop 0] with J c j
  filter_upwards [eventually_far_le m, eventually_prime_ge J, eventually_toLine W m θ' thin, eventually_crossBasis W m θ' (add_pos thin thin)]
    with p large deep line cross l y x γ meet
  obtain ⟨ne, δ, k, eq⟩ := exists_crossBasis (y := y) j deep
    (by simpa only [map_mul, cast_residuePow j, map_natCast] using congrArg (ZMod.castHom (dvd_pow_self p.1 j.ne') (ZMod p.1)) meet.first) meet.second l
  have near {P Q} (c : Congruent W (power W p θ') (r * r / Y.C / 2 + r * r / Y.C / 2) P Q) :
      distAt (power W p θ) (Y.val P) (Y.val Q) ≤ 2 * r + localEx Y p θ' P / r := by
    have d := distAt_le_localEx Y o' c
    rw [add_halves, mul_div_cancel₀ _ Y.C_pos.ne'] at d
    rw [← mul_one θ, ← smul_power]
    grw [distAt_smul_mono _ _ (power_nonneg zero_le_one) o le, smul_power, mul_one, ← sub_le_iff_le_add', le_div_iff₀ hr]
    generalize distAt _ (Y.val _) _ = a at d
    nlinarith [sq_nonneg (a - r)]
  replace c := c p (m.leg 0 * p.leg) (by rwa [mul_one, Leg.coe_mul, p.coe_leg]) (by rw [Leg.coe_mul, p.coe_leg]; rfl) δ k (m.g * crossBasis p l y x)
  rw [mul_assoc m.g, ← eq] at c
  have v := (modulus_power (W := W) (p := p) o).1
  have a := near (cross l y x ne)
  have b := near (P := m.problem ⟨crossBasis p l y x, p.leg, 1, 0⟩) (.trans c (line (basis l * ofInt γ)))
  rw [distAt_comm v] at a; rw [far_zero] at b
  exact (distAt_triangle v ..).trans ((add_le_add a b).trans_eq (two_mul _).symm)

def Coupled (d : RayPrime → Lattices.Lat × ℕ × (Fin n → ℕ) → IntMat → (Fin n → ℕ) → ℝ) : Prop := ∀ ε > 0, ∃ err : _ → _ → ℝ,
  (Bdd fun z : _ × _ => err z.1 z.2) ∧ (∀ᶠ t in atTop, (primeSum t fun p => columnLaw p n (err p)) ≤ ε) ∧ ∀ᶠ J in atTop, ∀ᶠ p : RayPrime in cofinite,
    ∀ z γ (k : Fin n → ℕ), (∀ r, Meets p J (γ * .slide (k r : FldInt)) (z.2.2 r) z.2.1) → d p z γ k ≤ err p z

namespace Coupled
variable {d d' : RayPrime → Lattices.Lat × ℕ × (Fin n → ℕ) → IntMat → (Fin n → ℕ) → ℝ}

theorem mono (h : Coupled d) (l : ∀ p z γ k, d' p z γ k ≤ d p z γ k) : Coupled d' := fun ε e =>
  (h ε e).imp fun _ h => ⟨h.1, h.2.1, h.2.2.mono fun _ h => h.mono fun _ h z γ k m => (l ..).trans (h z γ k m)⟩

theorem of_le (h : ∀ ε > 0, ∀ᶠ J in atTop, ∀ (p : RayPrime) z γ (k : Fin n → ℕ), (∀ r, Meets p J (γ * .slide (k r : FldInt)) (z.2.2 r) z.2.1) →
    d p z γ k ≤ ε) : Coupled d := fun ε e => have := fldDeg_pos; ⟨fun _ _ => ε / (9 * fldDeg), .const _,
  .of_forall fun t => by grw [show (fun p => columnLaw p n fun _ => ε / (9 * fldDeg)) = fun _ => ε / (9 * fldDeg) by simp, Weight.const, mass_primeSum]; field_simp; rfl,
  (h _ (by positivity)).mono fun _ => .of_forall⟩

theorem add (h : Coupled d) (h' : Coupled d') : Coupled fun p z γ k => d p z γ k + d' p z γ k := fun ε e => by
  obtain ⟨⟨u, b, s, h⟩, u', b', s', h'⟩ := And.intro (h _ (half_pos e)) (h' _ (half_pos e))
  exact ⟨fun p z => u p z + u' p z, b.add b', (s.and s').mono fun _ h => by simpa using add_le_add h.1 h.2,
    (h.and h').mono fun _ h => (h.1.and h.2).mono fun _ h z γ k m => add_le_add (h.1 z γ k m) (h.2 z γ k m)⟩

theorem zero : Coupled (n := n) fun _ _ _ _ => 0 := of_le fun _ e => .of_forall fun _ _ _ _ _ _ => e.le

theorem sum {α : Type} [Fintype α] {d : α → _} (h : ∀ a, Coupled (n := n) (d a)) : Coupled fun p z γ k => ∑ a, d a p z γ k :=
  mono (sum_induction (s := univ) d Coupled (fun _ _ => add) zero fun a _ => h a) (by simp)

theorem member [SmallExcess Y] (m) (o : 0 < θ) (r : Fin n) : Coupled fun p z γ k => distAt (power W p θ)
    (Y.member (far p (crossing p z.1 (z.2.2 r) z.2.1)) m) (Y.member (.ofPoint (basis z.1 * ofInt γ * slide (k r : Adele)) p.leg 1) m) := fun _ e => by
  obtain ⟨u, b, s, h⟩ := exists_error Y m o e
  refine ⟨fun p z => u p (crossBasis p z.1 (z.2.2 r) z.2.1), b.imp fun _ b _ => b (_, _), s.mono fun t => le_trans (le_of_eq (Weight.congr _ fun p => ?_)),
    h.mono fun _ h => h.mono fun _ h z γ k m => by simpa [mul_assoc] using h z.1 _ _ _ (m r)⟩
  exact (Weight.ofMeasure volume).congr fun l => ((slopes p).congr fun x => (slopes p).pow_eval (f := fun y => u p (crossBasis p l y x)) r).trans
    (IsFinite.comm (slopes p) (slopes p) _)

theorem mirror [SmallExcess Y] (m) (o : 0 < θ) (r : Fin n) : Coupled fun p z γ k => distAt (power W p θ)
    (Y.member (far p (crossing p z.1 z.2.1 (z.2.2 r))) m) (Y.member (.ofPoint (basis z.1 * ofInt γ * slide (k r : Adele) * fricke) p.leg 1) m) := fun _ e => by
  obtain ⟨u, b, s, h⟩ := exists_error Y m o e
  refine ⟨fun p z => u p (crossBasis p z.1 z.2.1 (z.2.2 r)), b.imp fun _ b _ => b (_, _), s.mono fun t => le_trans (le_of_eq (Weight.congr _ fun p => ?_)),
    h.mono fun _ h => h.mono fun _ h z γ k m => by simpa [mul_assoc] using h z.1 _ _ _ (m r).symm⟩
  exact (Weight.ofMeasure volume).congr fun l => (slopes p).congr fun x => (slopes p).pow_eval (f := fun y => u p (crossBasis p l x y)) r

end Coupled

theorem exists_columnInt (γ : IntMat) : auxMu * γ.det ∣ -(γ 1 0 * γ 1 1) := (mul_dvd_mul γ.mu_dvd (γ.det_dvd_diag 1)).neg_right

def columnInt (B : G) : FldInt := (exists_columnInt (coord B)).choose

theorem columnInt_spec (B : G) : -(coord B 1 0 * coord B 1 1) = auxMu * (coord B).det * columnInt B := (exists_columnInt _).choose_spec

theorem Coupled.explicit [Sheaves L] [Places L] (Λ : Planes.Levels W) {l₀} {l : RayPrime → ℝ} (pos : 0 < l₀) (le : ∀ p, l₀ ≤ l p) (s) (o : 0 < θ)
    (r : Fin n) : Coupled fun p z γ k =>
    distAt (power W p θ) (explicit Λ (l p) s (intEmb auxMu * (z.2.1 - z.2.2 r))⁻¹) (explicit Λ (l p) s (intEmb <| columnInt (basis z.1 * ofInt γ * slide (k r : Adele)))) := of_le fun ε e => by
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (half_pos e) pos)).eventually_ge_atTop θ]
    with J j large p ⟨B, x, y⟩ γ k meet
  rw [show basis B * ofInt γ * slide (k r : Adele) = basis B * ofInt (γ * .slide (k r : FldInt)) by simp [mul_assoc]]
  replace meet := meet r
  generalize γ * .slide (k r : FldInt) = δ at meet
  have dvd : auxMu * (x - y r) * columnInt (basis B * ofInt δ) - 1 ∈ p.asIdeal ^ J := by
    rw [p.mem_ideal_pow, ← (isUnit_of_dvd_mu δ.det_dvd).mul_right_eq_zero]
    have := congrArg (p.residuePow J) (columnInt_spec (basis B * ofInt δ))
    have d := det_zmod (p.residuePow J) δ
    simp [meet.1, meet.2] at this d ⊢; linear_combination d - (x - y r) * this
  generalize columnInt _ = c at dvd
  have unit : auxMu * (x - y r) ∉ p.asIdeal := fun h => p.asIdeal.one_notMem <| (Submodule.sub_mem_iff_right _ (Ideal.mul_mem_right c _ h)).1 (Ideal.pow_le_self j.ne' dvd)
  obtain ⟨q, eq⟩ := p.pow_dvd_mul_nu.2 dvd
  rw [show intEmb auxMu * (x - y r) = intEmb (auxMu * (x - y r)) by simp]
  generalize auxMu * (x - y r) = b at eq unit
  have v := (modulus_power (W := W) (p := p) o).1
  have := fact_infty (W := W) v.1 (power_le o.le)
  have int (c) : Powers (W.Integral (power W p θ)) (intEmb c) := powers_depth (Rows.powers_intEmb c)
  have inv {c} (n : c ∉ p.asIdeal) : Powers (W.Integral (power W p θ)) (intEmb c)⁻¹ := powers_depth (Rows.powers_intEmb_inv n)
  have := Rows.intEmb_ne_zero unit; have := Rows.intEmb_ne_zero (p.nu_pow_notMem (k := J))
  have eq : (intEmb b * intEmb c - 1) * intEmb (p.nu ^ J) = p.1 ^ J * (intEmb p.gen / p.1) ^ J * intEmb q := by
    simpa [← mul_pow, mul_div_cancel₀, p.2.ne_zero] using congrArg intEmb eq
  have u : Powers (W.Integral (power W p θ)) ((intEmb p.gen / p.1) ^ J) :=
    C_mem_powerRing.1 (by rw [map_pow]; exact pow_mem (Powers.mem (powers_depth Rows.powers_gen_div)) J)
  generalize (intEmb p.gen / p.1) ^ J = a at eq u
  refine ((Λ.frame (l p)).distAt_kernel_le v (inv unit) (int c) s.nonneg (half_pos e).le s.le s.le_card (Frame.kills _ v ?_)).trans_eq (by ring)
  convert (AllFields.vanishes_prime_pow p.rat (Width.ratio_mul _ J ((Λ.width (l p)).ratio_N ((Λ.width (l p)).ratio_len (half_pos e).le))) v.1
    ((power_le o.le).trans (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right (by grw [Λ.scale_width (pos.trans_le (le p)), large, le p]) (log_natCast_nonneg _))
      (W.splitting.div_nonneg _)))).mul_right ((((u.mul (int q)).mul (inv unit)).mul (inv (p.nu_pow_notMem (k := J)))) ((Λ.width (l p)).short_len (ε / 2))) using 2
  rw [pow_mul, ← mul_pow]; congr 1; field_simp; exact .trans (by ring) eq

end RankTwoForms.Points.Levels
