import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.CodeHeight

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp
open GaussianFoundations Maass Planes Filter Topology Finset Polynomial Points.Line
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} [Q.Linear] {κ : Type} [Finite κ] {d e u v θ : ℝ} {Z : Finset Frac}

variable (Q) in
theorem exists_spread (R : (τ → Qbar) → Prop) [PolyClosed R] (adm : ∀ x, R x → Adm x) {p : ℕ} (pr : p.Prime) (u θ : ℝ) (c : ℕ) (b : Fin p) : ∃ S, IsOper Adm S ∧
    (∀ i (f : Qbar[X]), f.degree < Q.len u i → (S i f).degree < (p * (Q.len u i + 2 * Q.len θ i) : ℕ)) ∧ ∀ (j : Fin p) w, Powers R w → ∃ U, IsOper R U ∧
      ∀ i (f : Qbar[X]), f.degree < Q.len u i → (S i f).comp (C ((p * c : ℕ) : Qbar) * X + C ((j : ℕ) + p * w)) =
        (if j = b then f.comp (C (c : Qbar) * X + C w) else 0) + C ((p : Qbar) ^ Q.len θ i) * U i f := by
  have s := (Q.short_len u).add (Q.short_len θ)
  have p0 : (p : Qbar) ≠ 0 := Nat.cast_ne_zero.2 pr.ne_zero
  obtain ⟨g, h, pg, ph, deg, e⟩ : ∃ g h, IsPoly R g ∧ IsPoly R h ∧ (∀ i, (h i).natDegree ≤ Q.len θ i) ∧
      ∀ i, h i * (X - 1) ^ (Q.len u i + Q.len θ i) = 1 - g i * X ^ Q.len θ i := by
    obtain ⟨g, h, a, b, e⟩ := Bezout.pow (R := R) .zero .one ⟨zero_ne_one, by simpa using Powers.one.neg⟩ (Q.short_len θ) s
    obtain ⟨_, r⟩ := (Q.short_len θ).exists_ratio
    refine ⟨_, _, a.add (((IsMonic.X_pow r).quo.poly b).mul (.pow (sub_mem X_mem_powerRing (one_mem _)) s)), (IsOper.cut (Q.len θ)).poly b,
      fun i => (natDegree_modByMonic_le _ (monic_X_pow _)).trans (by simp), fun i => ?_⟩
    simp only [C_0, C_1, sub_zero] at e
    linear_combination e i + (X - 1) ^ (Q.len u i + Q.len θ i) * modByMonic_add_div (h i) (X ^ Q.len θ i)
  have E := ((IsOper.subst (R := R) (pow_mem (sub_mem X_mem_powerRing (Powers.nat b).mem) (p - 1))).poly (ph.mul (.pow (sub_mem X_mem_powerRing (one_mem _)) s))).mono adm
  have S := (IsOper.mul E).comp (.affine (.adm (p : Qbar)⁻¹) (.adm (-(b : ℕ) / p : Qbar)))
  refine ⟨_, S, fun i f l => ?_, fun j w pw => ?_⟩
  · refine (Acts.degree_mul_lt_add (k := (Q.len θ i + (Q.len u i + Q.len θ i)) * (p - 1)) (natDegree_comp_le.trans (Nat.mul_le_mul (natDegree_mul_le_of_le (deg i) ?_) ?_))
      ((Acts.degree_affine_le ..).trans_lt l)).trans_le (Nat.cast_le.2 ?_)
    · rw [← C_1, natDegree_pow, natDegree_X_sub_C, mul_one]
    · rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' pr.one_le; rw [Nat.add_sub_cancel]; nlinarith
  let y : powerRing R := ⟨C (c : Qbar) * X + C w, add_mem (mul_mem (Powers.nat c).mem X_mem_powerRing) pw.mem⟩
  let x : powerRing R := (((j : ℕ) - (b : ℕ) : ℤ) : powerRing R) + p * y
  have x₁ : (X - C ((b : ℕ) : Qbar)).comp (C ((p * c : ℕ) : Qbar) * X + C ((j : ℕ) + p * w)) = x.1 := by simp [x, y]; ring
  have x₂ : C (p : Qbar)⁻¹ * X + C (-(b : ℕ) / p : Qbar) = C (p : Qbar)⁻¹ * (X - C ((b : ℕ) : Qbar)) := by rw [div_eq_inv_mul, C_mul, C_neg]; ring
  have inv : C (p : Qbar)⁻¹ * p = 1 := by rw [← C_eq_natCast, ← C_mul, inv_mul_cancel₀ p0, C_1]
  simp only [mul_comp (comp _ _), comp_assoc, pow_comp, x₂, mul_comp (C _), C_comp, x₁]
  split_ifs with n
  · obtain ⟨t, k⟩ : (p : powerRing R) ∣ x ^ (p - 1) := Dvd.dvd.pow ⟨y, by simp [x, n]⟩ (Nat.sub_ne_zero_of_lt pr.one_lt)
    replace k : x.1 ^ (p - 1) = p * t := by simpa using congrArg Subtype.val k
    refine ⟨_, (IsOper.mul (((IsOper.subst (p * t).2).poly pg).mul (.pow t.2 (Q.short_len θ))).neg).comp (.subst y.2), fun i f _ => ?_⟩
    rw [k, e, show C (p : Qbar)⁻¹ * x.1 = y.1 by simp [x, n, ← mul_assoc, inv]]
    simp [y]; ring
  obtain ⟨t, k⟩ : (p : powerRing R) ∣ x ^ (p - 1) - 1 := by
    have := Fact.mk pr
    have : (p : ℤ) ∣ ((j : ℕ) - (b : ℕ)) ^ (p - 1) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      exact sub_eq_zero.2 (ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 fun e => n (Fin.ext (((ZMod.natCast_eq_natCast_iff ..).1 e).eq_of_lt_of_lt j.2 b.2))))
    convert dvd_add (Int.cast_natCast (R := powerRing R) p ▸ Int.cast_dvd_cast (α := powerRing R) _ _ this)
      (Dvd.dvd.trans ⟨y, add_sub_cancel_left ..⟩ (sub_dvd_pow_sub_pow x (((j : ℕ) - (b : ℕ) : ℤ) : powerRing R) (p - 1))) using 1
    push_cast; ring
  replace k : x.1 ^ (p - 1) - 1 = p * t := by simpa using congrArg Subtype.val k
  have form : IsOper R fun i f => C ((p : Qbar) ^ Q.len u i) * (f %ₘ X ^ Q.len u i).comp (C (p : Qbar)⁻¹ * x.1) := by
    refine .of_monomials (fun i => ⟨by simp [add_modByMonic, mul_add], by simp [smul_modByMonic]⟩) fun m s => ?_
    obtain l | l := τ.𝒰.em fun i => m i < Q.len u i
    · refine ((Planes.IsPoly.const (Powers.nat p ((Q.short_len u).mono (.of_forall fun i => Nat.sub_le _ (m i))))).mul (.pow x.2 s)).congr (l.mono fun i l => ?_)
      rw [cut_eq_self (by simpa), X_pow_comp, mul_pow, ← mul_assoc, ← C_pow, ← C_mul, inv_pow, pow_sub₀ _ p0 l.le]
    · exact Planes.IsPoly.zero.congr (l.mono fun i l => by simp [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow (X : Qbar[X]) (not_lt.1 l))])
  refine ⟨_, (IsOper.mul (((IsOper.subst (pow_mem x.2 (p - 1))).poly ph).mul (.pow t.2 s))).comp form, fun i f l => ?_⟩
  simp only [cut_eq_self l, mul_comp, pow_comp, sub_comp, X_comp, one_comp, k, C_pow, C_eq_natCast]; ring

variable {L : Lin} [World L] {W : AllFields τ L} (Φ : Frame W Q) {V : L.Div} [Fact (W.infty ⊓ V = 0)]

theorem sum_rk_le_code {p c : ℕ} (pr : p.Prime) (kills : (Φ.mod V).Kills fun i => (p : Qbar) ^ Q.len θ i) (unit : Distinct (W.Integral V) c 0) (he : 0 ≤ e) (hu : 0 ≤ u)
    (hθ : 0 ≤ θ) (l : p * (u + 2 * θ) = v) (lt : v < d) (fit : v ≤ Nat.card κ) {j : Z → Fin p} {w : Z → Qbar} (eq : ∀ z : Z, ((z.1 : Frac) : Qbar) = (j z : ℕ) + p * w z)
    (pw : ∀ z, Powers (W.Integral V) (w z)) (int : ∀ a, Powers (W.Integral V) (intEmb a)) (den : ∀ z : Z, Distinct (W.Integral V) (intEmb z.1.den) 0)
    (apart : Pairwise fun y z => j y = j z → Distinct (W.Integral V) (w y) (w z))
    (mass : ∀ b, u ≤ #{z | j z = b} * e) {B : Fin p → Qbar → L.Sub Unit} (o : ∀ b z, On Φ.sitesᶜ (B b z)) :
    ∑ b, rk (Φ.polys κ u ⊓ conditions Φ.toActs κ (B b) {z | j z = b} w fun _ => e) ≤
      rk (red V (code Φ κ d e (p * c) Z v) ⊓ .pi fun z => (Φ.mod V).polys κ e ⊓ (red V (B (j z) (w z))).pow κ) := by
  choose S oS deg h using exists_spread Q (W.Integral V) (fun _ h => h.adm) pr u θ c
  choose U oU h using fun z b => h b (j z) (w z) (pw z)
  let G (z : Z) (i : τ) (f : Qbar[X]) := (C (intEmb z.1.den ^ Q.len d i) * f) %ₘ X ^ Q.len e i
  have oG (z) : IsOper (W.Integral V) (G z) := (IsOper.cut _).comp (.mul (.const (int _ (Q.short_len d))))
  have oI (z b) : IsOper (W.Integral V) fun _ f => if j z = b then f.comp (C (c : Qbar) * X + C (w z)) else 0 := by split; exacts [.affine (.nat c) (pw z), .zero]
  let T (z b i) (f : Qbar[X]) := G z i ((if j z = b then f.comp (C (c : Qbar) * X + C (w z)) else 0) + C ((p : Qbar) ^ Q.len θ i) * U z b i f)
  have oT (z b) : IsOper (W.Integral V) (T z b) := (oG z).comp ((oI z b).add ((IsOper.mul (.const kills.1)).comp (oU z b)))
  let Γ (b) := Φ.polys κ u ⊓ conditions Φ.toActs κ (B b) {z | j z = b} w fun _ => e
  let M := Lin.Map.matrix fun z b => (Φ.mod V).oper κ κ (T z b)
  have lifts : Degree.Lifts V (.matrix fun z b => Φ.oper κ κ (T z b)) M := .tuple fun z => .comp (.ofMat _) (.pi fun b => (Φ.red_oper (oT z b)).le)
  have r : Q.Ratio (fun i => p * (Q.len u i + 2 * Q.len θ i)) v := l ▸ Q.ratio_mul p (Q.ratio_add (Q.ratio_len hu) (Q.ratio_mul 2 (Q.ratio_len hθ)))
  have mem := lifts.reduces.mapsTo (X := .pi Γ) (Y := code Φ κ d e (p * c) Z v) fun x m => by
    replace m b := (Lin.Sub.mem_pi.1 m b).1
    refine Lin.Map.mem_image.2 ⟨_, sum_mem (t := univ) fun b _ => Φ.oper_mem_polys (oS b) (m b) (Q.ratio_len hu) r (.of_forall (deg b)), funext fun z => ?_⟩
    rw [map_sum, Lin.Map.matrix_apply, Finset.sum_apply]
    refine sum_congr rfl fun b _ => congrFun ((Φ.oper_oper_on isOper_evalOp (oS b) (m b) (Q.ratio_len hu) r (.of_forall (deg b)) fit).trans <|
      Φ.oper_congr_on (isOper_evalOp.comp (oS b)) ((oT z.1 b).mono fun _ h => h.adm) (m b) (Q.ratio_len hu) ((Q.le_len r lt).mono fun i k f l => ?_)) z.2
    rw [evalOp, cut_eq_self ((deg b i f l).trans_le (Nat.cast_le.2 k)), wholeOp, eq, h _ _ _ _ l]
  have val (x z) : (fun k => M x (z, k)) = (Φ.mod V).oper κ κ (fun i f => G z i (f.comp (C (c : Qbar) * X + C (w z)))) fun k => x (j z, k) := by
    have same (b) : (Φ.mod V).oper κ κ (T z b) = _ := (Φ.mod V).oper_eq_of_kills kills ((oG z).comp (oI z b)) ((oG z).comp (oU z b)) <| .of_forall fun i f => by
      simp only [T, ← smul_eq_C_mul (_ ^ _), ((oG z).linear i).map_add, ((oG z).linear i).map_smul]
    ext k
    simp only [M, Lin.Map.matrix_apply, same]
    rw [sum_eq_single (j z) (fun b _ n => by simp [n.symm, G]) (by simp)]; simp
  have prop {x} (m : x ∈ red V (.pi Γ)) (b) : (fun k => x (b, k)) ∈ (Φ.mod V).polys κ u ∧
      ∀ z, j z = b → (Φ.mod V).jet κ (w z) e (fun k => x (b, k)) ∈ (red V (B b (w z))).pow κ := by
    rw [Lax.map_pi, Lin.Sub.mem_pi] at m
    exact ⟨Φ.red_polys (κ := κ) (V := V) hu ▸ Lax.mono _ inf_le_left (m b), fun z n => (mem_condition _).1 <|
      red_condition Φ (pw z) (Lax.mono _ (inf_le_right.trans (Finset.inf_le (f := fun z => condition Φ.toActs κ (w z) e (B b (w z))) (by simpa))) (m b))⟩
  rw [← rk_pi Γ, ← (red V).rk_eq, ← M.rk_exact]
  refine add_le_of_nonpos_of_le (le_of_eq (rk_eq_zero.2 (le_bot_iff.1 ?_))) (rk_mono (Lin.Map.image_le_iff.2 fun x m => ?_))
  · intro x ⟨m, k⟩
    refine Lin.Sub.mem_bot.2 (funext fun ⟨b, t⟩ => ?_)
    refine congrFun ((Φ.mod V).eq_zero_of_jets (s := {z | j z = b}) (c := w) (ε := fun _ => e) (fun z _ => pw z) (fun _ _ => he)
      (fun y m z k n => apart n ((mem_filter.1 m).2.trans (mem_filter.1 k).2.symm)) ((Φ.mod V).polys_mono (by simpa using mass b) (prop m b).1) fun z n => ?_) t
    obtain rfl := (mem_filter.1 n).2
    have := congrArg ((Φ.mod V).oper κ κ (scaleOp Q d (intEmb z.1.den)⁻¹ (c : Qbar)⁻¹)) (val x z)
    rw [Acts.oper_oper _ (isOper_scaleOp (sub_zero (intEmb z.1.den) ▸ (den z).2) (sub_zero (c : Qbar) ▸ unit.2)) ((oG z).comp (.affine (.nat c) (pw z))) fun _ => degree_jet_le,
      Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 k)] at this
    simp only [G, scaleOp_jet (den z).1 unit.1] at this
    exact this.symm.trans (map_zero _)
  refine Lin.Map.mem_preimage.2 (Lin.Sub.mem_inf.2 ⟨mem x m, Lin.Sub.mem_pi.2 fun z => ?_⟩)
  have s := isOper_scaleOp (R := W.Integral V) (Q := Q) (d := d) (int z.1.den) (.nat c)
  have : (fun k => M x (z, k)) = (Φ.mod V).oper κ κ (scaleOp Q d (intEmb z.1.den) c) ((Φ.mod V).jet κ (w z) e fun k => x (j z, k)) := by
    rw [val, Acts.oper_jet _ s (pw z)]; congr 2; ext i f k
    simp only [G, scaleOp, coeff_C_mul, coeff_comp_affine, taylor_zero, coeff_modByMonic_X_pow]; split <;> simp
  rw [this]
  exact ⟨Acts.oper_mem_of_le _ s (fun _ _ => (smul_eq_C_mul (R := Qbar) _ ▸ degree_smul_le ..).trans (Acts.degree_affine_le ..)) he (Acts.jet_mem_polys _ (pw z) ..),
    Acts.oper_mem _ s (Φ.stable_mod (On.redOn (o ..))) ((prop m _).2 z rfl)⟩

end RankTwoForms.Integers.Orbits.Sharp
