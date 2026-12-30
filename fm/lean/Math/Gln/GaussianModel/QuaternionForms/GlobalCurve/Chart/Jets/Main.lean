import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Jets.Annihilation
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Jets.CoefficientFunctionalsFactor

noncomputable section
namespace QuaternionForms.Global.Charts
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite Polys Jets
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries
open PowerSeries (C coeff)
variable {L E : Type} [CField L] [OpField E] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {R : Rules α κ} {b : Entire L}
  (X : Expansion R.T b) {c : Const L →ₒ E} {y : Act (Entire L) E} {χ : Act (Two L) E⟦X⟧}

theorem Jets.rank_act_idem [y.Unital] (o : Over c y) {e : Entire L} (i : e * e = e) : ‖(e : L)‖ ≤ ‖y e‖ := by
  have a := (norm_sub_norm_le 1 (y e)).trans (by simpa using rank_act_le o (1 - e) : _ ≤ ‖(1 - e : L)‖)
  rw [rank_one_sub (e := (e : L)) (congrArg CSubring.Ty.val i), norm_one] at a; linarith

theorem Jets.rank_act_const [y.Unital] (o : Over c y) (x : Const L) : ‖x‖ ≤ ‖y ((entire L).ofConst x)‖ := by
  obtain ⟨s, r⟩ := OpField.regular x
  have := rank_act_idem o (e := (entire L).ofConst (x * s)) (by rw [← map_mul, ← mul_assoc, r])
  exact (rank_mul_quasi r).ge.trans (this.trans (by simpa using rank_mul_le_left ..))

theorem Jets.le_rk_near {k u m n q : E} {ε : ℝ} (a : ‖1 - k‖ ≤ ε) (b : ‖1 - u‖ ≤ ε) (e : m * n = 0) :
    .ofReal ‖m * q‖ ≤ Rk (img (k * (q * u))) (img (k * n)) + .ofReal (3 * ε) := by
  have p := (norm_nonneg _).trans a
  have t := (Rk.triangle _ _ ⊥).trans (add_le_add_left (Rk.map_le (DistribSMul.toLinearMap Eᵐᵒᵖ E m) (img (k * (q * u))) (img (k * n))) _)
  have i x : (img x).map (DistribSMul.toLinearMap Eᵐᵒᵖ E m) = img (m * x) := smul_img m x
  have h : ‖m * (k * n)‖ ≤ ε := by simpa [mul_sub, sub_mul, e, mul_assoc] using (rank_mul_le_mid m _ n).trans a
  have l := norm_add₃_le (a := m * (k * (q * u))) (b := m * (1 - k) * (q * u)) (c := m * q * (1 - u))
  grw [rank_mul_le_mid m (1 - k), rank_mul_le_right _ (1 - u), a, b, show _ + m * q * (1 - u) = m * q by noncomm_ring] at l
  simp only [i, Rk_img, rkOf_field] at t
  grw [l, add_assoc, ENNReal.ofReal_add_le, t, h, add_assoc, ← ENNReal.ofReal_add p (by positivity)]
  exact le_of_eq (by ring_nf)

theorem Expansion.exists_level [y.Unital] (o : Over c y) (d : y ⫫ X.act) (joint : Joint (fun a => c.toNHom.series (X.act a)) y χ)
    {ρ τ F} {j : ℕ → Entire L} (both : Both ρ τ) (oρ : Over (entire L).ofConst ρ) (l : Linear R.T (entire L).ofConst F j ρ) (qj : X.q ⫫ (j, ρ))
    {N : ℕ} {k : E} (i : k * k = k) (ker : ∀ φ, .X ^ N ∣ row (cs L) X.π φ → k * y (jet j (X.q • φ)) = 0) {z : Entire L × Const L}
    (stable : ∀ f, f ⫫ z → k * y (τ f) * k = k * y (τ f)) :
    ∃ (μ : E⟦X⟧ →+ E) (w : Frame), Lies (range w) z ∧ Level N μ ∧ (∀ u, ∃ s, μ s = k * y ((entire L).ofConst X.q * pairing (.id L) (.id L) j u)) ∧
      (∀ a, a ⫫ X.π → (∀ n, j n * a = 0) → ∀ s, μ (C (y a) * s) = 0) ∧ ∀ f s, μ (χ (fresh w 0 f) * s) = k * y (τ (fresh w 0 f)) * μ s := by
  let c' := y.toRingHom.comp (entire L).ofConst.toRingHom
  have le x : ‖c' x‖ ≤ ‖x‖ := rank_act_le o _
  obtain ⟨μ, lev, eq⟩ := Jets.exists_level le (fun s _ => X.dense s N) ((AddMonoidHom.mulLeft (k * c' X.q)).comp (y.toAddMonoidHom.comp (jet j)))
    (fun φ x => show _ * y _ = _ * y _ * _ by simp [jet_mul, mul_assoc, c']) fun φ m => show _ * y _ = _ by
      simpa [jet_left (apart_prod.1 qj).1, mul_assoc, c'] using ker φ m
  replace eq φ : μ (.map c' (row (cs L) X.π φ)) = k * y ((entire L).ofConst X.q) * y (jet j φ) := eq φ
  have basis n : μ (.map c' (X.π n)) = k * y ((entire L).ofConst X.q * j n) := by simpa [jet_eq, mul_assoc] using eq (.single n 1)
  have ext {ν ν'} (a : Level N ν) (b : Level N ν') (e : ∀ n, ν (.map c' (X.π n)) = ν' (.map c' (X.π n))) : ∀ s, ν s = ν' s :=
    a.ext le b (H := univ) (fun s _ p => by simpa using X.dense s N p) fun φ _ => by
      simp only [row_apply, cs_apply]; simp [map_finsuppSum, a.mul, b.mul, e]
  have coef a (p : a ⫫ X.π) n : μ (C (y a) * .map c' (X.π n)) = k * y ((entire L).ofConst X.q * j n * a) := by
    rw [map_mul y, ← mul_assoc, ← basis, ← lev.mul]; congr 1; ext m
    simpa [c'] using! ((NHom.apart (entire L).ofConst (Series.coeff_apart₁ (n := m) (p.symm.apply n))).symm.comm.map y).eq
  obtain ⟨t, joint⟩ := joint
  obtain ⟨w, lies⟩ := exists_frame (t, y, z, ρ, τ, F, j, R.frame, X.extra, X.q, X.π)
  refine ⟨μ, w, lies.of (by simp +contextual), lev, fun u => ⟨u.sum fun n a => .map c' (X.π n) * C (y a), ?_⟩,
    fun a p e s => (ext (lev.comp (C (y a))) (lev.left 0) (by simp [coef a p, mul_assoc, e]) s).trans (zero_mul _), fun f => ?_⟩
  · simp [pairing, map_finsuppSum, lev.mul, basis, Finsupp.mul_sum, mul_assoc]
  have one : ∀ s, μ s = k * μ s := ext lev (lev.left k) (by simp [basis, ← mul_assoc, i])
  have st (f : Two L) := stable (fresh w 0 f) (by have := lies.of_frame (fresh_apart w 0 f); apart!)
  have χ1 : χ 1 = 1 := by simpa using (joint 1 (by simp)).2
  have τ1 : τ 1 = 1 := by simpa using (both 1 (by simp)).2
  let S : Subring (Two L) := {
    carrier := {f | ∀ s, μ (χ (fresh w 0 f) * s) = k * y (τ (fresh w 0 f)) * μ s}
    zero_mem' := by simp
    one_mem' := by simpa [χ1, τ1] using one
    add_mem' := by simp +contextual [mul_add, add_mul]
    neg_mem' := by simp
    mul_mem' {f g} a b s := by simp only [fresh_mul, map_mul]; rw [mul_assoc, a, b]; simp only [← mul_assoc, st] }
  refine RTensor₂.mem (Q := S) (fun a s => ?_) (fun a s => ?_) f <;> have p := lies.of_frame (fresh_apart w 0 a)
  · change μ (χ (fresh w 0 (Two.x L a)) * s) = k * y (τ (fresh w 0 (Two.x L a))) * μ s
    rw [← map_fresh, (joint _ (by apart!)).1, (both _ (by apart!)).1]
    generalize fresh w 0 a = a at *
    refine eq_of_forall_dist_le fun ε z => ?_
    obtain ⟨e, tame, near, q⟩ := R.T.exists_tame (ε := ε / (N + 1)) (by positivity) p
    have same : c.toNHom.series (X.act a) = PowerSeries.map c' (X.act a) := by
      ext n; simpa using! (o _ (Series.coeff_apart₁ (n := n) (Act.apply_apart d.symm (a := a) (by apart!)))).symm
    have main : μ (.map c' (X.act e) * s) = k * y (ρ e) * μ s := (lev.comp _).ext le (lev.left _)
      (fun s _ => X.dense_dom s N tame (by apart!) (by apart!)) (fun φ m => by
        obtain ⟨ψ, v⟩ := mem_dom.1 m
        have a := l (m := 1) (a := fun _ => e) (φ := fun _ => φ) (ψ := ψ) (fun _ => ⟨tame, by apart!⟩) (by simpa [Kernels.Takes] using v)
        have b := X.linear (m := 1) (a := fun _ => e) (φ := fun _ => φ) (ψ := ψ) (fun _ => ⟨tame, by apart!⟩) (by simpa [Kernels.Takes] using v)
        have st := stable (Two.x L e) (by apart!)
        have com := (show (entire L).ofConst X.q ⫫ ρ e by apart!).comm.map y
        rw [(both _ (by apart!)).1] at st
        simp only [Fin.sum_univ_one, ← jet_eq] at a b
        change μ (_ * _) = _ * μ _
        rw [← map_mul, ← b, eq, eq, a, map_mul]; simp only [← mul_assoc, st, com.right_comm]) s
    obtain ⟨r, u, v, rk, x⟩ := small_act (c' := cs L) X.act X.act X.const (small_entire (a - e))
    have h₁ := (lev.comp (.map c' u)).rank_le (c' r) (.map c' v * s)
    have h₂ := (rank_mul_le_mid k _ (μ s)).trans ((rank_act_le o _).trans (small_iff.1 (small_act ρ ρ oρ (small_entire (a - e)))))
    grw [le, rk] at h₁
    rw [map_sub, sub_eq_iff_eq_add] at x
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le h₁ h₂).trans ?_)
    · rw [dist_eq_norm]; congr 1; beta_reduce; rw [same]; simp only [x, cs_apply, map_add, add_mul, main]; simp [mul_assoc, mul_sub, sub_mul]; abel
    · rw [lt_div_iff₀ (by positivity)] at near; simp; linarith
  · have st := st (Two.y L a)
    change μ (χ (fresh w 0 (Two.y L a)) * s) = k * y (τ (fresh w 0 (Two.y L a))) * μ s
    rw [← map_fresh, (both _ (by apart!)).2] at st ⊢
    rw [(joint _ (by apart!)).2]
    generalize fresh w 0 a = a at *
    refine ext (lev.comp _) (lev.left _) (fun n => (coef a (by apart!) n).trans (show _ = _ * μ _ from ?_)) s
    have : j n ⫫ a := Apart.apply (by apart!) n
    rw [basis, ← mul_assoc, st, (show (entire L).ofConst X.q * j n ⫫ a by apart!).comm, map_mul, mul_assoc]

variable (c) in
theorem Expansion.le_jets (tame : (b : L) ∈ R.tame) (o : Over c y) (d : y ⫫ X.act) (s : ∀ z ∈ y.spectrum.support, ∀ σ, (α.tp σ z).rank b < 1)
    (joint : Joint (fun a => c.toNHom.series (X.act a)) y χ) (P : Profile Z) :
    .ofReal P.mass ≤ .ofReal X.unit * SRk ⊤ (RIdeal.push χ (R.T.ideal P)) := by
  have : y.Unital := ⟨Over.one (c := c.toRingHom) o⟩
  obtain ⟨t, jt⟩ := id joint
  have : χ.Unital := ⟨by simpa using (jt 1 (by simp)).2⟩
  obtain ⟨Q, le, big⟩ : ∃ Q, P ≤ Q ∧ 1 ≤ Q.mass := by
    obtain ⟨β, n⟩ := (Profile.thin_ne_zero (1 : Z)).exists
    exact ⟨P + β.mass⁻¹ • β, le_add_of_nonneg_right (by simp), by simp [n]⟩
  obtain ⟨q, ⟨i, rq⟩, fq⟩ := (apart_unit (z := (t, X.π, X.extra, R.frame, R.swap • R.frame))).symm.exists_fresh
    (exists_idempotent (Const L) (r := Q.mass⁻¹) (by simp) (inv_le_one_of_one_le₀ big)) (by simp [← smul_mul'])
  have one : ‖q‖ * Q.mass = 1 := by rw [rq]; field_simp
  obtain ⟨j, m, h, far⟩ := exists_presents R (z := (X.extra, R.swap • R.frame)) le i one (by apart!) (by have := X.apart; have := R.apart; apart!)
  obtain ⟨ρ, F, oρ, fF, fF', fρ, lin⟩ := h.exists_linear (z := (X.extra, R.swap • R.frame)) (by have := X.apart; have := R.apart; apart!)
  obtain ⟨τ, fτ, both⟩ := exists_both oρ fρ
  have qm := X.lies.of_frame (x := (m, j, ρ)) (by apart!)
  suffices ∀ ε > 0, .ofReal (‖X.q‖ * (‖q‖ * P.mass)) ≤ .ofReal ‖q‖ * SRk ⊤ (RIdeal.push χ (R.T.ideal P)) + .ofReal (3 * ε) by
    have l := ENNReal.le_of_forall_pos_le_add fun ε p _ => (this (ε / 3) (by positivity)).trans_eq (congrArg _ (by simp [mul_div_cancel₀]))
    rw [mul_left_comm, ENNReal.ofReal_mul (by simp), ENNReal.mul_le_mul_iff_right (by simp only [rq]; positivity) (by simp)] at l
    grw [← l, ← ENNReal.ofReal_mul X.unit_pos.le, ← mul_assoc, X.unit_mul, one_mul]
  intro ε p
  obtain ⟨n, nil⟩ := eventually_atTop.1 (nilpotent (R := R) (Q := Q) both
    (fun f k => by simpa using (h.whole one).kills_ideal oρ lin fF both (by apart!) k) s p)
  obtain ⟨N, n', a, l, pow, lies, -, ker⟩ := X.kernel n
  replace nil := nil n' l a pow
  have fa := lies.of_frame (x := (R.frame, F, ρ, τ)) (by have := X.apart; apart!)
  have ta : (a : L) ∈ R.tame := pow.rec (one_mem _) fun g _ _ k => mul_mem k (R.tame.smul_mem g tame)
  obtain ⟨r, reg⟩ := OpField.regular (y (ρ a))
  have kill : (1 - y (ρ a) * r) * y (ρ a) = 0 := by simp [sub_mul, reg]
  obtain ⟨μ, w, fw, lev, onto, scale, rel⟩ := X.exists_level o d joint both oρ lin (by apart!) (N := N) (k := 1 - y (ρ a) * r) (z := (a, q))
    (by simp [mul_sub, ← mul_assoc, kill]) (fun φ m => norm_le_zero_iff.1 <| le_of_forall_gt fun δ p => by
      obtain ⟨x, m, big⟩ := exists_of_rk (ε := δ / 2) ((ker φ m).trans_lt (by simpa))
      obtain ⟨_, m, s⟩ := lin.zeros_mem ta (by apart!) fF (by apart!) m _ (half_pos p)
      obtain ⟨v, rfl⟩ := mem_img.1 m
      have e := (rank_mul_le_right (1 - y (ρ a) * r) _).trans ((rank_act_le o _).trans (small_iff.1 s))
      simp only [← jet_eq, jet_mul, map_sub, map_mul, mul_sub, ← mul_assoc, kill, zero_mul, sub_zero] at e
      linarith [rank_sylvester ((1 - y (ρ a) * r) * y (jet j (X.q • φ))) (y ((entire L).ofConst x)), rank_act_const o x])
    fun f p => by
      have := ((show f ⫫ Two.x L a by apart!).comm.map τ).map y
      rw [(both _ (by apart!)).1] at this
      simp [mul_sub, ← mul_assoc, this.right_comm, kill]
  have small : ‖1 - (1 - y (ρ a) * r)‖ ≤ ε := by simpa using (rank_mul_le_left _ r).trans nil.le
  generalize 1 - y (ρ a) * r = k at *
  obtain ⟨f, mem, gen⟩ := R.ideals.countable P
  have term n : fresh w 0 f n = fresh w 0 (f n) := map_move _ (fun f : ℕ → Two L => f n) (fun _ _ => rfl) f
  let J : RIdeal E⟦X⟧ := img (.X ^ N) ⊔ ⨆ n, img (χ (fresh w 0 (f n)))
  have sub : RIdeal.push χ (R.T.ideal P) ≤ hull ((Series.constHom Unit E).comp c.toNHom) J := (RIdeal.push_le _).2 fun x m δ p => by
    obtain ⟨g, e⟩ := exists_fresh_eq w 0 f
    obtain ⟨v, k, s⟩ := copy_mem_hull (gen (copy_mem_ideal g⁻¹ m)) g δ p
    refine ⟨χ v, (show _ ≤ RIdeal.pull χ J from iSup_le fun n => img_le.2 (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem n ?_))) k, ?_⟩
    · rw [← e, term]; simp
    · simpa using small_act (c' := (Series.constHom Unit E).comp c.toNHom) χ (t, y)
        (fun q p => by rw [← (Two.y L).const, (jt _ (by apart!)).2, o _ (by apart!)]; rfl) s
  have cor := SRk.triangle ⊤ (hull ((Series.constHom Unit E).comp c.toNHom) J) J
  grw [SRk_hull_eq_zero c (J := J) (Submodule.mem_sup_left (self_mem_img _)) (by rw [← img_one, ← map_one C, seriesRank_C_X_pow]; finiteness), add_zero, ← sub] at cor
  let ℓ := (Module.toModuleEnd E⟦X⟧ᵐᵒᵖ E⟦X⟧).comp (χ.toRingHom.comp (Two.base L).toRingHom)
  have prop := gauge_idem SRk ℓ (X := ⊤) (Y := J) (z := fresh w 0 f) (q := q) (fun a p => ⟨le_top, RIdeal.smul_le.2 <|
    RIdeal.mem_stab_sup ((PowerSeries.commute_X _).pow_right N).mem_stab <| RIdeal.mem_stab_iSup fun n =>
      ((NHom.apart (Two.base L) (term n ▸ p.symm.apply n).symm).comm.map χ).mem_stab⟩)
    (by have := fw.of_frame (fresh_apart w 0 f); apart!)
  obtain ⟨u, near⟩ := h.onto ε p
  obtain ⟨v, val⟩ := onto u
  have low := lev.rk_le (J := J.comap (ℓ q)) (Y := img (k * y (1 - m))) (fun s l => by
    have e := scale (1 - (entire L).ofConst q) (by apart!) (fun n => CSubring.Ty.ext <| by
      simpa [mul_sub, sub_eq_zero, -Finsupp.single_mul] using (h.toJets_scale (.single n 1)).symm) s
    simp only [map_sub, sub_mul, Act.map_one, map_one, one_mul, sub_eq_zero] at e
    rw [e, ← (jt _ (by apart!)).2, Var.const, ← mul_one (_ * s)]
    refine (show J ≤ .mk' {s | ∀ t, μ (s * t) ∈ img (k * y (1 - m))} (by simp) (by simp +contextual [add_mul, add_mem])
      (by simp +contextual [mul_assoc]) from sup_le (img_le.2 (by simp [lev.kill])) (iSup_le fun n => img_le.2 fun t => ?_)) l 1
    obtain ⟨g, e⟩ := exists_fresh_eq w 0 (f n)
    have := e ▸ h.kills_ideal oρ lin fF both (by apart!) (copy_mem_ideal g (mem n))
    rw [rel, show τ (fresh w 0 (f n)) = (1 - m) * τ (fresh w 0 (f n)) by simp [sub_mul, this], map_mul, ← mul_assoc, mul_assoc]
    exact mul_mem_img _ _) v
  grw [← cor, ← prop, Gauge.map_left, ← low, val]
  have rank := rank_act_idem o (e := m * (entire L).ofConst X.q)
    (IsIdempotentElem.mul_of_commute (Apart.comm (by apart!)) h.idem (IsIdempotentElem.map X.idem _))
  grw [CSubring.Ty.coe_mul, Apart.rank_mul (by apart!), ← h.rank, mul_comm] at rank
  refine (ENNReal.ofReal_le_ofReal rank).trans ?_
  simp only [map_mul]
  exact le_rk_near small (by simpa using (rank_act_le o (1 - pairing (.id L) (.id L) j u)).trans (by simpa [coe_pairing] using near.le))
    (by rw [← map_mul, mul_one_sub, h.idem]; simp)

end QuaternionForms.Global.Charts
