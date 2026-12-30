import Gln.GaussianModel.QuaternionForms.Completion.Twist.TwistedAction
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Theorems
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Orbit

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Global Translations
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries
variable {L B k F : Type} [CField L] [NRing B] [OpField k] [VField F] {Z : Flow} {α : Translations L Z} {o : α.Place} {A : o.Germ} {Γ : Ideals α}
  {κ : Measure Z} {Ω : Set (RankType (Entire L))} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {φ ψ : Act (Two L) B}

theorem agrees_two (z : γ) (h : ∀ a, a ⫫ z → φ (Two.x L a) = ψ (Two.x L a) ∧ φ (Two.y L a) = ψ (Two.y L a)) : φ.Agrees ψ := by
  obtain ⟨f, l⟩ := exists_frame (z, φ, ψ)
  have (a : Two L) : φ (fresh f 0 a) = ψ (fresh f 0 a) := by
    have k (a) := h (fresh f 0 a) (apart_prod.1 (l.of_frame (by simp))).1
    refine RTensor₂.mem (Q := (⟨⟨⟨⟨{a | φ (fresh f 0 a) = ψ (fresh f 0 a)}, by simp +contextual⟩, by simpa using k 1⟩, by simp +contextual, by simp⟩, by simp⟩ :
      Subring (Two L))) (fun a => ?_) (fun a => ?_) a
    exacts [(map_fresh f (Two.x L).hom ▸ (k a).1 :), (map_fresh f (Two.y L).hom ▸ (k a).2 :)]
  intro a p q
  obtain ⟨g, e⟩ := exists_fresh_eq f 0 a
  obtain ⟨g, m, n⟩ := (apart_prod.2 ⟨p, q⟩).exists_glue (g := g) (h := 1) (by simpa [e] using (apart_prod.1 (l.of_frame (fresh_apart f 0 a))).2)
  simp only [one_smul, Prod.smul_mk, Prod.mk.injEq, Act.smul_eq_iff] at n
  simpa [e, ← m, n] using this a

theorem push_le_hull {c : Const L →ᵣ B} (z : γ) (h : ∀ q, q ⫫ z → φ (Two.base L q) = c q) {I : RIdeal (Two L)} {s : ℕ → Two L} {J}
    (l : I ≤ hull (Two.base L) (⨆ n, img (s n))) (m : ∀ n, φ (s n) ∈ J) : I.push φ ≤ hull c J := (RIdeal.push_le _).2 fun f i ε p => by
  obtain ⟨a, i, s⟩ := l i ε p
  obtain ⟨q, u, w, r, e⟩ := s
  obtain ⟨g, -, d⟩ := (apart_unit (z := q)).exists_away z
  obtain ⟨u, w, e⟩ := Small.through (p := g • q) ⟨q, u, w, le_rfl, e⟩ (by simp)
  exact ⟨φ a, (iSup_le fun n => img_le.2 (m n) : _ ≤ J.pull φ) i, g • q, φ u, φ w, by simpa, by rw [← map_sub, e, map_mul, map_mul, h _ d]⟩

def colength (J : RIdeal (𝒪 F)) : ℝ≥0∞ := ⨆ r : ℝ, ⨅ a ∈ J, .ofReal (lenTo r (a : F))

theorem iInf_len_le {c : k →ᵣ 𝒪 F} {d : ℕ → 𝒪 F} (m : Monotone fun n => img (d n)) (fin : len (d 0 : F) ≠ ∞) {J} (l : J ≤ hull c (⨆ n, img (d n))) :
    ⨅ n, len (d n : F) ≤ colength J := by
  simp only [← Len_top_img] at fin ⊢
  rw [← Len.iSup_right m.directed_le fin]
  refine ENNReal.le_of_add_le_add_right (Len_top_img (d 0) ▸ fin) (le_of_tendsto ((tendsto_lenTo _).const_add _) ?_)
  filter_upwards [eventually_ge_atTop 0] with r p
  grw [colength, ← le_iSup _ r]
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun a i => Measured.le_of_errors (c := .ofReal r) (by simp) fun ε q => ?_
  obtain ⟨b, i, x, u, w, small, e⟩ := l i ε q
  have : rks r ((a : F) - b) ≤ ε := by
    grw [← 𝒪.coe_sub, e, 𝒪.coe_mul, 𝒪.coe_mul, rks_mul_int_le w.v_nonneg, rks_int_mul_le u.v_nonneg, c.rks_field x p, small]
  grw [Len.anti_right (sup_le (img_le.2 i) (le_iSup (fun n => img (d n)) 0)), row_le, add_right_comm, ← ENNReal.ofReal_mul q.le, ← ENNReal.ofReal_add_le]
  gcongr
  nlinarith [neg_le_of_abs_le (abs_lenTo_sub_le p (a : F) b)]

theorem exists_apart_img_eq_partialSups (a : ℕ → Entire L) {z : γ} (p : ∀ n, a n ⫫ z) :
    ∃ d : ℕ → Entire L, (∀ n, d n ⫫ z) ∧ (fun n => img (d n)) = partialSups fun n => img (a n) := by
  have (n : ℕ) : ∃ d, d ⫫ z ∧ img d = partialSups (fun n => img (a n)) n := by
    induction n with
    | zero => exact ⟨_, p 0, by simp⟩
    | succ n i => obtain ⟨d, q, e⟩ := i; simpa [← e, eq_comm] using exists_gcd q (p (n + 1))
  choose d p e using this
  exact ⟨d, p, funext e⟩

theorem mass_le_colength (T : Chart Γ κ Ω) (h : o.orbit ⊆ Ω) (n : A.Normal Γ) {y : Act (Entire L) (Const L)} (const : Over id y) (p : y ⫫ T.act)
    (spec : y.spectrum.support ⊆ {o.z.tp}) {μ : Act (Two L) (Entire L)} (q : μ ⫫ T.act) (z : γ)
    (j : ∀ a, a ⫫ z → μ (Two.x L a) = a ∧ μ (Two.y L a) = (entire L).ofConst (y a)) (P : Profile Z) :
    .ofReal (P.comap (Cocompact.incl o.D)).mass ≤ colength ((Γ.I P).push (A.y.hom.toAct.comp μ)) := by
  set G := colength ((Γ.I P).push (A.y.hom.toAct.comp μ))
  obtain ⟨⟨e⟩, w, c⟩ := T.nonempty_parts, exists_isCut o.D
  refine ENNReal.le_of_forall_nnreal_lt fun m lt => ?_
  have cont : Continuous fun P : Profile Z => ENNReal.ofReal (P.comap (Cocompact.incl o.D)).mass := Global.Orders.continuous_massOn o
  obtain ⟨Q, inside, lt⟩ := (P.frequently_inside.and_eventually ((cont.tendsto P).eventually_const_lt lt)).exists
  obtain ⟨N, one, good, compact⟩ := local_compact_nhds <| (Continuous.tendsto' (f := Q.sharp) (by fun_prop) 1 Q (by simp)).eventually
    (inside.eventually_left.and ((cont.tendsto Q).eventually_const_lt lt))
  have mV := (compact.image (continuous_spot o)).measurableSet
  have mU := (continuous_spot o).measurable mV
  have origin : o.z.tp ∈ Ω := h ⟨1, by simp [Translations.tp]⟩
  have joint : Joint (fun a => (OpHom.id _).toNHom.series (T.act a)) y (T.act.comp μ) := (exists_frame (z, T.act)).imp fun f l a d => by
    obtain ⟨d, r⟩ := apart_prod.1 (l.of_frame d)
    exact ⟨by simp [j a d]; rfl, by simp [j a d, T.const (y a) (by apart)]⟩
  have jets := T.jets_part e (.id _) const p origin spec joint Q mV
  obtain ⟨f, mem, fin⟩ := T.equation Q one_pos
  obtain ⟨g, -, r⟩ := (apart_unit (z := f)).exists_away (T.act, μ)
  replace fin := fin (.id _) const p (spec.trans (by simpa)) joint g (by generalize g • f = x at r; apart!)
  obtain ⟨s, fresh, mems, gen⟩ := Γ.exists_generators Q (T.act, μ)
  replace fresh (n) := apart_prod.1 (fresh.apart_apply_dependent n)
  obtain ⟨d, apart, sups⟩ := exists_apart_img_eq_partialSups (fun n => μ (n.casesOn (g • f) s)) (z := T.act) fun n =>
    Act.apply_apart q (n.casesOn (apart_prod.1 r).1 fun n => (fresh n).1)
  have mono : Monotone fun n => img (d n) := sups ▸ OrderHom.mono _
  have dvd (n) := img_le_img.1 ((le_partialSups _ n).trans (congrFun sups n).ge)
  let F (n σ) := ENNReal.ofReal (expo σ)⁻¹ * len (A.ι (α σ (d n)))
  have order (i) : e.order (d i) _ = ∫⁻ σ in spot o ⁻¹' (spot o '' N), F i σ ∂w.measure := T.order_eq e h n c (apart i) mV (image_subset_range ..)
  have mF (n) : Measurable (F n) := by simp only [F, len_eq_iSup]; exact .mul (by fun_prop) (.iSup fun _ => .ennreal_ofReal (Continuous.measurable (by fun_prop)))
  have first : ∫⁻ σ in spot o ⁻¹' (spot o '' N), F 0 σ ∂w.measure ≠ ∞ := order 0 ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((mul_le_mul_right (SRk.mono le_top (img_le_img.2 (map_dvd T.act (dvd 0)))) _).trans fin)
  have upper : Q.measure (spot o ⁻¹' (spot o '' N)) ≤ ∫⁻ σ in spot o ⁻¹' (spot o '' N), ⨅ n, F n σ ∂w.measure := by
    rw [lintegral_iInf mF (fun a b l σ => mul_le_mul_right (𝒪.coe_divides.2 (map_dvd (α.move σ A.y).hom (img_le_img.1 (mono l)))).len_le _) first]
    refine le_iInf fun i => jets.ge.trans ((mul_le_mul_right (SRk.anti_right (img_le.2 ?_)) _).trans (order i).le)
    rw [← RIdeal.push_push μ T.act _ fun _ => rfl]
    exact RIdeal.mem_push _ (img_le.1 ((congrFun sups i).trans_le (partialSups_le _ _ _ fun n _ =>
      img_le.2 (RIdeal.mem_push _ (n.casesOn (Γ.smul_mem g mem) mems)))))
  have pos : Q.measure (spot o ⁻¹' (spot o '' N)) ≠ 0 := by
    obtain ⟨δ, l⟩ := Profile.ne_zero_iff.1 (Profile.mass_pos.1 (ENNReal.ofReal_pos.1 (pos_of_gt lt)))
    refine ((Measure.mem_support_iff_forall _).1 (Q.support_measure.ge (Profile.mem_tsupport l)) _ ?_).ne'
    filter_upwards [Continuous.tendsto' (f := (· * (δ : Z)⁻¹)) (by fun_prop) δ 1 (by simp) one] with σ m using ⟨_, m, spot_mul o (inv_mem δ.2)⟩
  have weil := c.lintegral_profile Q (measurable_one.indicator mU) fun σ δ d => congrArg ((spot o '' N).indicator 1) (spot_mul o d)
  simp only [← indicator_mul_right _ fun σ : Z => ENNReal.ofReal (∫ δ : o.D, Q (σ * δ) ∂haar o.D), lintegral_indicator mU, Pi.one_apply, mul_one,
    setLIntegral_one] at weil
  rw [← ENNReal.mul_le_mul_iff_left pos (by simp)]
  refine (mul_le_mul_right upper _).trans ((lintegral_const_mul_le ..).trans ?_)
  rw [weil, ← lintegral_const_mul _ (continuous_coset o.D Q).measurable.ennreal_ofReal]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem mU, ae_lt_top (mF 0) first] with τ ⟨σ, i, same⟩ fin
  obtain ⟨δ, rfl⟩ : ∃ δ : o.D, σ * δ = τ := ⟨⟨_, (spot_eq_iff o).1 same⟩, by simp⟩
  have (n : ℕ) : F n (σ * δ) = F n σ := by
    simp only [F, α.mul_apply, ← A.equivariant, (scales A δ).len_map, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (by simp), exponent_mul₂, Cocompact.discExp_coe]; field_simp [discExp_ne_zero]
  simp only [this, mul_assoc σ] at fin ⊢
  have bound : ⨅ n, len (A.ι (α σ (d n))) ≤ G := by
    refine iInf_len_le (c := A.base) (d := fun n => α.move σ A.y (d n)) (fun _ _ l => img_le_img.2 (map_dvd _ (img_le_img.1 (mono l))))
      (ENNReal.lt_top_of_mul_ne_top_right fin.ne (by simp)).ne ?_
    let ν := (α.move σ (Two.x L)).pair (Two.y L)
    have k := agrees_two (φ := μ.comp ν.toAct) (ψ := (α.ent σ).toAct.comp μ) z fun a d => by simp [ν, j a d, j _ ((α.ent σ).apart d)]
    grw [Γ.anti (good i).1.le, ← Γ.of_self, Γ.of_sharp, Ideals.of, RIdeal.push_push ν _ ((A.y.hom.toAct.comp μ).comp ν.toAct) fun _ => rfl]
    refine push_le_hull z (fun x d => ?_) gen fun n => Submodule.mem_iSup_of_mem (n + 1) (mem_img.2 (map_dvd A.y.hom ?_))
    · simpa [ν] using congrArg A.y.hom (j _ ((entire L).ofConst.apart d)).1
    · have := (fresh n).2
      exact (map_dvd (α.ent σ) (dvd (n + 1))).trans (k (a := s n) (by apart) (by apart)).symm.dvd
  have mass : (m : ℝ≥0∞) ≤ .ofReal (∫ δ : o.D, expo σ * Q (σ * δ) ∂haar o.D) := (good i).2.le
  have shift := integral_mul_left_eq_self (μ := haar o.D) (fun δ : o.D => Q (σ * δ)) δ
  simp only [Subgroup.coe_mul] at shift
  grw [← ENNReal.mul_iInf_of_ne (by simp) (by simp), bound, mass, shift, ← mul_assoc, ← ENNReal.ofReal_mul' (by simp), integral_const_mul, mul_comm]
  simp [mul_comm (expo σ)]

end QuaternionForms.Twist
