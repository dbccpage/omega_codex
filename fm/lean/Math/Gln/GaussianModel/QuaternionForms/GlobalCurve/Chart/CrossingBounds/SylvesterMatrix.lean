import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.CrossingBounds.DensePolynomials

noncomputable section
namespace QuaternionForms.Global.Charts.Bounds
open GaussianFoundations.Laurent Set Function Filter MeasureTheory MulOpposite Polys Gauge.Build
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries
open PowerSeries (C)
variable {L E : Type} [CField L] [OpField E] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {T : Kernels α} {b : Entire L} {g : 𝔖}
  {β : Profile Z} {w w' : ℕ} {u : Poly (Entire L)} {j : ℕ → Entire L} {c : Const L →ₒ E} {y : Act (Entire L) E} {χ : Act (Two L) E⟦X⟧}

attribute [local simp high] cs_apply

theorem mul_mem_box {A : Type} [Ring A] {X Y X' Y' : Submodule Aᵐᵒᵖ (Poly A)} {a : A} {V} (h : ∀ v ∈ X, a • v ∈ X') (k : ∀ v ∈ Y, a • v ∈ Y')
    (m : V ∈ box X Y) : a • V ∈ box X' Y' :=
  mem_box.2 ⟨fun i => let ⟨v, m, e⟩ := (mem_box.1 m).1 i; ⟨_, h v m, by simp [e]⟩, fun n => k _ ((mem_box.1 m).2 n)⟩

variable (T β w w') in
def Covers (u : Poly (Entire L)) (t : Poly₂ (Entire L)) : Prop := box (width _ w) (width _ w') ≤ entSpan (T.D β w) ⊔ box (.span _ {u}) ⊤ ⊔ .span _ {t}

theorem Covers.copy {t} (h : Covers T β w w' u t) (f : g • T.frame = T.frame) (f' : g • T.swap • T.frame = T.swap • T.frame) :
    Covers T β w w' (g • u) (g • t) := fun V m => by
  obtain ⟨θ, p, p', e⟩ := exists_swap (Sum.elim u fun i : ℕ × ℕ => t i.1 i.2) f f'
  have : _ ≤ (entSpan (T.D β w) ⊔ box (.span _ {g • u}) ⊤ ⊔ .span _ {g • t}).comap (DistribSMul.toLinearMap _ _ ((entire L).ofConst θ)) := h.trans <| by
    refine sup_le (sup_le (Submodule.span_le.2 fun V ⟨d, m, e⟩ => ?_) fun V m => ?_) ((Submodule.span_singleton_le_iff_mem ..).2 ?_)
    · exact Submodule.mem_sup_left <| Submodule.mem_sup_left <| Submodule.subset_span
        ⟨_, mul_mem_sections p (fun _ => mul_mem_lat (NHom.apart _ p')) m, fun n => by ext1; simp [e]⟩
    · refine Submodule.mem_sup_left (Submodule.mem_sup_right (mul_mem_box (fun v m => ?_) (by simp) m))
      obtain ⟨a, k⟩ := Submodule.mem_span_singleton.1 m
      exact Submodule.mem_span_singleton.2 ⟨a * op ((entire L).ofConst θ), by ext1 n; simpa [← k, mul_assoc] using congrArg (· * a.unop) (e (.inl n)).symm⟩
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨op ((entire L).ofConst θ), funext fun n => Finsupp.ext fun i => (e (.inr (n, i))).symm⟩)
  simpa [← mul_smul, ← map_mul] using this (mul_mem_box (a := (entire L).ofConst ↑θ⁻¹) (fun _ m => mul_mem_width m _) (fun _ m => mul_mem_width m _) m)

theorem eq_zero_of_hull {s} (m : s ∈ hull (cs L) ⊥) : s = 0 := PowerSeries.ext fun n => norm_le_zero_iff.1 <| le_of_forall_gt fun δ o => by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt o (n + 1)
  obtain ⟨_, rfl, q, u, v, r, e⟩ := m ε p
  rw [show s = _ by simpa using e, PowerSeries.coeff_mul]
  exact (norm_sum_le_of_le _ (n := fun _ => ε) fun _ _ => by simpa using (rank_mul_le_mid _ q _).trans r).trans_lt (by simpa using l)

theorem rk_mul_le {M : Type} [AddCommGroup M] [Module Eᵐᵒᵖ M] (a : E) (x : M) (Y) : Rk (Eᵐᵒᵖ ∙ (op a • x)) Y ≤ .ofReal ‖a‖ := by
  obtain ⟨b, e⟩ := OpField.regular a
  refine (Bezout.Rk_span_le (a := 1 - b * a) (by rw [op_smul_op_smul, mul_one_sub, ← mul_assoc, e]; simp)).trans (ENNReal.ofReal_le_ofReal ?_)
  simpa [rank_quasi_mul e] using norm_sub_norm_le 1 (1 - b * a)

theorem SRk_sum_sup_X_pow_le_norm_mul (X : Expansion T b) {r : ℝ} {t : ℕ → Poly₂ (Entire L)} {q : ℕ → Const L} (k : Kills (T.K' β) w (j ·))
    (h : ∀ w', ‖q w'‖ ≤ r ∧ Covers T β w w' u (op ((entire L).ofConst (q w')) • t w')) (p : u ⫫ T.frame) (p' : (u, t, q) ⫫ X.extra) (o : Over c y)
    (d : y ⫫ (X.act, X.π, j, X.q, q)) {ι} (mem : ι ∈ width _ w) (N : ℕ) :
    SRk (img (c.toNHom.series (X.act (dot j ι)))) (img (∑ n ∈ .range w, c.toNHom.series (X.act (j n)) * C (y (u n))) ⊔ img (PowerSeries.X ^ N)) ≤
      .ofReal (‖X.q‖ * r) := by
  simp only [apart_prod, prod_apart] at d p'
  let ρ n : E⟦X⟧ := c.toNHom.series (X.act (j n))
  let π n : E⟦X⟧ := c.toNHom.series (X.π n)
  let Y := img (∑ n ∈ .range w, ρ n * C (y (u n))) ⊔ img (PowerSeries.X ^ N)
  let Φ : Poly₂ (Entire L) →+ E⟦X⟧ := .mk' (fun V => ∑ n ∈ .range w, ρ n * (V n).sum fun m a => π m * C (y a))
    (by simp [Finsupp.sum_add_index', mul_add, Finset.sum_add_distrib])
  have val V : Φ V = ∑ n ∈ .range w, ρ n * (V n).sum fun m a => π m * C (y a) := rfl
  have mul a V : Φ (op a • V) = Φ V * C (y a) := by simp [val, Finsupp.sum_smul_index', Finset.sum_mul, Finsupp.sum_mul, mul_assoc]
  let W : Submodule (Entire L)ᵐᵒᵖ _ := ⟨Y.toAddSubmonoid.comap Φ, fun a V m => (congrArg (· ∈ Y) (mul a.unop V)).mpr (Y.mul_mem m _)⟩
  have le : entSpan (T.D β w) ⊔ box (.span _ {u}) ⊤ ≤ W := by
    refine sup_le (Submodule.span_le.2 fun V ⟨s, m, e⟩ => (congrArg (· ∈ Y) (?_ : Φ V = 0)).mpr Y.zero_mem) fun V m => Submodule.mem_sup_left (mem_img.2 ?_)
    · let ψ : Act (Const L)⟦X⟧ E⟦X⟧ := (y.comp (entire L).ofConst.toAct).series
      have eq {s} (a : s ⫫ y) : ψ s = c.toNHom.series s := PowerSeries.ext fun n => o _ (Series.coeff_apart₁ a)
      have := congrArg ψ <| eq_zero_of_hull <| X.linear.sections_mem lat_le X.apart.symm X.apart'.symm (fun _ _ f _ => copy_mem_lat f) (fun n => X.act (j n))
        (Y := ⊥) (fun v m _ _ => by simpa [pairing_eq _ _ (lat_le m)] using congrArg X.act (pairing_self (.id L) k m.1 (lat_le m))) m
      have const a : ψ (C a) = C (y ((entire L).ofConst a)) := Act.series_C₁ _
      simpa [val, e, toEnt, Finsupp.sum_mapRange_index, row_apply, map_finsuppSum, const, eq (d.2.1.symm.apply _),
        eq (Act.apply_apart d.1.symm (d.2.2.1.symm.apply _))] using this
    · have this i : ∃ a, ∀ n, V n i = u n * a := by
        obtain ⟨_, m, e⟩ := (mem_box.1 m).1 i
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
        exact ⟨a.unop, fun n => (e n).symm⟩
      choose a e using this
      obtain ⟨w', l⟩ := ((eventually_all_finset (.range w)).2 fun n _ => eventually_width (V n)).exists
      refine ⟨∑ i ∈ .range w', π i * C (y (a i)), ?_⟩
      rw [val, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n m => ?_
      have comm i : C (y (u n)) ⫫ π i := (NHom.apart _ (Series.C_apart₁ (Act.apply_apart (d.2.1.symm.apply i).symm
        ((coe_apart.2 (pi_apart X p p'.1 i)).apply n))).symm).symm
      rw [(V n).sum_of_support_subset (fun _ k => Finset.mem_range.2 (l n m k)) _ (by simp)]
      simp [e, Finset.mul_sum, mul_assoc, (comm _).comm.left_comm]
  let S (w' : ℕ) := Submodule.span Eᵐᵒᵖ (up (C (R := E)).op ⁻¹' {s | ∃ n < w, ∃ m < w', ρ n * π m = s})
  refine (IsLimitOfCombinations.seriesRank_le_of_dense (f := up _) (V := ⨆ w', S w') (Y := Y) fun x m => ?_).trans ?_
  · obtain ⟨s, rfl⟩ := mem_img.1 m
    simp only [dot_eq mem, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    exact .sum fun n l => (isLimitOfCombinations_range_series X c N _).map (DistribSMul.toLinearMap _ _ (ρ n)) (forall_mem_range.2 fun m => .of_mem
      ⟨(ρ n * π m :), Submodule.mem_iSup_of_mem (m + 1) (Submodule.subset_span ⟨n, Finset.mem_range.1 l, m, m.lt_succ_self, rfl⟩), rfl⟩)
      fun _ m => Submodule.mem_sup_right (mul_mem_pow _ _ m)
  have mono : Monotone S := fun _ _ l => Submodule.span_mono fun _ ⟨n, a, m, b, e⟩ => ⟨n, a, m, b.trans_le l, e⟩
  rw [Rk.iSup_left mono.directed_le]
  refine iSup_le fun w' => ?_
  have a : X.q ⫫ q w' := (X.lies.of_frame (p'.2.2.apply w')).symm
  have scale : Φ (op ((entire L).ofConst X.q) • t w') = Φ (t w') := by
    have comm n m : Commute (t w' n m) ((entire L).ofConst X.q) :=
      (NHom.apart _ (X.lies.of_frame ((coe_apart.2 ((p'.2.1.apply w').apply n)).apply m)).symm).symm.comm
    have fix m : π m * C (c X.q) = π m := by simpa using congrArg c.toNHom.series (X.scale m)
    replace comm n m : π m * C (y (t w' n m * (entire L).ofConst X.q)) = π m * C (y (t w' n m)) := by
      rw [comm, map_mul, o _ d.2.2.2.1.symm, map_mul, ← mul_assoc, fix]
    simp [val, Finsupp.sum_smul_index', -map_mul]
    simp only [Finsupp.sum, comm]
  let x : Down (C (R := E)).op E⟦X⟧ := Φ (t w')
  refine (Rk.mono_left (X := S w') (X' := dn Y ⊔ Eᵐᵒᵖ ∙ (op (c (X.q * q w')) • x)) (Submodule.span_le.2 fun s ⟨n, a, m, b, e⟩ => ?_)).trans ?_
  · obtain ⟨V, i, _, i', eq⟩ := Submodule.mem_sup.1 <| (h w').2 (x := Pi.single n (.single m 1)) <| mem_box.2
      ⟨fun i => ⟨_, single_mem a (Finsupp.single m 1 i), fun l => by by_cases h : l = n <;> simp [h]⟩, fun l => by by_cases h : l = n <;> simp [h, single_mem b]⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 i'
    refine Submodule.mem_sup.2 ⟨Φ V, le i, _, Submodule.mem_span_singleton.2 ⟨op (y z.unop), rfl⟩, Eq.trans ?_ e⟩
    have := congrArg Φ eq
    rw [map_add, ← MulOpposite.op_unop z, mul, mul, ← scale, mul, o _ d.2.2.2.1.symm, o _ (d.2.2.2.2.symm.apply _), val (Pi.single n _),
      Finset.sum_eq_single n (by simp +contextual) (by simp [a])] at this
    change Φ V + Φ (t w') * C (c (X.q * q w')) * C (y z.unop) = _
    simpa [mul_assoc, Over.one (c := c.toRingHom) o] using this
  · grw [Rk.self_sup, rk_mul_le, c.rank_map, a.rank_mul, (h w').1]

theorem exists_moved {γ δ : Type*} [MulAction 𝔖 γ] [MulAction 𝔖 δ] [Nominal γ] [Nominal δ] {ρ : Act (Entire L) (Const L)⟦X⟧} (o : Over c y) (d : y ⫫ ρ)
    (j : Joint (fun a => c.toNHom.series (ρ a)) y χ) (z : γ) {z' : δ} (p : z' ⫫ ρ) : ∃ (g : 𝔖) (f : Frame), Over c (g • y) ∧ g • y ⫫ z ∧ z' ⫫ f ∧
      ∀ a, a ⫫ f → (g • χ) (Two.x L a) = c.toNHom.series (ρ a) ∧ (g • χ) (Two.y L a) = C ((g • y) a) := by
  obtain ⟨f, j⟩ := j
  obtain ⟨g, e, a⟩ := d.exists_away (z, z')
  obtain ⟨h, e', b⟩ := (p.symm.prod (apart_prod.1 a).2).exists_copy (g • f)
  simp only [Prod.smul_mk, Prod.mk.injEq, ← mul_smul] at e' b
  have fix : (h * g)⁻¹ • ρ = ρ := by rw [inv_smul_eq_iff, mul_smul, e, e'.1]
  refine ⟨h * g, _, fun q k => ?_, e'.2 ▸ (apart_prod.1 a).1, b.symm, fun a k => ?_⟩ <;> generalize h * g = g at k fix
  · have := o (g⁻¹ • q) (by simpa using k.smul g⁻¹)
    simp only [map_smul] at this; simp [Act.smul_apply, this]
  · have := j (g⁻¹ • a) (by simpa using k.smul g⁻¹)
    simp only [map_smul, Act.smul_eq_iff.1 fix] at this; simp [Act.smul_apply, this]

theorem _root_.QuaternionForms.Global.Charts.Expansion.equation (R : Rules α κ) (X : Expansion R.T b) (P : Profile Z) {ε : ℝ} (pos : 0 < ε) :
    ∃ f ∈ R.T.ideal P, ∀ {E : Type} [OpField E] (c : Const L →ₒ E) {y : Act (Entire L) E} {χ}, Over c y → y ⫫ X.act →
      Joint (fun a => c.toNHom.series (X.act a)) y χ → ∀ g : 𝔖, .ofReal X.unit * SRk ⊤ (img (χ (g • f))) ≤ .ofReal (P.mass + ε) := by
  obtain ⟨β, P', w, n, u, q, fits, mass, wide, rank, mem, p, cover⟩ := R.sylvester P pos
  have : NeZero n := ⟨by rintro rfl; simp at mass⟩
  obtain ⟨e, Q, i, r, full, a, -⟩ := Mx.exists_full (Const L) (Fin n) (R.frame, X.extra)
  rw [Fintype.card_fin, inv_eq_of_mul_eq_one_right mass] at r
  simp only [apart_prod, prod_apart] at a p
  obtain ⟨u, t, q, mem, fix, p, p', cover⟩ : ∃ (u : _) (t : ℕ → Poly₂ (Entire L)) (q : ℕ → Const L), u ∈ R.T.lat P' w ∧ op ((entire L).ofConst e) • u = u ∧
      u ⫫ R.frame ∧ (u, t, q) ⫫ X.extra ∧ ∀ w', ‖q w'‖ ≤ β.mass * (P.mass + ε) ∧ Covers R.T β w w' u (op ((entire L).ofConst (q w')) • t w') := by
    obtain ⟨x, ⟨y, rfl⟩, d⟩ := (a.1.prod p.2).exists_fresh (exists_factor (rank.trans r.ge)) fun g f x ⟨y, k⟩ => ⟨g • y, by
      simp only [Prod.smul_mk, Prod.mk.injEq] at f; simpa [f] using congrArg (g • ·) k⟩
    choose t q l cover using cover
    let v := op ((entire L).ofConst (x * e)) • u
    obtain ⟨g, f, k⟩ := (X.apart.symm.prod (X.apart'.symm.prod a.2)).exists_copy (v, t, q)
    simp only [Prod.smul_mk, Prod.mk.injEq] at f
    have : v ⫫ R.frame := (d.mul a.1).of₂ p.1 fun g a b => by rw [copy_mul, ← map_smul, a, b]
    refine ⟨g • v, g • t, g • q, copy_mem_lat f.2.1 (Submodule.smul_mem _ _ mem), ?_, f.1 ▸ this.smul g, k, fun w' => ⟨by simpa using l w', ?_⟩⟩
    · rw [← f.2.2, map_smul, ← copy_mul, op_smul_op_smul, ← map_mul, mul_assoc, i]
    · refine (congrArg _ (by ext : 2; simp)).mp (Covers.copy (u := v) ((cover w').trans (sup_le_sup_right (sup_le_sup_left (fun V m => ?_) _) _)) f.1 f.2.1)
      refine mem_box.2 ⟨fun i => ((mem_box.1 m).1 i).imp fun _ => .imp_left fun m => Submodule.mem_span_singleton_trans m ?_, by simp⟩
      exact Submodule.mem_span_singleton.2 ⟨op ((entire L).ofConst y), by rw [op_smul_op_smul, ← map_mul]⟩
  obtain ⟨j, ι, jet, d, -⟩ := exists_jet' i r wide (apart_prod.2 ⟨R.apart.symm, X.apart'.symm⟩) (apart_prod.2 a)
  rw [apart_prod] at d
  let f := ∑ l, Two.base L (Q.inj l) * entry j u * Two.base L (Q.proj l)
  have col l : f * Two.base L (Q.inj l) = Two.base L (Q.inj l) * entry j u := by
    have : entry j u * Two.base L e = entry j u := by rw [← (Two.y L).const, ← pairing_mul, fix]
    simp [f, Finset.sum_mul, mul_assoc, ← map_mul, Q.proj_mul_inj, apply_ite (Two.base L), this]
  refine ⟨f, sum_mem fun _ _ => RIdeal.mul_mem (mul_mem_ideal _ (outer_mem_ideal fits jet.kills mem)) _, fun {E} _ c y χ o k joint g => ?_⟩
  obtain ⟨h, z, o, k, off, joint⟩ := exists_moved o k joint (X.act, X.π, j, X.q, q)
    (act_apart X (d.1.prod ((coe_apart.2 p).prod a.1)) (d.2.prod ((coe_apart.2 (prod_apart.1 p').1).prod a.2)))
  rw [← seriesRank_smul h, ← Act.smul_apply_smul]
  generalize h • χ = χ at joint
  have : χ.Unital := ⟨by simpa using (joint 1 (by simp)).1⟩
  rw [corank_act_smul, corank_act_smul, corank_eq_iSup, ENNReal.mul_iSup]
  refine iSup_le fun N => ?_
  simp only [prod_apart] at off
  have corner : SRk (img (χ (Two.base L e))) (img (χ (entry j u)) ⊔ img (PowerSeries.X ^ N)) ≤ .ofReal (‖X.q‖ * (β.mass * (P.mass + ε))) := by
    rw [← (Two.x L).const, (joint _ (NHom.apart _ off.2.2)).1, ← jet.one, pairing_eq _ _ (lat_le mem)]
    simpa only [map_sum, map_mul, (joint _ (off.1.apply _)).1, (joint _ (off.2.1.apply _)).2] using SRk_sum_sup_X_pow_le_norm_mul X jet.kills cover p p' o k jet.mem N
  have top : ⨆ l, img (χ (Two.base L (Q.inj l)) * χ (Two.base L e)) = ⊤ :=
    RIdeal.eq_top_iff.2 (mem_iSup_img.2 ⟨fun l => χ (Two.base L (Q.proj l)), by simp only [← map_mul, ← map_sum, Q.inj_mul]; rw [full]; simp⟩)
  have each l : SRk (img (χ (Two.base L (Q.inj l)) * χ (Two.base L e))) (img (χ f) ⊔ img (PowerSeries.X ^ N)) ≤ _ := corner.trans' <| by
    refine le_trans ?_ (SRk.smul_le (χ (Two.base L (Q.inj l))) ..)
    rw [Submodule.smul_sup', smul_img, smul_img, ← map_mul χ _ (entry j u), ← col, map_mul]
    exact SRk.anti_right (sup_le_sup (by simp) (RIdeal.smul_le.2 (mul_mem_pow _)))
  grw [← top, SRk.iSup_le_sum, Finset.sum_le_sum fun l _ => each l]
  rw [Fin.sum_const, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_mul X.unit_pos.le]
  exact ENNReal.ofReal_le_ofReal (by rw [nsmul_eq_mul, mul_left_comm (n : ℝ), ← mul_assoc, ← mul_assoc (n : ℝ), X.unit_mul, mass, one_mul, one_mul])

end QuaternionForms.Global.Charts.Bounds
