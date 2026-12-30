import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Orthogonal
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.VanishingTerms

namespace RankTwoForms.Hybrid.Count
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology SubsystemClass Origins
variable {A L : Multi} {n : ℕ} [NeZero n] {O : Origins A} {u v : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {ξ : NS (A.scaled u n)} {X R : ℕ → Sys (MultiSurfaceFunctions n A.k)} {δ : ℝ}

theorem pow_add_pow {R : Type*} [CommRing R] {x e : R} (h : e * x = 0) (y : R) (m : ℕ) : (x + y) ^ m + (y - e) ^ m = (x + y - e) ^ m + y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨p, a⟩ := sub_dvd_pow_sub_pow (x + y) y m
    obtain ⟨q, b⟩ := sub_dvd_pow_sub_pow (y - e) y m
    linear_combination (x + y - e) * ih + e * a - x * b + (p + q) * h

theorem whole_hamming₂ (O : Origins A) (s : Finset (Fin n)) (B m) :
    (O.ham s B m).whole = (A.diag (Fun.tuples n)).sys ((∏ j ∈ s, (Fun.value A.k j).sysMap ((O.of j).prod B.members)) ^ m) := by
  rw [ham, whole_among, Multiset.map_nsmul, Multiset.prod_nsmul, Hom.sys, map_pow, map_prod, Multiset.map_map, Finset.prod_map_val]
  congr! 2 with j
  obtain ⟨N, D, e⟩ := ((O.of j).prod B.members).exists_rep
  simp [vanishing, ← e, point]

omit [NeZero n] in
theorem Shifts.map (f : A.Hom L) : Shifts (A.scaled v n) X R → Shifts (L.scaled v n) (fun i => f.sys (X i)) fun i => f.sys (R i) :=
  fun ⟨θ, p, t, h⟩ => ⟨θ, p, t, h.mono fun _ h => by simpa using h.map (MultiSurfaceFunctions.map n f.emb)⟩

theorem exists_trivial_pow {E : Sys (MultiSurfaceFunctions n A.k)} (x : A.Fixed E) (pos : ∀ i, 0 < u i) (v0 : ∀ i, 0 < v i) : ∃ g, IsIdeal (A.scaled v n) g ∧
    (NS.cls (A.scaled v n) fun i => (g i).sub) = 0 ∧ ∀ i, (g i).whole = E ^ v i ∧ (g i).share = 1 ∧ A.Fixed (g i).sub ∧ ray A u (g i).sub = 0 := by
  obtain ⟨g, rfl, o, one, f, z⟩ := exists_trivial x
  refine ⟨(g ^ v ·), ⟨⟨.of_forall fun _ => o.pow _, by simpa using rational_line x v⟩, limShare_eq (by simp [one])⟩, by simpa using! z v v0, fun i => ?_⟩
  simpa [one, z u pos] using ray_prod (u := u) (fun _ : ℕ => f) (.range (v i))

variable (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include h ne pos top

theorem coprime {X} (x : IsIdeal (A.scaled u n) X) (o : ∀ j ∉ s, ∀ i, NS.degree (j, i) (NS.cls (A.scaled u n) fun i => (X i).whole) = 0) :
    divisor ((A.gen n).scaled u n) ((fun i => O.ham s B (u i)) + fun i => (MultiSurfaceFunctions.map n (A.diag (Fun.tuples n)).emb).subsystemMap (X i)) ≤ 0 := by
  simpa only [one_mul] using (h.coprime_of_mul ne pos top one_pos x rfl o (by simpa only [Hom.numericalMap_id] using h.ball_mul ne pos top (A.gen n).id (NS.nef_cls _) o)).le

variable (o : ∀ j ∉ s, ∀ i, NS.degree (j, i) ξ = 0)
include o

set_option maxHeartbeats 400000 in
theorem exists_sections (r : O.IsRoof 1 s B ξ v X R) (d : 0 < δ) : letI f := A.diag (Fun.tuples n); letI 𝓕 := (A.gen n).scaled v n
    letI x := f.ns (NS.cls (A.scaled v n) X); letI ω := f.ns ξ + (3 * δ) • NS.H _
    ∃ Z E, 𝓕.Rational Z ∧ 𝓕.Rational E ∧ x ≤ NS.cls 𝓕 Z + O.ball v s B ∧ x + f.ns (O.whole v s B) ≤ NS.cls 𝓕 E ∧ ∀ᶠ i in hyperfilter ℕ,
      (A.gen n).Fixed (Z i) ∧ Under (A.gen n) u (E i) ((v i : ℝ) • (ω + f.ns (O.whole u s B))) ∧
        Under (A.gen n) u (E i * Z i) ((v i : ℝ) • (ω + ω + (f.ns (O.whole u s B) - O.ball u s B + δ • NS.H _))) := by
  have k := h.isIdeal_hamming₂ ne r.pos r.top one_pos
  have div : divisor _ (fun i => O.ham s B (v i)) = O.ball v s B := rfl
  have cv := cls_whole_mul O s B r.pos r.top 1
  have scalar := (h.localShare_self ne r.pos r.top one_pos).le
  have flat := @r.flat
  have incl := r.incl_whole
  simp only [one_mul, Nat.cast_one, one_smul] at k cv scalar flat incl
  have ox (j) (m : j ∉ s) (i) := (r.degree (j, i)).trans (o j m i)
  have orth := h.ball_mul ne r.pos r.top (A.gen n).id (NS.nef_cls _) ox
  rw [Hom.numericalMap_id, Hom.numericalMap_id] at orth
  have fixed (u) (pos : ∀ i, 0 < u i) := (ray_prod (A := A) (u := u) (fun j : Fin n => fixed_value ((O.of j).fixed_prod B.members)) s).imp_right
    (·.trans (c := O.whole u s B) (Finset.sum_congr rfl fun j _ => (pullback_cls pos ((O.of j).fixed_prod _)).symm))
  obtain ⟨g, ig, g0, hg⟩ := exists_trivial_pow (fixed u pos).1 pos r.pos
  obtain ⟨Y, Q, y, wy, q, sy⟩ := exists_shift r.incl r.rational.over r.rational_roof
  obtain ⟨Y', Q', y', wy', q', sy'⟩ := exists_shift incl (rational_line (fixed u pos).1 v).over r.rational_roof
  have cy := coprime h ne r.pos r.top y' (by simpa only [wy', r.cls_eq] using ox)
  have cg := coprime h ne r.pos r.top ig fun j m i => by
    simp only [(hg _).1]
    refine (congrArg _ (fixed v r.pos).2).trans ((map_sum ..).trans (Finset.sum_eq_zero fun a p => ?_))
    simp [degree_pullback r.pos r.top a (Surf.nef_cls _), (ne_of_mem_of_not_mem p m).symm]
  obtain ⟨σ, s0, late⟩ := h.line_sup_le ne pos top δ d
  have whole := whole_hamming₂ O s B
  generalize A.diag (Fun.tuples n) = f at *
  have c := carries_neronSeveri (u := v) (n := n) f
  have null {Q} (q : Spectator (A.scaled v n) Q) := And.intro (c.rational q.1) ((c.cls q.1).symm.trans ((congrArg f.ns q.2).trans (map_zero _)))
  rw [c.cls r.rational] at orth ⊢
  obtain ⟨_, P, P', sp, thin⟩ := ((padding _ v n).isPad.and (eventually_thin pos top (A.gen n) n r.top d)).exists
  have p := P.box.even.rational
  obtain ⟨T, ⟨j, high, good⟩, main⟩ := rational_and_nonempty_vanishing_of_roof k (c.isIdeal ig) (c.isIdeal y) (c.isIdeal y') (fun i => by rw [SitedFieldEmbedding.whole_subsystemMap, (hg i).1, whole])
    (by simp [wy, wy']) (c.rational r.rational) p (null q) (null q') (by simpa [Shifts] using sy.map f) (by simpa [Shifts, whole] using sy'.map f)
    (by simpa [g0] using (c.cls ig.sub).symm) (by simpa [wy, c.cls r.rational, c.cls r.rational_roof] using congrArg f.ns r.cls_eq) scalar cy cg
    (fun η => by simp only [NS.vol, ← add_div, ← map_add, div, NS.coe_add, NS.coe_sub, pow_add_pow orth, le_rfl]) (fun a b e => by
      have w := (((c.rational r.rational).pow a).mul (k.whole.pow b)).mul (k.sub.pow e)
      refine ⟨lt_of_lt_of_le ?_ ((NS.nef_cls _).vol_mono (NS.nef_cls _) ((le_add_of_nonneg_right (NS.cls_nonneg _)).trans (NS.cls_mul p w).ge)),
        (min_self _).ge.trans (flat a b e P.box (NS.nef_cls _).vol_nonneg)⟩
      have := Varieties.hull_pow_le p zero_le_one
      rw [P.box.hull_eq zero_le_one, one_pow, mul_one, Varieties.volume_eq_vol (.cls _), ← NS.vol_mk] at this
      exact (pow_pos (lt_min (Finset.prod_pos fun i _ => P.pos i) one_pos) _).trans_le this)
    (padding _ v n) (fun m i T => ∃ T', Close (1 / (m + 1)) (full T) (full T') ∧ (A.gen n).Fixed T' ∧ ray (A.gen n) u T' ≤ (v i : ℝ) • δ • NS.H _) fun m =>
      (eventually_thin pos top (A.gen n) n r.top d).mono fun T ⟨T', ⟨θ, _, t, a⟩, b⟩ => by
        filter_upwards [a, b, t.eventually_le_const (Nat.one_div_pos_of_nat (n := m))] with i ⟨_, _, _, _, x, y, a⟩ b t
        exact ⟨_, ⟨_, _, _, _, x, y, a.trans (mul_le_mul_of_nonneg_right t (exc_nonneg ..))⟩, b⟩
  obtain ⟨T', good⟩ := skolem.1 good
  obtain ⟨m, ⟨van⟩⟩ := main (T' * P') (by filter_upwards [good, thin] with i a b using (Eventually.exists (Varieties.Rational.mul a.2.1 b.1).over).choose_spec)
    (.times ⟨_, fun _ => Nat.one_div_pos_of_nat.le, Varieties.Stable.tendsto_inv high, good.mono fun _ h => h.1⟩ sp)
  have w := CoversSameClass.null (c.rational r.rational) (null q)
  have terms := (f.continuousOn_neronSeveri ξ (.of_tendsto r.terms (.of_forall fun i => (nef_ray _).smul (by positivity)))).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨r.terms, .of_forall fun i => (nef_ray (X i)).smul (by positivity)⟩)
  obtain ⟨Z, E, z, e, lz, le, t⟩ := van.exists_terms (ω := f.ns ξ + (3 * δ) • NS.H _) (V := f.ns (O.whole u s B)) (ρ := f.ns (O.whole u s B) - O.ball u s B + δ • NS.H _)
    (w.2.mul m) k (c.isIdeal ig) scalar cg (by
      filter_upwards [good, thin, q.const, r.top.eventually late, (tendsto_iff_norm_sub_tendsto_zero.1 terms).eventually_le_const d] with i ⟨_, ft, lt⟩ ⟨fp, lp⟩ q late near
      replace q : Spectator (A.var n).family fun _ => Q i := .of_const (.of_forall fun _ => q)
      have a := ray_mul (u := u) ((r.fixed i).map f) (Fixed.map q.1 f)
      have b := ray_mul (u := u) ft fp
      have w := ray_mul (u := u) a.1 b.1
      have p := ray_prod (u := u) (fun _ : ℕ => (fixed u pos).1) (.range (v i))
      rw [Finset.prod_const, Finset.sum_const, Finset.card_range, (fixed u pos).2, ← Nat.cast_smul_eq_nsmul ℝ] at p
      have up {X} (x : A.Fixed (n := n) X) : ray (A.gen n) u (f.sys X) = f.ns (ray A u X) := (f.numericalMap_line x).symm
      refine ⟨⟨w.1, w.2.trans_le ?_⟩, whole _ ▸ .of_le (p.1.map f) (by rw [up p.1, p.2, map_smul]), ?_, by simp [(hg i).2.1], late w.1⟩
      · replace near := smul_le_smul_of_nonneg_left (NS.norm_le_iff.1 near).2 (v i).cast_nonneg (α := ℝ)
        rw [Function.comp_apply, map_smul, smul_sub, smul_inv_smul₀ (mod_cast (r.pos i).ne'), ← ray] at near
        rw [a.2, b.2, up (r.fixed i), up q.1, ray_eq_zero q.1 q.2 pos, map_zero]
        class_combination near + lt + lp
      · rw [SitedFieldEmbedding.sub_subsystemMap]
        exact .of_le ((hg i).2.2.1.map f) (by rw [up (hg i).2.2.1, (hg i).2.2.2, map_zero])) s0
  rw [NS.cls_mul w.2 m, w.cls] at lz le
  exact ⟨Z, E, z, e, (le_add_of_nonneg_right (NS.cls_nonneg _)).trans lz, (add_le_add (le_add_of_nonneg_right (NS.cls_nonneg _)) cv.ge).trans le, t⟩

theorem steady_sub_ball_of_isRoof (r : O.IsRoof 1 s B ξ v X R) (x : Steady ξ) : Steady ((A.diag _).ns ξ - O.ball u s B) := by
  refine isClosed_steady.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  replace x := x.map pos (A.diag (Fun.tuples n))
  obtain ⟨a, a0, near⟩ := eventually_near pos top ((x.add pos x).add pos (h.steady_rest ne pos top)) (ε := ε / 3) (by positivity)
  obtain ⟨b, b0, near'⟩ := eventually_near pos top (x.add pos ((whole_steady O s B pos top).map pos (A.diag _))) (ε := ε / 3) (by positivity)
  obtain ⟨Z, E, z, w, lz, le, t⟩ := exists_sections h ne pos top o r (δ := min a b / 7) (by positivity)
  have nef := (A.diag (Fun.tuples n)).nef_neronSeveri (NS.nef_cls (𝓕 := A.scaled v n) X)
  have mono {a b : ℝ} (l : a ≤ b) := smul_le_smul_of_nonneg_right l (NS.H_nonneg (𝓕 := (A.gen n).scaled u n))
  specialize near r.pos r.top (w.mul z) (le_trans (by
      have := congrArg ((2 : ℝ) ^ Fintype.card (Fin n × Fin 2) * ·) (r.vol 2⁻¹ 2⁻¹ 2⁻¹)
      simp only [← NS.vol_smul] at this
      convert this.ge using 2 <;> module) ((((nef.add nef).add (h.steady_rest ne r.pos r.top).nef).add NS.nef_H).vol_mono ((NS.nef_cls _).add NS.nef_H)
        (by class_combination lz + le + (NS.cls_mul w z).ge)))
    (t.mono fun i t => t.2.2.mono (smul_le_smul_of_nonneg_left (by class_combination mono (min_le_left a b)) (by positivity)))
  specialize near' r.pos r.top w (le_trans (by simpa only [one_smul, zero_smul, sub_zero] using (r.vol 1 0 1).ge)
      (((nef.add ((A.diag _).nef_neronSeveri (whole_steady O s B r.pos r.top).nef)).add NS.nef_H).vol_mono ((NS.nef_cls _).add NS.nef_H) (add_le_add le le_rfl)))
    (t.mono fun i t => t.2.1.mono (smul_le_smul_of_nonneg_left (by class_combination mono (a := 3 * (min a b / 7)) (b := b) (by linarith [min_le_right a b])) (by positivity)))
  obtain ⟨i, ⟨f, g, -⟩, p, q⟩ := (t.and (near.and near')).exists
  refine ⟨(v i : ℝ)⁻¹ • ray _ u (Z i), (steady_line f).smul (by positivity), lt_of_le_of_lt (le_of_eq_of_le ?_ (norm_sub_le_of_le q p)) (by linarith)⟩
  rw [dist_eq_norm, Pi.mul_apply, (ray_mul g.1 f).2]
  congr 1; module

end RankTwoForms.Hybrid.Count
