import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.GenerationCriterion
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Pullback
import Gln.GaussianModel.RankTwo.TameSystems.Quotient.PowerQuotients
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Roofs.IndependentSums

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Varieties Real

theorem isCut_map {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {k : SubField Ω} {k' : SubField Ω'} {V C X j η} (σ : SitedFieldEmbedding Ω Ω') (r : k.Rich) (r' : k'.Rich)
    (c : ∀ {C : Ω.Sub Unit}, k C → k' (σ C)) (v : k V.source) (h : Sys.IsCut k V j η C X) : Sys.IsCut k' (σ.sysMap (V.fill k)) j η (σ.sysMap C) (σ.sysMap X) := by
  obtain ⟨J, C, N, A, b, ⟨kc, le, n, a, K, kk, l, i, s⟩, rfl, rfl⟩ := h
  have ind {X Y : Ω.Sub Unit} : Indep X Y → Indep (σ X) (σ Y) := .imp fun _ h => ⟨σ.on h.1, σ.on h.2⟩
  refine ⟨fun l => σ (J l), σ C, σ N, σ A, ⟨fun l => ?_, fun l => by simp [b.rk_eq, Cut.rank_fill r v], fun l m e => ind (b.indep l m e)⟩,
    ⟨c kc, σ.mono le, fun l => ind (n l), fun l => ind (a l), fun l => σ (K l), fun l => c (kk l), fun m => σ.mono (l m), fun l m e => ind (i l m e), ?_⟩, by simp, by simp⟩
  · obtain ⟨N, A, Z, -, -, z, e, f⟩ := Cut.exists_fill (V := sys ⊤ (σ (J l))) r' (Sys.source_mem_sys.2 k'.top)
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
    obtain rfl : Z = ⊥ := by simpa using z.disjoint
    simpa [← b.copy l, ← f] using e.symm
  · simpa only [← Hom.map_sup, Emb.excess_hom_eq] using s

namespace Multi
variable (A : Multi) (u : ℕ → ℕ) {n : ℕ} [NeZero n] {b t τ w : ℝ} {m : ℕ}

variable {A u} in
theorem flat_mul {j : Fin n} {G P ξ η} (f : Flat (A.scaled u n) P ξ η) (x0 : 0 ≤ ξ) (e0 : 0 ≤ η) (p : (A.scaled u n).Over P) (g : ((A.S j).V.family.scale u).NormLe G b)
    (τ0 : 0 < τ) (t0 : 0 < t) (w0 : 0 < w) (lt : τ < m) (far : 4 * τ ≤ (m - τ) ^ 2) (big : 11 * τ * b ^ 2 < t * w ^ 2) : letI ξ' := ξ + τ • A.lift u j (cls _ G)
    Flat (A.scaled u n) ((fun i => (Fun.value A.k j).sysMap (G i ^ m)) * P) ξ' (η + (2 * t) • ξ' + ((1 + 4 * t) * w) • A.lift u j (rulings _)) := by
  obtain ⟨W, box⟩ := ((A.S j).V.family.scale u).exists_box fun _ => w0.le
  obtain ⟨Z, z, thin⟩ := ((A.S j).V.family.scale u).exists_thin
  have y : ((A.S j).V.family.scale u).NormLe (G * Z) b := by simpa using g.mul z.normLe
  obtain ⟨k, time⟩ := exists_timed y.rational.over (thin G) τ0.le
  obtain ⟨O, κ, o, -, absorbed, pad⟩ := exists_base fun p : ℕ × ℕ => (box.even.over.pow (p.1 + 1)).mul (y.rational.over.pow p.2)
  have oz := o.even.mul (z.pow m)
  have U := oz.rational.mul box.even.rational
  have rich := (A.S j).rich
  obtain ⟨v, incl, le⟩ := Printed.Roofs.of_fills (R := fun i => ((G * Z) i).fill (A.S j).V.const) y.rational (Eventually.mono y.rational.over fun _ o =>
    let ⟨N, A, Z, _, h⟩ := Cut.exists_fill rich o.source; ⟨N, A, Z, h⟩)
  have pull {X} := (A.pull u j).rational (X := X)
  have rank : (fun i => ((G * Z) i).rank) =ᶠ[hyperfilter ℕ] fun i => ((Fun.value A.k j).sysMap (((G * Z) i).fill (A.S j).V.const)).rank :=
    Eventually.mono y.rational.over fun _ o => (Cut.rank_fill rich o.source).symm.trans (by simp)
  have := f.step x0 e0 (pull (g.rational.pow m)).over p (j := k) ⟨(pull v).over, time.thin.congr' rank, time.time.congr' (.mul .rfl rank)⟩ τ0 t0
    (pull U) (pull v) (pull box.even.rational) fun i => ?_
  · rw [← lift_cls v, ← lift_cls U, ← lift_cls box.even.rational, le.antisymm (incl.cls_le y.rational.over v), cls_mul g.rational z.rational,
      cls_mul oz.rational box.even.rational, cls_eq_zero (congrFun z.deg_eq), cls_eq_zero (X := O * Z ^ m) (by simp [oz.deg_eq]), box.cls_eq, ← Finset.smul_sum, ← rulings,
      add_zero, zero_add, map_smul] at this
    convert! this using 1; module
  replace pad := pad (i, 0) _ (by simpa only [pow_zero, mul_one] using Stable.box_pow box (i + 1)) fun _ => by positivity
  simp only [pow_zero, mul_one] at pad
  obtain ⟨s, C, le, cut⟩ := y.hasCut_pow (k := m) (θ := t / (i + 1) ^ 2) pad time (fun r => by simpa only [mul_assoc] using absorbed (i, r)) lt far
    (big.trans_eq (by push_cast; field_simp))
  rw [show O * W ^ (i + 1) * (G * Z) ^ m = G ^ m * (O * Z ^ m * W * W ^ i) by simp only [mul_pow, pow_succ, mul_comm, mul_left_comm, mul_assoc]] at cut
  exact ⟨s, fun i => (Fun.value A.k j).sysMap (C i), le, ((pull (g.rational.pow m)).mul ((pull U).mul ((pull box.even.rational).pow i))).over,
    fun η e => ((cut.cut η e).and y.rational.over).mono fun _ h => by simpa using! isCut_map (Fun.value A.k j) rich (A.var n).rich const_pull h.2.source h.1,
    by simpa using! cut.share⟩

theorem flat_prod {G : Fin n → ℕ → Sys (Fun A.k)} (g : ∀ j : Fin n, ((A.S j).V.family.scale u).NormLe (G j) b) (b0 : 0 < b) (t0 : 0 < t) (t1 : t ≤ 1)
    (big : 100 * n ≤ t ^ 3 * m) : letI P := ∏ j, fun i => (Fun.value A.k j).sysMap (G j i ^ m)
    Flat (A.scaled u n) P (NS.cls _ P) ((10 * t * m * b) • NS.H _) := by
  have n1 : (1 : ℝ) ≤ n := mod_cast NeZero.one_le
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_right (big.trans_lt' (by positivity)) (by positivity)
  have tm := mul_pos t0 m0
  obtain ⟨τ, e, τ0, τ1⟩ : ∃ τ : ℝ, m - τ = t * m / 2 ∧ 0 < τ ∧ τ < m := ⟨m - t * m / 2, by ring, by nlinarith, by linarith⟩
  let x (j : Fin n) := A.lift u j (cls _ (G j))
  let h (j : Fin n) := A.lift u j (rulings _)
  have x0 (j) : 0 ≤ x j := by simpa using lift_mono (A := A) (u := u) (j := j) (Nef.cls (G j)).nonneg
  have h0 (j) : 0 ≤ h j := by simpa using lift_mono (A := A) (u := u) (j := j) (nef_rulings _).nonneg
  have s0 (s : Finset _) : 0 ≤ ∑ j ∈ s, x j := s.sum_nonneg fun _ _ => x0 _
  have top : ∑ j, x j ≤ (2 * b) • NS.H _ := by
    rw [← sum_lift_rulings, Finset.smul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := (dot_rulings_cls (g j).rational).trans_le (add_le_add ((g j).upperLe.deg_le 0) ((g j).upperLe.deg_le 1))
    have c := (Nef.cls (𝓕 := (A.S j).V.family.scale u) (G j)).dot_nonneg (.cls (G j))
    rw [← sub_nonneg, ← map_smul, ← map_sub]
    apply lift_nonneg <;>
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dot_rulings_self, Varieties.dot_comm _ (rulings _)] <;> nlinarith
  have (s : Finset (Fin n)) : letI P := ∏ j ∈ s, fun i => (Fun.value A.k j).sysMap (G j i ^ m)
      (A.scaled u n).Rational P ∧ NS.cls _ P = (m : ℝ) • ∑ j ∈ s, x j ∧
        Flat (A.scaled u n) P (τ • ∑ j ∈ s, x j) ((2 * (t / n) * τ * s.card) • ∑ j, x j + (5 * (t * m * b / 2)) • ∑ j ∈ s, h j) := by
    induction s using Finset.cons_induction with
    | empty => simpa [NS.cls] using flat_zero _
    | cons j s out ih =>
      obtain ⟨r, c, f⟩ := ih
      have q := (A.pull u j).rational ((g j).rational.pow m)
      have part := Finset.sum_le_univ_sum_of_nonneg (s := s.cons j out) x0
      simp only [Finset.prod_cons, Finset.sum_cons, Finset.card_cons, Nat.cast_succ] at part ⊢
      refine ⟨q.mul r, (NS.cls_mul q r).trans (by rw [c, ← lift_cls ((g j).rational.pow m), cls_pow (g j).rational, map_smul, smul_add]),
        (flat_mul (t := t / n) (w := t * m * b / 2) f (smul_nonneg τ0.le (s0 s))
          (add_nonneg (smul_nonneg (by positivity) (s0 _)) (smul_nonneg (by positivity) (s.sum_nonneg fun _ _ => h0 _))) r.over (g j) τ0 (by positivity) (by positivity) τ1 ?_ ?_).mono
          (q.mul r).over le_rfl (le_of_eq (by module)) ?_⟩
      · have : t ^ 3 * m ≤ t ^ 2 * m := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le t1 (by simp)) m0.le
        rw [e]; nlinarith
      · field_simp; nlinarith
      · class_combination smul_le_smul_of_nonneg_left part (show 0 ≤ 2 * (t / n) * τ by positivity) +
          smul_le_smul_of_nonneg_right (div_le_one_of_le₀ (t1.trans n1) (by positivity)) (smul_nonneg (show 0 ≤ 2 * t * m * b by positivity) (h0 j))
  obtain ⟨r, c, f⟩ := this .univ
  refine f.mono r.over (smul_nonneg (sub_pos.2 τ1).le (s0 .univ)) (c.trans_le (le_of_eq (by module))) ?_
  rw [sum_lift_rulings, Finset.card_fin, show 2 * (t / n) * τ * n = 2 * t * τ by field_simp, e]
  class_combination smul_le_smul_of_nonneg_left top (show 0 ≤ 15 / 4 * (t * m) by positivity) +
    smul_le_smul_of_nonneg_right (show 2 * t * τ + t * m / 2 ≤ 15 / 4 * (t * m) by nlinarith) (s0 .univ)

end Multi
end RankTwoForms.Hybrid
