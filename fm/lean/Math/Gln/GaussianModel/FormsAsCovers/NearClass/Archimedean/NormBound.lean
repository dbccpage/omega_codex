import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.Correction

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X)

variable {P κ : Type} [Fintype κ] {Y : Space P} {n m l N : ℕ} {F : Setup Y} {A : Norm.Atlas n F.toFibre} {τ W D : P → ℝ} {u : κ → P → ℝ}
  {π : Patches P} {a b : ℕ → ℝ} {K B ε : ℝ} {ζ : Poly P}

variable (F τ W D u K) in
structure IsLong (T : Sheaves P) (s : ℝ) : Prop where
  rules : Rules T F.C K
  shallow : Shallow T (τ ⊔ 0) K
  pos : 0 < s
  le_one : s ≤ 1
  fibre : T.Dom s F.z
  band : T.Dom s (W ⊔ 0)
  point : T.Dom s D
  base (k) : T.Dom s (u k)

theorem concave_deep {z} (h : IsBand Y z W) (l : ℕ) : -(W - (l : ℝ) • z) ∈ Y.Convex := by
  rw [neg_sub, sub_eq_add_neg]; exact add_mem (Y.Convex.smul_mem l.cast_nonneg h.convex) h.concave

omit [Fintype κ] in
theorem Tidy.deep_upto (t : Tidy F τ W D u π a) (pb : ∀ i, 0 ≤ b i) (sum : Summable fun i => |π.c i| * b i) : ∀ᶠ T in F.theories, ∀ s > 0,
    (∀ i, DeepNorm T F.z W (T.LiesOn W) (π.cycle D i) (b i * s)) →
    ∀ᶠ l : ℕ in atTop, ∀ N, NormOn T (T.LiesOn (W - (l : ℝ) • F.z)) (π.upto D N) ((∑' i, |π.c i| * b i + 1) * s) := by
  filter_upwards [eventually_countable_forall.2 fun i => (t.bounded_cycle i).norm] with T norm s ps deep
  obtain ⟨I, tail⟩ := (t.summable.mul_right (F.R * fee F)).vanishing (Iic_mem_nhds ps)
  filter_upwards [I.eventually_all.2 fun i _ => deep i] with l deep N c χ test M on
  have := test.nonneg; have := T.mass_nonneg M
  simp only [Patches.upto, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, one_mul]
  grw [abs_sum_le_sum_abs, ← sum_inter_add_sum_sdiff _ I]
  refine add_le_add ?_ ?_
  · grw [← sum.sum_le_tsum (range N ∩ I) fun i _ => mul_nonneg (abs_nonneg _) (pb i)]
    simp only [sum_mul]
    exact sum_le_sum fun i m => by
      grw [abs_mul, deep i (mem_inter.1 m).2 test ⟨on.mono fun p _ => sub_le_self _ (mul_nonneg l.cast_nonneg (F.nonneg p)), on⟩]; apply le_of_eq; ring
  · grw [← Set.mem_Iic.1 (tail (range N \ I) sdiff_disjoint)]
    simp only [sum_mul]
    exact sum_le_sum fun i _ => by grw [abs_mul, op_apply, (norm i thick_top test).le trivial]; apply le_of_eq; ring

theorem IsCorrection.isTest (x : IsCorrection F τ W D u π K B ε l N ζ) (t : Tidy F τ W D u π a) (h : IsBand Y F.z W) (dτ : τ ∈ Y.Div) (pB : 0 ≤ B) (pε : 0 < ε)
    {S} (pS : 0 ≤ S) : ∀ᶠ T in F.theories, ∀ s ≥ ε, IsLong F τ W D u K T s → NormOn T (T.LiesOn (W - (l : ℝ) • F.z)) (π.upto D N) (S * s) →
      ∀ χ, T.IsTest (fun _ => True) 1 χ → T.IsTest (fun _ => True)
        (K * ((2 ^ F.C) ^ 2 * (((2 ^ F.C) ^ 2 + 1) * (K * (Fintype.card (Option κ) * (fee F * (B + 1)) + 2)) + S) + B * slopeBoundConstant₂ F) * s) (T.op (ζ + π.upto D N) χ) := by
  have dz := h.dz; have dW := h.dW
  filter_upwards [x.sloped, price_eventually_theory_constants_eq F, normOn_of_based (K := K) (u := (Option.elim · D u)) x.mem (Option.forall.2 ⟨t.tame, t.base⟩)
      (concave_deep h l) (h.deep l) dτ pB pε fun U f d => based_of_norm pB (x.deep U f d),
    normOn_of_based (K := K) (ζ := ζ + π.upto D N) (u := (Option.elim · D u)) (add_mem x.mem (sum_mem fun i _ => F.polys.smul_mem (t.bounded_cycle i).mem _))
      (Option.forall.2 ⟨t.tame, t.base⟩) h.concave (by divisor) dτ pB pε x.based,
    F.rich (h.abs_le_on (concave_deep h l) (sub_le_self _ (smul_nonneg l.cast_nonneg F.nonneg))),
    F.rich (eventually_null (Ideal.mem_iInf.1 x.null ⟨W - ((2 * l + 4 : ℕ) : ℝ) • F.z, fun p q _ => by simpa using q.le⟩) (h.deep _)),
    F.rich (eventually_local h.concave ![(l + 1 : ℝ) • F.z - W, W - (l : ℝ) • F.z] (Fin.forall_fin_two.2 ⟨by dsimp; divisor, h.deep l⟩) (c := 2 * l + 1)
      (by simp) fun p _ => by
        have : (0 : ℝ) ≤ l := l.cast_nonneg
        exact (le_total (2 * W p) ((2 * l + 1) * F.z p)).elim (fun _ => ⟨0, by dsimp; nlinarith⟩) fun _ => ⟨1, by dsimp; nlinarith⟩)]
    with T sloped e deep top low null loc s le long patches χ test
  have ps := long.pos; have := long.rules.pos; have := local_to_sheaf_const_pos F; have := slopeBoundConstant_pos₂ F
  obtain ⟨C, pC, eC⟩ : ∃ C ≥ 0, K * (Fintype.card (Option κ) * (fee F * (B + 1)) + 2) = C := ⟨_, by positivity, rfl⟩
  have small : K * (Fintype.card (Option κ) * (s * fee F * (B + 1)) + 2 * ε) ≤ C * s := by grw [← eC, show ε ≤ s from le]; apply le_of_eq; ring
  have add := thick_top.additive_op test.additive
  rw [eC, ← e.2]
  have := T.cost_cut_constant_pos le_rfl
  refine ⟨add _, by positivity, fun {M} _ => (long.rules.abs_le le_sup_right long.band ps (add _) (a := T.cost 1 ^ 2 * (T.cost 1 ^ 2 * (C * s) + S * s + C * s))
    (b := B * slopeBoundConstant₂ F) (by positivity) (by positivity) (fun N _ on => ?_) ((sloped long.rules (long.band.mono long.le_one)).mono fun δ x N _ => ?_)).trans_eq (by ring)⟩
  swap
  · have := T.mass_nonneg N
    exact (x χ N test).trans (le_add_of_nonneg_of_le (by positivity) (mul_assoc ..).ge)
  refine loc _ _ (by positivity) (add _) (Fin.forall_fin_two.2 ⟨fun N f => ?_, fun N f => ?_⟩) N (liesOn_sup_zero ▸ on) <;> have := T.mass_nonneg N
  · grw [(top long.shallow s ps (Option.forall.2 ⟨long.point, long.base⟩)).mono small test ⟨f.liesOn.of_le (l + 1) fun p q => (min_le_left ..).trans (sub_le_self _ (lt_min_iff.1 q).2.le),
      (f.mono inf_le_right).liesOn, fun _ i _ => (f.inherits i).liesOn⟩, mul_one]
    gcongr ?_ * _; exact le_add_of_nonneg_left (by positivity)
  have on : T.LiesOn (W - (l : ℝ) • F.z) N := (f.mono inf_le_left).liesOn
  have bound := low (2 * l + 4) _ (C * s) (by positivity) (add ζ) (fun N on x => x.elim
    (fun z => by simpa using (deep long.shallow s ps (Option.forall.2 ⟨long.point, long.base⟩)).mono small test ⟨z, on, fun _ _ => id⟩)
    fun d => by have := T.mass_nonneg N; rw [null (test.mono (by simp)) d, abs_zero]; positivity) N on
  grw [map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, bound, patches test on, mul_one, ← add_mul]
  gcongr ?_ * _; exact le_add_of_nonneg_right (by positivity)

variable (F τ W D u π K) in
structure IsNear (B : ℝ) (ζ : ℕ → Poly P) : Prop where
  mem (j) : ζ j ∈ F.polys
  near (j) : ∃ N ≥ j, ∃ L, ζ j - π.upto D N ∈ shallow Y F.z W L
  isTest : ∀ᶠ T in F.theories, ∀ s, IsLong F τ W D u K T s → ∀ᶠ j in atTop, ∀ χ, T.IsTest (fun _ => True) 1 χ → T.IsTest (fun _ => True) (B * s) (T.op (ζ j) χ)

theorem Expansion.exists_near (E : Expansion A m τ W D u π) (t : Tidy F τ W D u π a) (h : IsBand Y F.z W) (dτ : τ ∈ Y.Div) (pb : ∀ i, 0 ≤ b i)
    (sum : Summable fun i => |π.c i| * b i)
    (deep : ∀ i, ∀ᶠ T in F.theories, ∀ s, IsLong F τ W D u K T s → DeepNorm T F.z W (T.LiesOn W) (π.cycle D i) (b i * s)) :
    ∃ B ζ, IsNear F τ W D u π K B ζ := by
  obtain ⟨B, pB, x⟩ := E.exists_correction t K
  have pos (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := by positivity
  choose l late x using fun j => ((eventually_ge_atTop j).and (x _ (pos j))).exists
  choose N many ζ x using fun j => ((eventually_ge_atTop j).and (x j)).exists
  have all := eventually_countable_forall.2 fun j => (x j).isTest t h dτ pB (pos j) (S := ∑' i, |π.c i| * b i + 1)
    (add_nonneg (tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (pb i)) zero_le_one)
  exact ⟨_, fun j => ζ j + π.upto D (N j), fun j => add_mem (x j).mem (sum_mem fun i _ => F.polys.smul_mem (t.bounded_cycle i).mem _),
    fun j => ⟨N j, many j, 2 * l j + 4, by simpa using (x j).null⟩,
    ((all.and (eventually_countable_forall.2 deep)).and (t.deep_upto pb sum)).mono fun T ⟨⟨all, deep⟩, upto⟩ s long =>
      ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const long.pos).and
        ((tendsto_atTop_mono late tendsto_id).eventually (upto s long.pos (deep · s long)))).mono fun j y => all j s y.1 long (y.2 _)⟩

theorem Expansion.deepNorm (E : Expansion A m τ W D u π) (t : Tidy F τ W D u π a) (h : IsBand Y F.z W) (dτ : τ ∈ Y.Div) {i} (dG : π.G i ∈ Y.Div) :
    ∀ᶠ T in F.theories, ∀ s, IsLong F τ W D u K T s → DeepNorm T F.z W (fun M => T.LiesOn F.z M ∧ KilledByDominatedDivisor T 1 (π.G i) M) (π.Θ i) (K * (2 * s)) ∧
      DeepNorm T F.z W (fun M => T.LiesOn F.z M ∧ T.LiesOn W M) (π.cycle D i) (K * (s * fee F * (a i + 1) + 4 * s)) := by
  have pos (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := by positivity
  have late {Q : ℕ → Sheaves P → Prop} (h : ∀ᶠ l in atTop, ∀ᶠ T in F.theories, Q l T) : ∀ᶠ T in F.theories, ∀ᶠ l in atTop, Q l T :=
    (eventually_countable_forall.2 fun l => eventually_imp_distrib_left.2 (id (α := ∀ᶠ T in F.theories, Q l T))).mono fun _ => h.mono
  filter_upwards [eventually_countable_forall.2 fun j => late ((E.norm_edge t i (pos j)).mono fun l x =>
      (normOn_of_based (K := K) (u := Empty.elim) (t.bounded i).mem nofun (concave_deep h l) (inf_div dG (h.deep l)) dτ le_rfl (pos j)
        fun U f d => based_of_norm le_rfl (x U f d)).and (F.rich (eventually_inf dG (h.deep l)))),
    eventually_countable_forall.2 fun j => late ((E.based_cycle t i (pos j)).mono fun l => normOn_of_based (K := K) (t.bounded_cycle i).mem (fun _ => t.tame)
      (concave_deep h l) (h.deep l) dτ (t.bounded i).nonneg (mul_pos two_pos (pos j)))] with T edge cycle s long
  obtain ⟨j, lt⟩ := exists_nat_one_div_lt long.pos
  have := long.rules.pos
  exact ⟨(edge j).mono fun l x c χ test M on => (x.1 long.shallow s long.pos nofun).mono (by grw [lt]; simp) test
      ⟨on.1.1, on.2, fun N i => x.2 N (on.1.2.inherits i).liesOn⟩,
    (cycle j).mono fun l x c χ test M on => (x long.shallow s long.pos fun _ => long.point).mono (by grw [lt, Fintype.card_unit]; apply le_of_eq; push_cast; ring) test
      ⟨on.1.1, on.2, fun _ _ => id⟩⟩

end FormsAsCovers.Near.Arch
