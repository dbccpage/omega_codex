import Gln.GaussianModel.SteinbergForms.Descent.Samples.FormulaRankBounds
import Gln.GaussianModel.SteinbergForms.Descent.Samples.Slices

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {h n s d : ℕ} {γ η μ a b : ℝ} {Z V : Set Site} {C : CoinSiteAssignment Ω (Coin h n s)} {X X' X'' : Cx Ω (Vertex h n s)}

variable (Ω n) in
theorem Slow.exists_core (S : Slow γ h s d) : ∃ M > 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {Y y μ δ P}, Reg d μ δ C Y y → (∀ k, Movable (C.sites k) P) →
    Y.toTwoTermComplex.In (C.within P) → ∀ ε > 0, ∃ (A G : Cx Ω _) (f : A.Hom Y.toTwoTermComplex) (g : A.Hom G), A.In (C.within P) ∧ G.In (C.within P) ∧
      (base γ C).mass (obj C f.cone) ≤ M * (δ * Y.unit) ∧ (base γ C).mass (obj C g.cone) ≤ M * (δ * Y.unit) ∧
        (base γ C).above (1 / 2) (obj C G) + (base γ C).below (-(1 / 2)) (obj C G) < ε ∧ (base γ C).mass (obj C G) < (base γ C).mass (obj C Y.toTwoTermComplex) + 1 := by
  obtain ⟨M, pM, le⟩ := Sample.exists_mass_le
  have := @reach_pos h n s γ; have := @loss_pos h n s
  refine ⟨M * (8 * (reach h n s γ * loss h n s)), by positivity, fun {C Y y μ δ P} r mv i ε pε => ?_⟩
  have := r.err_pos; have := Y.unit_pos
  have tail := r.tails_le (T := univ) (disjoint_empty_left univ) S
  obtain ⟨e, p, u⟩ := exists_pos_mul_lt (by positivity : 0 < min ε (min 1 (reach h n s γ * (4 * (loss h n s * (δ * Y.unit)))))) 3
  simp only [lt_min_iff] at u
  have H := isHeavy_vertex_of_pos (.refl (Coin h n s)) univ univ S.pos
  obtain ⟨A, f, a, c⟩ := exists_cut mv H i (1 / 2) p
  obtain ⟨B, g, b, k⟩ := exists_cut mv H a (-(1 / 2)) p
  refine ⟨A, _, f, g.inr, a, b.cone a g, ?_, ?_, ?_, ?_⟩
  · grw [le _ (1 / 4), mul_assoc M, show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num]; gcongr
    linarith [c.above_add (1 / 4), c.below_le, (base γ C).above_nonneg (1 / 4) (obj C A), (base γ C).below_nonneg (-(1 / 4)) (obj C Y.toTwoTermComplex)]
  · grw [obj, QuasiIsoClass.cl_cone_inr (in_top (in_cls b)) (in_top (in_cls a)), show QuasiIsoClass.shiftBy 1 = ⇑(Triangles.shift (C := QuasiIsoClass (C.within ⊤))) from rfl, mass_shift, le _ (-(1 / 2)),
      mul_assoc M, show (-(1 / 2) + 1 / 4 : ℝ) = -(1 / 4) by norm_num]; gcongr
    linarith [c.below_add (-(1 / 4)), k.below_add (-(1 / 4)), k.above_le, (base γ C).above_nonneg (1 / 4) (obj C Y.toTwoTermComplex),
      (base γ C).below_nonneg (-(1 / 4)) (obj C f.cone), (base γ C).below_nonneg (-(1 / 4)) (obj C g.cone)]
  · linarith [k.above_add (1 / 2), c.above_le, k.below_le, (base γ C).above_nonneg (1 / 2) (obj C B)]
  · linarith [k.mass_add, c.mass_add, (base γ C).mass_nonneg (obj C B), (base γ C).mass_nonneg (obj C f.cone)]

variable (C) in
def termSites (R : Set Site) (q : Fin h → Fin n) (T : Finset (Fin h)) : Finset (Fin h × Fin s) →o Set Site :=
  ⟨fun S => sitesOf R C ⟨q, S.disjSum T⟩, (sitesOf R C).mono.comp ((Vertex.of q).monotone.comp (disjSum_mono_left T))⟩

variable (μ a V C X X') in
structure Close : Prop where
  h_le (v) : |X.h 0 v - X'.h 0 v| ≤ a * μ ^ #v.2.toLeft
  rank : ∀ᶠ R in roomy V C, ∀ q T A t, Within (termSites C R q T) A t → |(term q T X).dg.rank A - (term q T X').dg.rank A| ≤ a * ∑ S, μ ^ #S * rk (t S)

theorem Close.join (x : Close μ a V C X X') (y : Close μ b V C X X'') : Close μ (a + b) V C X' X'' :=
  have k {u v w a b c : ℝ} (x : |u - v| ≤ a * c) (y : |u - w| ≤ b * c) : |v - w| ≤ (a + b) * c := by grw [abs_sub_le v u, abs_sub_comm, x, y, add_mul]
  ⟨fun v => k (x.h_le v) (y.h_le v), by filter_upwards [x.rank, y.rank] with _ x y q T A t w using k (x q T A t w) (y q T A t w)⟩

variable (Ω h n s) in
theorem exists_close (p : 0 < γ) : ∃ M > 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {η Z V P B μ x} {ω : Oper Ω B _ _} {A G : Cx Ω _} {f : A.Hom G}, Setting γ η Z V C P ω →
    η ≤ 1 → (C.μ = fun _ => μ) → A.In (C.within P) → G.In (C.within P) → (base γ C).mass (obj C f.cone) ≤ x → Close μ (M * x) V C (ω.act A) (ω.act G) := by
  obtain ⟨M, pM, size⟩ := exists_size_le_mass (Ω := Ω) (isHeavy_vertex_of_pos (.refl (Coin h n s)) univ univ p) (by simp)
  obtain ⟨W, pW, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun v : Vertex h n s => eventually_ge_atTop (∑ R, ((form γ v).on (low v) R).1))).exists
  refine ⟨2 * ((W + 1) * M), by positivity, fun {C η Z V P B μ x ω A G f} S l m a g u => ?_⟩
  have c := a.cone g f
  have key (v) : (ω.act A).h 0 v + (ω.act G).h 0 v - 2 * (ω.actHom f).rank 0 v ≤ 2 * ((W + 1) * M) * x * μ ^ #v.2.toLeft := by
    grw [error_le_size, sum_le_card_nsmul _ _ ((W + 1) * (M * x) * C.unit (low v)) fun k _ => ?_]
    · simp [unit_eq m]; exact le_of_eq (by ring)
    have := C.size_nonneg f.cone
    grw [← div_le_iff₀ (C.unit_pos _), sub_le_iff_le_add'.1 (le_of_abs_le (S.honest.abs_le (S.isIn c) v k)), deg, h_le_mass, Conditions.at,
      mass_le_size (in_cls c) (stable_on (isHeavy_vertex_of_pos _ _ _ p).stable _), big, l, ← add_mul, size C _ (in_cls c), ← u]
  refine ⟨fun v => le_trans (abs_le.2 (by constructor <;> linarith [(ω.actHom f).rank_le_source 0 v, (ω.actHom f).rank_le_target 0 v])) (key v), ?_⟩
  filter_upwards [S.lies a, S.lies g] with R x y q T E t w
  refine (abs_rank_sub_le (A := term q T _) (E := term q T _) ((ω.actHom f).comap ..) (fun _ _ => x ..) (fun _ _ => y ..) w).trans ?_
  rw [mul_sum]; refine sum_le_sum fun S _ => ?_
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((key ⟨q, S.disjSum T⟩).trans_eq (by rw [toLeft_disjSum])) (rk_nonneg _)

variable (Ω n) in
theorem Slow.exists_wild (S : Slow γ h s d) : ∃ M > 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {Y y μ δ}, Reg d μ δ C Y y → ∃ b, ∀ {m : ℕ} {η Z V P B} {ω : Oper Ω B _ _},
    Setting γ η Z V C P ω → V.Countable → Y.toTwoTermComplex.In (C.within P) → η ≤ 1 / (m + 1) ^ 3 → ∃ G : Cx Ω _, G.In (C.within P) ∧ (ω.act G).dg.total ≤ b ∧
      Sliced m γ (b / (m + 1)) Z V C P ω G ∧ Close μ (M * (δ * Y.unit)) V C (ω.act Y.toTwoTermComplex) (ω.act G) := by
  obtain ⟨M, pM, core⟩ := S.exists_core Ω n
  obtain ⟨L, pL, close⟩ := exists_close Ω h n s S.pos
  refine ⟨2 * (L * M), by positivity, fun {C Y y μ δ} r => ?_⟩
  obtain ⟨N, pN, sliced⟩ := S.exists_sliced C
  refine ⟨2 * N * (1 + ((base γ C).mass (obj C Y.toTwoTermComplex) + 1)), fun {m η Z V P B ω} H v i l => ?_⟩
  obtain ⟨A, G, f, g, a, k, x, y, tail, mass⟩ := core r H.movable i (1 / (m + 1) ^ 3) (by positivity)
  obtain ⟨t, s⟩ := sliced H v k l tail mass
  have one := l.trans (div_le_one_of_le₀ (one_le_pow₀ (by simp)) (by positivity))
  refine ⟨G, k, by nlinarith [(base γ C).mass_nonneg (obj C Y.toTwoTermComplex)], s, ?_⟩
  convert (close H one r.μ_eq a i x).join (close H one r.μ_eq a k y) using 1; ring

end SteinbergForms.Descent.Sample
