import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.Separation
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Generic.IndependentCentres
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.SchwarzOrthogonalIdeals
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

noncomputable section
namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Finset

variable {K K' L M : Ground} {O : Origin K} {B : Ball} {X : SubsystemClass (Fun K.k)} {θ : ℝ}

theorem Separated.map (h : Separated O B) (g : K.Hom K') : Separated (O.map g) B := fun η p => (h η p).imp fun Q h L f z b i => by
  simpa only [Origin.ideal, Origin.hamming_restrict] using h L (f.comp g) (fun i => (z i).restrict g) (fun i => b i ▸ rfl) (independent_restrict i b g)

theorem nef_one : Nef ((1, 0) : K.S.SystemClass₂) := nef_rulings _ zero_le_one

theorem dot_centre (p : O.Proper B) (z : Centre K L) (w : Centre K M) : (∀ α, dot (z.cl α) (O.divisor z B) = dot (w.cl α) (O.divisor w B)) ∧
    ∀ n X, K.S.FixedSub X → dot (O.rest z B) (L.S.div (O.ham z B n + z.subsystemClassMap X)) = dot (O.rest w B) (M.S.div (O.ham w B n + w.subsystemClassMap X)) := by
  obtain ⟨N, v, h⟩ := Centre.exists_least K
  suffices ∀ {L} (z : Centre K L), (∀ α, dot (z.cl α) (O.divisor z B) = dot (v.cl α) (O.divisor v B)) ∧
      ∀ n X, K.S.FixedSub X → dot (O.rest z B) (L.S.div (O.ham z B n + z.subsystemClassMap X)) = dot (O.rest v B) (N.S.div (O.ham v B n + v.subsystemClassMap X)) from
    ⟨fun α => ((this z).1 α).trans ((this w).1 α).symm, fun n X x => ((this z).2 n X x).trans ((this w).2 n X x).symm⟩
  intro L z
  obtain ⟨f, b, h⟩ := h L z
  have e (n) : O.ham z B n = f.subsystemClassMap (O.ham v B n) := by simp [Origin.ham, ← h _ (O.fixed_prod _).isOver]
  have d : O.divisor z B = f.cl (O.divisor v B) := by rw [← p.divisor_push]; simp only [Origin.divisor, e, Origin.hamming_push]
  refine ⟨fun α => by rw [d, ← b, Ground.Hom.cl_comp, IsChange.dot_cl], fun n X x => ?_⟩
  have : z.subsystemClassMap X = f.subsystemClassMap (v.subsystemClassMap X) := b ▸ subsystemClassMk_comp ..
  rw [e, this, ← SitedFieldEmbedding.subsystemMap_add, ← f.change.cl_div ((O.fixed_hamming ..).add (v.change.fixedSub x)), Origin.rest, d, ← b, Ground.Hom.cl_comp, ← map_sub, IsChange.dot_cl]; rfl

theorem Separated.orthogonal (h : Separated O B) (p : O.Proper B) (z : Centre K L) (α) : dot (z.cl α) (O.divisor z B) = 0 := by
  have ample {α} (n : Nef α) (d : 0 < dot α (1, 0)) : dot (z.cl α) (O.divisor z B) ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun ε e => le_of_not_gt fun lt => by
    obtain ⟨Q, h⟩ := h _ (div_pos e d)
    obtain ⟨M, f, w, b, s⟩ := exists_successive K Q
    have t (i) := ((tendsto_const_nhds (x := f.cl α)).dot (p.tendsto_div (w i))).eventually_const_lt (u := ε) (by rwa [← b i, (dot_centre p _ z).1])
    obtain ⟨m, h, t, m0⟩ := ((h M f w b (s.independent b)).and ((eventually_all.2 t).and (eventually_gt_atTop 0))).exists
    have n := f.change.nef n
    have deg : dot (f.cl α) (1, 0) = dot α (1, 0) := by simp
    obtain ⟨i, h⟩ := h _ 0 n (deg ▸ d) (fun _ => .refl _) (fun _ => by simpa) (by simpa using n.nonneg)
    replace t := t i
    rw [Pi.zero_apply, sub_zero, Origin.div_ideal, deg] at h
    rw [dot_smul_right, lt_inv_mul_iff₀ (by positivity)] at t
    exact (t.trans_le h).ne (by field_simp)
  have nef {α} (n : Nef α) : dot (z.cl α) (O.divisor z B) = 0 := by
    have a := ample (n.add nef_one) (by simp; linarith [n.fst_nonneg 0, n.fst_nonneg 1])
    have b {α} (n : Nef α) := (p.divisor_nonneg z).dot (z.change.nef n)
    simp only [map_add, dot_add_left, dot_zero_right] at a b
    linarith [b n, b nef_one]
  have rul (a) : dot (z.cl (a, 0)) (O.divisor z B) = 0 := by
    rw [show ((a, 0) : K.S.SystemClass₂) = (a⁺, 0) - (a⁻, 0) by simp, map_sub, dot_sub_left, nef (nef_rulings _ (posPart_nonneg a)), nef (nef_rulings _ (negPart_nonneg a)), sub_self]
  have fst : (O.divisor z B).1 = 0 := funext (Fin.forall_fin_two.2 ⟨by simpa [dot] using rul ![0, 1], by simpa [dot] using rul ![1, 0]⟩)
  suffices ∀ D, inner ℝ (z.prim D) (O.divisor z B).2 = 0 by simp [dot, fst, this]
  intro D
  induction D using Prim.induction with
  | closed => exact isClosed_eq (by fun_prop) continuous_const
  | of X => simpa [dot, fst] using nef (nef_cls X)
  | add _ _ a b => simp [inner_add_left, a, b]
  | smul _ _ a => simp [inner_smul_left, a]

theorem Separated.fst (h : Separated O B) (p : O.Proper B) (z : Centre K L) : (O.divisor z B).1 = 0 :=
  funext (Fin.forall_fin_two.2 ⟨by simpa [dot] using h.orthogonal p z (![0, 1], 0), by simpa [dot] using h.orthogonal p z (![1, 0], 0)⟩)

theorem cls_whole (z : Centre K L) (n : ℕ) : L.S.cls (O.ideal z B n).whole = (n : ℝ) • z.cl (K.S.cls (O.prod B.members)) := by
  rw [O.whole_ideal, ← map_pow, cls_map _ ((O.fixed_prod _).pow n), cls_pow (O.fixed_prod _), map_smul]

theorem Separated.sum_le (h : Separated O B) (p : O.Proper B) {Q} {f : K.Hom L} {z : Fin Q → Centre K L} (b : ∀ i, (z i).toHom = f) (s : Successive z) :
    ∀ᶠ n : ℕ in atTop, ∀ X, L.S.Ideal X → ∑ i, L.S.div (O.ideal (z i) B n + X) ≼ L.S.cls X.whole + (n : ℝ) • (1, 0) := by
  have pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by simpa only [Nat.cast_pos] using eventually_gt_atTop 0
  have t (i) : Tends atTop Nat.cast (O.ideal (z i) B) (f.cl (K.S.cls (O.prod B.members))) (O.divisor (z i) B) :=
    ⟨pos, O.isIdeal _ _, tendsto_const_nhds.congr' (pos.mono fun n p => by simp only [cls_whole, b, inv_smul_smul₀ p.ne']), by simpa using p.tendsto_div (z i)⟩
  have lt {i j} (l : i < j) : dot (O.divisor (z i) B) (O.divisor (z j) B) = 0 := by
    obtain ⟨K', g, w, e, s⟩ := s j
    obtain ⟨v, e'⟩ := s i l
    rw [e, e', p.divisor_push, Origin.divisor_restrict, (h.map g).orthogonal ((Origin.proper_map g).2 p)]
  filter_upwards [Tends.localShare_prod pos t (fun i => h.fst p _) (fun _ j => b j ▸ h.orthogonal p _ _)
    (fun i j n => n.lt_or_gt.elim lt fun l => (dot_comm ..).trans (lt l)) univ one_pos] with n le X x
  have prod (s : Finset (Fin Q)) : L.S.Ideal (∏ i ∈ s, O.ideal (z i) B n) ∧ L.S.div (∏ i ∈ s, O.ideal (z i) B n) = ∑ i ∈ s, L.S.div (O.ideal (z i) B n) := by
    induction s using Finset.cons_induction with
    | empty => simpa using And.intro (x.pow 0) (Surf.div_pow x 0)
    | cons i s _ ih => rw [prod_cons, sum_cons, ← ih.2]; exact ⟨(O.isIdeal ..).mul ih.1, Surf.div_mul (O.isIdeal ..) ih.1⟩
  refine (((le X x.toFixedSub).add (div_add_le x (prod univ).1.toFixedSub)).add (nef_cls X.sub).nonneg).congr ?_
  simp only [localShare, sum_sub_distrib, Finset.prod_apply, (prod univ).2, x.div_eq, X.add_comm]
  module

theorem eventually_common (p : O.Proper B) (z : Centre K L) (t : 0 < θ) : ∀ᶠ n : ℕ in atTop, ∀ X, K.S.Ideal X →
    letI a := (n : ℝ)⁻¹ • L.S.div (O.ideal z B n + z.subsystemClassMap X); letI b := (n : ℝ)⁻¹ • L.S.div (O.ham z B n + z.subsystemClassMap X)
    letI d := (n : ℝ)⁻¹ • L.S.div (O.ideal z B n); letI N := (n : ℝ)⁻¹ • K.S.cls X.whole
    0 ≼ a ∧ a ≼ O.divisor z B + θ • (1, 0) ∧ O.divisor z B ≼ d + θ • (1, 0) ∧ Nef (z.cl (K.S.cls (O.prod B.members) + N) - a) ∧ a ≼ b ∧ b ≼ a + θ • z.cl N := by
  have near {α β : L.S.SystemClass₂} (h : dist α β < θ / 4) : α ≼ β + θ • (1, 0) := by
    rw [dist_eq_norm] at h
    refine IsNefLe.congr (α := α - β) (β := θ • (1, 0)) ⟨fun i => ?_, fun {γ} n => ?_⟩ (by module)
    · have := ((le_abs_self _).trans (norm_le_pi_norm (α - β).1 i)).trans (norm_fst_le _)
      simp at this ⊢; linarith
    grw [le_abs_self (dot γ (α - β)), abs_dot_le, h, n.norm_le]; simp; linarith
  filter_upwards [Metric.tendsto_nhds.1 (p.tendsto_div z) (θ / 4) (by positivity), (p.tendsto_share z).eventually_const_lt (sub_lt_self 1 t), eventually_gt_atTop 0]
    with n d share n0 X x
  have i := O.isIdeal z B n; have h := O.fixed_hamming z B n; have y := z.change.ideal x; have s := i.add y.toFixedSub
  have n1 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  rw [← O.div_ideal] at d
  refine ⟨by simpa using (Surf.div_nonneg s.toFixedSub).smul n1, ((div_add_le i y.toFixedSub).smul n1).trans (near d), near (by rwa [dist_comm]), ?_, ?_, ?_⟩
  · convert (nef_cls (O.ideal z B n + z.subsystemClassMap X).sub).smul n1 using 1
    rw [s.div_eq, SubsystemClass.whole_add, cls_mul i.whole y.whole, cls_whole, SitedFieldEmbedding.whole_subsystemMap, cls_map _ x.whole, map_add, map_smul, smul_sub, smul_add,
      inv_smul_smul₀ (by positivity), sub_sub_cancel]
  · exact (div_anti (h.add y.toFixedSub) s.toFixedSub (SubsystemClass.add_le_add (O.hamming_le_ideal ..) le_rfl)).smul n1
  refine (((localShare_complete_le y h).add (((nef_cls (z.subsystemClassMap X).sub).smul (sub_nonneg.2 h.isOver.share_le_one)).add
    ((z.change.nef (nef_cls X.whole)).smul (sub_nonneg.2 share.le))).nonneg).smul n1).congr ?_
  simp only [localShare, y.div_eq, SitedFieldEmbedding.whole_subsystemMap, cls_map _ x.whole, (z.subsystemClassMap X).add_comm, Origin.ideal, map_smul]
  module

theorem Separated.generates (h : Separated O B) (p : O.Proper B) (z : Centre K L) {D ε : ℝ} (d0 : 0 < D) (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ X, K.S.Ideal X →
    dot (K.S.cls (O.prod B.members) + (n : ℝ)⁻¹ • K.S.cls X.whole + (1, 0)) (1, 0) ≤ D →
      dot (O.rest z B) ((n : ℝ)⁻¹ • L.S.div (O.ham z B n + z.subsystemClassMap X)) ≤ ε := by
  obtain ⟨θ, t, rfl⟩ : ∃ θ, 0 < θ ∧ ε = θ * (3 * D + 2 * D ^ 2) := ⟨ε / (3 * D + 2 * D ^ 2), by positivity, by field_simp⟩
  obtain ⟨Q, sep⟩ := h θ t
  obtain ⟨M, f, w, b, s⟩ := exists_successive K Q
  filter_upwards [sep M f w b (s.independent b), h.sum_le p b s, eventually_all.2 fun i => eventually_common p (w i) t, eventually_gt_atTop 0] with n sep sum c n0 X x deg
  have n1 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  replace c := fun i => c i X x
  replace sum := (sum _ (f.change.ideal x)).smul n1
  rw [smul_add, inv_smul_smul₀ (by positivity), smul_sum, SitedFieldEmbedding.whole_subsystemMap, cls_map _ x.whole, ← map_smul] at sum
  have nN := (nef_cls (S := K.S) X.whole).smul n1
  generalize (n : ℝ)⁻¹ • K.S.cls X.whole = N at c sum deg nN
  have nE := nef_cls (S := K.S) (O.prod B.members)
  have := nE.fst_nonneg 0; have := nE.fst_nonneg 1; have := nN.fst_nonneg 0; have := nN.fst_nonneg 1
  simp only [b] at c
  have nef (i) := (c i).2.2.2.1.add nef_one
  simp only [sub_add_eq_add_sub] at nef
  obtain ⟨i, le⟩ := sep _ _ ((f.change.nef (nE.add nN)).add nef_one) (by simp; positivity) (fun i => (c i).1) nef
    ((sum.add (f.change.nef nE).nonneg).congr (by simp only [map_add]; module))
  obtain ⟨pos, hi, lo, -, -, ham⟩ := c i
  obtain rfl := b i
  rw [dot_smul_right, (dot_centre p z (w i)).2 n X x.toFixedSub, ← dot_smul_right]
  have nr := p.nef_rest (w i); have o := h.orthogonal p (w i); have fst := h.fst p (w i)
  replace ham := ham.dot nr; replace lo := lo.dot (nef i); replace hi := hi.dot ((w i).change.nef nE)
  rw [mul_right_comm, ← inv_mul_le_iff₀' (by positivity), ← dot_smul_right] at le
  have a0 := pos.fst 0; have a1 := pos.fst 1
  generalize (n : ℝ)⁻¹ • M.S.div (O.ideal (w i) B n + (w i).subsystemClassMap X) = a at *
  rw [dot_add_right] at lo ham hi
  grw [le] at lo
  simp at deg
  have bez : dot (O.rest (w i) B) ((w i).cl N) ≤ 2 * D ^ 2 := (nr.dot_le ((w i).change.nef nN)).trans (by simp [Origin.rest, fst]; nlinarith)
  grw [ham, dot_smul_right, bez, Origin.rest, dot_sub_left, hi, dot_comm (O.divisor ..)]
  simp only [dot_sub_left, dot_add_left, o, dot_smul_right] at lo ⊢
  simp [fst] at lo a0 a1 ⊢
  nlinarith

theorem Separated.isGeneric (h : Separated O B) (p : O.Proper B) (z : Centre K L) : O.IsGeneric z B := by
  refine ⟨h.orthogonal p z, fun C ε e => ?_⟩
  have nE := nef_cls (S := K.S) (O.prod B.members)
  obtain ⟨D, large⟩ := exists_gt (max (dot (K.S.cls (O.prod B.members)) (1, 0) + 2 * C + 2) ε)
  obtain ⟨large, lt⟩ := max_lt_iff.1 large
  have d0 := e.trans lt
  obtain ⟨θ, t, et⟩ : ∃ θ, 0 < θ ∧ 2 * θ * D = ε ^ 2 := ⟨ε ^ 2 / (2 * D), by positivity, by field_simp⟩
  have half : θ ≤ ε / 2 := by nlinarith
  filter_upwards [h.generates p z d0 (pow_pos e 2), eventually_common p z t, eventually_gt_atTop 0] with n gen c n0 X x norm
  have b (i) : (n : ℝ)⁻¹ * (K.S.cls X.whole).1 i ≤ C :=
    (inv_mul_le_iff₀' (by positivity)).2 ((((le_abs_self _).trans (norm_le_pi_norm (K.S.cls X.whole).1 i)).trans (norm_fst_le _)).trans norm)
  simp at large
  obtain ⟨pos, hi, -, nef, ham, -⟩ := c X x
  replace gen := (ham.dot (p.nef_rest z)).trans (gen X x (by simp; linarith [b 0, b 1]))
  rw [← inv_mul_le_iff₀' (by positivity), ← norm_smul_of_nonneg (by positivity)]
  generalize (n : ℝ)⁻¹ • L.S.div (O.ideal z B n + z.subsystemClassMap X) = a at *
  have fst := h.fst p z
  have lo (i) : 0 ≤ a.1 i := pos.fst i
  have up (i) : a.1 i ≤ ε / 2 := (hi.fst i).trans (by simpa [fst])
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg e.le).2 fun i => by rw [Real.norm_of_nonneg (lo i)]; linarith [up i], le_of_sq_le_sq ?_ e.le⟩
  have a₁ := hi.dot nef; have a₂ := pos.dot (z.change.nef ((nef_cls X.whole).smul (t := (n : ℝ)⁻¹) (by positivity)))
  have a₃ : dot (z.cl (K.S.cls (O.prod B.members) + (n : ℝ)⁻¹ • K.S.cls X.whole) - a) (1, 0) ≤ D := by simp; linarith [b 0, b 1, lo 0, lo 1]
  grw [dot_add_right, dot_smul_right, a₃, dot_sub_left, dot_sub_left, h.orthogonal p, map_add, dot_add_left, dot_self] at a₁
  rw [Origin.rest, dot_sub_left, dot_comm (O.divisor ..)] at gen
  have a₄ := pos.dot (z.change.nef nE)
  rw [dot_zero_right] at a₂ a₄
  linarith [mul_le_mul (up 0) (up 1) (lo 1) (half_pos e).le]

end RankTwoForms.Balls
