import Gln.GaussianModel.RationalPoints.Height.TightSequenceExtension
import Gln.GaussianModel.RationalPoints.Height.DegreeLinearity

noncomputable section
namespace GaussianFoundations.Points.Point
open Filter Topology Herm ComplexConjugate
variable {k : Type} [Field k] [Ground k] {σ : Type} [Fintype σ] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {P Q : Point k L}

theorem bundle_copy_line (h : Bdl (P line)) (g) : Bdl (P.copy g line) := by simpa

private theorem polar_copy (p : Bdl (P line)) (q : Bdl (Q line)) {g g'} (h : Indep (P line) (Q line)) (h' : Indep (perm g (P line)) (perm g' (Q line))) :
    (P.copy g).polar (Q.copy g') = P.polar Q := by
  obtain ⟨S, T, cS, cT, d, oS, oT⟩ := h.exists_countable
  obtain ⟨A, oA, oB⟩ := h'
  obtain ⟨u, a, b⟩ := Site.exists_glue₂ (S := S ∩ g ⁻¹' A) (T := T ∩ g' ⁻¹' Aᶜ) (cS.mono Set.inter_subset_left) (cT.mono Set.inter_subset_left) g g'
    (d.mono Set.inter_subset_left Set.inter_subset_left)
    (disjoint_compl_right.mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  have J := joint_of_indep h; have J' := J.smul 1 ⟨0, 1⟩; rw [one_smul] at J'
  rw [show P.copy g = P.copy u from ext (by simpa using (On.congr (On.inter oS (on_perm.1 oA)) a).symm),
    show Q.copy g' = Q.copy u from ext (by simpa using (On.congr (On.inter oT (on_perm.1 oB)) b).symm),
    polar, ← hom_smul (perm u).toHom, ← J.hom_add (perm u).toHom, ← J'.hom_add (perm u).toHom, canonical_copy p, canonical_copy q, canonical_copy (J.add_mem p q),
    canonical_copy (J'.add_mem p (smul_mem _ q)), polar]

theorem polar_copies (p : Bdl (P line)) (q : Bdl (Q line)) {g g'} (h : Indep (perm g (P line)) (perm g' (Q line))) :
    (P.copy g).polar (Q.copy g') = P.pairing Q := by
  have i := (exists_indep (P line) (Q line)).choose_spec
  rw [pairing]; generalize Exists.choose _ = u at i ⊢
  rw [← polar_copy p (bundle_copy_line q u) (g := g) (g' := g' * u⁻¹) (by simpa) (by simpa [perm_mul]), ← copy_mul, inv_mul_cancel_right]

theorem polar_eq (p : Bdl (P line)) (q : Bdl (Q line)) (h : Indep (P line) (Q line)) : P.polar Q = P.pairing Q := by
  simpa using polar_copies p q (h.perm 1)

theorem pairing_copy (p : Bdl (P line)) (q : Bdl (Q line)) (g g') : (P.copy g).pairing (Q.copy g') = P.pairing Q := by
  obtain ⟨u, i⟩ := exists_indep (perm g (P line)) (perm g' (Q line))
  rw [← polar_copies (bundle_copy_line p g) (bundle_copy_line q g') (g := 1) (g' := u) (by simpa [perm_one]), copy_one, ← copy_mul, polar_copies p q (by rwa [perm_mul])]

theorem pairing_copy_left (p : Bdl (P line)) (q : Bdl (Q line)) (g) : (P.copy g).pairing Q = P.pairing Q := by simpa using pairing_copy p q g 1
theorem pairing_copy_right (p : Bdl (P line)) (q : Bdl (Q line)) (g) : P.pairing (Q.copy g) = P.pairing Q := by simpa using pairing_copy p q 1 g

theorem _root_.GaussianFoundations.Points.ScalesHeights.pairing {K : Class L} {φ : PHom K L'} [s : φ.KeepsScalars k] {c} (m : K (P line)) (p : Bdl (P line))
    (m' : K (Q line)) (q : Bdl (Q line)) (d : ScalesHeights φ c) : (P.push φ).pairing (Q.push φ) = c * P.pairing Q := by
  have := s.hasScalars
  obtain ⟨g, i⟩ := exists_indep (P line) (Q line)
  have on {S} {X : L.Sub (Fin 4)} (m : K X) : On S X → On S (φ X) := fun ⟨T, a, b, e⟩ => ⟨T, a, b, fun g h => by rw [← d.map_perm g m, e g h]⟩
  have n : K (Q.copy g line) := by simpa using d.mem_perm g m'
  have b := bundle_copy_line q g
  have J := joint_of_indep (P := P) (Q := Q.copy g) (by simpa); have J' := J.smul 1 ⟨0, 1⟩; rw [one_smul] at J'
  rw [← polar_copies p q (g := 1) (g' := g) (by rwa [perm_one]), ← polar_copies (d.bundle_push_line m p) (d.bundle_push_line m' q) (g := 1) (g' := g), copy_one, copy_one,
    show (Q.push φ).copy g = (Q.copy g).push φ from ext (by simp [push_apply φ n, push_apply φ m', d.map_perm g m']), polar, ← push_smul φ n,
    ← J.push_add φ m n, ← J'.push_add φ m (smul_mem _ n), d.canonical m p, d.canonical n b, d.canonical (J.add_mem m n) (J.add_mem p b),
    d.canonical (J'.add_mem m (smul_mem _ n)) (J'.add_mem p (smul_mem _ b))]
  · apply Complex.ext <;> simp [polar] <;> ring
  · rw [perm_one, push_apply φ m, push_apply φ m', ← d.map_perm g m']; exact i.imp fun _ => And.imp (on m) (on (d.mem_perm g m'))

theorem degree_apply [DecidableEq σ] (P : σ → Point k L) (N) :
    degree P N = ∑ j, ∑ l, ((N j l : ℂ) * if j = l then ((P j).canonical : ℂ) else (P j).pairing (P l)).re := by
  simp only [degree, AddMonoidHom.mk'_apply]; congr!

section
variable {P : σ → Point k L} (h : ∀ j, Bdl (P j line)) (d : OnDistinctSites P)
include h d

private theorem exists_form : ∃ f : Herm σ →+ ℝ, ∀ a, (comb a P).canonical = f (square a) := by
  have d' (r : ℕ) : OnDistinctSites fun j => 2 ^ r • P j := fun j l n => by simpa [nsmul_apply] using indep (d n) _ _
  have lim j := (tendsto_tate (h j)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨f, hf⟩ := (nearExact_pi (fun r j => smul_mem _ (h j)) d').exists_linear (c := fun r => (4 ^ r)⁻¹) (𝒰 := hyperfilter ℕ)
    (B := 2 * ⨆ j, ((P j).canonical + 2 * (P j).slack)) (fun r => (d' r).joint.lines ▸ d' r) (fun _ => by positivity)
    (by simpa [Finset.mul_sum, slack_two_pow (h _)] using tendsto_finsetSum .univ fun j _ => (lim j).sub_const (P j).canonical)
    (.of_forall fun r j => by
      grw [← Finite.le_ciSup (fun j => (P j).canonical + 2 * (P j).slack) j, ← tate_le (h j) r, (d' r).joint.lines, tate_eq, naive]; exact le_of_eq (by ring))
  refine ⟨f, fun a => ?_⟩
  have b : Subbundle fun p : σ → M k => line (M.row a p) := Subbundle.line.comp _
  refine tendsto_nhds_unique ((tendsto_tate (d.joint.comb_mem h a)).mono_left Nat.hyperfilter_le_atTop) ?_
  convert (hf (.sub b) _ ((Vect.of_eq b).symm.trans (Vect.of_line a))).div_const (-2) using 2 with r
  · rw [tate_eq, ← d.joint.comb_nsmul, naive, comb_apply _ _ .line]; simp; ring
  · simp

open Classical in
private theorem polar_comb (a b) : (comb a P).canonical = degree P (square a) ∧
    (comb a P).polar (comb b P) = ∑ j, ∑ l, conj (a j : ℂ) * b l * if j = l then ((P j).canonical : ℂ) else (P j).pairing (P l) := by
  obtain ⟨f, hf⟩ := exists_form h d
  obtain ⟨H, herm, hH⟩ := Herm.exists_matrix f
  let B (a b : σ → GaussianInt) := ∑ j, ∑ l, conj (a j : ℂ) * b l * H j l
  have diag a : (comb a P).canonical = B a a := by simp [hf, hH, B]
  have symm a b : B b a = conj (B a b) := by
    simp only [B, map_sum]; rw [Finset.sum_comm]; congr! 2 with j _ l; rw [← herm.apply l j]; simp [mul_comm]
  have add a b (c : GaussianInt) : B (a + c • b) (a + c • b) = B a a + conj (c : ℂ) * c * B b b + c * B a b + conj (c : ℂ) * B b a := by
    simp only [B, Finset.mul_sum, ← Finset.sum_add_distrib]; congr! 2; simp; ring
  have pol a b : (comb a P).polar (comb b P) = B a b := by
    have re a : (comb a P).canonical = (B a a).re := by simp [← diag]
    have one := add a b 1; rw [one_smul] at one
    simp only [polar, ← comb_smul, ← comb_add, re, add, one, symm a b]
    apply Complex.ext <;> simp [GaussianInt.toComplex_def'] <;> ring
  have entry j l : (if j = l then ((P j).canonical : ℂ) else (P j).pairing (P l)) = H j l := by
    have : B (Pi.single j 1) (Pi.single l 1) = H j l := by simp [B, Pi.single_apply, apply_ite]
    rw [← this]; split_ifs with e
    · rw [← e, ← diag, d.joint.comb_single, one_smul]
    · simp only [← pol, d.joint.comb_single, one_smul, polar_eq (h j) (h l) (d e)]
  simp only [degree_apply, entry]
  exact ⟨by simpa only [B, Complex.ofReal_re, Complex.re_sum, sq_apply, map_mul, GaussianInt.toComplex_star] using congrArg Complex.re (diag a), pol a b⟩

theorem canonical_comb (a) : (comb a P).canonical = degree P (square a) := (polar_comb h d a a).1

theorem pairing_comb (q : Bdl (Q line)) (a) : Q.pairing (comb a P) = ∑ j, a j * Q.pairing (P j) := by
  classical
  obtain ⟨S, c, o⟩ := exists_on_family fun j => P j line
  obtain ⟨g, o'⟩ := exists_on_compl c (Q line)
  have i {X : L.Sub (Fin 4)} (o : On S X) : Indep X (Q.copy g line) := ⟨S, o, by simpa⟩
  let R (j : Option σ) := j.elim (Q.copy g) P
  have d' : OnDistinctSites R := by rintro (_ | j) (_ | l) n; exacts [(n rfl).elim, (i (o l)).symm, i (o j), d (by simpa using n)]
  have e : comb (Option.elim · 0 a) R = comb a P := by
    rw [comb, comb, show pi P = _ from d'.joint.pi_comp some, LPoint.point_map _ _]; congr 1; ext; simp [M.row]
  have := (polar_comb (P := R) (Option.forall.2 ⟨bundle_copy_line q g, h⟩) d' (Pi.single none 1) (Option.elim · 0 a)).2
  rw [e, d'.joint.comb_single, one_smul, polar_eq (P := R none) (bundle_copy_line q g) (d.joint.comb_mem h a) (i (d.joint.comb_mem o a)).symm] at this
  simpa [R, pairing_copy_left q (h _), pairing_copy_left q (d.joint.comb_mem h a)] using this

end

theorem conj_pairing (p : Bdl (P line)) (q : Bdl (Q line)) : conj (Q.pairing P) = P.pairing Q := by
  obtain ⟨g, i⟩ := exists_indep (P line) (Q line)
  rw [← pairing_copy_left q p g, ← pairing_copy_right p q g]
  replace i : Indep (P line) (Q.copy g line) := by simpa
  replace q := bundle_copy_line q g; generalize Q.copy g = Q at *
  have e a := canonical_comb (P := ![P, Q]) (by simp [p, q]) (on_distinct_sites_pair.2 i) ![1, a]
  simp only [(joint_of_indep i).comb_pair, one_smul, degree_apply] at e
  have a := e 1; have b := e ⟨0, 1⟩; have c := polar_eq p q i
  simp [GaussianInt.toComplex_def', Complex.ext_iff, polar] at a b c ⊢
  constructor <;> linarith [c.1, c.2]

theorem canonical_add_smul (p : Bdl (P line)) (q : Bdl (Q line)) (i : Indep (P line) (Q line)) (a : GaussianInt) :
    (P + a • Q).canonical = P.canonical + ‖(a : ℂ)‖ ^ 2 * Q.canonical + 2 * (a * P.pairing Q).re := by
  have e := canonical_comb (P := ![P, Q]) (by simp [p, q]) (on_distinct_sites_pair.2 i) ![1, a]
  rw [(joint_of_indep i).comb_pair, one_smul] at e
  simp [e, degree_apply, ← conj_pairing q p, Complex.sq_norm, Complex.normSq_apply]; ring

theorem canonical_add (p : Bdl (P line)) (q : Bdl (Q line)) (i : Indep (P line) (Q line)) :
    (P + Q).canonical = P.canonical + Q.canonical + 2 * (P.pairing Q).re := by simpa using canonical_add_smul p q i 1

theorem canonical_sub (p : Bdl (P line)) (q : Bdl (Q line)) (i : Indep (P line) (Q line)) :
    (P - Q).canonical = P.canonical + Q.canonical - 2 * (P.pairing Q).re := by
  simpa [Point.neg_one_smul, sub_def, sub_eq_add_neg] using canonical_add_smul p q i (-1)

theorem comb_unit (P : Point k L) (a) : comb (fun _ : Unit => a) (fun _ => P) = a • P :=
  (OnDistinctSites.joint Subsingleton.pairwise).comb_single (P := fun _ => P) () a

theorem canonical_smul (p : Bdl (P line)) (a : GaussianInt) : (a • P).canonical = ‖(a : ℂ)‖ ^ 2 * P.canonical := by
  rw [← comb_unit, canonical_comb (fun _ => p) Subsingleton.pairwise]; simp [degree_apply, Complex.sq_norm, Complex.normSq_apply]

theorem canonical_nsmul (p : Bdl (P line)) (n : ℕ) : (n • P).canonical = n ^ 2 * P.canonical := by simp [← natCast_smul, canonical_smul p]

theorem canonical_neg (p : Bdl (P line)) : (-P).canonical = P.canonical := by simp [← Point.neg_one_smul, canonical_smul p]

theorem degree_eq (P : σ → Point k L) (N) : degree P N = (∑ j, ∑ l, N j l * (P j).pairing (P l)).re + ∑ j, (N j j).re * (P j).variance := by
  classical
  simp only [degree_apply, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (N j j).im = 0 := by have := congrArg Zsqrtd.im (N.star_eq j j); rw [Zsqrtd.im_star] at this; omega
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Fintype.sum_eq_single j fun l n => by simp [n.symm]]
  simp [variance, ← GaussianInt.intCast_im, this, mul_sub]

theorem variance_nonneg (p : Bdl (P line)) : 0 ≤ P.variance := by
  obtain ⟨g, i⟩ := exists_indep (P line) (P line)
  replace i : Indep (P line) (P.copy g line) := by simpa
  have := canonical_nonneg (P := P - P.copy g) ((joint_of_indep i).neg.add_mem p (neg_mem (bundle_copy_line p g)))
  rw [canonical_sub p (bundle_copy_line p g) i, canonical_copy p, pairing_copy_right p p] at this; rw [variance]; linarith

theorem variance_copy (p : Bdl (P line)) (g) : (P.copy g).variance = P.variance := by rw [variance, variance, canonical_copy p, pairing_copy p p]

theorem canonical_copies (p : Bdl (P line)) {g : σ → Equiv.Perm Site} (d : OnDistinctSites fun j => P.copy (g j)) :
    (comb 1 fun j => P.copy (g j)).canonical = Fintype.card σ ^ 2 * (P.pairing P).re + Fintype.card σ * P.variance := by
  simp [canonical_comb (fun _ => bundle_copy_line p _) d, degree_eq, pairing_copy p p, variance_copy p, sq, mul_assoc]

theorem pairing_nonneg {P : σ → Point k L} (h : ∀ j, Bdl (P j line)) (a : σ → GaussianInt) : 0 ≤ (∑ j, ∑ l, conj (a j : ℂ) * a l * (P j).pairing (P l)).re := by
  refine ge_of_tendsto (add_zero (Complex.re _) ▸ (tendsto_const_div_atTop_nhds_zero_nat (∑ j, (star (a j) * a j).re * (P j).variance)).const_add _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨g, d, -⟩ := exists_on_distinct_sites (fun j : σ × Fin n => P j.1) Set.countable_empty
  have := canonical_nonneg (d.joint.comb_mem (fun j => bundle_copy_line (h _) _) (a ·.1))
  simp only [canonical_comb (fun j => bundle_copy_line (h _) _) d, degree_eq, pairing_copy (h _) (h _), variance_copy (h _), Fintype.sum_prod_type, sq_apply,
    Finset.sum_const, ← Finset.smul_sum, Finset.card_fin, Complex.re_nsmul, map_mul, GaussianInt.toComplex_star] at this
  convert div_nonneg this (sq_nonneg (n : ℝ)) using 1; simp only [nsmul_eq_mul]; field_simp

end GaussianFoundations.Points.Point
