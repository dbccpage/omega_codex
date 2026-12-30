import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.GaussLemma

noncomputable section
namespace SteinbergRankThree.Half.Vertex
open scoped NNReal
open Polynomial IsUltrametricDist

variable [Datum] {𝕜 : Coef} {f : Hs → Cl} {p q : Cl[X]} {y z : Hs}

theorem nnnorm_sub_le_max (a b : Cl) : ‖a - b‖₊ ≤ ‖a‖₊ ⊔ ‖b‖₊ := by simpa only [sub_eq_add_neg, nnnorm_neg] using nnnorm_add_le_max a (-b)

theorem nnnorm_sub_eq_max {a b : Cl} (h : ‖a‖₊ ≠ ‖b‖₊) : ‖a - b‖₊ = ‖a‖₊ ⊔ ‖b‖₊ := by
  rw [sub_eq_add_neg, nnnorm_add_eq_max_of_nnnorm_ne_nnnorm] <;> simp [h]

theorem prod_roots_comm (a : ‖p.leadingCoeff‖₊ = 1) (b : q.Monic) : (q.roots.map (‖p.eval ·‖₊)).prod = (p.roots.map (‖q.eval ·‖₊)).prod := by
  have k (s : Multiset Cl) : ‖s.prod‖₊ = (s.map (‖·‖₊)).prod := map_multiset_prod nnnormHom s
  simp only [(IsAlgClosed.splits _).eval_eq_prod_roots, nnnorm_mul, a, b.leadingCoeff, one_mul, k, Multiset.map_map, Function.comp_def]
  rw [Multiset.prod_map_prod_map]; simp only [← nndist_eq_nnnorm, nndist_comm]

theorem exists_eval_lt {B : Set Cl} {S : Finset Cl} (u : ∀ b ∈ B, ‖b‖₊ = 1) (s : ↑S ⊆ B) (ne : S.Nonempty) (n : ∀ b ∈ B, ∃ a ∈ S, ‖b - a‖₊ ≤ (ℓ : ℝ≥0)⁻¹)
    (m : q.Monic) (r : ∀ b, q.eval b = 0 → b ∈ B) (d : p.natDegree = q.natDegree) (o : ‖p.leadingCoeff‖₊ = 1) (z : p.eval 0 = 0) :
    ∃ t, (∀ b ∈ B, (ℓ : ℝ≥0)⁻¹ < ‖t - b‖₊ ∧ ‖t - b‖₊ ≤ 1) ∧ ‖q.eval t‖₊ < ‖p.eval t‖₊ := by
  classical
  obtain ⟨G, gm, gd, g⟩ : ∃ G : Cl[X], G.Monic ∧ 0 < G.natDegree ∧ ∀ t, ‖G.eval t‖₊ = ∏ a ∈ S, ‖t - a‖₊ :=
    ⟨∏ a ∈ S, (X - C a), monic_prod_X_sub_C .., by simpa, by simp [eval_prod]⟩
  have le {t b} (h : ‖t‖₊ ≤ 1) (k : b ∈ B) : ‖t - b‖₊ ≤ 1 := (nnnorm_sub_le_max ..).trans (sup_le h (u b k).le)
  have ge {t a} (h : ‖t‖₊ ≤ 1) (k : a ∈ S) : ‖G.eval t‖₊ ≤ ‖t - a‖₊ := by
    rw [g, ← Finset.mul_prod_erase _ _ k]; exact mul_le_of_le_one_right' (Finset.prod_le_one fun _ m => le h (s (Finset.mem_of_mem_erase m)))
  obtain ⟨c, lo, hi, gen⟩ : ∃ c : Cl, (ℓ : ℝ≥0)⁻¹ < ‖c‖₊ ∧ ‖c‖₊ < 1 ∧ ∀ a ∈ p.roots, ‖G.eval a‖₊ ≠ ‖c‖₊ := by
    have i := inv_lt_one_of_one_lt₀ one_lt_ell
    let T := (insert (ℓ : ℝ≥0)⁻¹ (p.roots.toFinset.image (‖G.eval ·‖₊))).filter (· < 1)
    obtain ⟨n, h⟩ := NNReal.exists_pow_lt_of_lt_one (b := T.sup id) (inv_pos.2 ell_pos) ((Finset.sup_lt_iff one_pos).2 fun _ m => (Finset.mem_filter.1 m).2)
    have z : n ≠ 0 := by rintro rfl; exact i.asymm h
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : Cl) z.bot_lt
    have e : ‖c‖₊ ^ n = (ℓ : ℝ≥0)⁻¹ := by rw [← nnnorm_pow, e, nnnorm_ell]
    have l : ‖c‖₊ < 1 := lt_of_pow_lt_pow_left' n (by rwa [e, one_pow])
    have k {x} (m : x ∈ T) : x < ‖c‖₊ := (Finset.le_sup (f := id) m).trans_lt (lt_of_pow_lt_pow_left' n (e ▸ h))
    exact ⟨c, k (by simp [T, i]), l, fun a m e => (k (Finset.mem_filter.2
      ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨a, Multiset.mem_toFinset.2 m, e⟩), l⟩)).false⟩
  have hm : (G - C c).Monic := gm.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 gd))
  obtain ⟨t, k, l⟩ : ∃ t ∈ (G - C c).roots, ‖q.eval t‖₊ < ‖p.eval t‖₊ := by
    by_contra! h
    replace h := Multiset.prod_map_le_prod_map _ _ h
    rw [prod_roots_comm o hm, prod_roots_comm (p := q) (by simp [m.leadingCoeff]) hm, Multiset.map_congr (s := q.roots) (g := fun _ => ‖c‖₊) rfl] at h
    · obtain ⟨R, e⟩ := Multiset.exists_cons_of_mem ((mem_roots (by rintro rfl; simp at o)).2 z)
      have o : ‖G.eval 0‖₊ = 1 := (g 0).trans (Finset.prod_eq_one fun a m => by simpa using u a (s m))
      have k := Multiset.prod_map_le_prod_map (s := R) (fun _ => ‖c‖₊) (‖G.eval · - c‖₊) fun a m => by
        rw [nnnorm_sub_eq_max (gen a (e ▸ Multiset.mem_cons_of_mem m))]; exact le_sup_right
      simp only [(IsAlgClosed.splits _).natDegree_eq_card_roots] at d
      simp only [Multiset.map_const', Multiset.prod_replicate, ← d, e, Multiset.map_cons, Multiset.prod_cons, eval_sub, eval_C, Multiset.card_cons] at h k
      rw [nnnorm_sub_eq_max (o.trans_ne hi.ne'), o, sup_eq_left.2 hi.le, one_mul] at h
      exact (k.trans h).not_gt (pow_lt_pow_right_of_lt_one₀ lo.pos hi (by omega))
    · intro b k
      have k := r b (isRoot_of_mem_roots k)
      obtain ⟨a, m, l⟩ := n b k
      have l := ((ge (u b k).le m).trans l).trans_lt lo
      rw [eval_sub, eval_C, nnnorm_sub_eq_max l.ne, sup_eq_right.2 l.le]
  obtain rfl : G.eval t = c := by simpa [sub_eq_zero] using isRoot_of_mem_roots k
  have i : ‖t‖₊ ≤ 1 := le_of_not_gt fun l => hi.not_ge <| (g t).ge.trans' <| Finset.one_le_prod fun a m => by
    rw [nnnorm_sub_eq_max] <;> simp [u a (s m), l.ne']
  refine ⟨t, fun b k => ⟨lt_of_not_ge fun h => ?_, le i k⟩, l⟩
  obtain ⟨a, m, l⟩ := n b k
  exact lo.not_ge ((ge i m).trans (sub_add_sub_cancel t b a ▸ (nnnorm_add_le_max ..).trans (max_le h l)))

def crossings (y z : Hs) : Set Cl := (fun a => -y.form a / z.form a) '' {a | ‖a‖ = 1}

theorem neg_one_mem_crossings (y z) : -1 ∈ crossings y z := ⟨Pi.single 2 1, by simp [Pi.norm_single], by simp [Hs.form]⟩

theorem exists_on_line (h : IsFn 𝕜 f) (y z : Hs) : ∃ p q : Cl[X], q.Monic ∧ (∀ b, q.eval b = 0 → b ∈ crossings y z) ∧ p.natDegree ≤ q.natDegree ∧
    p.coeff q.natDegree = f z ∧ ∀ (t) (w : Hs), (∀ a, w.form a * (t + 1) = y.form a + t * z.form a) → p.eval t = f w * q.eval t := by
  induction h using IsFn.induction with
  | const c => exact ⟨C c, 1, by simp⟩
  | coord i =>
    refine ⟨C (coord z i) * X + C (coord y i), X - C (-1), monic_X_sub_C _, ?_, by rw [natDegree_X_sub_C]; exact natDegree_linear_le,
      by rw [natDegree_X_sub_C]; simp, fun t w h => ?_⟩
    · simpa [add_eq_zero_iff_eq_neg] using neg_one_mem_crossings y z
    · have := h (Pi.single i.castSucc 1)
      simp [Hs.form, Hs.coord_eq] at this ⊢; linear_combination -this
  | wall _ h =>
    obtain ⟨a, h, rfl⟩ := h
    have n (w : Hs) : w.form a ≠ 0 := by rw [Ne, Hs.form_eq_zero]; rintro rfl; simp at h
    refine ⟨C (z.form a)⁻¹ * X + C (z.form a)⁻¹, X - C (-y.form a / z.form a), monic_X_sub_C _, fun b e => ⟨a, h, ?_⟩,
      by rw [natDegree_X_sub_C]; exact natDegree_linear_le, by simp, fun t w h => ?_⟩
    · exact Eq.symm (by simpa [sub_eq_zero] using e)
    · have := n z; have := n w
      simp; field_simp; linear_combination h a
  | add _ _ _ _ a b =>
    obtain ⟨⟨p, q, m, r, d, c, e⟩, p', q', m', r', d', c', e'⟩ := And.intro a b
    refine ⟨p * q' + q * p', q * q', m.mul m', fun b => by simpa [or_imp] using And.intro (r b) (r' b), ?_⟩
    rw [m.natDegree_mul m', coeff_add, coeff_mul_add_eq_of_natDegree_le d le_rfl, coeff_mul_add_eq_of_natDegree_le le_rfl d']
    exact ⟨natDegree_add_le_of_degree_le (natDegree_mul_le_of_le d le_rfl) (natDegree_mul_le_of_le le_rfl d'), by simp [c, c', m, m'],
      fun t w h => by simp [e t w h, e' t w h]; ring⟩
  | mul _ _ _ _ a b =>
    obtain ⟨⟨p, q, m, r, d, c, e⟩, p', q', m', r', d', c', e'⟩ := And.intro a b
    refine ⟨p * p', q * q', m.mul m', fun b => by simpa [or_imp] using And.intro (r b) (r' b), ?_⟩
    rw [m.natDegree_mul m', coeff_mul_add_eq_of_natDegree_le d d', c, c']
    exact ⟨natDegree_mul_le_of_le d d', rfl, fun t w h => by simp [e t w h, e' t w h]; ring⟩

theorem form_le (m : z ∈ region Hs 0) (a) : ‖z.form a‖₊ ≤ ‖a‖₊ := by
  obtain rfl | n := eq_or_ne a 0
  · simp
  obtain ⟨c, n, e⟩ := exists_norm_smul n
  exact Eq.le (by simpa [nnnorm_smul, n] using (nnnorm_form m e).trans (NNReal.eq e.symm : 1 = ‖c • a‖₊))

theorem nnnorm_ne_one (h : f ∈ Sec 𝕜 (region Hs 1) 1) (my : y ∈ region Hs 0) (mz : z ∈ region Hs 0) (zero : f y = 0) : ‖f z‖₊ ≠ 1 := fun o => by
  classical
  obtain ⟨p, q, m, r, d, c, e⟩ := exists_on_line h.1 y z
  replace d := natDegree_eq_of_le_of_coeff_ne_zero d (c.trans_ne fun e => by simp [e] at o)
  have u : ∀ b ∈ crossings y z, ‖b‖₊ = 1 := Set.forall_mem_image.2 fun a h => by simp [nnnorm_form my h, nnnorm_form mz h]
  have v (t) {a} (h : ‖a‖ = 1) : ‖t - -y.form a / z.form a‖₊ = ‖y.form a + t * z.form a‖₊ := by
    have n := nnnorm_form mz h
    rw [sub_div' (nnnorm_ne_zero_iff.1 (n.trans_ne one_ne_zero)), nnnorm_div, n, div_one, sub_neg_eq_add, add_comm]
  have n : ∀ b ∈ crossings y z, ∃ a ∈ lines.image fun a => -y.form a / z.form a, ‖b - a‖₊ ≤ (ℓ : ℝ≥0)⁻¹ := fun t m => by
    have ⟨a, h, e⟩ := m
    obtain ⟨b, k, l⟩ := near_lines h
    have e : y.form a + t * z.form a = 0 := by rw [← nnnorm_eq_zero, ← v t h, ← e]; simp
    refine ⟨_, Finset.mem_image_of_mem _ k, l.trans' ?_⟩
    rw [v t (norm_lines k), ← nnnorm_neg, show -(y.form b + t * z.form b) = y.form (a - b) + t * z.form (a - b) by simp; linear_combination -e]
    exact (nnnorm_add_le_max ..).trans (max_le (form_le my _) (by rw [nnnorm_mul, u t m, one_mul]; exact form_le mz _))
  obtain ⟨t, k, l⟩ := exists_eval_lt u (by rw [Finset.coe_image]; exact Set.image_mono fun _ => norm_lines)
    ((n _ (neg_one_mem_crossings y z)).imp fun _ => And.left) n m r d (by rwa [leadingCoeff, d, c]) (by simpa [zero] using e 0 y)
  have a := k _ (neg_one_mem_crossings y z)
  rw [sub_neg_eq_add] at a
  replace k {a} (h : ‖a‖ = 1) := v t h ▸ k _ ⟨a, h, rfl⟩
  have nz : t + 1 ≠ 0 := nnnorm_pos.1 a.1.pos
  let x (i) := (coord y i + t * coord z i) / (t + 1)
  have w (a) : Hs.wall a x = (y.form a + t * z.form a) / (t + 1) := by
    simp [x, Hs.wall, Hs.form_apply, Fin.sum_univ_three, Hs.coord_eq, Algebra.smul_def]; field_simp; ring
  have b {a b : Cl} (h : ‖a‖₊ ≤ 1) (k : (ℓ : ℝ≥0)⁻¹ < ‖b‖₊) : ‖a / b‖₊ ≤ ℓ ^ 1 := by
    rw [nnnorm_div, pow_one]; exact mul_le_of_le_one_of_le h (inv_le_of_inv_le₀ ell_pos k.le)
  obtain ⟨s, i⟩ := (exists_coord (P := Hs) x).2 (Set.forall_mem_image.2 fun a h => (w a).trans_ne (div_ne_zero (nnnorm_pos.1 (k h).1.pos) nz))
  rw [e t s fun a => by rw [← Hs.wall_coord', i, w, div_mul_cancel₀ _ nz], nnnorm_mul] at l
  refine l.not_ge (mul_le_of_le_one_left' (h.2 s ⟨fun j => ?_, Set.forall_mem_image.2 fun _ h => by rw [i, w, inv_div]; exact b a.2 (k h).1⟩))
  rw [i]; exact b (by simpa [Hs.form, Hs.coord_eq] using (k (a := Pi.single j.castSucc 1) (by simp [Pi.norm_single])).2) a.1

theorem liouville (𝕜 : Coef) : Red (Sec 𝕜 (region Hs 1) 1) ≤ 1 := Red_le.2 fun f h => by
  have i : f ∈ Sec 𝕜 (region Hs 0) 1 := Integral_anti (region_mono zero_le_one) h
  obtain ⟨y, -⟩ := not_forall.1 (mt plane_ext zero_ne_one)
  refine Submodule.mem_one.2 ⟨res (f y), (red_eq i fun z => ?_).symm⟩
  obtain ⟨𝕜', m, l⟩ := ((Coef.eventually_mem (f y)).and (Filter.eventually_ge_atTop 𝕜)).exists
  have k : (f - fun _ => f y) ∈ Sec 𝕜' (region Hs 1) 1 := sub_mem ⟨h.1.mono l, h.2⟩ ⟨isFn_const m, fun _ _ => i.2 y y.2⟩
  have a : ‖f z - f y‖₊ < 1 := (k.2 z (region_mono zero_le_one z.2)).lt_of_ne (nnnorm_ne_one k y.2 z.2 (sub_self _))
  rw [← sub_add_cancel (f z) (f y), res_add a.le (i.2 y y.2), (res_eq_zero a.le).2 a]; simp

end SteinbergRankThree.Half.Vertex
