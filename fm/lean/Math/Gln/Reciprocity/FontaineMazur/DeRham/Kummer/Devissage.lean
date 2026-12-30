import Gln.PadicHodgeTheory.PeriodRings.Devissage

open Polynomial PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

variable {p : ℕ} {G B D : Type} [Group G] [TopologicalSpace G] [CommRing B]
  [TopologicalSpace B] [CommRing D] (P : Per p G B D) (J : Subgroup G) (h : ℕ)

theorem devissage_eigen [IsTopologicalRing B] [Algebra ℚ B] [IsLocalRing D] (hp : p ≠ 0)
    (hh : 0 < h) (hE : P.Ext J h) {d : ℕ} (s : Fin d → ℕ) (U : G → Matrix (Fin d) (Fin d) B)
    (hc : Continuous U) (hmul : ∀ g g', U (g * g') = U g * (U g').map (P.a g))
    (htri : ∀ g, (U g).BlockTriangular s)
    (hφ : ∀ g j k, p ^ s j * P.φ^[h] (U g j k) = p ^ s k * U g j k)
    (hJ : ∀ g ∈ J, blocks s (U g) = 1)
    (hdR : ∀ i < h, ∃ W : Matrix (Fin d) (Fin d) D, IsUnit W.det ∧
      ∀ g, (U g).map (fun x => P.j (P.φ^[i] x)) * W.map (P.b g) = W) :
    ∃ Y : Matrix (Fin d) (Fin d) B[X], IsUnit Y.det ∧
      (∀ l k, p ^ s l * P.fr h (Y l k) = p ^ s k * Y l k) ∧
      ∀ g ∈ J, (U g).map C * Y.map (P.act g) = Y := by
  have eU : ∀ g j k, p ^ s j * P.fr h (C (U g j k)) = p ^ s k * C (U g j k) := fun g j k => by
    simpa [Per.fr] using congrArg C (hφ g j k)
  have eA : ∀ g (f : B[X]) (a b : ℕ), p ^ a * P.fr h f = p ^ b * f →
      p ^ a * P.fr h (P.act g f) = p ^ b * P.act g f := fun g f a b e => by
    simpa only [map_mul, map_pow, map_natCast, P.fr_act] using congrArg (P.act g) e
  have cocycle : ∀ g g' l (v : Fin d → B[X]), ∑ m, C (U (g * g') l m) * P.act (g * g') (v m) =
      ∑ m, C (U g l m) * P.act g (∑ n, C (U g' m n) * P.act g' (v n)) := fun g g' l v => by
    simp only [hmul, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, P.act_mul]
    rw [Finset.sum_comm]
    simp [Per.act, mul_assoc]
  have col : ∀ k n, ∃ v : Fin d → B[X], (∀ l, p ^ s l * P.fr h (v l) = p ^ s k * v l) ∧
      (∀ l m, s k < s l + m * h → (v l).coeff m = 0) ∧
      (∀ l, s l = s k → v l = if l = k then 1 else 0) ∧ (∀ l, s l + n < s k → v l = 0) ∧
      ∀ g ∈ J, ∀ l, s k ≤ s l + n → ∑ m, C (U g l m) * P.act g (v m) = v l := by
    intro k n
    induction n with
    | zero =>
      refine ⟨fun l => if l = k then 1 else 0, fun l => ?_, fun l m hm => ?_, fun _ _ => rfl,
        fun l hl => if_neg (by rintro rfl; omega), fun g hg l hl => ?_⟩
      · by_cases e : l = k <;> simp [e]
      · by_cases e : l = k
        · simp [e, coeff_one, show m ≠ 0 by rintro rfl; simp [e] at hm]
        · simp [e]
      · rw [sum_unipotent (htri g) (hJ g hg) C fun m hm => by simp [show m ≠ k by rintro rfl; omega]]
        by_cases e : l = k <;> simp [e]
    | succ n ih =>
      obtain ⟨v, h1, h2, h3, h4, h5⟩ := ih
      have : ∀ l, ∃ y : B[X], p ^ s l * P.fr h y = p ^ s k * y ∧
          (∀ m, s k < s l + m * h → y.coeff m = 0) ∧ (s l + n + 1 ≠ s k → y = 0) ∧
          (s l + n + 1 = s k →
            ∀ g : J, ∑ m, C (U g l m) * P.act g (v m) - v l = P.act g y - y) := by
        intro l
        by_cases hl : s l + n + 1 = s k
        swap
        · exact ⟨0, by simp, by simp, by simp, by simp [hl]⟩
        simp only [hl, ne_eq, not_true, false_imp_iff, true_and, true_imp_iff]
        refine hE.poly_split hp (s k) _ (fun m => ?_) (fun g g' => ?_) (fun g => ?_)
          (fun i hi => ?_) fun g m hm => ?_
        · simp only [coeff_sub, finsetSum_coeff, coeff_C_mul]
          refine (continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_).fun_sub continuous_const
          · exact (hc.comp continuous_subtype_val).matrix_elem l j
          · exact (P.continuous_act _ m).comp continuous_subtype_val
        · rw [Subgroup.coe_mul, cocycle, ← sum_unipotent (htri g) (hJ g g.2) C (l := l)
            (w := fun m => P.act g (∑ n, C (U g' m n) * P.act g' (v n) - v m))
            fun m hm => by rw [h5 g' g'.2 m (by omega), sub_self, map_zero]]
          simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
          ring
        · rw [map_sub, mul_sub, mul_sub, h1, sum_eigen _ (eU g l) fun m => eA g _ _ _ (h1 m)]
        · obtain ⟨W, hW, hUW⟩ := hdR i hi
          obtain ⟨W', htr, hW', hUW'⟩ := exists_blockTriangular s W hW
          let F := (C.comp P.j).comp (P.φ ^ i)
          have eF : ∀ (g : G) l, P.ev (P.fr i (∑ m, C (U g l m) * P.act g (v m))) =
              ∑ m, F (U g l m) * (P.ev (P.fr i (v m))).map (P.b g) := fun g l => by
            simp only [map_sum, map_mul, P.fr_act, P.ev_act']
            simp [F, Per.fr, Per.ev]
          obtain ⟨v', i1, i2⟩ := exists_invariant_lift (s := s)
            (fun g : J => mapRingHom (P.b g)) (fun g => (U g).map F) (W := W'.map C)
            (htr.map C) (by simpa [RingHom.map_det] using hW'.map C)
            (fun g => by
              have := hUW' _ _ ((htri g).map (P.j.comp (P.φ ^ i))) (hUW g)
              ext j l : 1
              simpa [Matrix.mul_apply, F] using congrArg C (congrFun₂ this j l))
            (fun m => P.ev (P.fr i (v m))) (s l) fun g m hm =>
              (eF g m).symm.trans (by rw [h5 g g.2 m (by omega)])
          refine ⟨P.ev (P.fr i (v l)) - v' l, fun g => ?_⟩
          have e1 := i1 g l
          rw [map_sub, map_sub, eF, ← sum_unipotent (htri g) (hJ g g.2) F (l := l)
            (w := fun m => (P.ev (P.fr i (v m)) - v' m).map (P.b g)) fun m hm => by simp [i2 m hm]]
          simp only [Polynomial.map_sub, mul_sub, Finset.sum_sub_distrib, Matrix.map_apply,
            coe_mapRingHom] at e1 ⊢
          linear_combination e1
        · have hm : s k ≤ s l + m * h := hm.elim (fun e => by nlinarith) id
          rw [h4 l (by omega), sub_zero, finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : s l < s j
          · rw [coeff_C_mul, Per.act, coeff_shift_top _ _ fun n hn => h2 j n (by nlinarith),
              h2 j m (by omega), map_zero, mul_zero]
          · simp [h4 j (by omega)]
      choose y y1 y2 y3 y4 using this
      refine ⟨fun l => v l - y l, fun l => ?_, fun l m hm => by simp [h2 l m hm, y2 l m hm],
        fun l hl => by simp [h3 l hl, y3 l (by omega)],
        fun l hl => by simp [h4 l (by omega), y3 l (by omega)], fun g hg l hl => ?_⟩
      · rw [map_sub]
        linear_combination h1 l - y1 l
      · simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
        rw [sum_unipotent (htri g) (hJ g hg) C (w := fun m => P.act g (y m))
          fun m hm => by simp [y3 m (by omega)]]
        by_cases e : s l + n + 1 = s k
        · linear_combination y4 l e ⟨g, hg⟩
        · simp [y3 l e, h5 g hg l (by omega)]
  choose v h1 h2 h3 _ h5 using fun k => col k (s k)
  have tri : (Matrix.of fun l k => v k l).BlockTriangular s := fun l k e =>
    Polynomial.ext fun m => h2 k l m (by omega)
  have uni : blocks s (Matrix.of fun l k => v k l) = 1 := by
    ext l k : 1
    by_cases e : s l = s k
    · simp [blocks, e, h3 k l e, Matrix.one_apply]
    · simp [blocks, e, Matrix.one_apply_ne (ne_of_apply_ne s e)]
  refine ⟨.of fun l k => v k l, ?_, fun l k => h1 k l,
    fun g hg => Matrix.ext fun l k => h5 k g hg l le_add_self⟩
  · rw [tri.det, IsUnit.prod_iff]
    intro a _
    suffices e : Matrix.toSquareBlock _ s a = 1 by rw [e, Matrix.det_one]; exact isUnit_one
    ext l k : 1
    simpa [blocks, l.2, k.2, Matrix.one_apply, Subtype.ext_iff, Matrix.toSquareBlock_def] using congrFun₂ uni l k

end FontaineMazurTheory.DeRham.Kummer
