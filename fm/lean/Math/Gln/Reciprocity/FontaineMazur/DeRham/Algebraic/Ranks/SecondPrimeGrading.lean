import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.RankOnBoxIdeal
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.SemistableReadings
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.LinearAlongFlag

open Finset Function Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine
open scoped BigOperators NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Algebraic

namespace Grading

variable {l k m D w : ℕ} [Fact l.Prime]

theorem bijective_evalAt {ρ : Fin D → ℤ} (h : Injective fun r => (ρ r : ZMod l)) :
    Bijective (AddMonoidHom.pi fun r => evalAt m D (l ^ k) (ρ r)) := by
  have unit : IsUnit (Matrix.vandermonde fun r => (ρ r : ZMod (l ^ k))) := by
    simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde, IsUnit.prod_iff, mem_Ioi]
    intro a _ b lt
    rw [← Int.cast_sub, ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact .pow_left ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 fun dvd =>
      lt.ne (h ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 dvd)))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun f g eq => funext fun i =>
    Matrix.mulVec_injective_of_isUnit unit (funext fun r => ?_), by simp [pow_right_comm _ D]⟩
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun₂ eq r i

theorem evalAt_near {y y' : ℤ} (h : (y' : ZMod l) = y) (f) :
    ∃ u, evalAt m D (l ^ k) y f = evalAt m D (l ^ k) y' f + l • u := by
  choose c hc using fun a : Fin D => ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 h).trans (sub_dvd_pow_sub_pow y y' a)
  refine ⟨fun i => ∑ a, f i a * c a, funext fun i => ?_⟩
  simp only [evalAt_apply, Pi.add_apply, Pi.smul_apply, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have := congrArg (Int.cast (R := ZMod (l ^ k))) (hc a)
  push_cast at this
  rw [nsmul_eq_mul]; linear_combination f i a * this

variable {G A : Type} [AddCommGroup G] [Finite G] [AddCommGroup A] [Finite A]

variable (G A) in
@[simps] def difference : G × A × G ≃+ G × A × G where
  toFun x := (x.1 - x.2.2, x.2)
  invFun x := (x.1 + x.2.2, x.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [add_sub_add_comm]

theorem rankOn_eq {P : Points} (β : P.Pairing) {B : Type} (Z : P.Point G) (j : A → G) {e : A → B} (h : IsUniform e) :
    rankOn β Z j e = β.pair (P.sum (P.whole G) 0) (P.relabel (difference G A).toEquiv (P.sum Z (P.graphOf j))) -
      β.pair (P.sum (P.whole G) (P.sum (P.info e) 0)) (P.relabel (difference G A).toEquiv (P.sum Z (P.graphOf j))) := by
  rw [← P.info_fst, ← P.info_comp_fst, ← P.info_id, ← P.info_prodMap isUniform_id h.comp_fst, rankOn]
  congr 1 <;> rw [← β.pair_relabel (difference G A).toEquiv] <;> congr 1 <;> exact P.relabel_info_eq _ fun _ _ => .rfl

theorem exists_prime (M : Model) {Z : M.Point (G × (Fin m → Fin D → ZMod (l ^ k)) × G)} {θ : ℝ} (hθ : 0 < θ) (hw : 0 < w)
    (height : M.HeightLE Z (w * θ)) {t : Finset (ZMod l)} (pos : 0 < D) (card : #t = D) {s : ZMod l → Finset ℕ}
    {y : ZMod l → ℕ → ℤ} (many : ∀ r ∈ t, D * w ≤ #(s r)) (mem : ∀ r ∈ t, ∀ p ∈ s r, p.Prime ∧ y r p = r) :
    ∃ r p, (r ∈ t ∧ p ∈ s r) ∧
      𝔼 v : M.Place p, (M.atDepth v 1).pair (M.sum (M.whole G) (M.sum (M.info (evalAt m D (l ^ k) (y r p))) 0)) Z ≤
        ⟪Z, M.sum (M.whole G) (M.sum ((D : ℝ≥0)⁻¹ • M.whole _) 0)⟫ + 2 +
          θ * log (Nat.card (G × (Fin m → Fin D → ZMod (l ^ k)))) := by
  have := NeZero.of_pos pos
  have := NeZero.of_pos hw
  have ρ := (t.equivFinOfCardEq card).symm
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective fun x : Fin D × Fin w => s (ρ x.1)).1 fun u => by
    obtain rfl | ⟨x, hx⟩ := u.eq_empty_or_nonempty
    · simp
    exact (card_le_univ u).trans (le_trans (by simpa using many _ (ρ x.1).2) (card_le_card (subset_biUnion_of_mem _ hx)))
  obtain ⟨g, hg⟩ := inj.hasLeftInverse
  have good x := mem _ (ρ _).2 _ (hf x)
  have prime : ∀ p ∈ univ.image f, p.Prime := forall_mem_image.2 fun x _ => (good x).1
  have size : #(univ.image f) = D * w := by simp [card_image_of_injective _ inj]
  have ne := univ_nonempty.image f
  have deep : 0 < θ * #(univ.image f) / 2 := by rw [size]; positivity
  have middle := isBarycentre_info (M := M) (a := equalWeight (univ.image f)) (c := (D : ℝ≥0)⁻¹) (l := l) (k := k)
    (.ofBijective _ (bijective_evalAt (l := l) (k := k) (m := m) (ρ := fun r => (ρ r).1.val) fun a b h => by simpa using h))
    (fun x => by ext; simp only [Pi.smul_apply]; rw [nsmul_eq_mul, ZMod.natCast_self]; simp)
    (e := fun p => evalAt m D (l ^ k) (y (ρ (g p).1) (f (g p)))) (i := fun p => (g p).1)
    (fun p u => ⟨fun i => Pi.single 0 (u i), by ext; simp [Pi.single_apply]⟩)
    (fun p x => evalAt_near (by simpa using (good _).2.symm) x) (fun r => by
      have := integral_equalWeight (M := M) prime fun p _ => if (g p).1 = r then 1 else 0
      simp only [mul_ite, mul_one, mul_zero, Fintype.expect_const] at this
      rw [this, expect_image inj.injOn, ← univ_product_univ, expect_product]
      simp [hg.eq, NNRat.smul_def]) prime deep
  have total := integral_equalWeight (M := M) prime fun _ _ => 1
  simp only [mul_one, Fintype.expect_const, expect_const ne] at total
  obtain ⟨p, hp, le⟩ := exists_pair_le hθ ne
    (z := fun p => M.sum (M.whole G) (M.sum (M.info (evalAt m D (l ^ k) (y (ρ (g p).1) (f (g p))))) 0))
    (((isBarycentre_whole prime deep (equalWeight (univ.image f))).sum middle.sum_zero).congr (by simp [M.smul_sum])) height
  obtain ⟨x, -, rfl⟩ := mem_image.1 hp
  rw [hg x, total, toNNReal_one, one_smul] at le
  refine ⟨_, _, ⟨(ρ x.1).2, hf x⟩, le.trans (add_le_add_three le_rfl ?_ ((half_le_self (by positivity)).trans ?_))⟩
  · rw [div_le_iff₀ deep, size]
    have : (w : ℝ) ≤ (D * w : ℕ) := mod_cast Nat.le_mul_of_pos_left w pos
    nlinarith
  · rw [M.norm_sum_sq, M.norm_sum_zero, M.norm_whole_sq, log_card_prod]
    grw [M.norm_info_sq_le, logRange_le_log_card]

end Grading

open Grading

theorem exists_large_rank {I : Type} (S : Scale I) (M : I → Model) {G : I → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (G i)] [S.Moderate G] {l k m D w : I → ℕ} [∀ i, Fact (l i).Prime]
    [S.Moderate fun i => Fin (m i) → Fin (D i) → ZMod (l i ^ k i)] {Z : ∀ i, (M i).Point (G i)} (crude : S.IsCrudeSubgroup₂ Z)
    {j : ∀ i, (Fin (m i) → Fin (D i) → ZMod (l i ^ k i)) → G i} (hj : S.IsAlmostHom j)
    (hw : ∀ i, 0 < w i) (height : ∀ i, (M i).HeightLE (Z i) (w i / (S.size i + 1)))
    {t : ∀ i, Finset (ZMod (l i))} (pos : ∀ i, 0 < D i) (card : ∀ i, #(t i) = D i)
    {s : ∀ i, ZMod (l i) → Finset ℕ} {y : ∀ i, ZMod (l i) → ℕ → ℤ}
    (many : ∀ i, ∀ r ∈ t i, D i * w i ≤ #(s i r)) (mem : ∀ i, ∀ r ∈ t i, ∀ p ∈ s i r, p.Prime ∧ y i r p = r) :
    ∃ (r : ∀ i, ZMod (l i)) (p : I → ℕ), (∀ i, r i ∈ t i ∧ p i ∈ s i (r i)) ∧ S.Small fun i =>
      rankOn (M i).innerPairing (Z i) (j i) id / D i -
        𝔼 v : (M i).Place (p i), rankOn ((M i).atDepth v 1) (Z i) (j i) (evalAt _ _ _ (y i (r i) (p i))) := by
  let A i := Fin (m i) → Fin (D i) → ZMod (l i ^ k i)
  have size := S.size_nonneg
  have self := ((crude.sum hj.represents_graph.isCrudeSubgroup).relabel fun i => difference (G i) (A i)).self.short
  choose r p inside le using fun i => exists_prime (M i) (θ := (S.size i + 1)⁻¹) (by have := size i; positivity) (hw i)
    ((M i).height_relabel ((M i).height_mono ((M i).height_sum (y := (M i).graphOf (j i)) (height i) ((M i).noise_heightLE_infoSubWhole _))
      (by simp [div_eq_mul_inv])) (difference (G i) (A i)).toEquiv) (pos i) (card i) (many i) (mem i)
  obtain ⟨C, bounded⟩ := Scale.Moderate.bounded (S := S) (A := fun i => G i × A i)
  obtain ⟨ε, small, nonneg, bounded⟩ := bounded.exists_nonneg
  refine ⟨r, p, inside, (((self.mul_sqrt ((Scale.Moderate.bounded (A := fun i => G i × A i × G i)).const_mul 2)).add
    small).add (S.small_const (2 + |C|))).mono fun i => ?_⟩
  have swap : (S.size i + 1)⁻¹ * log (Nat.card (G i × A i)) ≤ ε i + |C| := by
    rw [inv_mul_le_iff₀ (by linarith [size i])]
    nlinarith [size i, nonneg i, bounded i, le_abs_self C, abs_nonneg C]
  specialize le i
  simp only [rankOn_eq _ _ _ (isUniform_addMonoidHom _), rankOn_eq (e := id) _ _ _ isUniform_id, expect_sub_distrib,
    (M i).info_of_injective injective_id, Points.innerPairing_pair, A] at le swap ⊢
  generalize (M i).relabel (difference (G i) _).toEquiv ((M i).sum (Z i) ((M i).graphOf (j i))) = Y at le ⊢
  have flag := inner_flag_le (D i).cast_inv_le_one Y
  have low := le_expect univ_nonempty fun (v : (M i).Place (p i)) _ =>
    ((M i).atDepth v 1).inner_le_pair ((M i).sum ((M i).whole (G i)) 0) Y
  simp only [← EuclideanCone.inner_comm Y, div_eq_mul_inv] at low ⊢
  push_cast at flag
  linarith

end FontaineMazurTheory.DeRham.Algebraic
