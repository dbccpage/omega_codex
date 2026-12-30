import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Grid.Product
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.Grid.Surface
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.ClassLimit

noncomputable section
namespace RankTwoForms.Hybrid.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology SubsystemClass Nagata
variable {I : Type} {𝒱 : Ultrafilter I} {A L : Multi} {n q : ℕ} {u : ℕ → ℕ} {B : Ball}

def cube₃ (O : Origins₃ A) (u : ℕ → ℕ) (s : Finset (Fin n)) (B : Ball) : ℕ → SubsystemClass (MultiSurfaceFunctions n (A.gen n).k) := ∑ j ∈ s, fun i => O.ham {j} B (u i)

variable [NeZero n] {O : Origins₃ A} {s : Finset (Fin n)}

theorem exists_nodes₃ (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop) : ∃ C : ℕ, ∀ q > 0,
    ∃ (L : _) (f : A.Hom L) (γ : Type) (_ : Fintype γ) (z : γ → (A.gen n).Hom L), Fintype.card γ = q ^ (2 * s.card) ∧ (∀ g, (z g).comp (A.diag _) = f) ∧
      ((C * q : ℝ) • f.ns (O.whole u s B) - ∑ g, (z g).ns (divisor ((A.gen n).scaled u n) (cube₃ O u s B))).Nef ∧ ∀ X, IsIdeal (A.scaled u n) X →
        ∑ g, (z g).ns (divisor ((A.gen n).scaled u n) (cube₃ O u s B + parts (A.diag _) X)) ≤ f.ns (NS.cls _ fun i => (X i).whole) := by
  let V (j : Fin n) := (A.S j).cls ((O.of j).prod B.members)
  have deg (j : Fin n) : 0 ≤ (O.of j).degree B * ((V j).1 0 + (V j).1 1) :=
    mul_nonneg ((O.of j).degree_nonneg B) (add_nonneg ((Surf.nef_cls _).fst_nonneg 0) ((Surf.nef_cls _).fst_nonneg 1))
  have sq (j : Fin n) : 0 < Surf.dot (V j) (V j) := by
    have n := (h j).proper.nef_rest (A.point j)
    linarith [(n.dot_nonneg n).trans_eq ((h j).dot_sub_sq (A.point j) (V j)), (h j).weight_pos]
  obtain ⟨C, one, big⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((eventually_ge_atTop 1).and (eventually_all.2 fun j : Fin n =>
    (tendsto_id.atTop_mul_const (sq j)).eventually_gt_atTop (2 * (O.of j).weight B + 4 * (O.of j).degree B * ((V j).1 0 + (V j).1 1))))).exists
  refine ⟨C, fun q q0 => ?_⟩
  have : NeZero (q ^ 2) := ⟨by positivity⟩
  let L := A.upow (power (tower (q ^ 2)) n)
  let z (j : Fin n) a := ((A.ground j).centres _ a).push (row A (q ^ 2) j)
  have ideal (j : Fin n) (a) : IsIdeal (fam (L.ground j) u) fun i => (O.of j).ham (z j a) B (u i) := by simpa using isIdeal_hamming (h j) (z j a) top one_pos
  let K (j : Fin n) a i := (Fun.value L.k j).subsystemMap ((O.of j).ham (z j a) B (u i))
  have k (j a) : IsIdeal (L.scaled u n) (K j a) := isIdeal_value (ideal j a)
  have k' (j) : IsIdeal (L.scaled u n) (∏ a, K j a) := .prod fun a _ => k j a
  obtain ⟨γ, _, g, card, grid⟩ := exists_grid k (fun j a b n => by
    simpa [Pi.add_def] using divisor_value_eq_zero (A := L) (j := j) ((ideal j a).1.add (ideal j b).1)
      (by simpa using hamming_coprime_of_orthogonal (h j) (h j) (z := z j a) (z' := z j b) rfl top one_pos one_pos (dot_centres₃ (h j) _ n))) s
  have part : IsPart ((A.gen n).scaled u n) (cube₃ O u s B) := isPart_sum (fun j => by simpa using h.isIdeal_hamming₃ (Finset.singleton_nonempty j) pos top one_pos) s
  have sum {X} (x : IsPart (A.scaled u n) X) : ∑ a, (node A (g a)).ns (divisor ((A.gen n).scaled u n) (cube₃ O u s B + parts (A.diag _) X)) =
      divisor (L.scaled u n) (∑ j ∈ s, ∏ a, K j a + parts (A.diag _) X) := by
    rw [grid _ ((carries _).isPart x)]
    refine Finset.sum_congr rfl fun a _ => ((carries _).divisor (part.add ((carries _).isPart x))).symm.trans (congrArg _ (funext fun i => ?_))
    simp only [Pi.add_apply, SitedFieldEmbedding.subsystemMap_add, cube₃, Finset.sum_apply, map_sum', K, z, ← point_node, O.hamming_singleton₂]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) ?_
    · obtain ⟨C, N, D, e⟩ := ((O.of j).ham (A.point j) B (u i)).exists_rep
      simp only [Origin₃.hamming_push, ← e, SitedFieldEmbedding.subsystemMap_subsys, MultiSurfaceFunctions.map_value]; rfl
    · obtain ⟨C, N, D, e⟩ := (X i).exists_rep
      simp only [← e, SitedFieldEmbedding.subsystemMap_subsys, MultiSurfaceFunctions.map_map, ← Multi.Hom.comp_emb, node_diag]
  refine ⟨L, A.diag _, γ, ‹_›, fun a => node A (g a), by simp [card, pow_mul], fun _ => node_diag _, ?_, fun X x => ?_⟩
  swap
  · have y := (carries (A.diag (power (tower (q ^ 2)) n))).isIdeal x
    rw [sum x.1, add_comm, Hom.numericalMap_cls _ x.whole]
    refine (divisor_add_le y (isPart_sum k' s)).trans ?_
    simpa only [y.divisor_eq, SitedFieldEmbedding.whole_subsystemMap] using sub_le_self _ (NS.cls_nonneg _)
  have zero {L} (f : A.Hom L) : parts (n := n) f 0 = 0 := funext fun _ => by simp [parts, SubsystemClass.zero_def]
  replace sum := sum isPart_zero
  simp only [zero, add_zero] at sum
  rw [sum, Origins₃.whole, map_sum, Finset.smul_sum]
  refine (Fits.sum (fun j => ?_) k' ne).nef
  have x := (O.of j).fixed_prod B.members
  convert (fits_balls₃ pos top (h j) (x.pow (C * q)) (row A (q ^ 2) j) ?_).value (A := L) (.prod fun a _ => ideal j a) using 1
  · ext; simp only [Finset.prod_apply, map_prod, K, z]
  · rw [row_diag, ← map_smul, ← map_smul, ← Nat.cast_mul, ← Surf.cls_pow x, pullback_eq (isLine_cls pos (x.pow _)), Hom.numericalMap_lift _ (rational_pow top (x.pow _))]; rfl
  have q1 : (1 : ℝ) ≤ q := mod_cast q0
  have w := (h j).weight_pos
  have b : _ < (C : ℝ) * _ := big j
  have d := deg j
  rw [Surf.cls_pow x]
  change _ + _ * ((((C * q : ℕ) : ℝ) • V j).1 0 + (((C * q : ℕ) : ℝ) • V j).1 1) < Surf.dot (((C * q : ℕ) : ℝ) • V j) (((C * q : ℕ) : ℝ) • V j)
  simp only [Surf.dot_smul_left, Surf.dot_smul_right, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination C * (q : ℝ) ^ 2 * b + 2 * (O.of j).weight B * q ^ 2 * one + 4 * C * q * mul_le_mul_of_nonneg_left q1 d

end RankTwoForms.Hybrid.Grid
