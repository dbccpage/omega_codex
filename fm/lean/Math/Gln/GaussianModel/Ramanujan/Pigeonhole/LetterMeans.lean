import Gln.GaussianModel.Ramanujan.Pigeonhole.SubspaceToMap
import Gln.GaussianModel.Ramanujan.Pigeonhole.DisjointMeans

noncomputable section
namespace RamanujanBound.Pigeon
open CategoryTheory Limits Finset Space
open GaussianFoundations.Laurent (Op Products Lies OpField)
open scoped BigOperators

attribute [local instance] Abelian.hasFiniteBiproducts

variable {p : ℕ} {F : Fld p} (K : Type) [Field K] {J A c : Type} [Fintype A] [Fintype c]

theorem exists_corner {R : Type} [OpField R] [Algebra K R] {S : Set GaussianFoundations.Site} (cS : S.Countable) {q : A → R} (idem : OrthogonalIdempotents q)
    (o : ∀ a, Lies Sᶜ (q a)) : ∃ (T : ∀ a, LenFunctor K (Space K R) (Space K R) ‖q a‖) (i : (sumFunctor T).obj (fun _ => W K R) ⟶ W K R) (r : _),
      i ≫ r = 𝟙 _ ∧ r ≫ i = op K (∑ a, q a) ∧ ∀ u : A → R, (∀ a, Lies S (u a)) →
        (sumFunctor T).map (X := fun _ => W K R) (fun a => op K (u a)) = i ≫ op K (∑ a, u a * q a) ≫ r := by
  classical
  choose T i r ir ri h using fun a => exists_spectator K cS (idem.idem a) (o a)
  have one : biproduct.desc i ≫ biproduct.lift r = 𝟙 _ := biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => by
    obtain rfl | n := eq_or_ne a b
    · simp [ir]
    have : i a ≫ ((r a ≫ i a) ≫ r b ≫ i b) ≫ r b = 0 := by rw [ri, ri, Space.op_comp, idem.ortho n.symm, map_zero]; simp
    simpa [n, ir, reassoc_of% ir] using this
  refine ⟨T, biproduct.desc i, biproduct.lift r, one, by simp [biproduct.lift_desc, ri], fun u l => ?_⟩
  have : op K (∑ a, u a * q a) = biproduct.lift r ≫ biproduct.map (fun a => (T a).map (op K (u a))) ≫ biproduct.desc i := by
    simp [h, l, biproduct.lift_desc, reassoc_of% ri]
  rw [this]; simp only [Category.assoc, reassoc_of% one, one, Category.comp_id]

variable {L : GaussianFoundations.Lin} [GaussianFoundations.Tensor L] [GaussianFoundations.Complete L] [Products L] [Algebra K (Op L)] (o : (Space K (Op L)).Over F)
include o

theorem OpRelation.means [Nonempty c] {S : Set GaussianFoundations.Site} {G : Letters (Op L) J A c} {η : ℝ} (h : OpRelation S G η) (cS : S.Countable)
    (oG : ∀ l a v, Lies S (G.u l a v)) : ∃ (P : Means F A (Space K (Op L)) h.σ) (φ : c → _), 𝔼 v, isoError (φ v) ≤ η * h.σ ∧
      ∀ l, 𝔼 v, rank (defect P.Φ (P := fun _ => W K _) (fun a => op K (G.u l a v)) (φ (G.τ l v)) (φ v)) ≤ η * h.σ := by
  choose T i r ir ri map using fun b => exists_corner K cS (h.idem b) (h.lies b)
  have rk {b b'} (g : _ ⟶ _) : rank g = rank (r b ≫ g ≫ i b') := by
    have := epi_of_epi_fac (ir b); have := mono_of_mono_fac (ir b'); simp
  have ii (b) := ((h.idem b).isIdempotentElem_sum (s := univ)).eq
  refine ⟨⟨_, fun b => sumFunctor (T b), _, o, by simp, h.sum, h.disjoint, fun b => rank_sumFunctor _, inferInstance, inferInstance⟩,
    fun v => i true ≫ op K (h.φ v) ≫ r false, le_of_eq_of_le ?_ h.large, fun l => le_of_eq_of_le (expect_congr rfl fun v _ => ?_) (h.comm l)⟩
  · have a (b) : len ((sumFunctor (T b)).obj fun _ => W K (Op L)) = h.σ := by
      rw [← rank_id, rk, Category.id_comp, ri, rank_op, norm_sum_orthogonal (h.idem b), h.sum]
    have b (v) : rank (i true ≫ op K (h.φ v) ≫ r false) = ‖h.φ v‖ := by
      rw [rk]; simp only [Category.assoc, reassoc_of% ri, ri, Space.op_comp, rank_op, h.corner]
    simp only [isoError_eq, a, b, expect_sub_distrib, ← mul_expect, Fintype.expect_const]; ring
  · have a : (∑ a, h.q false a) * h.φ v = h.φ v := by rw [← h.corner]; simp only [← mul_assoc, ii]
    have b (v) : h.φ v * ∑ a, h.q true a = h.φ v := by rw [← h.corner]; simp only [mul_assoc, ii]
    have cq (s a) := ((oG l a v).apart (h.lies s a) disjoint_compl_right).commute.eq
    classical
    have x (s) : (∑ a, G.u l a v * h.q s a) * ∑ a, h.q s a = ∑ a, G.u l a v * h.q s a := by simp [sum_mul_sum, mul_assoc, (h.idem s).mul_eq]
    have y (s) : (∑ a, h.q s a) * ∑ a, G.u l a v * h.q s a = ∑ a, G.u l a v * h.q s a := by simp [cq, sum_mul_sum, ← mul_assoc, (h.idem s).mul_eq]
    rw [defect, rk, map _ _ (oG l · v), map _ _ (oG l · v), ← rank_op (K := K), map_sub]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, reassoc_of% ri, ri, Space.op_comp, a, b, x, y]
    rw [mul_assoc, x, mul_assoc, b]

theorem theorem_5_1 [Fintype J] [Nonempty J] [Nonempty c] {k : ℝ} (hard : HardWith L k) (G : Letters (Op L) J A c) {b : ℕ} {η : ℝ} (b0 : 0 < b)
    (big : 2 ^ b ≤ Fintype.card A) (small : 1600 * Fintype.card J ^ 2 * k ^ 3 / √b ≤ η) :
    ∃ (P : Means F A (Space K (Op L)) 1) (φ : c → _), 𝔼 v, isoError (φ v) ≤ η ∧
      ∀ l, 𝔼 v, rank (defect P.Φ (P := fun _ => W K _) (fun a => op K (G.u l a v)) (φ (G.τ l v)) (φ v)) ≤ η := by
  classical
  obtain ⟨S, cS, l⟩ := GaussianFoundations.Laurent.exists_lies G.u
  simp only [GaussianFoundations.Laurent.lies_pi] at l
  obtain ⟨h⟩ := ((hallData cS G l b0 big hard).some.packed cS l).some.relation cS l
  obtain ⟨P, φ, iso, comm⟩ := h.means K o cS l
  obtain ⟨D, o, ⟨T⟩⟩ := P.isOver.exists_scale (inv_pos.2 h.pos).le
  have le {f : c → ℝ} (l : 𝔼 v, f v ≤ 8 * (200 * Fintype.card J ^ 2 * k ^ 3 / √b) * h.σ) : 𝔼 v, h.σ⁻¹ * f v ≤ η := by
    rw [← mul_expect]; exact ((inv_mul_le_iff₀' h.pos).2 l).trans (by linear_combination small)
  exact ⟨P.comp T o (inv_pos.2 h.pos).le (inv_mul_cancel₀ h.pos.ne'), fun v => T.map (φ v),
    (expect_congr rfl fun v _ => isoError_map T.toFunctor _).trans_le (le iso),
    fun l => (expect_congr rfl fun v _ => rank_defect_comp P.Φ T.toFunctor ..).trans_le (le (comm l))⟩

end RamanujanBound.Pigeon
