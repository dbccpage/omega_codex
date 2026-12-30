import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.FactorExchanges
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.FlagCovariance

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub Maass Function
variable {L : Lin} [World L] {k R : ℕ} {ε : ℝ}

theorem rk_sup_inf {X Y U : L.Sub Unit} (x : Indep X U) (y : Indep Y U) : rk (U ⊓ Y ⊔ X) = rk X + rk U * (rk (Y ⊔ X) - rk X) := by
  rw [← rk_sup_inf_pow (y.sup_left x) x le_sup_right, pow_unit, y.sup_inf x]; congr 1; order

theorem rk_mix_inf_le {Q : Partition L (Fin k)} {E : L.Sub Unit} {U : Fin k → L.Sub Unit} {p c : ℝ} (pos : 0 ≤ c) (r : ∀ a, rk (U a) = p)
    (i : Pairwise fun a b => Indep (U a) (U b)) (q : ∀ a b, Indep (Q b) (U a)) (e : ∀ a, Indep E (U a))
    (g : ∀ t : Finset (Fin k), rk (t.sup Q ⊓ E) ≤ ε + c * (#t - p * k) ^ 2) : rk (Q.mix U ⊓ E) ≤ ε + c * k := by
  suffices ∀ s t : Finset (Fin k), Disjoint s t → rk (((s.sup fun a => U a ⊓ Q a) ⊔ t.sup Q) ⊓ E) ≤ ε + c * ((#t + p * #s - p * k) ^ 2 + #s) by
    simpa [Q.mix_unit] using this univ ∅
  intro s
  induction s using Finset.induction with
  | empty => simpa using g
  | insert a s n h =>
    intro t d
    rw [disjoint_insert_left] at d
    have h₀ := h t d.2
    have h₁ := h (insert a t) (disjoint_insert_right.2 ⟨n, d.2⟩)
    have x : Indep ((s.sup fun a => U a ⊓ Q a) ⊔ t.sup Q) (U a) :=
      .sup_left (.finsetSup fun b m => (i (ne_of_mem_of_not_mem m n)).inf_left (q a b)) (.finsetSup fun b _ => q a b)
    rw [sup_insert, sup_left_comm, card_insert_of_notMem d.1] at h₁
    rw [sup_insert, sup_assoc, card_insert_of_notMem n]
    generalize (s.sup fun a => U a ⊓ Q a) ⊔ t.sup Q = X at *
    have : rk ((U a ⊓ Q a ⊔ X) ⊓ E) = (1 - p) * rk (X ⊓ E) + p * rk ((Q a ⊔ X) ⊓ E) := by
      simp only [fun X => eq_sub_of_add_eq' (rk_sup_add_inf X E), sup_assoc, rk_sup_inf x (q a a), rk_sup_inf (x.sup_left (e a)) (q a a), r]; ring
    have p₀ : 0 ≤ p := r a ▸ rk_nonneg _
    have p₁ : 0 ≤ 1 - p := sub_nonneg.2 (r a ▸ rk_le_one _)
    push_cast at *
    linarith [mul_le_mul_of_nonneg_left h₀ p₁, mul_le_mul_of_nonneg_left h₁ p₀, mul_nonneg pos (add_nonneg p₁ (sq_nonneg p))]

variable (sw : (Neutral : Class L).HasSwaps)
include sw

theorem exists_general {A : Set Site} (a : ¬A.Countable) [NeZero k] {p : ℝ} (p₀ : 0 ≤ p) (p₁ : p ≤ 1) :
    ∃ (Q : Partition L (Fin k)) (E : L.Sub Unit), Q.In (On A) ∧ On A E ∧ rk E = 1 - p ∧ ∀ t : Finset (Fin k), rk (t.sup Q ⊓ E) = max 0 (#t / k - p) := by
  have rich := (isRich_of_hasSwaps sw).out
  obtain ⟨Q, r, -⟩ := rich.packings.exists_uniform (Fin k) Set.countable_empty
  obtain ⟨E, -, -, e, h⟩ := rich.exists_general (Y := fun t : Finset (Fin k) => t.sup Q) (N := ⊤) (fun _ => auxiliaryOperator_top) trivial (sub_nonneg.2 p₁) (by simpa)
  obtain ⟨N, n, o⟩ := exists_on_family fun a : Option (Fin k) => a.elim E Q
  obtain ⟨g, -, m⟩ := exists_into a Set.countable_empty n
  have o (a) := On.mono (T := A) (On.image (o a) g) (by grind)
  refine ⟨Q.image (perm g), perm g E, fun a => o (some a), o none, by simpa, fun t => ?_⟩
  have := h t
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ le_top, Q.rk_sup, inf_comm] at this
  erw [← Hom.map_finsetSup, ← Hom.map_inf, Emb.rk_eq]
  simp [r, e, ← div_eq_mul_inv] at this; grind

variable {A B : Fin R → Set Site} (a : ∀ i, ¬(A i).Countable) (b : ∀ j, ¬(B j).Countable) {U : Fin R → Fin R → L.Sub Unit}
  (o : ∀ i j, On (A i ∪ B j) (U i j)) (pos : 0 < ε)

variable (A B U ε) in
structure Exchange where
  (l r : Fin R → L.Map Unit Unit)
  V : Fin R → Fin R → L.Sub Unit
  left (i) : (On (A i)).HasMap (l i)
  right (j) : (On (B j)).HasMap (r j)
  injective (i j) : Injective ((l i).comp (r j))
  rk_eq (i j) : rk (V i j) = rk (U i j)
  near (i j) : dist (((l i).comp (r j)).image (U i j)) (V i j) ≤ ε + ε

include a b o pos

theorem exists_exchanges : ∃ e : ℕ → Exchange ε A B U, Pairwise fun s t => ∀ i j, Indep ((e s).V i j) ((e t).V i j) := by
  suffices _ by
    obtain ⟨e, -, h⟩ := exists_seq_of_forall_finset_exists (fun _ => True) (fun e e' : Exchange ε A B U => ∀ i j, Indep (e.V i j) (e'.V i j)) this
    exact ⟨e, fun s t n i j => n.lt_or_gt.elim (h s t · i j) fun l => (h t s l i j).symm⟩
  intro s _
  obtain ⟨N, n, h⟩ := exists_on_family fun p : s × Fin R × Fin R => p.1.1.V p.2.1 p.2.2
  choose r or ir Y oY rY dY using fun j => exists_swap sw (b j) n (fun i => Set.union_comm .. ▸ o i j) pos
  choose l ol il V oV rV dV using fun i => exists_swap sw (a i) n (oY · i) pos
  refine ⟨⟨l, r, V, ol, or, fun i j => (il i).comp (ir j), by simp [rV, rY], fun i j => ?_⟩, trivial,
    fun e m i j => On.indep (h (⟨e, m⟩, i, j)) (oV i j) (by grind)⟩
  rw [Lin.Map.image_comp]
  exact (dist_triangle ..).trans (add_le_add (((l i).dist_image_le ..).trans (dY j i)) (dV i j))

theorem exists_position (l : 1 ≤ k * ε ^ 2) (r : ∀ i j, rk (U i j) = rk (U i i)) : ∃ e : Fin k → Exchange ε A B U, ∀ i,
    ∃ (Q : Partition L (Fin k)) (E : L.Sub Unit), Q.In (On (A i)) ∧ On (A i) E ∧ rk E = 1 - rk (U i i) ∧ ∀ j,
      Injective (op Q fun s => ((e s).l i).comp ((e s).r j)) ∧ rk ((op Q fun s => ((e s).l i).comp ((e s).r j)).image (U i j) ⊓ E) ≤ 4 * ε := by
  obtain ⟨e, ind⟩ := exists_exchanges sw a b o pos
  have : NeZero k := ⟨by rintro rfl; norm_num at l⟩
  have k₀ : (0 : ℝ) < k := by simpa using NeZero.pos k
  refine ⟨(e ·), fun i => ?_⟩
  obtain ⟨N, n, h⟩ := Site.exists_large <| eventually_countable_forall.2 fun s => eventually_countable_forall.2 fun j =>
    (eventually_on ((e s).V i j)).and <| (eventually_on (U i j)).and (eventually_on (((e s).l i).comp ((e s).r j)).graph)
  obtain ⟨Q, E, oQ, oE, rE, g⟩ := exists_general (k := k) sw (room_diff (a i) n) (rk_nonneg (U i i)) (rk_le_one _)
  have off {ι : Type} [Finite ι] {X : L.Sub ι} : On N X → Q.Off X := oQ.off_of_disjoint Set.disjoint_sdiff_right
  refine ⟨Q, E, oQ.subset sdiff_le, On.mono oE sdiff_le, rE, fun j => ?_⟩
  have t (s : Fin k) : Q.Off.HasMap (((e s).l i).comp ((e s).r j)) := off (h s j).2.2
  have u := off (h 0 j).2.1
  refine ⟨injective_op t fun s => (e s).injective i j, ?_⟩
  rw [← Q.mix_const u, image_op t _ fun _ => u]
  have v := rk_mix_inf_le (Q := Q) (E := E) (ε := ε) (U := fun s => (e s).V i j) (c := 1 / (ε * k ^ 2)) (by positivity)
    (fun s => ((e s).rk_eq i j).trans (r i j)) (fun s t n => ind (Fin.val_injective.ne n) i j) (fun s t => (off (h s j).1 t).symm)
    (fun s => On.indep oE (h s j).1 Set.disjoint_sdiff_left) fun t => by
      rw [g]; refine max_le (by positivity) ?_
      field_simp; nlinarith [sq_nonneg (#t - rk (U i i) * k - ε * k)]
  have : 1 / (ε * k ^ 2) * k ≤ ε := by field_simp; linarith
  refine (rk_le_rk_add_excess _ _).trans ((add_le_add v <| (excess_inf_right_le ..).trans <| (excess_le_dist₂ ..).trans <|
    Q.dist_mix_le (fun s => (t s).image u) (fun s => off (h s j).1) fun s => (e s).near i j).trans (by linarith))

end GaussianFoundations.Points.Construction.Recording
