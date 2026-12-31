import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main
import Gln.GaussianModel.Foundations.Classes.PartialEmbeddings

noncomputable section
namespace GaussianFoundations.Moduli.Height
open Lin.Sub Galois
variable {L Ω : Lin} {ι κ α : Type} [Finite ι] [Finite κ] {P : Class L} {X Y : L.Sub ι} {a : ℝ}

structure Cost (P : Class L) where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ
  nonneg' {ι : Type} [Finite ι] {X : L.Sub ι} : P X → 0 ≤ toFun X
  top {ι : Type} [Finite ι] : toFun (⊤ : L.Sub ι) = 0
  map' {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : P X → toFun (X.map f) ≤ toFun X
  comap' {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {X : L.Sub ι} : P X → toFun (X.comap f) ≤ toFun X
  sup_inf' {ι : Type} [Finite ι] {X Y : L.Sub ι} : P X → P Y → toFun (X ⊔ Y) + toFun (X ⊓ Y) ≤ toFun X + toFun Y

attribute [simp] Cost.top

structure Gauge (L : Lin) [Ranked L] extends Cost (⊤ : Class L) where
  le_dist {ι : Type} [Finite ι] (X Y : L.Sub ι) : toFun X ≤ toFun Y + dist Y X

section
variable [Ranked L] [Ranked Ω]

instance : CoeFun (Gauge L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ := ⟨fun p => @Cost.toFun _ _ p.toCost⟩

theorem dist_sup_add_inf (X Y X' Y' : L.Sub ι) : dist (X ⊔ Y) (X' ⊔ Y') + dist (X ⊓ Y) (X' ⊓ Y') ≤ dist X X' + dist Y Y' := by
  have e (A B C : L.Sub ι) : exc (A ⊔ C) (B ⊔ C) + exc (A ⊓ C) (B ⊓ C) ≤ exc A B :=
    calc _ ≤ exc (A ⊔ B ⊔ C) (B ⊔ C) + exc ((A ⊔ B) ⊓ C) (B ⊓ C) := by gcongr <;> exact le_sup_left
      _ = _ := by
        rw [excess_of_ge₂ (sup_le_sup_right le_sup_right _), excess_of_ge₂ (inf_le_inf_right _ le_sup_right), exc]
        linarith [rk_sup_add_inf (A ⊔ B) C, rk_sup_add_inf B C]
  have d (A B C : L.Sub ι) : dist (A ⊔ C) (B ⊔ C) + dist (A ⊓ C) (B ⊓ C) ≤ dist A B := by simp only [dist_eq_excess_add_excess]; linarith [e A B C, e B A C]
  have := d Y Y' X'
  simp only [sup_comm _ X', inf_comm _ X'] at this
  linarith [d X X' Y, dist_triangle (X ⊔ Y) (X' ⊔ Y) (X' ⊔ Y'), dist_triangle (X ⊓ Y) (X' ⊓ Y) (X' ⊓ Y')]

theorem Cost.exists_gauge (h : Cost P) (j : Emb L Ω) : ∃ p : Gauge Ω, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι} {a},
    a ≤ p X ↔ ∀ Y, P Y → a ≤ h.toFun Y + dist (j Y) X := by
  obtain ⟨p, iff⟩ : ∃ p : ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι} {a},
      a ≤ p X ↔ ∀ Y, P Y → a ≤ h.toFun Y + dist (j Y) X := ⟨fun {ι} _ X => ⨅ Y : {Y : L.Sub ι // P Y}, h.toFun Y.1 + dist (j Y.1) X, by
    intro ι _ X a
    have : Nonempty {Y : L.Sub ι // P Y} := ⟨⊤, P.top⟩
    rw [le_ciInf_iff ⟨0, Set.forall_mem_range.2 fun Y => add_nonneg (h.nonneg' Y.2) dist_nonneg⟩, Subtype.forall]⟩
  have le {ι : Type} [Finite ι] (X : Ω.Sub ι) {Y} (m : P Y) := (iff (X := X)).1 le_rfl Y m
  refine ⟨⟨⟨p, fun _ => iff.2 fun _ m => add_nonneg (h.nonneg' m) dist_nonneg, ?_, fun f X _ => iff.2 fun Y m => ?_,
    fun f X _ => iff.2 fun Y m => ?_, @fun _ _ X X' _ _ => ?_⟩, fun X X' => ?_⟩, iff⟩
  · exact @fun ι _ => le_antisymm (by simpa using le (ι := ι) ⊤ P.top) (iff.2 fun _ m => add_nonneg (h.nonneg' m) dist_nonneg)
  · exact (le _ (P.map (f := f) m)).trans (add_le_add (h.map' f m) (by simpa using dist_map_le ..))
  · exact (le _ (P.comap (f := f) m)).trans (add_le_add (h.comap' f m) (by simpa using dist_comap_le ..))
  · refine sub_le_iff_le_add.1 (iff.2 fun Y m => sub_le_comm.1 (iff.2 fun Y' m' => ?_))
    have s := le (X ⊔ X') (P.sup m m'); have i := le (X ⊓ X') (P.inf m m')
    simp only [Hom.map_sup, Hom.map_inf] at s i
    linarith [h.sup_inf' m m', dist_sup_add_inf (j Y) (j Y') X X']
  · exact sub_le_iff_le_add.1 (iff.2 fun Y m => by linarith [le X m, dist_triangle (j Y) X' X])

namespace Gauge
variable (p : Gauge L)

@[simp] theorem nonneg (X : L.Sub ι) : 0 ≤ p X := p.nonneg' trivial
theorem map (f : Mat ι κ) (X : L.Sub ι) : p (X.map f) ≤ p X := p.map' f trivial
theorem comap (f : Mat κ ι) (X : L.Sub ι) : p (X.comap f) ≤ p X := p.comap' f trivial
theorem sup_inf (X Y : L.Sub ι) : p (X ⊔ Y) + p (X ⊓ Y) ≤ p X + p Y := p.sup_inf' trivial trivial
theorem sup (X Y : L.Sub ι) : p (X ⊔ Y) ≤ p X + p Y := by linarith [p.sup_inf X Y, p.nonneg (X ⊓ Y)]
theorem inf (X Y : L.Sub ι) : p (X ⊓ Y) ≤ p X + p Y := by linarith [p.sup_inf X Y, p.nonneg (X ⊔ Y)]

theorem inter_sum [Fintype α] (X : α → L.Sub ι) : p (inter X) ≤ ∑ k, p (X k) :=
  inter_eq_inf X ▸ Finset.apply_sup_le_sum (α := (L.Sub ι)ᵒᵈ) (f := fun X : L.Sub ι => p X) p.top (p.inf _ _) _

theorem inter [Fintype α] {X : α → L.Sub ι} (h : ∀ k, p (X k) ≤ a) : p (inter X) ≤ Nat.card α * a := by
  simpa using (p.inter_sum X).trans (Finset.sum_le_sum fun k _ => h k)

theorem pow (Q : L.Sub Unit) (k : ℕ) : p (Q.pow (Fin k)) ≤ k * p Q := by
  simpa [Lin.Sub.pow] using p.inter (α := Fin k) fun i => p.comap (.pull fun _ => i) Q

theorem exists_pull (p : Gauge Ω) (φ : PartialRankEmbedding P Ω) : ∃ q : Gauge L, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → q X = p (φ X) := by
  obtain ⟨q, h⟩ := Cost.exists_gauge (P := P) ⟨fun X => p (φ X), by simp, by simp, by simp +contextual [p.map], by simp +contextual [p.comap],
    by simp +contextual [p.sup_inf]⟩ (.id L)
  exact ⟨q, @fun _ _ X m => le_antisymm (by simpa using (h (X := X)).1 le_rfl X m) (h.2 fun Y n => by simpa [m, n] using p.le_dist (φ X) (φ Y))⟩

def mean [Fintype α] [Nonempty α] (p : α → Gauge L) : Gauge L where
  toFun X := Finset.univ.expect fun a => p a X
  nonneg' _ := Finset.expect_nonneg (by simp)
  top := by simp
  map' _ _ _ := Finset.expect_le_expect fun _ _ => map ..
  comap' _ _ _ := Finset.expect_le_expect fun _ _ => comap ..
  sup_inf' _ _ := by simp only [← Finset.expect_add_distrib]; exact Finset.expect_le_expect fun _ _ => sup_inf ..
  le_dist X Y := by simpa [Finset.expect_add_distrib] using Finset.expect_le_expect (s := .univ) fun a _ => (p a).le_dist X Y

theorem divide (f : Mat κ ι) {D : L.Sub ι} (l : D ≤ X) : p X ≤ p D + p (X.comap f) + exc ⊤ (D ⊔ Lin.Sub.map f ⊤) := by
  refine (p.le_dist X (D ⊔ (X.comap f).map f)).trans (add_le_add ((p.sup ..).trans (by grw [p.map])) ?_)
  rw [map_comap_eq, ← sup_inf_assoc_of_le _ l, dist_eq_excess_add_excess, excess_eq_zero₂.2 inf_le_right, zero_add]
  simpa using excess_inf_right_le ⊤ (D ⊔ Lin.Sub.map f ⊤) X

theorem split {K K' : L.Sub ι} (e : K ⊔ K' = ⊤) (l : K ≤ X) (l' : K' ≤ Y) : p X + p Y ≤ p (X ⊓ Y) + p K + p K' := by
  have s := p.sup_inf K (X ⊓ Y); have t := p.sup K' (K ⊓ Y)
  rw [← inf_assoc, inf_eq_left.2 l, inf_comm X, ← sup_inf_assoc_of_le _ l, top_unique (e.ge.trans (sup_le_sup_left l' _)), top_inf_eq, inf_comm Y] at s
  rw [← sup_inf_assoc_of_le _ l', sup_comm, e, top_inf_eq] at t
  linarith

end Gauge
end

variable [Tensor L]

theorem exists_perm_off {S : Set Site} (s : S.Countable) (o : On Sᶜ X) (Y : L.Sub κ) : ∃ g, perm g X = X ∧ On Sᶜ (perm g Y) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  obtain ⟨U, u, d, y⟩ := exists_on_union T Y
  obtain ⟨g, fix, d⟩ := exists_copy t u s d
  exact ⟨g, On.fixed o fix, On.mono (On.copy y fix) (Set.union_subset l d.subset_compl_left)⟩

theorem Gauge.cancel (p : Gauge L) {k N : SubField L} (l : k ≤ N) (packs : k.HasPackings) (swaps : k.Swaps N)
    (free : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, k X → p X = 0) {H : L.Sub Unit} (h : N H) (i : Indep X H) {n : ℕ} (r : 1 ≤ n * (1 - rk H)) :
    p X ≤ n * p (X ⊔ H.pow ι) := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (Nat.card ι - rk X)
  obtain ⟨S, T, s, -, d, oX, oH⟩ := i.exists_countable
  replace oH := On.compl oH d
  set A : L.Sub (Unit ⊕ Fin n) := prod ⊤ (H.pow _) with eA
  have oA : On Sᶜ A := by rw [eA]; in_class
  obtain ⟨C, const, oC, inj, rC, near⟩ : ∃ C, k C ∧ On Sᶜ C ∧ ker .fst ⊓ C = ⊥ ∧ rk C = 1 ∧ rk (A ⊓ C) ≤ δ := by
    obtain ⟨C, const, inj, rC, near⟩ := SubField.exists_generic l packs swaps (X := A) (V := ker .fst) (C := prod ⊤ ⊥) (by rw [eA]; in_class)
      (by in_class) (by simp [ker, comap_fst, ← prod_inf]) (by simp [A]; linarith) pos
    obtain ⟨g, e, o⟩ := exists_perm_off s oA C
    exact ⟨perm g C, by simpa, o, by simpa using congrArg (perm g ·) inj, by simpa using rC, by rwa [← e, ← Hom.map_inf, Emb.rk_eq]⟩
  let R : L.Sub (ι × (Unit ⊕ Fin n)) := .inter fun a : Fin n => (X ⊔ H.pow ι).comap (.pull (·, .inr a))
  have lower : X.tens C ≤ R ⊓ C.right ι := inf_le_inf_right _ fun x m => by simpa [R] using fun a => le_sup_left (a := X) (mem_left.1 m (.inr a))
  have upper : R ≤ X.left _ ⊔ A.right ι := fun x m => by
    simp only [R, mem_inter, mem_comap, Mat.pull_app, mem_sup_iff_sub] at m
    choose y hy hx using m
    refine mem_sup_iff_sub.2 ⟨fun q => q.2.elim 0 (y · q.1), by simpa using hy, ?_⟩
    simpa [A] using fun i a => mem_pow.1 (hx a) i
  have onto : C.map .fst = ⊤ := rk_eq_card.1 (by simpa [inf_comm C, inj, rC] using rk_exact .fst C)
  have first : p X ≤ p (X.tens C) := by
    refine le_trans ?_ (p.map (Mat.fst.right ι) _)
    rw [← tens_map (On.indep_compl oX oC), onto]
    convert p.comap (.pull Prod.fst) (X.tens (⊤ : L.Sub Unit)); ext; simp
  have cost : p R ≤ n * p (X ⊔ H.pow ι) := by simpa using p.inter (α := Fin n) fun a => p.comap (.pull (·, (.inr a : Unit ⊕ _))) (X ⊔ H.pow ι)
  have ranks := rk_sup_add_inf (X.left _ ⊔ A.right ι) (C.right ι)
  rw [sup_assoc, ← right_sup, rk_left_sup_right (by indep), rk_left_sup_right (On.indep_compl oX oA), rk_right, rC] at ranks
  have := p.le_dist (X.tens C) (R ⊓ C.right ι)
  rw [dist_comm, dist_of_le lower, rk_tens (On.indep_compl oX oC), rC] at this
  rw [show rk (A ⊔ C) = rk A + 1 - rk (A ⊓ C) by linarith [rk_sup_add_inf A C]] at ranks
  linarith [p.inf R (C.right ι), free (k.right (κ := ι) const), rk_mono (inf_le_inf_right (C.right ι) upper),
    mul_le_mul_of_nonneg_left near (sub_nonneg.2 (rk_le_card X))]

end GaussianFoundations.Moduli.Height
