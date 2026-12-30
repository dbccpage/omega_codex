import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.LargeExtensions.TiltTwistApproximation
import Gln.GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations
open Lin.Sub Collect Limit
variable {L L' : Lin} [World L] [World L'] {ι P : Type} [Finite ι] [Infinite P] {D : ι → L.Div} {Y' Y : L.Sub ι} {w m : ℝ}

def PrimeDivisors.sequence (π : PrimeDivisors L P) : PrimeDivisors L ℕ :=
  ⟨π.div ∘ Infinite.natEmbedding P, fun _ => π.div_nonneg _, fun _ => π.divisorDegree_div _, fun h => π.div_inf (by simpa)⟩

def Collect.between (D : ι → L.Div) (b : Bdl Y') (l : Y' ≤ Y) : Super (L.Sub ι) where
  P X := Bdl X ∧ Y' ≤ X ∧ X ≤ Y
  d := deg D
  nonempty := ⟨_, b, le_rfl, l⟩
  sup h k := ⟨Bdl.sup h.1 k.1, le_sup_of_le_left h.2.1, sup_le h.2.2 k.2.2⟩
  inf h k := ⟨Bdl.inf h.1 k.1, le_inf h.2.1 k.2.1, inf_le_of_left_le h.2.2⟩
  super h k := deg_sup_add_inf D h.1 k.1
  bounded := have := Fintype.ofFinite ι
    ⟨∑ i, ddeg |D i|, fun X h => (deg_le_vol D h.1).trans (by simpa using le_of_abs_le (abs_vol_sub_vol_le_sum 0 D X))⟩
  closed c := by convert (isClosed_le_deg D c).inter (isClosed_Icc (a := Y') (b := Y)) using 1; exact Set.ext fun _ => and_right_comm

namespace WeakExt
variable (φ : WeakExt L L')

theorem div_inf (U V : L.Div) : φ.div (U ⊓ V) = φ.div U ⊓ φ.div V := by rw [← neg_inj, ← map_neg, neg_inf, neg_inf, div_sup, map_neg, map_neg]

@[simp] theorem distAt_eq (V : L.Div) (X Y : L.Sub ι) : distAt (φ.div V) (φ X) (φ Y) = distAt V X Y := by
  simp only [distAt, lenAt, ← φ.vol_eq, φ.divisorDegree_div, Emb.rk_eq, Hom.map_map, Lax.map_prod]
  congr; ext1 (i | i) <;> simp

@[simps] def primes {P : Type} (D : PrimeDivisors L P) : PrimeDivisors L' P :=
  ⟨fun p => φ.div (D.div p), fun p => by simpa [D.div_nonneg] using φ.div_sup 0 (D.div p), fun p => (φ.divisorDegree_div _).trans (D.divisorDegree_div p),
    fun h => by rw [← div_inf, D.div_inf h, map_zero]⟩

def KeepsSlopes : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w m⦄ ⦃Y' Y : L.Sub ι⦄, Bdl Y' → Bdl Y → Y' ≤ Y →
  (∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X + w * rk X ≤ m) → ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X + w * rk X ≤ m

def Keeps : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w a m⦄ ⦃R' R : L.Sub ι⦄, 0 ≤ a → Bound D w a R' R m → Bound (fun i => φ.div (D i)) w a (φ R') (φ R) m

variable {φ}

theorem Keeps.le_ht (k : φ.Keeps) (b : Bdl (φ Y)) : Bdl Y ∧ ht Y ≤ ht (φ Y) := bdl_and_height_le_of_approximation fun ε e => by
  suffices Bdl Y ∧ ht Y ≤ ht (φ Y) + ε from ⟨Y, this.1, by simpa using e.le, this.2⟩
  by_contra n
  obtain ⟨a, p, h⟩ := ((Filter.eventually_ge_atTop 0).and (eventually_le_ht n)).exists
  have := @k ι _ 0 0 a (-(ht (φ Y) + ε)) Y Y p (fun X x => by rw [← dist_eq_excess_add_excess, deg_zero]; linarith [h X x]) _ b
  simp at this; linarith

def Keeps.ext (k : φ.Keeps) : Ext L L' :=
  { φ with bdl_iff := ⟨fun b => (k.le_ht b).1, fun b => (φ.ht_le b).1⟩, ht_eq := fun b => (φ.ht_le b).2.antisymm (k.le_ht (φ.ht_le b).1).2 }

theorem KeepsSlopes.tilts (k : φ.KeepsSlopes) (π : PrimeDivisors L P) {n : ℕ} (b : Fin n → ℝ) {A : Fin n → L.Sub ι} (a : ∀ j, Bdl (A j))
    (y' : Bdl Y') (y : Bdl Y) (l : Y' ≤ Y) (h : ∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X - ∑ j, |b j| * exc X (A j) + w * rk X ≤ m) :
    ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X - ∑ j, |b j| * exc X (φ (A j)) + w * rk X ≤ m := by
  induction n generalizing ι m with
  | zero => simpa using k y' y l (by simpa using h)
  | succ n ih =>
    refine fun X x low high => le_of_forall_pos_le_add fun ε e => ?_
    let t (X : L.Sub ι) := ∑ j : Fin n, |b j.succ| * exc X (A j.succ)
    have sub X Z : t (X ⊔ Z) + t (X ⊓ Z) ≤ t X + t Z := by
      simp only [t, ← Finset.sum_add_distrib, ← mul_add]; gcongr 2; exact Super.excess_submodular₃ ..
    let S := (between D y' l).subContinuous t (by fun_prop) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (exc_nonneg ..))
      fun {X Z} x z => by dsimp only [between]; linarith [sub X Z, deg_sup_add_inf D x.1 z.1]
    have d X : S.d X = deg D X - t X := rfl
    obtain ⟨V, p, c, near⟩ := exists_divisor D π.sequence S (fun _ => And.left) (fun X Z _ _ => by simp only [d]; linarith [sub X Z]) (a 0) (b 0) e
    have H : (S.price (A 0) (b 0)).H w ≤ m := Super.H_le _ fun X x => by
      change deg D X - t X - |b 0| * exc X (A 0) + _ ≤ _
      have := h X x.1 x.2.1 x.2.2; rw [Fin.sum_univ_succ] at this; linarith
    have bdl {K : Lin} [World K] {A X : K.Sub ι} (a : Bdl A) (x : Bdl X) : Bdl (lift A X) := by unfold lift; in_class
    have := ih (D := Sum.elim D (D · + -V)) (m := m + ε + (deg D (A 0) - ddeg V * rk (A 0)) + w * rk (A 0)) (b ·.succ)
      (fun j => bdl (a 0) (a j.succ)) (bdl (a 0) y') (bdl (a 0) y) (lift_mono _ l) (fun Z z l' l => by
        have := near w (Z.map .fst) ⟨Bdl.map z, (map_fst_lift ..).ge.trans (map_mono _ l'), (map_mono _ l).trans (map_fst_lift ..).le⟩
        rw [← lift_map_fst l' l, deg_lift D V (a 0) (Bdl.map z)]
        simp only [excess_lift₂, rk_lift, d, t] at this ⊢; linarith)
      _ (bdl (φ.ht_le (a 0)).1 x) (by simpa using lift_mono _ low) (by simpa using lift_mono _ high)
    rw [show (fun i => φ.div (Sum.elim D (D · + -V) i)) = Sum.elim (fun i => φ.div (D i)) fun i => φ.div (D i) + -φ.div V by simp [funext_iff],
      deg_lift _ _ (φ.ht_le (a 0)).1 x] at this
    have loss := len_le (fun i => φ.div (D i)) (V := φ.div V) (by simpa [p] using φ.div_sup 0 V) (φ (A 0)) X
    simp only [map_lift, excess_lift₂, rk_lift, Fin.sum_univ_succ, φ.divisorDegree_div, φ.rk_eq, deg, φ.vol_eq, c] at this loss ⊢
    linarith [(φ.ht_le (a 0)).2]

theorem KeepsSlopes.keeps (k : φ.KeepsSlopes) (π : PrimeDivisors L P) : φ.Keeps := by
  intro ι _ D w a m R' R p h X x
  have key (A' A : L.Sub ι) : deg (fun i => φ.div (D i)) X + w * rk X ≤ m + a * (exc X (φ A) + exc (φ A') X + exc A R + exc R' A') := by
    revert A; refine le_of_le_on_bundle fun A b => ?_
    revert A'; refine le_of_le_on_bundle fun A' b' => ?_
    have := k.tilts π (D := D) (w := w + a) (m := m + a * (rk A' + exc A R + exc R' A')) (fun _ => a) (A := ![A, A']) (by simp [b, b'])
      Bdl.bot Bdl.top bot_le (fun X x _ _ => by
        have := h X x
        grw [excess_triangle₄ X A R, excess_triangle₄ R' A' X, excess_swap₂ X A'] at this
        simp [abs_of_nonneg p]; linarith) X x (by simp) (by simp)
    simp [abs_of_nonneg p, excess_swap₂ X (φ A')] at this ⊢; linarith
  simpa using key R' R

end WeakExt

theorem Ext.keepsSlopes_iff {φ : Ext L L'} : φ.KeepsSlopes ↔
    ∀ ⦃ι : Type⦄ [Finite ι] (D : ι → L.Div) ⦃Y' Y⦄, IsSubbundlePair Y' Y → ∀ w, (hn fun i => φ.div (D i)).h0 (φ Y') (φ Y) w = (hn D).h0 Y' Y w := by
  refine ⟨fun k ι _ D Y' Y h w => le_antisymm (HarderNarasimhanLattice.h0_le _ (φ.isSubbundlePair_map h) fun X x l l' => ?_) (HarderNarasimhanLattice.h0_le _ h fun X x l l' => ?_),
    fun k ι _ D w m Y' Y b' b l h X x low high => ?_⟩
  · have := k (D := D) (w := w) (m := (hn D).h0 Y' Y w + deg D Y' + w * rk Y') h.1 h.2 h.3 (fun X x l l' => by linarith [(hn D).le_h0 h x l l' w]) X x l l'
    rw [φ.deg_eq D h.1, φ.rk_eq]; linarith
  · simpa [φ.deg_eq D h.1, φ.deg_eq D x] using (hn fun i => φ.div (D i)).le_h0 (φ.isSubbundlePair_map h) (φ.bdl_iff.2 x) (φ.mono l) (φ.mono l') w
  · have := (((hn _).le_h0 (φ.isSubbundlePair_map ⟨b', b, l⟩) x low high w).trans_eq (k D ⟨b', b, l⟩ w)).trans
      (show _ ≤ m - deg D Y' - w * rk Y' from HarderNarasimhanLattice.h0_le _ ⟨b', b, l⟩ fun X x l l' => by linarith [h X x l l'])
    rw [φ.deg_eq D b', φ.rk_eq] at this; linarith

theorem Ext.KeepsSlopes.keeps {φ : Ext L L'} (k : φ.KeepsSlopes) (π : PrimeDivisors L P) : φ.Keeps := WeakExt.KeepsSlopes.keeps (φ := φ.weak) k π

end GaussianFoundations
