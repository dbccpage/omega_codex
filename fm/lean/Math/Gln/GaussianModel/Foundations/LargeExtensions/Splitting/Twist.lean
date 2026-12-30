import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.LimitStability
import Gln.GaussianModel.Foundations.LargeExtensions.TiltTwistApproximation

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Collect NNReal
variable {L : Lin} {ι κ α : Type} [Finite ι] [Finite κ] {S : Set Site} {A X' X : L.Sub ι} {Y' Y : L.Sub κ} {t : Tilt (L.Sub ι)} {t' : Tilt (L.Sub κ)}

def liftLeft (B Z : L.Sub (ι × κ)) : L.Sub ((ι ⊕ ι) × κ) := (lift B Z).reindex (Equiv.sumProdDistrib ι ι κ).symm

theorem liftLeft_inf (B Z B' Z' : L.Sub (ι × κ)) : liftLeft B Z ⊓ liftLeft B' Z' = liftLeft (B ⊓ B') (Z ⊓ Z') :=
  Lin.Sub.ext fun _ => and_and_and_comm

theorem left_lift : (lift A X).left κ = liftLeft (A.left κ) (X.left κ) := by ext; simp [liftLeft, lift, Pi.sub_def, forall_and]

theorem right_eq_lift : Y.right (ι ⊕ ι) = liftLeft (Y.right ι) (Y.right ι) := by ext; simp [liftLeft, lift_of_le]

theorem lift_tens : (lift A X).tens Y = liftLeft (A.tens Y) (X.tens Y) := by rw [tens, left_lift, right_eq_lift, liftLeft_inf]; rfl

theorem rk_span_inf {α β γ : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] [Lattice γ] [OrderBot γ]
    [RankLattice γ] {I} {m : α → β → γ} (p : IsProduct I m) {a' a c b' b} (i : ∀ x ∈ [a', a, c], I x b' ∧ I x b) (l : a' ≤ a) (k : b' ≤ b) :
    rk ((m a' b ⊔ m a b') ⊓ m c ⊤) + rk (m a' b' ⊓ m c ⊤) = rk (m a' b ⊓ m c ⊤) + rk (m a b' ⊓ m c ⊤) := by
  simp only [List.forall_mem_cons] at i
  obtain ⟨x', x, z, -⟩ := i
  have u := (p.left x.1 z.1).2; have v := (p.left x.2 z.2).2
  have r := rk_sup_add_inf (m a b' ⊔ m a' b) (m (a ⊓ c) b)
  rw [sup_assoc, ← p.sup x'.2 v, p.rk_sup (p.left x'.2 v).1 (p.left x'.1 u).1 x.1 (sup_le l inf_le_left) k, p.rk_sup x'.2 x'.1 x.1 l k, p.rk_eq v] at r
  rw [← inf_eq_left.2 (sup_le (p.mono l le_rfl) (p.mono le_rfl k)), inf_assoc, sup_comm]
  simp only [p.inf, inf_top_eq, p.rk_eq u, p.rk_eq (p.left x'.1 z.1).2, p.rk_eq (p.left x'.2 z.2).2]
  have e := rk_sup_add_inf a' (a ⊓ c)
  rw [← inf_assoc, inf_eq_left.2 l] at e
  linear_combination r - (rk b - rk b') * e

variable [World L]

namespace Tilt

def Obey (S : Set Site) (t : Tilt (L.Sub ι)) (t' : Tilt (L.Sub κ)) : Prop :=
  ∀ (D E) ⦃X' X Y' Y⦄, On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → IsSubbundlePair X' X → IsSubbundlePair Y' Y →
    HarderNarasimhanLattice.Adds (t.hn D) (t'.hn E) ((t.tens t').hn fun p => D p.1 + E p.2) X' X Y' Y (X'.tens Y ⊔ X.tens Y') (X.tens Y)

theorem Obey.symm (h : Obey Sᶜ t' t) : Obey S t t' := fun D E X' X Y' Y x' x y' y p q => by
  have k := (h E D y' y (by simpa) (by simpa) q p).symm
  have l (Z : L.Sub ι) : Z.left κ = _ := left_eq_right ..
  have r (Z : L.Sub κ) : Z.right ι = (Z.left ι).reindex (.prodComm κ ι) := by ext; simp
  rw [sup_comm]
  simpa only [reindex_sup, tens_comm] using k.alike (HarderNarasimhanLattice.Scales.of_surjective (T := (t.tens t').hn fun p => D p.1 + E p.2)
    (φ := reindex (.prodComm κ ι)) k.pair zero_le_one (fun Z z a b => ⟨Bdl.reindex z, comap_mono _ a, comap_mono _ b, by simp, by
      simp only [Tilt.deg, Tilt.tens, sum_append, sum_map, l, r, ← reindex_inf, rk_reindex, deg_reindex _ _ z, deg_reindex _ _ k.pair.1]
      simp [add_comm]⟩)
    fun Z z a b => ⟨Z.reindex (.prodComm ι κ), Bdl.reindex z, fun _ h => a (by simpa using h), fun _ h => by simpa using b h, by ext; simp⟩).toAlike

section
variable (o : t.All (On S).Mem) (o' : t'.All (On Sᶜ).Mem) (D : ι → L.Div) (E : κ → L.Div)
include o o'

protected theorem deg_tens (x : On S X) (y : On Sᶜ Y) (a : Bdl X) (b : Bdl Y) :
    (t.tens t').deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * t.deg D X + rk X * t'.deg E Y := by
  have l := (o.imp fun Z z => show rk (X.tens Y ⊓ Z.left κ) = rk Y * rk (X ⊓ Z) by
    rw [← tens_top, tens_inf_tens, inf_top_eq, rk_tens ⟨S, (On _).inf x z, y⟩, mul_comm]).sum_eq
  have r := (o'.imp fun Z z => show rk (X.tens Y ⊓ Z.right ι) = rk X * rk (Y ⊓ Z) by
    rw [← top_tens, tens_inf_tens, inf_top_eq, rk_tens ⟨S, x, (On _).inf y z⟩]).sum_eq
  simp only [Tilt.deg, Tilt.tens, sum_append, sum_map, l, r, sum_mul, World.deg_tens D E x y a b]; ring

theorem deg_span (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) (p : IsSubbundlePair X' X) (q : IsSubbundlePair Y' Y) :
    letI d := (t.tens t').deg fun p => D p.1 + E p.2
    d (X'.tens Y ⊔ X.tens Y') = d (X'.tens Y) + d (X.tens Y') - d (X'.tens Y') := by
  have i {A : L.Sub ι} {B : L.Sub κ} (a : On S A) (b : On Sᶜ B) : Indep A B := ⟨S, a, b⟩
  have := All.sum_eq (t := t.tens t') (f := fun Z => rk ((X'.tens Y ⊔ X.tens Y') ⊓ Z) + rk (X'.tens Y' ⊓ Z))
    (g := fun Z => rk (X'.tens Y ⊓ Z) + rk (X.tens Y' ⊓ Z)) <| (all_append _).2
      ⟨t.all_map.2 (o.imp fun A a => by simpa using rk_span_inf isProduct_tens (c := A) (by simp [i, *]) p.le q.le),
        t'.all_map.2 (o'.imp fun B b => by simpa [sup_comm, add_comm] using rk_span_inf isProduct_tens.flip (c := B) (by simp [i, *]) q.le p.le)⟩
  simp only [sum_add, Tilt.deg] at this ⊢; linarith [(World.slopes_tens D E x' x y' y p.1 p.2 q.1 q.2 p.le q.le).1]

theorem Obey.of_le (H : ∀ (D E) ⦃X' X Y' Y⦄ (a b), On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → IsSubbundlePair X' X → IsSubbundlePair Y' Y → (t.hn D).Le X' X a →
    (t'.hn E).Le Y' Y b → ((t.tens t').hn fun p => D p.1 + E p.2).Le (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)) : Obey S t t' :=
  fun D E _ _ _ _ x' x y' y p q => HarderNarasimhanLattice.Product.adds (A := fun X => Bdl X ∧ On S X) (B := fun Y => Bdl Y ∧ On Sᶜ Y) (m := tens)
    { left := fun ⟨x', x, l⟩ => have p : IsSubbundlePair _ _ := ⟨x'.1, x.1, l⟩; ⟨p, fun s => ⟨HarderNarasimhanLattice.step_mem _ p s, o.on_harderNarasimhan_step D x'.2 x.2 p s⟩⟩
      right := fun ⟨x', x, l⟩ => have p : IsSubbundlePair _ _ := ⟨x'.1, x.1, l⟩; ⟨p, fun s => ⟨HarderNarasimhanLattice.step_mem _ p s, o'.on_harderNarasimhan_step E x'.2 x.2 p s⟩⟩
      inf := tens_inf_tens
      apply x y := ⟨Bdl.tens x.1 y.1, rk_tens ⟨S, x.2, y.2⟩, Tilt.deg_tens o o' D E x.2 y.2 x.1 y.1⟩
      degree := fun ⟨x', x, l⟩ ⟨y', y, k⟩ => deg_span o o' D E x'.2 x.2 y'.2 y.2 ⟨x'.1, x.1, l⟩ ⟨y'.1, y.1, k⟩
      le := fun a b ⟨x', x, l⟩ ⟨y', y, k⟩ => H D E a b x'.2 x.2 y'.2 y.2 ⟨x'.1, x.1, l⟩ ⟨y'.1, y.1, k⟩ }
    ⟨⟨p.1, x'⟩, ⟨p.2, x⟩, p.le⟩ ⟨⟨q.1, y'⟩, ⟨q.2, y⟩, q.le⟩

end

theorem exists_twist (π : PrimeDivisors L ℕ) (t : Tilt (L.Sub ι)) (D) (p : IsSubbundlePair X' X) (a : Bdl A) (c : ℝ≥0) {ε : ℝ} (e : 0 < ε) :
    ∃ V, 0 ≤ V ∧ ddeg V = c ∧ ∀ w Z, Bdl Z → X' ≤ Z → Z ≤ X →
      t.deg D Z - len D V A Z + (c + w) * rk Z ≤ ((cons c A t).hn D).h0 X' X w + (cons c A t).deg D X' + w * rk X' + ε := by
  let U : Super (L.Sub ι) := ⟨fun Z => Bdl Z ∧ Z ∈ Set.Icc X' X, t.deg D, ⟨_, p.1, le_rfl, p.le⟩,
    fun h k => ⟨Bdl.sup h.1 k.1, le_sup_of_le_left h.2.1, sup_le h.2.2 k.2.2⟩, fun h k => ⟨Bdl.inf h.1 k.1, le_inf h.2.1 k.2.1, inf_le_of_left_le h.2.2⟩,
    fun h k => (t.hn D).supermodular h.1 k.1, ((t.hn D).bounded p.2).imp fun _ h Z z => h Z z.1 z.2.2,
    fun c => by convert (t.isClosed D c).inter (isClosed_Icc (a := X') (b := X)) using 1; exact Set.ext fun _ => and_right_comm⟩
  obtain ⟨V, v, d, h⟩ := exists_divisor D π U (fun _ => And.left) (fun Y Z _ _ => by simp only [U, Tilt.deg]; linarith [t.sum_supermodular Y Z]) a c e
  refine ⟨V, v, by simpa using d, fun w Z z l l' => (h _ Z ⟨z, l, l'⟩).trans (add_le_add_left (Super.H_le _ fun Y y => ?_) _)⟩
  have := ((cons c A t).hn D).le_h0 p y.1 y.2.1 y.2.2 w
  generalize HarderNarasimhanLattice.h0 _ X' X w = m at this
  simp [Super.price, Super.subContinuous, U, Tilt.deg, excess_eq_rank_sub_rank_inf₂] at this ⊢; linarith

theorem le_deg_liftLeft (t : Tilt (L.Sub ι)) (o' : t'.All (On Sᶜ).Mem) (on : On S A) (y : On Sᶜ Y) (a : Bdl A) (q : Bdl Y) (D E) {V : L.Div} {c : ℝ≥0}
    (v : 0 ≤ V) (d : ddeg V = c) {Z} (z : Bdl Z) (hi : Z ≤ X.tens Y) :
    ((Tilt.cons c A t).tens t').deg (fun p => D p.1 + E p.2) Z - c * rk Z + rk Y * (deg D A + (t.weight - c) * rk A) + rk A * t'.deg E Y ≤
    ((t.map (lift A)).tens t').deg (fun p => Sum.elim D (D · + -V) p.1 + E p.2) (liftLeft (A.tens Y) Z) := by
  have b := Bdl.tens a q
  have e := deg_lift (fun p : ι × κ => D p.1 + E p.2) V b z
  have f : deg (fun p => Sum.elim D (D · + -V) p.1 + E p.2) (liftLeft (A.tens Y) Z) = _ :=
    (deg_reindex _ _ (by unfold lift; in_class)).trans (Eq.trans (congrArg (deg · _) (by simp [funext_iff, add_right_comm])) e)
  have l := len_le (fun p : ι × κ => D p.1 + E p.2) v (A.tens Y) Z
  rw [excess_eq_rank_sub_rank_inf₂, show Z ⊓ A.tens Y = Z ⊓ A.left κ by unfold tens at hi ⊢; clear * - hi; order, d] at l
  have u := (o'.imp fun R z => show rk (A.tens Y ⊓ R.right ι) = rk A * rk (Y ⊓ R) by
    rw [← top_tens, tens_inf_tens, inf_top_eq, rk_tens ⟨S, on, (On _).inf y z⟩]).sum_eq
  simp only [Tilt.deg, f, Tilt.tens, sum_append, sum_map, left_lift, right_eq_lift, liftLeft_inf]
  simp only [liftLeft, rk_reindex, rk_lift, sum_add, sum_const, u, sum_mul, show A.tens Y ⊓ A.left κ = _ from inf_eq_left.2 inf_le_left,
    rk_tens ⟨S, on, y⟩, World.deg_tens D E on y a q, d, sum]
  linarith

theorem Obey.cons (π : PrimeDivisors L ℕ) (o : t.All (On S).Mem) (o' : t'.All (On Sᶜ).Mem) (a : Bdl A) (on : On S A) (c)
    (h : Obey S (t.map (lift A)) t') : Obey S (cons c A t) t' := by
  have oc : (Tilt.cons c A t).All (On S).Mem := ⟨on, o⟩
  refine .of_le oc o' fun D E X' X Y' Y s s' x' x y' y p q H H' Z z lo hi => le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt e (rk Y)
  obtain ⟨V, v, d, bound⟩ := t.exists_twist π D p a c pos
  have mem (P : Class L) {X} (a : P A) (x : P X) : P (lift A X) := by unfold lift; in_class
  have k := h (Sum.elim D (D · + -V)) E (mem _ on x') (mem _ on x) y' y ⟨mem _ a p.1, mem _ a p.2, lift_mono A p.le⟩ q
  have first {X} (x : Bdl X) : (t.map (lift A)).deg (Sum.elim D (D · + -V)) (lift A X) = t.deg D X - len D V A X + (deg D A + (t.weight - c) * rk A) := by
    simp only [Tilt.deg, deg_lift D V a x, sum_map, ← lift_inf, rk_lift, sum_add, sum_const, d]; ring
  have top : t.deg D X - len D V A X + c * rk X - (Tilt.cons c A t).deg D X - δ ≤ 0 :=
    ge_of_tendsto' (((Tilt.cons c A t).hn D).tendsto_h1 p) fun w => by unfold HarderNarasimhanLattice.h1; linarith [bound w X p.2 p.le le_rfl]
  have low := HarderNarasimhanLattice.h0_le ((t.map (lift A)).hn (Sum.elim D (D · + -V))) k.left (w := -(s - c))
    (C := δ + (Tilt.cons c A t).deg D X' - (t.deg D X' - len D V A X' + c * rk X')) fun U u l l' => by
      have := bound (-s) (U.map .fst) (Bdl.map u) (map_fst_lift A X' ▸ map_mono _ l) (map_fst_lift A X ▸ map_mono _ l')
      rw [← lift_map_fst l l', first (Bdl.map u), first p.1, rk_lift, rk_lift]; linarith [(HarderNarasimhanLattice.le_iff _ p).1 H]
  have r {ι : Type} [Finite ι] {X : L.Sub ι} (x : On S X) (y : On Sᶜ Y) := rk_tens ⟨S, x, y⟩
  have mono {B Z B' Z' : L.Sub (ι × κ)} (l : B ≤ B') (k : Z ≤ Z') : liftLeft B Z ≤ liftLeft B' Z' := fun _ h => ⟨k h.1, l h.2⟩
  have up := (HarderNarasimhanLattice.le_h0 _ k.pair (x := liftLeft (A.tens Y) Z) (by have := q.2; unfold liftLeft lift; in_class)
    (by rw [lift_tens, lift_tens]; exact sup_le (mono le_rfl (le_sup_left.trans lo)) (mono (tens_mono le_rfl q.le) (le_sup_right.trans lo)))
    ((mono le_rfl hi).trans lift_tens.ge) _).trans (k.h0_le_add (s - c) (c - s - s'))
  have ol : (t.map (lift A)).All (On S).Mem := t.all_map.2 (o.imp fun _ => mem _ on)
  have u := k.degree_eq; have u' := k.rk_eq
  rw [Tilt.deg_tens ol o' _ E (mem _ on x) y k.left.2 q.2, first p.1, first p.2] at u; rw [r (mem _ on x) y] at u'
  rw [H'.h0_eq (w := s - c + (c - s - s')) q (by linarith), liftLeft, rk_reindex, ← liftLeft] at up
  simp only [rk_lift, r on y] at u u' up
  simp only [deg_span oc o' D E x' x y' y p q, Tilt.deg_tens oc o', x, x', y, y', p.1, p.2, q.1, q.2,
    rk_tens_sup_tens ⟨S, x, y'⟩ ⟨S, x', y⟩ ⟨S, x', y'⟩ p.le q.le]
  linear_combination le_deg_liftLeft t o' on y a q.2 D E v d z hi + up - u - (c - s - s') * u' +
    mul_le_mul_of_nonneg_right low (sub_nonneg.2 (rk_mono q.le)) + mul_le_mul_of_nonneg_right top (rk_nonneg Y') + small.le

theorem Obey.of_nil (π : PrimeDivisors L ℕ) (o' : t'.All (On Sᶜ).Mem) (h : ∀ (ι : Type) [Finite ι], Obey S (nil : Tilt (L.Sub ι)) t')
    (o : t.All fun Z => Bdl Z ∧ On S Z) : Obey S t t' := by
  suffices ∀ (μ : Type) [Finite μ] (f : _ → L.Sub μ), t.All (fun Z => Bdl (f Z) ∧ On S (f Z)) → Obey S (t.map f) t' from t.map_id ▸ this ι _ o
  clear o
  induction t with
  | nil => exact fun μ _ _ _ => h μ
  | cons c A t ih =>
    intro μ _ f ⟨⟨a, b⟩, o⟩
    refine .cons π (t.all_map.2 (o.imp fun _ => And.right)) o' a b c ?_
    rw [t.map_map]; exact ih _ _ (o.imp fun Z ⟨_, _⟩ => by unfold lift; constructor <;> in_class)

theorem Obey.nil : Obey S (nil : Tilt (L.Sub ι)) (nil : Tilt (L.Sub κ)) := .of_le ⟨⟩ ⟨⟩ fun D E _ _ _ _ a b x' x y' y p q => by
  simpa [HarderNarasimhanLattice.Le, SlopesLe, Tilt.deg, Tilt.tens] using (World.slopes_tens D E x' x y' y p.1 p.2 q.1 q.2 p.le q.le).2 a b

end Tilt

theorem c4_of_primes (π : PrimeDivisors L ℕ) : C4 L := c4_of_dense (P := Bdl) (fun _ _ => Degrees.dense) Invariant.bdl_perm fun _ _ _ _ D E _ _ _ o o' => by
  simpa using Tilt.Obey.of_nil π (o'.imp fun _ => And.right) (fun _ _ => .symm (.of_nil π ⟨⟩ (fun _ _ => .nil) o')) o
    D E (On _).bot (On _).top (On _).bot (On _).top whole whole

end GaussianFoundations.Splitting
