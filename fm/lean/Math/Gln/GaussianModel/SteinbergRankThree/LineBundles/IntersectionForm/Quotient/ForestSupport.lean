import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.LatticeSums
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TwistedModule

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Filter Function MeasureTheory
open scoped NNReal FinsetFamily

section

variable {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V] [LinearOrder ι] {q : ι → Module.End R V} {M N : Finset ι → Submodule R V}

variable (q M) in
private def Acyclic : Prop := KosExact q M ∧ ∀ x : Finset ι → V, (∀ S, x S ∈ M S) → ∀ S, kos q x S ∈ M S

private theorem Acyclic.sup (c : ∀ a b, Commute (q a) (q b)) (h : Acyclic q M) (k : Acyclic q N) (i : Acyclic q (M ⊓ N)) : Acyclic q (M ⊔ N) := by
  have split {x : Finset ι → V} (m : ∀ S, x S ∈ (M ⊔ N) S) : ∃ a b, (∀ S, a S ∈ M S) ∧ (∀ S, b S ∈ N S) ∧ x = (a + b : Finset ι → V) := by
    choose a u b v e using fun S => Submodule.mem_sup.1 (m S)
    exact ⟨a, b, u, v, (funext e).symm⟩
  refine ⟨fun x m z => ?_, fun x m S => ?_⟩ <;> obtain ⟨a, b, u, v, rfl⟩ := split m
  · rw [kos_add, add_eq_zero_iff_eq_neg] at z
    obtain ⟨y, m, e⟩ := i.1 _ (fun S => ⟨h.2 a u S, z ▸ (N S).neg_mem (k.2 b v S)⟩) (kos_kos c a)
    obtain ⟨a', u, f⟩ := h.1 (a - y) (fun S => sub_mem (u S) (m S).1) (by simp [kos_sub, e])
    obtain ⟨b', v, g⟩ := k.1 (b + y) (fun S => add_mem (v S) (m S).2) (by simp [kos_add, e, z])
    exact ⟨a' + b', fun S => Submodule.add_mem_sup (u S) (v S), by simp [kos_add, f, g]⟩
  · rw [kos_add]; exact Submodule.add_mem_sup (h.2 a u S) (k.2 b v S)

end

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A B I κ α : Type} [Fintype A] [Fintype B] [Fintype I]
  [DecidableEq A] [DecidableEq I] [DecidableEq κ] {D : ThickGraphForest σ A κ} {w : A → ℝ} {E : Finset κ}

variable (D B E) in
def ThickGraphForest.tube : Set (Tr A B × Pt A B) := ⋂ e ∈ E, graphTube (.x B (D.parent e)) (.x B (D.child e)) (support (D.ψ e))

namespace ThickGraphForest.Wide

variable (h : D.Wide w) (L : Label K (Pt A B) (ProductGroup A B) (Tr A B)) {δ : Tr A B → Pt A B → ℝ} {x y : twists σ (Pt A B) (ProductGroup A B) (Tr A B)}
include h

private theorem closed {F : (α → Submodule (UnitBallSubring₆ K) L.Fun) → Prop} (b : F ⊥) (s : ∀ {M N}, F M → F N → F (M ⊓ N) → F (M ⊔ N)) {x : α → _}
    (o : ∀ S, F fun n => D.forestLattices L w {S} (x n)) (𝔉) : F fun n => D.forestLattices L w 𝔉 (x n) := by
  induction 𝔉 using sums_induction with
  | empty => exact b
  | single S => exact o S
  | union _ _ a b c => simp only [← h.testLattices_inf] at c; simp only [ThickGraphForest.forestLattices, Finset.sup_union]; exact s a b c

private theorem inf_eq (v : IsVertical (ProductGroup A B) δ) (o : 0 ≤ δ) (e : y.1 = x.1 * (1, (-vert (ProductGroup A B) δ).weight 1)) (𝔉 t) :
    D.forestLattices L w {∅} (y * t) ⊓ D.forestLattices L w 𝔉 (x * t) = D.forestLattices L w 𝔉 (y * t) := by
  obtain ⟨n, l⟩ := v.exists_le
  have f (j ρ) : Bundles.twistLattice L j ρ (y * t) = L.lat (j * (x * t).1.1) ((-vert (ProductGroup A B) δ).weight 1 * (ρ * (x * t).1.2)) := by
    simp only [Bundles.twistLattice, Submonoid.coe_mul, e, Prod.fst_mul, Prod.snd_mul, mul_one]; congr 1; ac_rfl
  have k : deep n (D.forestLattices L w 𝔉 (x * t)) ≤ D.forestLattices L w 𝔉 (y * t) := by
    simp only [ThickGraphForest.forestLattices, Finset.sup_apply, Finset.sup_eq_iSup, deep, Submodule.map_iSup, f]
    refine iSup₂_mono fun S _ s m => ?_
    obtain ⟨c, u, s, k, rfl⟩ := mem_deep.1 m
    refine Label.lat_mono ?_ (Label.lat_congr (L := L) (.refl _) ((akin_bulk _).mul (.refl _)) ▸ Label.smul_mem_lat k u)
    filter_upwards [eventually_exponent_nat_mul n 1] with i e g z
    rw [mul_one] at e; refine mul_le_mul_left ?_ _
    simp only [neg_neg, e, exponent_eq_zero_of_nonpos (neg_nonpos.2 n.cast_nonneg), pow_zero, one_mul, pow_mul, Line.weight]
    gcongr; rw [inv_pow, ← NNReal.rpow_natCast, ← NNReal.rpow_neg]
    exact NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le (by simpa [v] using le_of_abs_le (l g z))
  refine le_antisymm (fun s m => h.saturated L 𝔉 _ (-n) ⟨deep_mono le_rfl k (by simpa using m.2), m.1⟩) (le_inf ?_ ?_)
  · exact (inf_eq_left.1 ((h.testLattices_inf L 𝔉 {∅}).trans (by simp))) _
  · simp only [ThickGraphForest.forestLattices, Finset.sup_apply, f]
    exact Finset.sup_mono_fun fun S _ => Label.lat_mono (.of_forall fun i g z => mul_le_of_le_one_left' (pow_le_one' (v.ω_neg_le o g z) _))

theorem lattices_le_sup_image_singleton (v : IsVertical (ProductGroup A B) δ) (o : 0 ≤ δ) (z : ∀ p ∈ D.tube B E, δ p.1 p.2 = 0) (e : y.1 = x.1 * (1, (-vert (ProductGroup A B) δ).weight 1)) :
    D.forestLattices L w {∅} x ≤ D.forestLattices L w {∅} y ⊔ D.forestLattices L w (E.image ({·})) x := by
  obtain ⟨_, ⟨⟨W, rfl⟩, -⟩, l⟩ := ZerosIn.lat_le_sup (σ := σ) (fun e : E => (D.isEdge e).zerosIn (Map.tame_x B (D.parent e)) (Map.tame_x B (D.child e)))
    v o (fun p m => z p (Set.mem_iInter₂.2 fun e k => m ⟨e, k⟩)) L
  let t := W.nef_line.twist (σ := σ) 1
  let q c := (W.sect c).scalar L.toCuts 1
  have c (a b) : Commute (q a) (q b) := Sect.commute _ _ one_pos one_pos
  have g (S) (x : twists σ (Pt A B) (ProductGroup A B) (Tr A B)) := ((h S).isGood B).mul (twists.isFair_of_mem_twists x)
  have up {S x s} (c) (m : s ∈ D.forestLattices L w {S} x) : q c s ∈ D.forestLattices L w {S} (x * t) := by
    simp only [ThickGraphForest.forestLattices, Finset.sup_singleton] at m ⊢
    simpa only [W.line_sect, mul_assoc] using! ((W.sect c).raises L one_pos).lat (g S x).near m
  have sup {M N} := Acyclic.sup (M := M) (N := N) fun a b => (c a b).map (restrictScalarsIntegral K L.Fun)
  have ex (x) := h.closed L (F := Acyclic fun c => restrictScalarsIntegral K _ (q c)) (x := fun S => x * t ^ S.card)
    ⟨fun x m z => ⟨x, m, z.trans (funext m).symm⟩, fun x m => by simp [kos, show ∀ S, x S = 0 from m]⟩ sup fun S => ⟨by
      simpa only [ThickGraphForest.forestLattices, Finset.sup_singleton, mul_assoc] using! W.exact_pow L (g S x) one_pos,
      fun x m T => sum_mem fun c k => zsmul_mem (by
        dsimp only; rw [← Finset.card_erase_add_one k, pow_succ, ← mul_assoc]; exact up c (m _)) _⟩
  have inf (S : Finset (Fin W.m)) (𝔉) := h.inf_eq L v o e 𝔉 (t ^ S.card)
  intro s m
  have := (ex x {∅}).1.mem (x := s) (sup (ex y {∅}) (ex x (E.image ({·}))) (by simpa only [Pi.inf_def, inf] using ex y (E.image ({·})))).1
    (fun S _ m => sup_le ((inf S _).ge.trans inf_le_right) (inf_eq_left.1 ((h.testLattices_inf L _ {∅}).trans (by simp)) _) m)
    (fun a b => (c a b).map (restrictScalarsIntegral K L.Fun)) (by simpa using m) fun c => ?_
  · simpa using this
  simp only [Pi.sup_apply, Finset.card_singleton, pow_one]
  refine (?_ : D.forestLattices L w {∅} (x * t) ≤ _) (up c m)
  simp only [ThickGraphForest.forestLattices, Finset.sup_singleton, Finset.sup_image, Finset.sup_apply, comp, Bundles.twistLattice, Submonoid.coe_mul, e, Prod.fst_mul, Prod.snd_mul,
    mul_one, ← mul_assoc]
  refine (l _ _ (g ∅ x)).trans (sup_le_sup (by rw [mul_right_comm _ (W.line.weight 1)]; rfl) (iSup_le fun e => Finset.le_sup_of_le e.2
    (Label.lat_mono (.of_forall fun i g z => le_of_eq ?_))))
  change _ * D.edge e i g.x z.x = _
  simp only [Pi.mul_apply, Sheaf.weight_apply, ThickGraphForest.mono, Finset.prod_empty, Finset.prod_singleton, mul_one, t, Line.Nef.twist]; ring

end ThickGraphForest.Wide

theorem Twist.Stage.Row.misses {τ : Twist K} [τ.Sound] {Z : τ.Stage I} (R : Z.Row A) (h : D.Wide w) {δ : (weights I).Vert} (o : 0 ≤ δ)
    (z : ∀ p ∈ D.tube (I × Fin 2) E, δ.1 (R.toOver.map.base p.1) (R.toOver.map.leaf p.2) = 0) : (R.sum h {∅}).Misses (R.sum h (E.image ({·}))) δ := by
  obtain ⟨F, f⟩ := Sound.exact R.toOver.setup
  have k (𝔉) := R.auxElement_mem₂ h 𝔉 f
  refine ⟨0, fun a b e => ?_⟩
  have v := R.toOver.map.isVertical δ.2
  have r : ((R.toOver.map.nef a.2.1).twist (σ := σ) 1).1 = ((R.toOver.map.nef b.2.1).twist 1).1 * (1, (-R.toOver.map.line (vert _ δ.1)).weight 1) := by
    have : a.1.1.1 = b.1.1.1 + -vert _ δ.1 := by rw [← show b.1.1.1 - a.1.1.1 = vert _ δ.1 from congr(($e).1.1)]; abel
    simp only [Line.Nef.twist, this, map_add, map_neg, Line.add_cocycle, Line.add_weight, Prod.mk_mul_mk]; congr 2; ext; simp
  rw [R.toOver.map.line_vert δ.2] at r
  rw [zero_add, zero_add, sum_obj, sum_obj, sum_obj, pencilDegrees, pencilDegrees, show a.1.2 = b.1.2 from (sub_eq_zero.1 congr(($e).2)).symm]
  have l : R.raw D w {∅} b τ.margin ≤ R.raw D w {∅} a τ.margin ⊔ R.raw D w (E.image ({·})) b τ.margin :=
    h.lattices_le_sup_image_singleton R.pi v (fun _ _ => o _ _) z (by rw [Submonoid.coe_mul, Submonoid.coe_mul, r, mul_right_comm])
  have i : R.raw D w {∅} a ⊓ R.raw D w (E.image ({·})) b = R.raw D w (E.image ({·})) a := funext fun _ => h.inf_eq R.pi v (fun _ _ => o _ _) r _ _
  exact (Setup.twist_mono _ l).trans (f.twist_sup _ (k _ a) (k _ b) (i ▸ k _ a))

end SteinbergRankThree.Bundles
