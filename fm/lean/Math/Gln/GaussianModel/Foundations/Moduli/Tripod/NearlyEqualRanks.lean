import Gln.GaussianModel.Foundations.Moduli.Tripod.PlaneConstruction
import Gln.GaussianModel.Foundations.Moduli.Tripod.SameLimit

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Lin.Sub Set Filter Topology Galois

namespace Term

@[simp] def deg : Term → ℝ
  | zero => 0
  | box p q => max p.1 q.1
  | sup σ τ | inf σ τ => max σ.deg τ.deg

@[simp] def size : Term → ℝ
  | zero | box _ _ => 2
  | sup σ τ | inf σ τ => σ.size + τ.size

@[simp] def swap : Term → Term
  | zero => zero
  | box p q => box q p
  | sup σ τ => σ.swap.sup τ.swap
  | inf σ τ => σ.swap.inf τ.swap

theorem size_nonneg (τ : Term) : 0 ≤ τ.size := by induction τ <;> simp only [size] <;> positivity

end Term

section
variable {α β : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Lattice β] [OrderBot β] [RankLattice β]

structure Injects (D : α → Prop) (φ : α → β) (z t : α) (u v e : ℝ) : Prop where
  pos : 0 < v
  bot : D z
  top : D t
  lat {X Y : α} : D X → D Y → D (X ⊔ Y) ∧ D (X ⊓ Y)
  mem {X : α} : D X → z ≤ X ∧ X ≤ t
  map_sup {X Y : α} : D X → D Y → φ (X ⊔ Y) = φ X ⊔ φ Y
  exc_le {X Y : α} : D X → D Y → exc (φ X) (φ Y) / v ≤ exc X Y / u
  le_top : exc t z / u - e ≤ exc (φ t) (φ z) / v

namespace Injects
variable {D : α → Prop} {φ : α → β} {z t X Y : α} {u v e : ℝ} (h : Injects D φ z t u v e)
include h

theorem nonneg : 0 ≤ e := by linarith [h.le_top, h.exc_le h.top h.bot]
theorem mono (x : D X) (y : D Y) (l : X ≤ Y) : φ X ≤ φ Y := by rw [← sup_eq_right, ← h.map_sup x y, sup_eq_right.2 l]

theorem sub_le_excess_div (x : D X) (y : D Y) : exc X Y / u - e ≤ exc (φ X) (φ Y) / v := by
  have s := (h.lat x y).1; have a := h.exc_le h.top s; have b := h.exc_le y h.bot; have c := h.le_top
  rw [excess_of_ge₂ (h.mem s).2, excess_of_ge₂ (h.mono s h.top (h.mem s).2), h.map_sup x y] at a
  rw [excess_of_ge₂ (h.mem y).1, excess_of_ge₂ (h.mono h.bot y (h.mem y).1)] at b
  rw [excess_of_ge₂ (h.mem h.top).1, excess_of_ge₂ (h.mono h.bot h.top (h.mem h.top).1)] at c
  unfold exc; linear_combination a + b + c

theorem dist_inf (x : D X) (y : D Y) : dist (φ (X ⊓ Y)) (φ X ⊓ φ Y) ≤ e * v := by
  have s := (h.lat x y).2; have a := h.exc_le x s; have b := h.sub_le_excess_div x y; have l := h.mono s x inf_le_left
  rw [excess_of_ge₂ l, excess_of_ge₂ inf_le_left] at a; rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at b
  rw [dist_of_le (le_inf l (h.mono s y inf_le_right)), ← div_le_iff₀ h.pos]; linear_combination a + b

theorem abs_excess_sub_le₃ (x : D X) {Y d} (l : dist (φ X) Y ≤ d * v) : |exc X z / u - exc Y (φ z) / v| ≤ d + e := by
  have a := (div_le_iff₀ h.pos).2 (show exc Y (φ z) - exc (φ X) (φ z) ≤ d * v by
    linarith [excess_triangle₄ Y (φ X) (φ z), excess_le_dist₂ Y (φ X), dist_comm Y (φ X)])
  have b := (div_le_iff₀ h.pos).2 (show exc (φ X) (φ z) - exc Y (φ z) ≤ d * v by linarith [excess_triangle₄ (φ X) Y (φ z), excess_le_dist₂ (φ X) Y])
  rw [sub_div] at a b; exact abs_le.2 ⟨by linarith [h.exc_le x h.bot, h.nonneg], by linarith [h.sub_le_excess_div x h.bot]⟩

theorem eval {g g'} {T : ℝ} (k : ∀ p q, p.1 ≤ T → q.1 ≤ T → D (g p q) ∧ dist (φ (g p q)) (g' p q) ≤ e * v) (τ : Term) (l : τ.deg ≤ T) :
    D (τ.eval z g) ∧ dist (φ (τ.eval z g)) (τ.eval (φ z) g') ≤ (τ.size - 1) * e * v := by
  have p := mul_nonneg h.nonneg h.pos.le
  induction τ <;> simp only [Term.deg, max_le_iff, Term.eval, Term.size] at l ⊢
  case zero => exact ⟨h.bot, by rw [dist_self]; linarith⟩
  case box => exact (k _ _ l.1 l.2).imp_right fun _ => by linarith
  case sup σ τ a b =>
    obtain ⟨x, a⟩ := a l.1; obtain ⟨y, b⟩ := b l.2
    exact ⟨(h.lat x y).1, by grw [h.map_sup x y, dist_sup_sup]; linarith⟩
  case inf σ τ a b =>
    obtain ⟨x, a⟩ := a l.1; obtain ⟨y, b⟩ := b l.2
    exact ⟨(h.lat x y).2, by grw [dist_triangle _ (φ (σ.eval z g) ⊓ φ (τ.eval z g)), h.dist_inf x y, dist_inf_inf]; linarith⟩

end Injects

theorem excess_sup_self₃ (a b : α) : exc (a ⊔ b) b = exc a b := by simp [exc]

end

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {U : Rough Ω κ} {V : Rough Ω ι} {W : Rough Ω μ}
  {S : Set Site} {T T' e e' q t ε : ℝ}

variable (U V) in
def ranks : Term → ℝ := U.rank (V.map (perm (Classical.epsilon fun g => U.Apart (V.map (perm g ·))) ·))

variable (U) in
def size (t : ℝ) : ℝ := exc (U.A t) U.zero / U.unit

section
variable (u : U.Valid) (v : V.Valid)
include u v

theorem ranks_eq {g} (a : U.Apart (V.map (perm g ·))) : ranks U V = U.rank (V.map (perm g ·)) := by
  have b := Classical.epsilon_spec (u.exists_apart v); unfold ranks; generalize Classical.epsilon (α := Equiv.Perm Site) _ = f at *
  obtain ⟨k, e, e'⟩ := a.exists_perm (g := 1) (g' := f * g⁻¹) (by simpa [perm_mul] using b) u (v.map fun _ _ => (perm g).mono)
  ext τ; rw [← Rough.rank_map U (V.map (perm g ·)) τ (perm k), e, e']; simp [perm_mul]

theorem ranks_map (j : SitedFieldEmbedding Ω Ω') : ranks (U.map (j ·)) (V.map (j ·)) = ranks U V := by
  obtain ⟨g, a⟩ := u.exists_apart v
  rw [ranks_eq u v a, ranks_eq (g := g) (u.map fun _ _ => j.mono) (v.map fun _ _ => j.mono) (by simpa using a.map j)]
  ext τ; simpa using Rough.rank_map U (V.map (perm g ·)) τ j.toEmb

theorem ranks_swap (τ : Term) : ranks V U τ.swap = ranks U V τ := by
  obtain ⟨g, a⟩ := u.exists_apart v
  rw [ranks_eq u v a, ranks_eq (g := g⁻¹) v u, ← Rough.rank_map _ _ _ (perm g)]
  · simp only [Rough.map_map, perm_perm_inv, Rough.map_id]; generalize V.map _ = W
    have n : W.null U = flip (U.null W) := by simp [Rough.null, sup_comm]
    have : W.eval U τ.swap = flip (U.eval W τ) := by unfold Rough.eval; clear a; induction τ <;> simp_all
    rw [Rough.rank, this, n, excess_flip₂, mul_comm]; rfl
  obtain ⟨S, o, o'⟩ := a.symm
  exact ⟨g ⁻¹' S, by simpa only [Rough.In, Rough.map, on_perm] using o, o'.map fun _ o => on_perm.2 (On.mono o fun _ => by simp)⟩

end

theorem close_of_ranks [ByRanks] (p : 0 < ε) : ∃ δ > 0, ∃ s : Finset Term, ∀ ⦃Ω Ω' : Lin⦄ [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω']
    ⦃ι κ ι' κ' : Type⦄ [Finite ι] [Finite κ] [Finite ι'] [Finite κ'] ⦃V : Rough Ω ι⦄ ⦃V' : Rough Ω κ⦄ ⦃W : Rough Ω' ι'⦄ ⦃W' : Rough Ω' κ'⦄,
    V.Close δ V' → W.Near δ → W'.Near δ → (∀ τ ∈ s, |ranks V V' τ - ranks W W' τ| ≤ δ) → W.Close ε W' := by
  obtain ⟨δ, d, s, H⟩ := ByRanks.out ε p
  refine ⟨δ, d, s, fun Ω Ω' _ _ _ _ ι κ ι' κ' _ _ _ _ V V' W W' h n n' r => ?_⟩
  obtain ⟨g, a⟩ := h.left.exists_apart h.right.toValid; obtain ⟨g', b⟩ := n.exists_apart n'.toValid
  rw [ranks_eq h.left.toValid h.right.toValid a, ranks_eq n.toValid n'.toValid b] at r
  exact Rough.close_perm_right.1 (H a b (by simpa) n (n'.map _) r)

variable (T e V W) in
def Like : Prop := ∀ ⦃κ : Type⦄ [Finite κ] ⦃U : Rough Ω κ⦄, U.Valid → ∀ τ : Term, τ.deg ≤ T →
  |ranks U V τ - ranks U W τ| ≤ e * (τ.size * size U τ.deg)

theorem Like.symm (h : Like V W T e) : Like W V T e := fun _ _ _ u τ l => abs_sub_comm (α := ℝ) .. ▸ h u τ l

theorem Like.trans (h : Like U V T e) (h' : Like V W T e') : Like U W T (e + e') := fun _ _ _ u τ l =>
  (abs_sub_le ..).trans ((add_le_add (h u τ l) (h' u τ l)).trans (add_mul ..).ge)

theorem Like.mono (h : Like V W T e) (l : T' ≤ T) (l' : e ≤ e') : Like V W T' e' := fun _ _ _ u τ k =>
  (h u τ (k.trans l)).trans (mul_le_mul_of_nonneg_right l' (mul_nonneg τ.size_nonneg (div_nonneg (by simp) u.unit_pos.le)))

structure Extends (S : Set Site) (P : Class Ω) (A : Ω.Sub ι) (Z : Ω.Sub μ) (q : ℝ) (ψ : Ω.Sub ι → Ω.Sub μ) (φ : Ω.Sub (κ × ι) → Ω.Sub (κ × μ)) : Prop where
  map_sup {X Y : Ω.Sub (κ × ι)} : P X → P Y → X ≤ A.right κ → φ (X ⊔ Y) = φ X ⊔ φ Y
  exc_le {X Y : Ω.Sub (κ × ι)} : P X → P Y → exc (φ X) (φ Y ⊔ Z.right κ) ≤ q * exc X Y
  map_tens {a : Ω.Sub ι} {b : Ω.Sub κ} : P a → On S a → a ≤ A → On Sᶜ b → φ (b.tens a) = b.tens (ψ a)

theorem like_of_map {P : Class Ω} (ψ : Ω.Sub ι → Ω.Sub μ) (c : S.Countable) (v : V.Valid) (w : W.Valid) (ov : V.In (On S)) (ow : W.In (On S))
    (pv : V.In P) (off : On Sᶜ ≤ P) (oψ : ∀ a, On S a → On S (ψ a)) (H : ∀ (κ : Type) [Finite κ], ∃ φ, Extends (κ := κ) S P (V.A T) W.zero q ψ φ)
    (unit : q * V.unit ≤ W.unit) (zero : ψ V.zero ≤ W.zero) (top : size V T - e ≤ exc (ψ (V.A T)) W.zero / W.unit)
    (step : ∀ p, p.1 ≤ T → dist (ψ (V.step p) ⊔ W.zero) (W.step p) ≤ e * W.unit) : Like V W T e := by
  intro κ _ U u τ l
  wlog ou : U.In (On Sᶜ) generalizing U
  · obtain ⟨R, r, o⟩ := u.exists_on; obtain ⟨g, d⟩ := Site.exists_disjoint r c
    have u' := u.map fun _ _ => (perm g).mono; have o' : (U.map (perm g ·)).In (On Sᶜ) := o.map fun _ o => On.compl (On.image o g) d
    have k {ι : Type} [Finite ι] {V : Rough Ω ι} (v : V.Valid) (o : V.In (On S)) : ranks U V τ = ranks (U.map (perm g ·)) V τ := by
      rw [← ranks_swap u v, ← ranks_swap u' v, ranks_eq v u ⟨S, o, o'⟩, ranks_eq (g := 1) v u' ⟨S, o, by simpa⟩]; simp
    rw [k v ov, k w ow]; simpa [size, Rough.map] using this u' o'
  rw [ranks_eq (g := 1) u v ⟨_, ou, by simpa⟩, ranks_eq (g := 1) u w ⟨_, ou, by simpa⟩]; simp only [perm_one, Rough.map_id]
  obtain ⟨φ, h⟩ := H κ; have pu := u.unit_pos; have pw := w.unit_pos; have p₀ := v.unit_pos
  have mul {ι : Type} [Finite ι] {a z : Ω.Sub ι} {b} (o : On Sᶜ b) (x : On S a) (y : On S z) :
      exc (b.tens a) (U.zero.left ι ⊔ z.right κ) = exc b U.zero * exc a z := excess_tensor_eq_mul o ou.1 (by simpa) (by simpa)
  have pA : P ((V.A T).right κ) := P.right (pv.2 T).1; have pn : P (U.null V) := P.sup (P.left (off ou.1)) (P.right pv.1)
  let Φ X := φ (X ⊓ (V.A T).right κ) ⊔ U.null W
  have bot : Φ (U.null V) = U.null W := sup_eq_right.2 <| by
    rw [Rough.null, sup_comm, sup_inf_assoc_of_le _ (right_mono (v.le_A T)), h.map_sup (P.right pv.1) (P.inf (P.left (off ou.1)) pA)
      (right_mono (v.le_A T)), ← tens, ← top_tens, h.map_tens pv.1 ov.1 (v.le_A T) (Class.top _), h.map_tens (pv.2 T).1 (ov.2 T).1 le_rfl ou.1, sup_comm]
    exact sup_le_sup inf_le_left (inf_le_right.trans (right_mono zero))
  have box {a b} (p : P a) (x : On S a) (l : a ≤ V.A T) (y : On Sᶜ b) : Φ (b.tens a ⊔ U.null V) = b.tens (ψ a) ⊔ U.null W := by
    have k : b.tens a ≤ (V.A T).right κ := inf_le_right.trans (right_mono l)
    unfold Φ at bot ⊢; rw [sup_inf_assoc_of_le _ k, h.map_sup (P.tens (off y) p) (P.inf pn pA) k, sup_assoc, bot, h.map_tens p x l y]
  let top' := (U.A τ.deg).tens (V.A T) ⊔ U.null V
  have I : Injects (fun X => P X ∧ U.null V ≤ X ∧ X ≤ top') Φ (U.null V) top' (U.unit * V.unit) (U.unit * W.unit) (e * size U τ.deg) := by
    refine ⟨by positivity, ⟨pn, le_rfl, le_sup_right⟩, ⟨P.sup (P.tens (off (ou.2 _).1) (pv.2 _).1) pn, le_sup_right, le_rfl⟩,
      fun x y => ⟨⟨P.sup x.1 y.1, le_sup_of_le_left x.2.1, sup_le x.2.2 y.2.2⟩, P.inf x.1 y.1, le_inf x.2.1 y.2.1, inf_le_of_left_le x.2.2⟩,
      And.right, fun {X Y} x y => ?_, fun {X Y} x y => ?_, ?_⟩
    · unfold Φ; rw [← sup_sup_distrib_right, ← h.map_sup (P.inf x.1 pA) (P.inf y.1 pA) inf_le_right, ← sup_inf_assoc_of_le _ inf_le_right]; congr 3
      have := sup_inf_assoc_of_le ((V.A T).right κ) x.2.1; have := x.2.2.trans (sup_le_sup_right inf_le_right _); have := y.2.1; order
    · have k (X Y) : exc (X ⊔ U.null W) (Y ⊔ U.null W) ≤ exc X (Y ⊔ W.zero.right κ) :=
        (excess_mono₃ le_rfl (by unfold Rough.null; clear * -; order)).trans (excess_sup_right_le ..)
      unfold Φ; grw [k, h.exc_le (P.inf x.1 pA) (P.inf y.1 pA), mul_le_mul_of_nonneg_right ((le_div_iff₀ p₀).2 unit) (exc_nonneg ..), excess_inf_right_le]
      field_simp; rfl
    rw [bot, box (pv.2 T).1 (ov.2 T).1 le_rfl (ou.2 _).1, excess_sup_self₃, excess_sup_self₃, Rough.null, Rough.null, mul (ou.2 _).1 (ov.2 _).1 ov.1,
      mul (ou.2 _).1 (oψ _ (ov.2 _).1) ow.1]
    have := mul_le_mul_of_nonneg_left top (div_nonneg (exc_nonneg (U.A τ.deg) U.zero) pu.le); unfold size at this ⊢; linear_combination this
  obtain ⟨x, d⟩ := I.eval (g := fun p q => (U.step p).tens (V.step q) ⊔ U.null V) (g' := fun p q => (U.step p).tens (W.step q) ⊔ U.null W)
    (fun p r a b => by
      have a : U.step p ≤ U.A τ.deg := inf_le_left.trans (inf_le_left.trans (u.mono a)); have s := step r (b.trans l)
      have b : V.step r ≤ V.A T := inf_le_left.trans (inf_le_left.trans (v.mono (b.trans l)))
      refine ⟨⟨P.sup (P.tens (off (ou.step p)) (pv.step r)) pn, le_sup_right, sup_le_sup_right (tens_mono a b) _⟩, ?_⟩
      have k {x y} (o : On S x) (o' : On S y) :
          exc ((U.step p).tens x ⊔ U.null W) ((U.step p).tens y ⊔ U.null W) = exc (U.step p) U.zero * exc (x ⊔ W.zero) (y ⊔ W.zero) := by
        have m := mul (ou.step p) (Class.sup _ o o') ow.1; have m' := mul (ou.step p) o' ow.1
        rw [tens_sup (On.indep_compl o (ou.step p)).symm (On.indep_compl o' (ou.step p)).symm] at m
        simp only [exc, ← sup_sup_distrib_right, Rough.null] at m m' ⊢; linarith
      rw [box (pv.step r) (ov.step r) b (ou.step p), dist_eq_excess_add_excess, k (oψ _ (ov.step r)) (ow.step r), k (ow.step r) (oψ _ (ov.step r)), ← mul_add,
        ← dist_eq_excess_add_excess, sup_eq_left (a := W.step r) |>.2 (le_inf (le_inf (w.le_A _) (w.zero_x _)) (w.zero_m _))]
      exact (mul_le_mul (excess_mono₃ a le_rfl) s dist_nonneg (by simp)).trans_eq (by unfold size; field_simp)) τ le_rfl
  have := I.abs_excess_sub_le₃ x d; rw [bot] at this; exact this.trans_eq (by ring)

end GaussianFoundations.Moduli.Tripod
