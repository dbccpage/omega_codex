import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Cutting
open Filter Topology Finset
variable {I : Type} {l : Filter I} {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι] {f g : I → ℝ}

scoped instance instIsModularLatticeForall {α : I → Type*} [∀ i, Lattice (α i)] [∀ i, IsModularLattice (α i)] : IsModularLattice (∀ i, α i) :=
  ⟨fun y _ h i => IsModularLattice.sup_inf_le_assoc_of_le (y i) (h i)⟩

def Small (l : Filter I) (f : I → ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in l, f i ≤ ε

theorem Small.mono (h : Small l f) (k : ∀ i, g i ≤ f i) : Small l g := fun ε p => (h ε p).mono fun i => (k i).trans
theorem Small.of {a : ℝ} (h : Tendsto f l (𝓝 a)) : Small l fun i => f i - a := fun _ p => (tendsto_sub_nhds_zero_iff.2 h).eventually_le_const p

theorem Small.add (h : Small l f) (k : Small l g) : Small l fun i => f i + g i := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i a b; linarith

theorem Small.le [l.NeBot] (h : Small l f) {a b : ℝ} (k : ∀ i, a ≤ b + f i) : a ≤ b :=
  le_of_forall_pos_le_add fun ε p => (h ε p).exists.elim fun i _ => by linarith [k i]

structure Scale (J : I → Type) where
  (weight shift : ∀ i, J i → ℝ)
  nonneg (i j) : 0 ≤ weight i j

namespace Scale
variable {J : I → Type} [∀ i, Fintype (J i)] (w : Scale J) (X Y : ∀ i, J i → L.Sub ι) (i : I)

def sum (f : J i → ℝ) : ℝ := ∑ j, w.weight i j * f j
protected def rk : ℝ := w.sum i fun j => rk (X i j)
protected def exc : ℝ := w.sum i fun j => exc (X i j) (Y i j)
protected def deg : ℝ := w.sum i fun j => w.shift i j * rk (X i j) - ht (X i j)
protected def h0 (t : ℝ) (i : I) : ℝ := w.sum i fun j => h0 (X i j) (Y i j) (w.shift i j + t)
protected def h1 (t : ℝ) (i : I) : ℝ := w.sum i fun j => h1 (X i j) (Y i j) (w.shift i j + t)

def Near (l : Filter I) (X Y : ∀ i, J i → L.Sub ι) : Prop := Tendsto (w.exc X Y) l (𝓝 0)

theorem sum_add (f g) : w.sum i f + w.sum i g = w.sum i fun j => f j + g j := by simp only [sum, mul_add, sum_add_distrib]
theorem sum_sub (f g) : w.sum i f - w.sum i g = w.sum i fun j => f j - g j := by simp only [sum, mul_sub, sum_sub_distrib]
theorem mul_sum (t f) : t * w.sum i f = w.sum i fun j => t * f j := by simp only [sum, Finset.mul_sum, mul_left_comm]
theorem sum_le {f g} (h : ∀ j, f j ≤ g j) : w.sum i f ≤ w.sum i g := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (w.nonneg i j)

macro "each_piece" j:ident : tactic => `(tactic| (
  simp only [Scale.rk, Scale.exc, Scale.deg, Scale.h0, Scale.h1, Scale.sum_add, Scale.sum_sub, Scale.mul_sum, Pi.inf_apply, Pi.sup_apply]
  refine Scale.sum_le _ _ fun $j => ?_))

protected theorem sequence_excess_nonneg : 0 ≤ w.exc X Y i := sum_nonneg fun j _ => mul_nonneg (w.nonneg i j) (exc_nonneg ..)
protected theorem sequence_excess_eq_rk_sub : w.exc X Y i = w.rk X i - w.rk (X ⊓ Y) i := by simp only [Scale.exc, Scale.rk, sum_sub, excess_eq_rank_sub_rank_inf₂, Pi.inf_apply]
theorem rk_modular : w.rk (X ⊔ Y) i + w.rk (X ⊓ Y) i = w.rk X i + w.rk Y i := by simp only [Scale.rk, sum_add, Pi.inf_apply, Pi.sup_apply, rk_sup_add_inf]
theorem rk_le : w.rk X i ≤ w.rk Y i + w.exc X Y i := by each_piece j; exact rk_le_rk_add_excess ..

variable {w X Y} {X' Y' S H₀ H₁ H₂ H₃ P₀ P₁ P₃ K K' : ∀ i, J i → L.Sub ι} {b C C' t : ℝ}

theorem Near.of_le (h : X ≤ Y) : w.Near l X Y := tendsto_const_nhds.congr fun i => by simp [Scale.exc, sum, excess_eq_zero₂.2 (h i _)]
@[refl] theorem Near.refl (X : ∀ i, J i → L.Sub ι) : w.Near l X X := .of_le le_rfl

theorem Near.of_two (h : w.Near l X Y) (k : w.Near l X' Y') (e : ∀ i j, exc (K i j) (K' i j) ≤ exc (X i j) (Y i j) + exc (X' i j) (Y' i j)) : w.Near l K K' :=
  squeeze_zero (w.sequence_excess_nonneg _ _) (fun i => by each_piece j; exact e i j) (add_zero (0 : ℝ) ▸ Tendsto.add h k)

theorem Near.trans (h : w.Near l X Y) (k : w.Near l Y S) : w.Near l X S := h.of_two k fun _ _ => excess_triangle₄ ..
theorem Near.inf (h : w.Near l X Y) (k : w.Near l X' Y') : w.Near l (X ⊓ X') (Y ⊓ Y') := h.of_two k fun _ _ => excess_inf_inf ..
theorem Near.sup (h : w.Near l X Y) (k : w.Near l X' Y') : w.Near l (X ⊔ X') (Y ⊔ Y') := h.of_two k fun _ _ => excess_sup_sup ..
theorem Near.mono (h : w.Near l X Y) (a : X' ≤ X) (b : Y ≤ Y') : w.Near l X' Y' := ((Near.of_le a).trans h).trans (.of_le b)
theorem Near.le_inf (h : w.Near l X Y) (k : w.Near l X Y') : w.Near l X (Y ⊓ Y') := (h.inf k).mono (by simp) le_rfl
theorem Near.sup_le (h : w.Near l X Y) (k : w.Near l X' Y) : w.Near l (X ⊔ X') Y := (h.sup k).mono le_rfl (by simp)
theorem Near.small (h : w.Near l X Y) (t : ℝ) : Small l fun i => t * w.exc X Y i := by simpa using Small.of (Tendsto.const_mul t h)

theorem Near.small_rk (h : w.Near l X Y) (k : w.Near l Y X) (t : ℝ) : Small l fun i => t * (w.rk X i - w.rk Y i) :=
  ((h.small t).add (k.small (-t))).mono fun i => by rw [w.sequence_excess_eq_rk_sub, w.sequence_excess_eq_rk_sub, inf_comm]; linarith

abbrev Bundles (X : ∀ i, J i → L.Sub ι) : Prop := ∀ i j, Bdl (X i j)

theorem Bundles.inf (h : Bundles X) (k : Bundles Y) : Bundles (X ⊓ Y) := fun i j => Bdl.inf (h i j) (k i j)
theorem Bundles.sup (h : Bundles X) (k : Bundles Y) : Bundles (X ⊔ Y) := fun i j => Bdl.sup (h i j) (k i j)

variable (w)

abbrev gain (b : ℝ) (X Y : ∀ i, J i → L.Sub ι) (i : I) : ℝ := w.deg Y i - w.deg X i + b * (w.rk Y i - w.rk X i)

theorem super (x : Bundles X) (y : Bundles Y) (i) : w.deg X i + w.deg Y i ≤ w.deg (X ⊔ Y) i + w.deg (X ⊓ Y) i := by
  each_piece j; linear_combination ht_sup_add_inf (x i j) (y i j) - w.shift i j * rk_sup_add_inf (X i j) (Y i j)

theorem gain_le (x : Bundles X) (y : Bundles Y) (y' : Bundles Y') (k : X ≤ Y) (k' : Y' ≤ Y) (e : Y' ⊓ X = X') (t i) : w.gain t X' Y' i ≤ w.h0 X Y t i := by
  subst e; unfold gain; each_piece j
  have q : IsSubbundlePair (Y' i j ⊓ X i j) (Y' i j) := ⟨y'.inf x i j, y' i j, inf_le_left⟩
  linarith [le_h0 q q.2 q.3 le_rfl (w.shift i j + t), h0_le_of_inf q ⟨x i j, y i j, k i j⟩ (k' i j) rfl (w.shift i j + t)]

theorem le_gain (x : Bundles X) (y : Bundles Y) (s : Bundles S) (k : X ≤ S) (k' : S ≤ Y) (t i) : w.gain t Y S i ≤ w.h1 X Y t i := by
  unfold gain; each_piece j
  linarith [le_h1 ⟨x i j, y i j, k.trans k' i j⟩ (s i j) (k i j) (k' i j) (w.shift i j + t)]

variable (l)

def Best (P₀ X P₃ : ∀ i, J i → L.Sub ι) : Prop := ∀ ε > 0, ∃ t u, ∀ᶠ i in l, w.h1 P₀ X t i ≤ ε ∧ w.h0 X P₃ u i ≤ ε

def Cuts (H₀ H₁ H₂ H₃ K K' : ∀ i, J i → L.Sub ι) (b C : ℝ) : Prop := ∀ X, Bundles X → X ≤ H₃ ⊓ K → w.Near l (H₁ ⊓ K) X → w.Near l X (X ⊓ K' ⊔ H₂) →
  Small l fun i => w.gain b (H₀ ⊓ K) X i - w.gain b (H₀ ⊓ K') (X ⊓ K') i - C

structure Embeds (H₀ H₃ P₀ P₃ : ∀ i, J i → L.Sub ι) : Prop where
  (h₀ : Bundles H₀) (h₃ : Bundles H₃) (p₀ : Bundles P₀) (p₃ : Bundles P₃)
  h_le : H₀ ≤ H₃
  p_le : P₀ ≤ P₃
  near : w.Near l H₀ P₀
  injective : w.Near l (H₃ ⊓ P₀) H₀
  h0 : Small l (w.h0 H₀ H₃ 0)
  h1 : Small l (w.h1 H₀ H₃ 0)
  values : Small l (w.h0 P₀ P₃ 0)
  above : Small l (w.h0 P₃ (P₃ ⊔ H₃) 0)

variable {w l}

theorem small_between (p₀ : Bundles P₀) (p₃ : Bundles P₃) (x : Bundles X) (y : Bundles Y) (s : Bundles S) (l₀ : P₀ ≤ X) (l₁ : X ≤ Y) (l₂ : Y ≤ P₃) (s₀ : P₀ ≤ S)
    (s₃ : S ≤ P₃) (bx : w.Best l P₀ X P₃) (bY : w.Best l P₀ Y P₃) (n : w.Near l X S) (n' : w.Near l S Y) (b) : Small l fun i => w.gain b X S i - w.h0 X Y b i := by
  intro ε p
  have q : 0 < ε / 4 := by positivity
  obtain ⟨t, _, a⟩ := bx _ q
  obtain ⟨_, u, a'⟩ := bY _ q
  filter_upwards [a, a', (n.le_inf (.refl X)).small_rk (.of_le inf_le_right) (t - b) _ q, ((Near.refl S).le_inf n').small_rk (.of_le inf_le_left) (b - u) _ q] with i a a' r r'
  have k₁ := w.le_gain p₀ x (s.inf x) (le_inf s₀ l₀) inf_le_right t i
  have k₂ := w.gain_le x y (s.inf y) l₁ inf_le_right (X' := S ⊓ X) (by order) b i
  have k₃ := w.gain_le y p₃ s l₂ s₃ rfl u i
  unfold gain at *; linarith [a.1, a'.2]

theorem cuts_of_weighted {R : ℝ} (rank : Tendsto (fun i => w.rk (H₁ ⊓ K) i - w.rk (H₀ ⊓ K) i - (w.rk (H₁ ⊓ K') i - w.rk (H₀ ⊓ K') i)) l (𝓝 R))
    (h : ∀ X, Bundles X → X ≤ H₃ ⊓ K → ∀ ε > 0, ∃ T ≥ |b|, ∀ᶠ i in l, w.gain (-T) (X ⊓ K') X i + (T - b) * (w.rk (X ⊓ H₁) i - w.rk (X ⊓ K' ⊓ H₁) i) +
      (b + T) * (w.rk (X ⊓ H₂) i - w.rk (X ⊓ K' ⊓ H₂) i) - w.gain T (H₀ ⊓ K') (H₀ ⊓ K) i ≤ C + (T - b) * R + ε) : w.Cuts l H₀ H₁ H₂ H₃ K K' b C := by
  intro X x le n n' ε p
  obtain ⟨T, big, h⟩ := h X x le _ (half_pos p)
  filter_upwards [h, (((n.small (T - b)).add (n'.small (b + T))).add (.of (rank.const_mul (b - T)))) _ (half_pos p)] with i h s
  have a : w.rk (H₁ ⊓ K) i - w.rk (H₁ ⊓ K') i ≤ w.exc (H₁ ⊓ K) X i + (w.rk (X ⊓ H₁) i - w.rk (X ⊓ K' ⊓ H₁) i) := by
    each_piece j; rw [excess_eq_rank_sub_rank_inf₂]
    linarith [rk_mono (show H₁ i j ⊓ K i j ⊓ X i j ≤ X i j ⊓ H₁ i j by order), rk_mono (show X i j ⊓ K' i j ⊓ H₁ i j ≤ H₁ i j ⊓ K' i j by order)]
  have a' : w.rk X i - w.rk (X ⊓ K') i ≤ w.exc X (X ⊓ K' ⊔ H₂) i + (w.rk (X ⊓ H₂) i - w.rk (X ⊓ K' ⊓ H₂) i) := by
    each_piece j; rw [exc, ← sup_assoc, sup_inf_self]
    linarith [rk_sup_add_inf (X i j) (H₂ i j), rk_sup_add_inf (X i j ⊓ K' i j) (H₂ i j)]
  obtain ⟨_, _⟩ := abs_le.1 big
  unfold gain at *
  linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ T - b by linarith), mul_le_mul_of_nonneg_left a' (show 0 ≤ b + T by linarith)]

namespace Embeds
variable (e : w.Embeds l H₀ H₃ P₀ P₃) (s : Bundles S) (s₀ : P₀ ≤ S) (s₃ : S ≤ P₃)
include e

theorem inf_near (n : w.Near l S (H₂ ⊔ P₀)) (l₀ : H₀ ≤ H₂) (l₃ : H₂ ≤ H₃) : w.Near l (S ⊓ H₃) H₂ :=
  (n.inf (.refl H₃)).trans (((Near.refl H₂).sup e.injective).mono (by rw [sup_inf_assoc_of_le _ l₃, inf_comm]) (sup_le le_rfl l₀))

include s s₀ s₃

theorem lift : Small l fun i => w.gain 0 P₀ S i - w.gain 0 H₀ (S ⊓ H₃) i := ((e.h1.add e.values).add e.above).mono fun i => by
  have k₁ := w.le_gain e.h₀ e.h₃ e.h₀ le_rfl e.h_le 0 i
  have k₂ := w.gain_le e.p₀ e.p₃ ((s.sup e.h₃).inf e.p₃) e.p_le inf_le_right (X' := P₀) (by order) 0 i
  have k₃ := w.gain_le e.p₃ (e.p₃.sup e.h₃) (s.sup e.h₃) le_sup_left (by order) rfl 0 i
  unfold gain at *; linarith [w.super s e.h₃ i]

theorem cut (c : w.Cuts l H₀ H₁ H₂ H₃ K K' b C) (k : H₃ ≤ K) (k' : Bundles K') (below : Small l (w.h1 (H₀ ⊓ K' ⊓ (P₀ ⊓ K')) (H₀ ⊓ K') 0))
    (l₀ : H₀ ≤ H₂) (l₁ : H₁ ≤ H₃) (l₂ : H₂ ≤ H₃) (n : w.Near l H₁ S) (n' : w.Near l S (H₂ ⊔ P₀)) :
    Small l fun i => w.gain b P₀ S i - w.gain b (P₀ ⊓ K') (S ⊓ H₃ ⊓ K' ⊔ P₀ ⊓ K') i - C := by
  have cut := c _ (s.inf e.h₃) (by order) ((n.le_inf (.of_le l₁)).mono inf_le_left le_rfl) ((e.inf_near n' l₀ l₂).mono le_rfl le_sup_right)
  have r₁ := (((Near.refl S).le_inf n').mono le_rfl (Y' := S ⊓ H₃ ⊔ P₀) (by grw [inf_sup_assoc_of_le _ s₀, l₂])).small_rk (.of_le (by order)) b
  have back := (Near.of_le e.h_le).le_inf e.near
  have r₂ := back.small_rk e.injective b
  have r₃ := (e.injective.inf (.refl K')).small_rk (back.inf (.refl K')) b
  refine ((((((cut.add r₁).add r₂).add r₃).add (e.lift s s₀ s₃)).add below).add e.h0).mono fun i => ?_
  have p' := e.p₀.inf k'
  have h' := e.h₀.inf k'
  have := e.h_le
  have m₁ := w.rk_modular (S ⊓ H₃) P₀ i
  have m₂ := w.rk_modular (S ⊓ H₃ ⊓ K') (P₀ ⊓ K') i
  have k₁ := w.super ((s.inf e.h₃).inf k') p' i
  have k₂ := w.gain_le e.h₀ e.h₃ ((e.h₃.inf e.p₀).inf k') e.h_le (by order) (X' := H₀ ⊓ K' ⊓ (P₀ ⊓ K')) (by order) 0 i
  have k₃ := w.le_gain (h'.inf p') h' (h'.inf p') le_rfl inf_le_left 0 i
  rw [show S ⊓ H₃ ⊓ P₀ = H₃ ⊓ P₀ by order] at m₁
  rw [show S ⊓ H₃ ⊓ K' ⊓ (P₀ ⊓ K') = H₃ ⊓ P₀ ⊓ K' by order] at m₂ k₁
  rw [inf_of_le_left (e.h_le.trans k)]; unfold gain at *
  linear_combination k₁ + k₂ + k₃ + b * m₁ - b * m₂

theorem cut_twice {K''} (c : w.Cuts l H₀ H₁ H₁ H₃ K K' 0 C) (c' : w.Cuts l H₀ H₂ H₂ H₃ K' K'' 0 C') (k : H₃ ≤ K) (k' : Bundles K') (l₁ : H₁ ≤ H₂) (l₂ : H₂ ≤ H₃)
    (n₁ : w.Near l H₁ S) (n₂ : w.Near l (H₂ ⊓ K') S) (n : w.Near l S (H₂ ⊓ K' ⊔ P₁)) (one : w.Near l (P₁ ⊓ H₃) H₁) :
    Small l fun i => w.gain 0 P₀ S i - w.gain 0 (H₀ ⊓ K'') (S ⊓ H₃ ⊓ K' ⊓ K'') i - (C + C') := by
  have up : w.Near l (S ⊓ H₃) (H₂ ⊓ K' ⊔ H₁) :=
    (n.inf (.refl H₃)).trans (((Near.refl _).sup one).mono (sup_inf_assoc_of_le _ (inf_le_of_left_le l₂)).le le_rfl)
  have low : w.Near l (H₂ ⊓ K') (S ⊓ H₃ ⊓ K') := (n₂.le_inf (.of_le (inf_le_of_left_le l₂))).le_inf (.of_le inf_le_right)
  have a := c _ (s.inf e.h₃) (by order) ((n₁.le_inf (.of_le (l₁.trans l₂))).mono inf_le_left le_rfl) (up.trans (low.sup (.refl _)))
  have a' := c' _ ((s.inf e.h₃).inf k') (by order) low (up.mono inf_le_left (by order))
  refine ((a.add a').add (e.lift s s₀ s₃)).mono fun i => ?_
  rw [inf_of_le_left (e.h_le.trans k)]; linarith

end Embeds
end Scale
end GaussianFoundations.Points.Construction.Flat.Cutting
