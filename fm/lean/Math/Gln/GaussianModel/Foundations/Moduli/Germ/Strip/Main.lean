import Gln.GaussianModel.Foundations.Moduli.Germ.Strip.Diagonal
import Gln.GaussianModel.Foundations.Moduli.Germ.Strip.Cells

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Strip
open Set Filter Topology
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {ε : ℝ}

theorem excess_sub_excess_le_inf {R G P Z : α} (r : R ≤ P ⊔ Z) (g : Z ≤ G) : exc R Z - exc R G ≤ exc (G ⊓ P) Z := by
  have := RankLattice.isModular (α := α)
  have h₁ := excess_triangle₄ R (G ⊓ P ⊔ Z) Z
  have h₂ := excess_sup_le₂ (G ⊓ P) Z Z
  have h₃ := excess_inf_le₂ R G (P ⊔ Z)
  rw [excess_self₃] at h₂; rw [excess_eq_zero₂.2 r, ← inf_sup_assoc_of_le _ g] at h₃; linarith

theorem exists_thickness (hε : 0 < ε) : ∃ η > 0, ∀ p ∈ Icc 0 ε⁻¹ ×ˢ Icc 0 ε⁻¹,
    area (p.1 - p.2) - ε < area (p.1 - η ^ 2 * (1 + η)) - waste ε η * (area p.1 - area (p.1 - p.2)) ∧
    waste ε η * (area p.1 * (1 + η * (1 + η)) - (area (p.1 - η) - area (p.1 - η - p.2))) < area (p.1 - p.2) + ε := by
  refine Eventually.exists_gt ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => .and ?_ ?_) <;>
    exact ContinuousAt.eventually_lt (by (try unfold waste); fun_prop) (by (try unfold waste); fun_prop) (by simpa [waste])

variable [CompleteSpace α] {N t c η Δ κ : ℝ} {lies : Set (Fin 4) → α → Prop} {e : Fin 4 → Fin 4 → ℝ → α} {V V' : Slabs α}
  {S : Finset (ℝ × ℝ)} {τ : ℕ → ℕ → ℝ × ℝ}

variable (N e) in
def AreSlabs (a b : Fin 4) (V : Slabs α) : Prop := ∀ i ∈ Finset.range V.n, V.w + i * V.δ + V.δ ≤ N ∧
  V.zero i = order N e a b (V.w + i * V.δ + V.δ) ∧ V.s (V.w + i * V.δ) = order N e a b (V.w + i * V.δ)

variable (N t η Δ κ e V V' S τ) in
structure Cover : Prop where
  left : AreSlabs N e 3 0 V
  right : AreSlabs N e 2 1 V'
  pos : 0 < V.δ
  pos' : 0 < V'.δ
  unit : 0 < V.unit * V'.unit
  ρ : V.ρ * V'.ρ = (24 * N ^ 4)⁻¹
  card : S.card * (η * Δ / (24 * N ^ 4)) ≤ κ * (V.unit * V'.unit)
  bounds : ∀ v ∈ S, v.1 + v.2 + η + Δ ≤ N ∧ t ≤ v.1 ∧ t ≤ v.2
  mem : ∀ i ∈ Finset.range V.n, ∀ j ∈ Finset.range V'.n, τ i j ∈ S
  tile : ∀ i ∈ Finset.range V.n, ∀ j ∈ Finset.range V'.n, Tile η Δ (τ i j) (V.w + i * V.δ) V.δ (V'.w + j * V'.δ) V'.δ

variable (N η Δ e V V' τ) in
def gradedGraph (c : ℝ) (i j : ℕ) : α := cell N e (V.w + i * V.δ) V.δ (V'.w + j * V'.δ) V'.δ (graph N e (τ i j).1 (τ i j).2 η Δ c)

theorem gradedGraph_anti : Antitone (gradedGraph N η Δ e V V' τ) := fun _ _ l _ _ => by
  unfold gradedGraph cell graded; exact sup_le_sup_right (inf_le_inf_right _ (graph_anti l)) _

namespace Cover
variable (h : Cover N t η Δ κ e V V' S τ)
include h

theorem scale {B : ℝ} (b : 0 ≤ B) : S.card * (B * η * Δ / (24 * N ^ 4)) ≤ κ * B * (V.unit * V'.unit) := by linear_combination B * h.card

variable (F : IsFamily N lies e) (pos : 0 < N) (hη : 0 < η) (hΔ : 0 ≤ Δ) (ht : 0 ≤ t) (hc : 0 ≤ c)
include F pos hη hΔ ht hc

theorem upper {q} (hq : q = id ∨ q = ![0, 1, 1, 0]) :
    V.excess V' (gradedGraph N η Δ e V V' τ c) (fun i j => plus (fun a => V.induce i (tree e q 3 a)) (fun a => V'.induce j (tree e q 2 a)) t) ≤
      κ * (area t * (1 + Δ / η) - (area (t - η) - area (t - η - c))) := by
  have T := isTree F pos q (by obtain rfl | rfl := hq <;> decide)
  have strip v m := graph_excess F pos hη.le hΔ (h.bounds v m).1 ht (h.bounds v m).2.1 (h.bounds v m).2.2 hc hq
  rw [show area t * (η + Δ) - _ = (area t * (1 + Δ / η) - (area (t - η) - area (t - η - c))) * η by field_simp] at strip
  refine (div_le_iff₀ h.unit).2 (((Finset.sum_le_sum fun i a => Finset.sum_le_sum fun j b => excess_mono₃ le_rfl ?_).trans
    (sum_cell (N := N) (e := e) h.pos h.pos' h.mem strip)).trans (h.scale ?_))
  · obtain ⟨a₁, a₂, a₃⟩ := h.left i a; obtain ⟨b₁, b₂, b₃⟩ := h.right j b
    simp only [Slabs.induce, a₂, a₃, b₂, b₃]
    refine cell_le F pos h.pos.le h.pos'.le a₁ b₁ hq (by clear * -; coords) 3 2 fun x m x₃ x₂ ⟨_, _⟩ ⟨_, _⟩ => ?_
    have m : t ≤ x 3 + x 2 := m.resolve_right (by linarith [(h.tile i a j b).2.2.2])
    exact ⟨min (x 3) t, ⟨le_min x₃ ht, min_le_right ..⟩, T.anti 3 (min_le_left ..), T.anti 2 (by clear * - m x₂; grind)⟩
  · linarith [area_mono (sub_le_self t hη.le), area_nonneg (t - η - c), mul_nonneg (area_nonneg t) (div_nonneg hΔ hη.le)]

theorem lower (y : V.y = e 0 0) (y' : V'.y = e 1 1) : area (t - Δ) - κ * (area t - area (t - c)) ≤
    V.excess V' (fun i j => gradedGraph N η Δ e V V' τ c i j ⊓ plus (V.A i) (V'.A j) t) ⊥ := by
  have sum := (sum_cell (N := N) (e := e) h.pos h.pos' h.mem fun v m =>
    excess_strip_graph_le F pos hη.le hΔ (h.bounds v m).1 ht (h.bounds v m).2.1 (h.bounds v m).2.2 hc).trans (h.scale (sub_nonneg.2 (area_mono (sub_le_self t hc))))
  refine (le_div_iff₀ h.unit).2 (le_trans (le_of_eq ?_)
    ((sub_le_sub_left sum (∑ _ ∈ .range V.n, ∑ _ ∈ .range V'.n, area (t - Δ) * V.δ * V'.δ / (24 * N ^ 4))).trans ?_)) <;> clear sum
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Slabs.unit]
    linear_combination area (t - Δ) * V.n * V.δ * V'.n * V'.δ * h.ρ
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i a => Finset.sum_le_sum fun j b => ?_
  obtain ⟨a₁, a₂, a₃⟩ := h.left i a; obtain ⟨b₁, b₂, b₃⟩ := h.right j b
  obtain ⟨t₁, t₂, t₃, t₄⟩ := h.tile i a j b; obtain ⟨-, t₅, t₆⟩ := h.bounds _ (h.mem i a j b)
  unfold Slabs.A; simp only [Slabs.induce, a₂, a₃, b₂, b₃, Pi.bot_apply, bot_sup_eq]
  have u : IsUpperSet (stripRegion (τ i j).1 (τ i j).2 η ∩ {p | (τ i j).1 + (τ i j).2 + η + Δ - t ≤ p 0 + p 1}) := by clear * -; coords
  refine (sub_le_sub_right (le_cell F pos h.pos.le h.pos'.le a₁ b₁ u (by linarith) (by linarith) fun x _ _ _ => ?_) _).trans
    (excess_sub_excess_le_inf (cell_le F pos h.pos.le h.pos'.le a₁ b₁ (.inl rfl) u 0 1 fun x m x₃ _ ⟨_, _⟩ ⟨_, _⟩ => ?_) le_sup_right)
  · refine ⟨⟨?_, ?_, ?_⟩, mem_ofPred.2 ?_⟩ <;> linarith
  · rw [y, y']; refine ⟨x 3, ⟨x₃, ?_⟩, F.anti le_rfl ?_, F.anti le_rfl ?_⟩ <;> linarith [m.2.out]

end Cover

theorem areSlabs (F : IsFamily N lies e) (pos : 0 < N) {a b} (σ : IsSum (e a a) (e b b) V.s) (w : 0 ≤ V.w) (p : 0 < V.δ) (l : V.w + V.n * V.δ ≤ N) :
    AreSlabs N e a b V := fun i m => by
  have : (i : ℝ) + 1 ≤ V.n := by exact_mod_cast Finset.mem_range.1 m
  have := mul_le_mul_of_nonneg_right this p.le
  have := mul_nonneg i.cast_nonneg p.le
  refine ⟨?_, sum_eq F pos σ ?_ ?_, sum_eq F pos σ ?_ ?_⟩ <;> linarith

instance : Strips := by
  refine ⟨fun {ε} hε => ?_⟩
  obtain ⟨η, hη, small⟩ := exists_thickness hε
  obtain ⟨J, far, fine⟩ := exists_ge_ge (ε⁻¹ + η) (η ^ 3 / 2)⁻¹
  have thin {I : Cuts} (h : I.Beyond J ε) {r} (p : 0 < r) (l : r⁻¹ ≤ J) : I.δ ≤ r := by
    simpa [inv_mul_le_iff₀ p] using (mul_le_mul_of_nonneg_right l h.pos.le).trans h.fine
  have facts {I : Cuts} (h : I.Beyond J ε) : 0 < I.δ ∧ (0 : ℝ) < I.n ∧ I.δ ≤ ε ∧ ε⁻¹ ≤ I.w :=
    ⟨h.pos, pos_of_mul_pos_left (hε.trans_le h.long) h.pos.le, thin h hε (by linarith), by linarith [h.far]⟩
  refine ⟨J, fun I I' h h' => ?_⟩
  obtain ⟨S, card, beyond, tile⟩ := exists_tiling h h' hε hη (by linarith [thin h (by positivity) fine, thin h' (by positivity) fine])
  choose! τ mem tile using tile
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (I.w + I.n * I.δ), eventually_ge_atTop (I'.w + I'.n * I'.δ),
    S.eventually_all.2 fun v _ => eventually_ge_atTop (v.1 + v.2 + η + η ^ 2 * (1 + η))] with N pos l l' top
  intro α _ _ _ _ lies e s s' F σ σ'
  obtain ⟨p, n, d, w⟩ := facts h; obtain ⟨p', n', d', w'⟩ := facts h'
  let V : Slabs α := ⟨I, (4 * N ^ 2)⁻¹, e 3 3, e 0 0, e 3 0, s⟩
  let V' : Slabs α := ⟨I', (6 * N ^ 2)⁻¹, e 2 2, e 1 1, e 2 1, s'⟩
  refine ⟨?_, ?_, gradedGraph N η (η ^ 2 * (1 + η)) e V V' τ, gradedGraph_anti, fun t ht c hc => ?_⟩
  · rw [show 4 * N ^ 2 = side N 3 * side N 0 by simp [side]; ring]; exact near F pos (by decide) σ p d w n l
  · rw [show 6 * N ^ 2 = side N 2 * side N 1 by simp [side]; ring]; exact near F pos (by decide) σ' p' d' w' n' l'
  obtain ⟨lower, upper⟩ := small (t, c) ⟨ht, hc⟩
  dsimp only at lower upper; rw [← area]
  have C : Cover N t η (η ^ 2 * (1 + η)) (waste ε η) e V V' S τ :=
    ⟨areSlabs (V := V) F pos σ ((inv_pos.2 hε).le.trans w) p l, areSlabs (V := V') F pos σ' ((inv_pos.2 hε).le.trans w') p' l', p, p',
      by simp only [Slabs.unit, V, V']; positivity, by simp only [V, V']; ring, by simp only [Slabs.unit, V, V']; linear_combination card / (24 * N ^ 4),
      fun v m => ⟨top v m, by constructor <;> linarith only [beyond v m, ht.2, far]⟩, mem, tile⟩
  rw [show η * (1 + η) = η ^ 2 * (1 + η) / η by field_simp] at upper
  have straight q hq := (C.upper F pos hη (by positivity) ht.1 hc.1 (q := q) hq).trans upper.le
  have x := straight _ (.inl rfl); have m := straight _ (.inr rfl)
  simp only [tree, id, Matrix.cons_val] at x m
  unfold Slabs.X Slabs.M
  exact ⟨lower.le.trans (C.lower F pos hη (by positivity) ht.1 hc.1 rfl rfl), x, m⟩

end GaussianFoundations.Moduli.Germ.Strip
