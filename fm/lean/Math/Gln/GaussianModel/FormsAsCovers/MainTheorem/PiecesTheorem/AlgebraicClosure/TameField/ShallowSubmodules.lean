import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSubmodules.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TowerOfCovers

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels FormsAsCovers.Summit.Prime Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open FormsAsCovers.Tuples.Stable (box)
open Ground.Cell (limit)

variable {B : Ground} {J ι : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {V : Tuple A} {C α δ ε η γ : ℝ} {n₀ : ℕ}

def IsDeterminedOnCellForOperators (t : V.Test C) (c : B.Cell 𝒮) (a : ι → Op A.L) (n₀ : ℕ) (η α δ : ℝ) : Prop :=
  ∀ n ≤ n₀, ∀ (X Y : Fin n ⊕ Fin n → A.L.Sub Unit) (R m), δ ≤ m → Matches (fun i _ => a i) (η * m) X Y R →
    (∀ l, V.IsSub (X l) ∧ V.IsSub (Y l) ∧ X l ≤ Y l ∧ ∃ Z, On B.sitesᶜ Z ∧ Y l ≤ Z ∧ rk Z ≤ m) → ∑ l, (rk (Y l) - rk (X l)) ≤ 2 * m →
    ∑ l, irregularity V.d (X l) (Y l) ≤ 2 * η * m →
    ∑ l, t.on c (c.emb A (X (.inr l))) (c.emb A (Y (.inr l))) ≤ ∑ l, t.on c (c.emb A (X (.inl l))) (c.emb A (Y (.inl l))) + α * m

theorem _root_.FormsAsCovers.Summit.Prime.Decide.isStableOnCell_of_splitsAt_of_within {N : Type} {V : N → Tuple A} {t : ∀ n, (V n).Test C} {a : N → ι → Op A.L} {n r} (h : Decide A V (t · |>.t) a η α n₀ {n} r false)
    (mem : ∀ i, a n i ∈ (V n).ops) (s : B.SplitsAt 𝒮) (pos : 0 < δ) (big : 1 ≤ r * δ) {c : B.Cell 𝒮} (within : c.Within r) : IsDeterminedOnCellForOperators (t n) c (a n) n₀ η α δ := by
  intro k few X Y R m le rel good size reg
  have based {κ : Type} [Finite κ] (X : A.L.Sub κ) : ∃ T, T.Countable ∧ c.based T (c.emb A X) := c.based_emb 𝒮.map_id X
  have far {Z : A.L.Sub Unit} : On B.sitesᶜ Z → c.Off B.sites (c.emb A Z) := fun ⟨S, out, s, fix⟩ => by
    obtain ⟨T, t, X, x, e⟩ := based Z
    obtain ⟨g, f, d⟩ := exists_away s B.countable t (Set.subset_compl_iff_disjoint_right.1 out)
    exact ⟨_, t.image g, d, _, x.copy g, by rw [← fix g f, c.emb_perm, ← e]; exact Maass.ultralimit_perm ..⟩
  replace rel := rel.map (c.emb A)
  simp only [← Tuple.op_eq (mem _)] at rel
  refine h.limit (fun _ => n) c (fun _ => id) (fun _ => 𝒮.map_id) rel (by simpa) (by simp) ⟨within, by nlinarith, trivial⟩ (pos.trans_le le) (based R) (fun l => ?_)
    (by simpa only [Emb.rk_eq] using size) ((Finset.sum_congr rfl fun _ _ => Tuple.irregularity_emb (c := c) ..).trans_le reg)
  obtain ⟨x, y, l, Z, o, top, rank⟩ := good l
  exact ⟨x.isLimit (c := c) s, y.isLimit (c := c) s, (c.emb A).mono l, _, _, far (Class.bot _), far o, (c.emb A).mono top, by simp, by simpa using rank⟩

variable {E : Frame V} {a : ι → Op A.L} {mem : ∀ i, a i ∈ V.ops ∧ Lies B.sites (a i)} {Y : E.L.Sub Unit}

theorem isModuleOn_iff {T} : IsModuleOn (E.withLetters a mem) T Y ↔ V.IsSubOn T (E.j Y) :=
  ⟨fun h => ⟨h.1, h.2, E.j.on h.lies, fun a m l => E.up_val m ▸ (h.3 _ ⟨E.val_mem m, E.lies_val m l⟩).up E.j⟩, fun h => ⟨h.1, h.2, fun x m => keeps_up_iff.1 <|
    keeps_generated _ h.1 (h.2.mono_left Set.subset_union_left) h.lies (Set.forall_mem_image.2 fun b m g f l => by
      rw [← (up E.j).lies_iff] at l
      rw [map_smul, E.up_val m] at l ⊢; exact h.keeps _ (V.copy f m) l) x m⟩⟩

theorem isModule_iff : IsModule (E.withLetters a mem) Y ↔ V.IsSub (E.j Y) := exists_congr fun _ => isModuleOn_iff

@[simp] theorem rise_withLetters : rise (E.withLetters a mem) Y = E.excess (E.j Y) :=
  have e i : rk (img (E.val (E.row i)) Y) = rk (img (E.row i) (E.j Y)) := by rw [← E.j.rk_eq, ← img_up, E.up_val (E.row_mem i).1]
  congrArg₂ (· - E.l * ·) (e _) (e _)

theorem IsDeterminedOnCellForOperators.isSteady {t : V.Test C} {c} (h : IsDeterminedOnCellForOperators t c a n₀ η α δ) (s : B.SplitsAt 𝒮) (C0 : 0 ≤ C) (α0 : 0 ≤ α) (ε0 : 0 ≤ ε) (top : V.irr ⊤ ≤ η) :
    IsSteady (E.withLetters a mem) (E.val V.d) (fun Y => ε * t.val c (E.j Y)) n₀ η (ε * (α + C * η)) δ := by
  refine ⟨fun {T X Z} x o reg => ?_, fun {n X X' Z Z' R} few mono mono' z z' x x' o o' big e reg reg' rel => ?_⟩
  · have := (t.val_spectator c s (isModuleOn_iff.1 x) (E.j.on o)).2
    have pos := rk_nonneg Z
    rw [Emb.rk_eq, V.err_eq, Frame.irr_eq] at this
    grw [mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg ε0, Hom.map_inf, this, sup_le reg top, ← α0, zero_add, mul_assoc ε]
  have irr X Y : irregularity V.d (E.j X) (E.j Y) = irregularity (E.val V.d) X Y :=
    (congrArg (irregularity · _ _) (E.up_val V.d_mem).symm).trans (irregularity_map E.j.toEmb ..)
  have sub {X : ℕ → E.L.Sub Unit} {Z} (x : ∀ l, IsModule (E.withLetters a mem) (X l) ∧ X l ≤ Z) l := isModule_iff.1 (x l).1
  have size {X : ℕ → E.L.Sub Unit} {Z} (l : X n ≤ Z) : ∑ l : Fin n, (rk (E.j (X (l + 1))) - rk (E.j (X l))) ≤ rk Z := by
    simp only [Emb.rk_eq, ← Finset.sum_range fun l => rk (X (l + 1)) - rk (X l), Finset.sum_range_sub (rk <| X ·)]
    linarith [rk_mono l, rk_nonneg (X 0)]
  replace rel := rel.map E.j.toEmb
  have prod (X Y : Fin n → A.L.Sub Unit) : box (Sum.elim X Y) = (box X).prod (box Y) := by ext; simp
  have key := h n few (Sum.elim (E.j <| X ·) (E.j <| X' ·)) (Sum.elim (fun l => E.j (X (l + 1))) fun l => E.j (X' (l + 1))) _ _ big
    ⟨prod .. ▸ rel.low, prod .. ▸ rel.high, rel.total, rel.onto, rel.injective, rel.single, fun i => E.up_val (mem i).1 ▸ rel.commutes i⟩
    (Sum.rec (fun l => ⟨sub x _, sub x _, E.j.mono (mono (by omega)), _, E.j.on o, E.j.mono (x _).2, by simp⟩)
      fun l => ⟨sub x' _, sub x' _, E.j.mono (mono' (by omega)), _, E.j.on o', E.j.mono (x' _).2, by simp [e]⟩)
    (by rw [Fintype.sum_sum_type, two_mul]; exact add_le_add (size (x n).2) (e ▸ size (x' n).2))
    (by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, irr]; rw [Finset.sum_range] at reg reg'; linarith)
  have lo := (t.on_chain (fun l => (sub x l).isLimit (c := c) s) (fun _ _ l => (c.emb A).mono (E.j.mono (mono l))) n).1
  have hi := (t.on_chain (fun l => (sub x' l).isLimit (c := c) s) (fun _ _ l => (c.emb A).mono (E.j.mono (mono' l))) n).2
  simp only [Tuple.irregularity_emb, irr] at hi
  grw [reg'] at hi
  simp only [Finset.sum_range, Sum.elim_inl, Sum.elim_inr, z, z', Lax.map_bot] at lo hi key
  simp only [Tuple.Test.val]
  linear_combination ε * (lo + hi + key)

variable {K : Lin} [Tensor K] [Complete K] [Products K] (E) (i : SitedFieldEmbedding E.L K) (j : SitedFieldEmbedding K A.L) (square : j.comp i = E.j)

abbrev widen : Frame V :=
  have e x : up j (up i x) = up E.j x := Op.graph_inj.1 (by simp [← square])
  ⟨⟨K⟩, j, (up i <| E.val ·), fun m => (e _).trans (E.up_val m), E.row, fun b => (E.row_mem b).imp_right (.imp_right fun h => by rw [← map_mul, h]), E.l, E.l_mem⟩

variable {E}

theorem pure_widen (C0 : 0 ≤ C) (h : ∀ Y, V.IsSub (E.j Y) → -γ ≤ E.excess (E.j Y) ∧ V.irr (E.j Y) ≤ C * (E.excess (E.j Y) + γ)) (Y) :
    letI F := widen E i j square
    F.IsWild Y → -γ ≤ F.growth Y ∧ irregularity (F.val V.d) ⊥ Y ≤ C * (F.growth Y + γ) := by
  intro y
  obtain ⟨T, y⟩ := (isWild_iff (j := .id K)).1 y
  have le : E.mod.ring ≤ (widen E i j square).mod.ring.comap (up i).toRingHom := Subring.closure_le.2 <| Set.union_subset
    (Set.forall_mem_image.2 fun _ => (widen E i j square).val_mem) fun _ l => (widen E i j square).mod.mem_of_lies ((up i).lies_iff.2 l)
  rw [show (widen E i j square).growth Y = E.kron.tilt i Y from tilt_eq_rise (widen E i j square).kron (.id K)]
  have near ζ (p : 0 < ζ) : -γ ≤ E.kron.tilt i Y + ζ ∧ irregularity (up i (E.val V.d)) ⊥ Y ≤ C * (E.kron.tilt i Y + γ) + (C + 1) * ζ := by
    obtain ⟨_, H⟩ := exists_shallow Empty p
    obtain ⟨X, x, -, r, irr⟩ := H (j := i) (M := E.kron) ⟨T, y.1, y.2, y.lies, fun a m => y.keeps _ ⟨le m.1, (up i).lies_iff.2 m.2⟩⟩
    obtain ⟨a, b⟩ := h X (isModule_iff.1 x)
    rw [rise_withLetters] at r; rw [Frame.irr_eq] at b
    exact ⟨by linarith, by linear_combination irr _ (E.val_mem V.d_mem) (E.lies_val V.d_mem V.d_lies) + b + C * r⟩
  exact ⟨le_of_forall_pos_le_add (near · · |>.1), le_of_forall_pos_le_add fun ε p =>
    let ⟨ζ, q, l⟩ := exists_pos_mul_lt p (C + 1); (near ζ q).2.trans (by linarith)⟩

variable (E) in
abbrev Decided (a : ι → Op A.L) (mem : ∀ i, a i ∈ V.ops ∧ Lies B.sites (a i)) (R : Set (Op E.L)) (c : ℕ) (θ γ ζ δ : ℝ) : Prop :=
  ∀ U P, IsModuleOn (E.withLetters a mem) U P → Reduces (E.withLetters a mem) (E.val V.d) R c θ γ ζ δ U P

theorem Decided.inequalities {R depth θ γ₀ ζ} (h : Decided E a mem R depth θ γ₀ ζ δ) (one : 1 ≤ C) (ζ0 : 0 < ζ) (ζε : ζ ≤ C * ε) (small : C * ε ≤ γ₀)
    (top : E.excess ⊤ ≤ γ₀) (good : ∀ Y, V.IsSub (E.j Y) → IsShallow R depth ζ Y →
      -(C * ε) ≤ E.excess (E.j Y) - ζ ∧ V.irr (E.j Y) + ζ ≤ C * (E.excess (E.j Y) - ζ + C * ε)) :
    (∀ Y, V.IsSub (E.j Y) → -(C * ε) ≤ E.excess (E.j Y) ∧ V.irr (E.j Y) ≤ C * (E.excess (E.j Y) + C * ε)) ∧
    ∀ {t : V.Test C} {c η α β}, B.SplitsAt 𝒮 → V.irr ⊤ ≤ η → (4 * C + 1) * θ ≤ η → IsDeterminedOnCellForOperators t c a ⌈θ / γ₀⌉₊ η α δ → 0 ≤ η → 0 ≤ α → 0 ≤ β →
      (∀ Y, V.IsSub (E.j Y) → IsShallow R depth ζ Y → 0 ≤ E.excess (E.j Y) + ε * (t.val c (E.j Y) + β)) →
      ∀ Y, V.IsSub (E.j Y) → 0 ≤ E.excess (E.j Y) + ε * (t.val c (E.j Y) + β + 3 * (α + C * η)) + ζ := by
  have C0 : 0 ≤ C := by linarith
  have ε0 := (pos_of_mul_pos_right (ζ0.trans_le ζε) C0).le
  obtain ⟨all, third⟩ := Closed.inequalities h (E.lies_val V.d_mem V.d_lies) ((up E.j).injective (by simp [E.up_val V.d_mem, V.d_sq])) C0 ζ0 ζε small
    (by simpa using top) (by simpa only [isModule_iff, rise_withLetters, Frame.irr_eq] using good)
  refine ⟨by simpa only [isModule_iff, rise_withLetters, Frame.irr_eq] using all, fun {t c η α β} s whole le robust η0 α0 β0 low Y y => ?_⟩
  simp only [isModule_iff, rise_withLetters] at third
  linear_combination third (β := ε * β) le (robust.isSteady s C0 α0 ε0 whole) (by positivity) (fun Y y s => by linear_combination low Y y s) Y y
    (by linear_combination ε * ((abs_le.1 (t.abs_val c s y)).1 + rk_le_one (E.j Y) + one))

end FormsAsCovers.Summit.Closed
