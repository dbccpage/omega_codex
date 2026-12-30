import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Cutoffs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Defs

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Gens (all)
open scoped ENNReal Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔾 ℒ : Type} [Group 𝔾] [Preorder ℒ] [OrderBot ℒ]

variable (n 𝔾 ℒ) in
structure Cells where
  label : 𝔾 →* Label n
  cell : ℒ → Subgroup 𝔾
  anti : Antitone cell
  compact (l : ℒ) : IsCompact (label '' cell l)
  index : ℒ → ℕ
  index_bot : index ⊥ = 1
  cosets {l l' : ℒ} : l ≤ l' → ∃ (k : ℕ) (c : Fin (k + 1) → cell l), index l' = index l * (k + 1) ∧ ∀ g ∈ cell l, ∃! i, (c i).1⁻¹ * g ∈ cell l'
  conj (g : 𝔾) (l₀ : ℒ) : ∀ᶠ l in atTop, ∃ l' ≥ l₀, index l' = index l ∧ ∀ h, g⁻¹ * h * g ∈ cell l' ↔ h ∈ cell l
  E : Set (Label n)
  isCompact : IsCompact E
  comm {x : Label n} (g : 𝔾) : x ∈ E → Commute x (label g)
  inj {x x' : Label n} {g g' : 𝔾} : x ∈ E → x' ∈ E → label g * x = label g' * x' → g = g'

namespace Cells
variable (𝓒 : Cells n 𝔾 ℒ) (S : Square L n) {X X' : Set 𝔾} {U U' : Set (Label n)} {l l' : ℒ} {θ ε : ℝ}

def box (X : Set 𝔾) (U : Set (Label n)) : Set (Label n) := 𝓒.label '' X * (𝓒.E ∩ U)

abbrev set (l : ℒ) : Set (Label n) := 𝓒.box (𝓒.cell l) .univ

structure Action (H : Type) [Group H] where
  incl : H →* 𝔾
  dense (g : 𝔾) (l : ℒ) : ∃ h, g⁻¹ * incl h ∈ 𝓒.cell l
  act : H × H →* RingAut S.R
  respects (g : H × H) : S.space₂.Respects ⊥ (act g)
  copy (g : H × H) (γ : Laurent.Sym) (s : S.R) : act g (γ • s) = γ • act g s
  nearly (g : H × H) {A A' : Set (Label n)} {θ ε : ℝ} {f : S.R} : S.Nearly A θ ε f → (∀ h ∈ A', (𝓒.label (incl g.1))⁻¹ * h * 𝓒.label (incl g.2) ∈ A) →
    S.Nearly A' θ ε (act g f)

structure IsSmall (C : ℝ) : Prop where
  separated : ∀ A ⊆ 𝓒.set ⊥, ∀ A' ⊆ 𝓒.set ⊥, IsCompact A → IsCompact A' → Disjoint A A' → S.Separated 1 A A'
  nonneg : 0 ≤ C
  glues {l : ℒ} {k : ℕ} (c : Fin k → 𝓒.cell ⊥) : (∀ i j, (c i).1⁻¹ * c j ∈ 𝓒.cell l → i = j) → S.Glues 1 C fun i => 𝓒.box {h | (c i).1⁻¹ * h ∈ 𝓒.cell l} .univ

structure IsPiece (X : Set 𝔾) : Prop where
  subset : X ⊆ 𝓒.cell ⊥
  compact : IsCompact (𝓒.label '' X)
  compl : IsCompact (𝓒.label '' (𝓒.cell ⊥ \ X))

def shift (g : 𝔾 × 𝔾) (l : ℒ) : Set 𝔾 := {h | g.1⁻¹ * h * g.2 ∈ 𝓒.cell l}

section
omit [NeZero n]

theorem mem_box {h} : h ∈ 𝓒.box X U ↔ ∃ g ∈ X, ∃ x ∈ 𝓒.E ∩ U, 𝓒.label g * x = h := by simp only [box, Set.mem_mul, Set.exists_mem_image]
theorem box_mono (h : X ⊆ X') (k : U ⊆ U') : 𝓒.box X U ⊆ 𝓒.box X' U' := by unfold box; gcongr

theorem disjoint_box (h : Disjoint X X' ∨ Disjoint U U') : Disjoint (𝓒.box X U) (𝓒.box X' U') := Set.disjoint_left.2 fun _ a b => by
  obtain ⟨g, m, x, k, rfl⟩ := 𝓒.mem_box.1 a
  obtain ⟨g', m', x', k', e⟩ := 𝓒.mem_box.1 b
  obtain rfl := 𝓒.inj k'.1 k.1 e
  exact h.elim (·.ne_of_mem m m' rfl) (·.ne_of_mem k.2 k'.2 (mul_left_cancel e).symm)

theorem compact_shift (g l) : IsCompact (𝓒.label '' 𝓒.shift g l) := by
  convert (𝓒.compact l).image (f := (𝓒.label g.1 * · * 𝓒.label g.2⁻¹)) (by fun_prop)
  simp only [Set.image_image, ← map_mul]
  rw [← Set.image_image 𝓒.label (g.1 * · * g.2⁻¹), Set.image_eq_preimage_of_inverse (f := (g.1 * · * g.2⁻¹)) (g := (g.1⁻¹ * · * g.2))]
  exacts [rfl, fun _ => by group, fun _ => by group]

theorem compact_compl {ι : Type} [Finite ι] {Y : ι → Set 𝔾} (c : ∀ i, IsCompact (𝓒.label '' Y i)) (d : Pairwise fun i j => Disjoint (Y i) (Y j)) (i) :
    IsCompact (𝓒.label '' ((⋃ j, Y j) \ Y i)) := by
  rw [Set.iUnion_sdiff, Set.image_iUnion]
  exact isCompact_iUnion fun j => (eq_or_ne j i).elim (by simp [·]) fun n => (d n).sdiff_eq_left.symm ▸ c j

end

variable {𝓒 S} {C : ℝ}

theorem IsSmall.box (h : 𝓒.IsSmall S C) (sub : X ⊆ 𝓒.cell l) (a : IsCompact (𝓒.label '' X)) (b : IsCompact (𝓒.label '' (𝓒.cell l \ X))) (c : IsClosed U) (o : IsOpen U')
    (le : U ⊆ U') : S.Separated 1 (𝓒.box X U) (𝓒.set l \ 𝓒.box X U') := by
  have top {X} (U) (k : X ⊆ (𝓒.cell l : Set 𝔾)) : 𝓒.box X U ⊆ 𝓒.set ⊥ := 𝓒.box_mono (k.trans (𝓒.anti bot_le)) U.subset_univ
  refine (h.separated _ (top U sub) (𝓒.box (𝓒.cell l \ X) .univ ∪ 𝓒.box X U'ᶜ) (Set.union_subset (top _ Set.sdiff_subset) (top _ sub)) (a.mul (𝓒.isCompact.inter_right c))
    ((b.mul (𝓒.isCompact.inter_right isClosed_univ)).union (a.mul (𝓒.isCompact.diff o)))
    ((𝓒.disjoint_box (.inl Set.disjoint_sdiff_right)).union_right (𝓒.disjoint_box (.inr (Set.disjoint_compl_right_iff_subset.2 le))))).mono subset_rfl fun _ ⟨m, n⟩ => ?_
  obtain ⟨g, m, x, k, e⟩ := 𝓒.mem_box.1 m
  exact (em' (g ∈ X)).imp (fun h => 𝓒.mem_box.2 ⟨g, ⟨m, h⟩, x, k, e⟩) fun h => 𝓒.mem_box.2 ⟨g, h, x, ⟨k.1, fun u => n (𝓒.mem_box.2 ⟨g, h, x, ⟨k.1, u⟩, e⟩)⟩, e⟩

theorem IsSmall.partition (h : 𝓒.IsSmall S C) {k} {g : Fin (k + 1) → 𝔾 × 𝔾} (cover : ⋃ i, 𝓒.shift (g i) l' = 𝓒.cell l)
    (d : Pairwise fun i j => Disjoint (𝓒.shift (g i) l') (𝓒.shift (g j) l')) : ∃ E ≥ 0, ∃ σ χ, S.IsPartition (𝓒.set l) (fun i => 𝓒.box (𝓒.shift (g i) l') .univ) E σ χ :=
  exists_partition (by simp only [set, Cells.box, ← cover, Set.image_iUnion, Set.iUnion_mul]; rfl) fun i => h.box (cover ▸ Set.subset_iUnion (fun i => 𝓒.shift (g i) l') i)
    (𝓒.compact_shift ..) (cover ▸ 𝓒.compact_compl (fun _ => 𝓒.compact_shift ..) d i) isClosed_univ isOpen_univ subset_rfl

namespace Action
variable {H : Type} [Group H] (a : 𝓒.Action S H)

def levels : Levels H ℒ S.space₂ := ⟨fun l => (𝓒.cell l).comap a.incl, 𝓒.index, a.act, a.respects, S.one_mem, S.mul_mem⟩

theorem mem_cell {c} : c ∈ a.levels.cell l ↔ a.incl c ∈ 𝓒.cell l := .rfl

abbrev shift (g : H × H) : ℒ → Set 𝔾 := 𝓒.shift (a.incl g.1, a.incl g.2)

theorem cosets (le : l ≤ l') : ∃ (k : ℕ) (c : Fin (k + 1) → a.levels.cell l), 𝓒.index l' = 𝓒.index l * (k + 1) ∧ ∀ g ∈ 𝓒.cell l, ∃! i, (a.incl (c i))⁻¹ * g ∈ 𝓒.cell l' := by
  obtain ⟨k, c, index, h⟩ := 𝓒.cosets le
  choose c' near using fun i => a.dense (c i) l'
  refine ⟨k, fun i => ⟨c' i, a.mem_cell.2 (by simpa using (𝓒.cell l).mul_mem (c i).2 (𝓒.anti le (near i)))⟩, index, fun g m => (existsUnique_congr fun i => ?_).1 (h g m)⟩
  simpa [mul_assoc] using (𝓒.cell l').mul_mem_cancel_left (y := (a.incl (c' i))⁻¹ * g) (near i)

theorem exists_pieces (le : l ≤ l') (y : Bool) : ∃ (k : ℕ) (c : Fin (k + 1) → a.levels.cell l), 𝓒.index l' = 𝓒.index l * (k + 1) ∧
    ⋃ i, a.shift (onSide y (c i).1) l' = 𝓒.cell l ∧ Pairwise fun i j => Disjoint (a.shift (onSide y (c i).1) l') (a.shift (onSide y (c j).1) l') := by
  obtain ⟨k, c, index, h⟩ := a.cosets le
  have mem (i g) : g ∈ a.shift (onSide y (c i).1) l' ↔ (a.incl (c i))⁻¹ * cond y g g⁻¹ ∈ 𝓒.cell l' := by cases y <;> simp [Cells.shift, onSide, ← mul_inv_rev]
  have same (g : 𝔾) : cond y g g⁻¹ ∈ 𝓒.cell l ↔ g ∈ 𝓒.cell l := by cases y <;> simp
  have sub {i g} (m : (a.incl (c i))⁻¹ * g ∈ 𝓒.cell l') : g ∈ 𝓒.cell l := by simpa using (𝓒.cell l).mul_mem (a.mem_cell.1 (c i).2) (𝓒.anti le m)
  refine ⟨k, c, index, ?_⟩
  simp only [Set.ext_iff, Set.mem_iUnion, Set.disjoint_left, mem]
  exact ⟨fun g => ⟨fun ⟨_, m⟩ => (same g).1 (sub m), fun m => (h _ ((same g).2 m)).exists⟩, fun i j n g a b => n ((h _ (sub a)).unique a b)⟩

theorem move (g J s) : a.act g (QuaternionForms.move J s) = QuaternionForms.move J (a.act g s) := QuaternionForms.map_move J _ (a.copy g) s

theorem box (g : H × H) {f} (h : S.Nearly (𝓒.box X U) θ ε f) (sub : ∀ h ∈ X', (a.incl g.1)⁻¹ * h * a.incl g.2 ∈ X) : S.Nearly (𝓒.box X' U) θ ε (a.act g f) :=
  a.nearly g h fun _ m => let ⟨h, m, x, k, e⟩ := 𝓒.mem_box.1 m; 𝓒.mem_box.2 ⟨_, sub h m, x, k, by simp [← e, mul_assoc, (𝓒.comm (a.incl g.2) k.1).eq]⟩

theorem mem (g) {D s} (h : s ∈ S.sec D) : a.act g s ∈ S.sec D := (a.respects g).mem ⟨(D, s), h, rfl⟩

theorem stable (y) {c f} (m : a.incl c ∈ 𝓒.cell l) (h : S.Nearly (𝓒.box (𝓒.cell l) U) θ ε f) : S.Nearly (𝓒.box (𝓒.cell l) U) θ ε (a.act (onSide y c) f) :=
  a.box _ h fun _ k => by cases y <;> simp [onSide, mul_mem_cancel_left, mul_mem_cancel_right, m] <;> exact k

theorem map_rels (g l) : (S.rels (𝓒.set l)).map (a.act g) = S.rels (𝓒.box (a.shift g l) .univ) :=
  Set.Subset.antisymm (Set.image_subset_iff.2 fun _ h => ⟨a.mem g h.1, a.box g h.2 fun _ => id⟩) <| Gens.subset_map <| map_inv a.act g ▸
    Set.image_subset_iff.2 fun _ h => ⟨a.mem _ h.1, a.box _ h.2 fun _ k => by simpa [Cells.shift, mul_assoc] using k⟩

variable (pure : S.IsPure) (small : 𝓒.IsSmall S C)
include a pure small

theorem colength_le (l) {D} (large : (C, C) ≤ D) : 𝓒.index l * S.colength (𝓒.set l) D ≤ S.colength (𝓒.set ⊥) ((C, C) + D) := by
  obtain ⟨k, c, index, h⟩ := a.cosets (bot_le (a := l))
  have glue := small.glues (l := l) (fun i => ⟨a.incl (c i), (c i).2⟩) (fun i j m => (h _ (c j).2).unique m (by simp)) D large
  have θ := IsDenom.theta (S := S) (D := (C, C)) ⟨small.nonneg, small.nonneg⟩
  have ideal (A D) : S.ideal A 1 D = S.space₂.ideal S.Γ (S.rels A) D := (ideal_rels S.space₂ ..).symm
  have each (i) : S.G (S.im (S.theta (C, C)) D) (S.ideal (𝓒.box {h | (a.incl (c i))⁻¹ * h ∈ 𝓒.cell l} .univ) 1 ((C, C) + D)) = S.colength (𝓒.set l) D := by
    have := (a.respects ((c i).1, 1)).excess (𝔞 := {(0, 1)}) (Set.singleton_subset_iff.2 S.one_mem) (rels_subset (A := 𝓒.set l)) D
    rw [a.map_rels, show Gens.map (a.act ((c i).1, 1)) {(0, 1)} = {(0, 1)} by simp [Gens.map], ← colength, ← pure θ] at this
    simpa [Space₂.excess.eq_1 _ {((C, C), _)}, Space₂.ideal_singleton, shift, Cells.shift, ideal, im, colength] using this
  refine le_of_eq_of_le (b := S.G (.pi .univ fun _ => S.im (S.theta (C, C)) D) (.pi .univ fun i => S.ideal (𝓒.box {h | (a.incl (c i))⁻¹ * h ∈ 𝓒.cell l} .univ) 1 ((C, C) + D)))
    (by rw [S.G.pi]; simp only [each]; simp [index, 𝓒.index_bot]) ((S.G.triangle ..).trans ((add_le_add glue.le ?_).trans (zero_add _).le))
  rw [S.G.sup_self, S.G.map_left, colength_eq]
  exact S.G.anti_right fun _ m i _ => (ideal ..).ge (S.space₂.ideal_mono (rels_mono (𝓒.box_mono (fun _ m => by
    simpa using (𝓒.cell ⊥).mul_mem (a.mem_cell.1 (c i).2) (𝓒.anti bot_le m)) subset_rfl)) m)

theorem isRing (D) : a.levels.IsRing (fun l => S.rels (𝓒.set l)) D where
  subset _ := rels_subset
  mono _ _ le := rels_mono (𝓒.box_mono (𝓒.anti le) subset_rfl)
  stable y _ _ m := Set.image_subset_iff.2 fun _ h => ⟨a.mem _ h.1, a.stable y m h.2⟩
  split y _ _ le := by
    obtain ⟨k, c, index, cover, d⟩ := a.exists_pieces le y
    obtain ⟨_, -, _, _, p⟩ := small.partition cover d
    exact ⟨k, c, index, by simpa only [← a.map_rels, levels] using p.inf_eq_zero pure D⟩
  finite := ⟨_, fun l => (mul_le_mul_right (colength_eq.ge.trans (pure.mono _ le_sup_left)) _).trans <| (a.colength_le pure small l le_sup_right).trans
    (ENNReal.coe_toNNReal (colength_eq.trans_ne (Square.ne_top le_rfl))).ge⟩
  conj g l₀ := (𝓒.conj (a.incl g) l₀).mono fun l ⟨l', le, index, h⟩ => ⟨l', le, index, (a.map_rels ..).trans (by congr 2; exact Set.ext h)⟩

end Action
end Cells
end FormsAsCovers.Blur.Diagonal
