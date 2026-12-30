import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.WildSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.WildSubmoduleConjugate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.SauerLemma

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Maass
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open FormsAsCovers.Tuples.Stable (box mem_box)
open Ground.Cell (limit)

variable {B : Ground} {I J ι : Type} {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {R S T U : Set Site} {C γ e e' η α : ℝ}

namespace Ground

variable (B 𝒰) in
def HasPieces : Prop := ∀ ⦃c : B.Cell 𝒰⦄ ⦃T⦄ ⦃Z Z' : c.Sub⦄, T.Countable → c.IsSub T Z → c.IsSub T Z' → Z ≤ Z' → rk (limit Z) < rk (limit Z') → ∃ c', c.IsPiece T Z Z' c'

namespace Cell
variable {c c' : B.Cell 𝒰}

variable (c) in
def Off (R : Set Site) (Z : c.L.Sub Unit) : Prop := ∃ T, T.Countable ∧ Disjoint R T ∧ c.based T Z

theorem eventually_within (c : B.Cell 𝒰) : ∀ᶠ r in atTop, c.Within r := let ⟨k, o⟩ := c.covered
  Eventually.and ((eventually_ge_atTop (k : ℝ)).mono fun _ l => ⟨k, l, o⟩) <| let ⟨r, h⟩ := c.below; (eventually_ge_atTop r).mono fun _ l m a =>
  ⟨(h m a).1.trans (mul_le_mul_of_nonneg_right l (ge_of_tendsto' (B.tendsto_depth m _) fun _ => (B.depth_mem ..).1)),
    (h m a).2.trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (le_of_tendsto' (B.tendsto_depth m _) fun _ => (B.depth_mem ..).2.trans (Laurent.rank_le_one _))))⟩

theorem Off.mono {Z} (l : S ⊆ R) : c.Off R Z → c.Off S Z | ⟨T, k, d, b⟩ => ⟨T, k, d.mono_left l, b⟩

theorem Off.exists_piece (p : B.HasPieces 𝒰) {X X'} (l : X ≤ X') (lt : rk X < rk X') :
    c.Off R X → c.Off R X' → ∃ T Z Z' c', c.IsPiece T Z Z' c' ∧ Disjoint R T ∧ limit Z = X ∧ limit Z' = X'
  | ⟨T, k, d, Z, z, e⟩, ⟨U, k', d', Z', z', f⟩ =>
    have q : limit (Z ⊔ Z') = X' := (ultralimit_sup ..).trans ((congrArg₂ _ e f).trans (sup_eq_right.2 l))
    have z := z.mono (Set.subset_union_left (t := U))
    let ⟨c', h⟩ := p (k.union k') z (z.sup (z'.mono Set.subset_union_right)) le_sup_left (by rwa [e, q])
    ⟨_, _, _, c', h, d.union_right d', e, q⟩

variable (c c') in
def Embeds (p : B.seqs I → Prop := fun _ => True) : Prop := ∀ m, ∃ f : Op (c.Λ m).L →+* Op (c'.Λ m).L, ∀ a, p a → f (c.ρ m a) = c'.ρ m a

theorem Embeds.refl : c.Embeds c := fun _ => ⟨.id _, fun _ _ => rfl⟩

theorem isPiece_top (h : c.Embeds c') : c.IsPiece ∅ ⊥ ⊤ c' :=
  ⟨by simp, .bot, .top, bot_le, .of_forall fun m => let ⟨f, e⟩ := h m; ⟨f, fun a _ => e a trivial, by simp⟩⟩

theorem IsPiece.copy {Z Z'} (h : c.IsPiece T Z Z' c') (g : Laurent.Sym) : c.IsPiece (g '' T) (fun m => perm (spare g) (Z m)) (fun m => perm (spare g) (Z' m)) c' := by
  refine ⟨h.1.image g, h.2.copy g, h.3.copy g, fun m => (perm _).mono (h.le m), h.hom.mono fun m ⟨f, e, k⟩ => ⟨.mk' (fun x => spare g • f ((spare g)⁻¹ • x)) (by simp), fun a l => ?_, ?_⟩⟩
  · simpa [c.smul m g (a := Ground.copy g⁻¹ a) (smul_inv_smul ..).symm, c'.smul m g (a := Ground.copy g⁻¹ a) (smul_inv_smul ..).symm] using e _ (lies_copy l)
  have keeps {x} {X : (c.Λ m).L.Sub Unit} (h : Keeps x (perm (spare g) X)) : Keeps ((spare g)⁻¹ • x) X := by simpa [← img_smul, Keeps] using (perm (spare g)⁻¹).mono h
  intro x a b
  obtain ⟨r, mul⟩ := k _ (keeps a) (keeps b)
  rw [← (perm (spare g)).excess_hom_eq, ← img_smul] at r
  exact ⟨by simpa using r, fun y a b => by simp [smul_mul', mul _ (keeps a) (keeps b)]⟩

@[simp] theorem limit_bot : limit (⊥ : c.Sub) = ⊥ := ultralimit_bot ..
@[simp] theorem limit_top : limit (⊤ : c.Sub) = ⊤ := ultralimit_top₂ ..

structure Extends (c : B.Cell 𝒰) (R : Set Site) (f : B.Cell 𝒰 → ℝ) (e : ℝ) (F : c.L.Sub Unit → c.L.Sub Unit → ℝ) : Prop where
  short : ∃ D, IsShort (c.Off R) D F
  zero {Z} : c.Off R Z → F Z Z = 0
  add {X Y Z} : c.Off R X → c.Off R Y → c.Off R Z → X ≤ Y → Y ≤ Z → F X Z ≤ F X Y + F Y Z
  near {T Z Z' c'} : c.IsPiece T Z Z' c' → Disjoint R T → |F (limit Z) (limit Z') - (rk (limit Z') - rk (limit Z)) * f c'| ≤ e * (rk (limit Z') - rk (limit Z))

end Cell
end Ground

def IsConvex (f : B.Cell 𝒰 → ℝ) (e : ℝ) : Prop := ∃ R : Set Site, R.Countable ∧ ∀ c : B.Cell 𝒰, ∃ F, c.Extends R f e F

namespace IsConvex
variable {f f' : B.Cell 𝒰 → ℝ}

theorem zero : IsConvex (0 : B.Cell 𝒰 → ℝ) 0 := ⟨∅, by simp, fun _ => ⟨0, ⟨0, by simp [IsShort]⟩, by simp, by simp, by simp⟩⟩

theorem mono (l : e ≤ e') : IsConvex f e → IsConvex f e'
  | ⟨R, k, h⟩ => ⟨R, k, fun c => (h c).imp fun _ x => { x with
    near p d := (x.near p d).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono (ultralimit_mono₄ (.of_forall p.le))))) }⟩

theorem add {w : ℝ} (pos : 0 ≤ w) : IsConvex f e → IsConvex f' e' → IsConvex (f + w • f') (e + w * e')
  | ⟨R, k, h⟩, ⟨S, k', h'⟩ => ⟨_, k.union k', fun c => by
    obtain ⟨F, x⟩ := h c; obtain ⟨G, y⟩ := h' c
    have l {Z} := Ground.Cell.Off.mono (c := c) (Z := Z) (Set.subset_union_left (s := R) (t := S))
    have r {Z} := Ground.Cell.Off.mono (c := c) (Z := Z) (Set.subset_union_right (s := R) (t := S))
    obtain ⟨D, p⟩ := x.short; obtain ⟨E, q⟩ := y.short
    refine ⟨fun X Y => F X Y + w * G X Y, ⟨D + w * E, fun _ _ _ _ a b c d u v => by linear_combination p (l a) (l b) (l c) (l d) u v + w * q (r a) (r b) (r c) (r d) u v⟩,
      fun o => by simp [x.zero (l o), y.zero (r o)], fun a b c u v => ?_, fun p d => ?_⟩
    · linear_combination x.add (l a) (l b) (l c) u v + w * y.add (r a) (r b) (r c) u v
    obtain ⟨a, b⟩ := abs_le.1 (x.near p (Set.disjoint_union_left.1 d).1); obtain ⟨u, v⟩ := abs_le.1 (y.near p (Set.disjoint_union_left.1 d).2)
    simp only [abs_le, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination a + w * u, by linear_combination b + w * v⟩⟩

theorem le {c c' : B.Cell 𝒰} (same : c.Embeds c') : IsConvex f e → f c ≤ f c' + 2 * e
  | ⟨R, _, h⟩ => by
    obtain ⟨F, x⟩ := h c
    have a := x.near (c.isPiece_top same) (by simp); have b := x.near (c.isPiece_top .refl) (by simp)
    simp [abs_le] at a b; linarith [a.2, b.1]

end IsConvex

variable [Countable I] [Countable J] {A : B.Tame 𝒮} {V : Tuple A}

theorem Ground.Cell.IsSub.along [Finite ι] {c : B.Cell 𝒰} {X : c.Sub ι} (x : c.IsSub T X) {π} (h : 𝒰.map π = 𝒮) : (c.along π h).IsSub T X :=
  ⟨x.lies, fun m a o => x.keeps m (a := B.pull π a) (lies_pi.2 fun _ => lies_pi.1 o _)⟩

theorem Ground.Cell.IsPiece.along {c c' : B.Cell 𝒰} {Z Z'} (p : c.IsPiece T Z Z' c') {π} (h : 𝒰.map π = 𝒮) : (c.along π h).IsPiece T Z Z' (c'.along π h) :=
  ⟨p.1, p.2.along h, p.3.along h, p.le, p.hom.mono fun _ ⟨f, e, k⟩ => ⟨f, fun a o => e (B.pull π a) (lies_pi.2 fun _ => lies_pi.1 o _), k⟩⟩

theorem Ground.Cell.Off.along {c : B.Cell 𝒰} {Z π} (h : 𝒰.map π = 𝒮) : c.Off R Z → (c.along π h).Off R Z | ⟨T, k, d, X, x, e⟩ => ⟨T, k, d, X, x.along h, e⟩

theorem Ground.Cell.Off.isLimit {c : B.Cell 𝒮} {Z} : c.Off B.sites Z → V.IsLimit c Z | ⟨_, k, d, X, x, e⟩ => ⟨X, .value k d x, e⟩

theorem IsConvex.along {f : B.Cell 𝒮 → ℝ} {π} (h : 𝒰.map π = 𝒮) : IsConvex f e → IsConvex (fun c : B.Cell 𝒰 => f (c.along π h)) e
  | ⟨R, k, x⟩ => ⟨R, k, fun c => (x (c.along π h)).imp fun _ x =>
    ⟨x.short.imp fun _ k _ _ _ _ a b d e => k (a.along h) (b.along h) (d.along h) (e.along h),
      fun o => x.zero (o.along h), fun a b d => x.add (a.along h) (b.along h) (d.along h), fun p => x.near (p.along h)⟩⟩

variable (V) in
structure Frame extends Values where
  j : SitedFieldEmbedding L A.L
  val : Op A.L → Op L
  up_val {a} : a ∈ V.ops → up j (val a) = a
  row : Bool → Op A.L
  row_mem (i) : row i ∈ V.ops ∧ Lies B.rows (row i) ∧ val (row i) * val (row i) = val (row i)
  l : ℝ
  l_mem : l ∈ Set.Icc 0 4

namespace Frame
variable (F : Frame V)

theorem lies_val {a} (m : a ∈ V.ops) (l : Lies S a) : Lies S (F.val a) := (up F.j).lies_iff.1 (by rwa [F.up_val m])

def mod : Mod F.L := .of (B.countable.mono Set.subset_union_left) (F.val '' V.ops)

theorem val_mem {a} (m : a ∈ V.ops) : F.val a ∈ F.mod.ring := Subring.subset_closure (.inl ⟨a, m, rfl⟩)

def withLetters (a : ι → Op A.L) (h : ∀ i, a i ∈ V.ops ∧ Lies B.sites (a i)) : Kron F.L ι :=
  have own i : F.val (F.row i) ∈ own F.mod := ⟨F.val_mem (F.row_mem i).1, F.lies_val (F.row_mem i).1 (F.row_mem i).2.1⟩
  { F.mod with
    spare := B.shared, spare_countable := B.countable.mono Set.subset_union_right, disjoint := B.disjoint, l := F.l, l_mem := F.l_mem
    letter i := F.val (a i), letter_mem i := F.val_mem (h i).1, letter_lies i := F.lies_val (h i).1 (h i).2
    p := _, q := _, p_mem := own false, q_mem := own true, p_idem := (F.row_mem _).2.2, q_idem := (F.row_mem _).2.2 }

abbrev kron : Kron F.L Empty := F.withLetters nofun nofun

abbrev growth (Y : F.L.Sub Unit) : ℝ := F.kron.tilt (.id _) Y

abbrev IsWild (Y : F.L.Sub Unit) : Prop := F.kron.IsWild (.id _) Y

structure IsPure (C γ : ℝ) : Prop where
  closed : SeparablyClosed F.L
  const : ∀ u ∈ B.consts, ∃ x, A.ι (up F.j x) = UltraPower.mk 𝒮 fun _ => u
  top : F.growth ⊤ ≤ γ
  pure (Y) : F.IsWild Y → -γ ≤ F.growth Y ∧ irregularity (F.val V.d) ⊥ Y ≤ C * (F.growth Y + γ)

def tilt (c : B.Cell 𝒮) (X : c.L.Sub Unit) : ℝ := rk (img (c.lim A (F.row true)) X) - F.l * rk (img (c.lim A (F.row false)) X)

variable {F}

theorem IsWild.isSub {Y} : F.IsWild Y → V.IsSub (F.j Y)
  | ⟨T, k, d, o, h⟩ => ⟨T, k, d, F.j.on o, fun a m l => F.up_val m ▸ ((keeps_up (j := .id _)).1 (h _ ⟨F.val_mem m, F.lies_val m l⟩)).up F.j⟩

theorem irr_eq (Y) : V.irr (F.j Y) = irregularity (F.val V.d) ⊥ Y := by
  rw [← irregularity_map F.j.toEmb, Tuple.irr]; nth_rw 1 [← F.up_val V.d_mem]; simp; rfl

theorem keeps {c : B.Cell 𝒮} {P} (k : U.Countable) (d : Disjoint B.rows U) (sub : c.IsSub (B.rows ∪ U) P) (h : ∀ a ∈ V.ops, Lies Uᶜ a → ∀ m, Keeps (c.loc m (A.ι a)) (P m))
    {x} (m : x ∈ off F.mod.ring U) : Keeps (c.act A (up F.j x)) (limit P) := by
  have rows := B.countable.mono Set.subset_union_left
  obtain ⟨m, l⟩ := m
  suffices ∃ W : Set Site, W.Countable ∧ ∀ g : Laurent.Sym, (∀ s ∈ B.rows, g s = s) → Disjoint U (g '' W) → Keeps (c.act A (up F.j (g • x))) (limit P) by
    obtain ⟨W, w, h⟩ := this
    obtain ⟨S, out, s, l⟩ := l.exists_countable
    obtain ⟨g, f, d⟩ := exists_away (rows.union s) k w (d.union_left (Set.subset_compl_iff_disjoint_right.1 out))
    exact l.fixed (fun s m => f s (.inr m)) ▸ h g (fun s m => f s (.inl m)) d
  clear l
  have two {p q r : Laurent.Sym → Prop} (h : ∀ g, p g → q g → r g) : letI P (p : Laurent.Sym → Prop) := ∃ W : Set Site, W.Countable ∧ ∀ g : Laurent.Sym, (∀ s ∈ B.rows, g s = s) → Disjoint U (g '' W) → p g
      P p → P q → P r := fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, a.union b, fun g f d => by rw [Set.image_union, Set.disjoint_union_right] at d; exact h g (x g f d.1) (y g f d.2)⟩
  induction m using Subring.closure_induction with
  | mem x m =>
    obtain ⟨a, m, rfl⟩ | l := m
    · obtain ⟨W, -, w, l⟩ := (Nominal.lies a).exists_countable
      refine ⟨W, w, fun g f d => ?_⟩
      rw [map_smul, F.up_val m, (V.isLocal (V.copy f m)).act_eq]
      exact keeps_ultralimitOperator (h _ (V.copy f m) ((l.image g).mono d.subset_compl_left))
    obtain ⟨W, out, w, l⟩ := Lies.exists_countable l
    exact ⟨W, w, fun g f d => c.keeps_act (rows.union k) ⟨P, sub, rfl⟩ <| (up F.j).lies_iff.2 <| (l.image g).mono fun _ ⟨s, m, e⟩ n =>
      n.elim (fun n => out m (g.injective (e.trans (f _ n).symm) ▸ n)) fun n => Set.disjoint_left.1 d n ⟨s, m, e⟩⟩
  | zero => exact ⟨∅, by simp, fun _ _ _ => by simp [Keeps]⟩
  | one => exact ⟨∅, by simp, fun _ _ _ => by simp [Keeps]⟩
  | add x y _ _ a b => exact two (fun _ a b => by rw [smul_add, map_add, map_add]; exact keeps_iff.2 fun v m => add_mem (keeps_iff.1 a v m) (keeps_iff.1 b v m)) a b
  | neg x _ a => exact two (fun _ a _ => by rw [smul_neg, map_neg, map_neg]; exact keeps_iff.2 fun v m => neg_mem (keeps_iff.1 a v m)) a a
  | mul x y _ _ a b => exact two (fun _ a b => by simpa [smul_mul', Keeps, img_mul] using (img_mono b).trans a) a b

end Frame

variable (V) in
def Tuple.IsLift (c : B.Cell 𝒰) {π} (h : 𝒰.map π = 𝒮) (P : c.Sub) : Prop := c.HasCopies P ∧ ∃ U : Set Site, U.Countable ∧ Disjoint B.sites U ∧ c.IsSub (B.rows ∪ U) P ∧
  ∀ a ∈ V.ops, Lies Uᶜ a → ∀ m, Keeps ((c.along π h).loc m (A.ι a)) (P m)

theorem AreDeterminedTests.mono {N : Type} {V : N → Tuple A} {t : ∀ n, (V n).Test C} {η' α'} (r : AreDeterminedTests A t ι η α) (l : η' ≤ η) (l' : α ≤ α') : AreDeterminedTests A t ι η' α' := fun k s ρ =>
  (r k s ρ).imp fun _ r => ⟨r.1, fun n _ c π h X Y Z Z' R T U m h₁ h₂ h₃ h₄ h₅ h₆ h₇ pos size reg cU sub rel => by
    have e := mul_le_mul_of_nonneg_right l pos.le
    grw [← l']
    exact r.2 n c π h X Y Z Z' R T U m h₁ h₂ h₃ h₄ h₅ h₆ h₇ pos size (by linarith) cU sub
      ⟨rel.1, rel.2, rel.3.trans e, rel.4.trans e, rel.5.trans e, rel.6.trans e, fun i => (rel.7 i).imp fun _ x => ⟨x.1.trans e, x.2⟩⟩⟩

theorem Ground.Cell.Within.mono {c : B.Cell 𝒮} {r s : ℝ} (h : c.Within r) (pos : 0 < r) (l : r ≤ s) : c.Within s :=
  ⟨h.1.imp fun _ => .imp_left (·.trans l), fun i x => (h.2 i x).imp (fun k => k.trans (mul_le_mul_of_nonneg_right l (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans k) pos)))
    fun k => k.trans (mul_le_mul_of_nonneg_right l (nonneg_of_mul_nonneg_right ((sub_nonneg.2 (Laurent.rank_le_one _)).trans k) pos))⟩

theorem Decide.limit {N : Type} {V : N → Tuple A} {t : ∀ n, (V n).Test C} {a : N → ι → Op A.L} {k s ρ small} (r : Decide A V (t · |>.t) a η α k s ρ small) :
    ∀ {I κ : Type} [Countable I] [Fintype κ] (n : κ ⊕ κ → N) {𝒰 : Ultrafilter I} (c : B.Cell 𝒰)
      (π : κ ⊕ κ → I → J) (h : ∀ l, 𝒰.map (π l) = 𝒮) {X Y : κ ⊕ κ → c.L.Sub Unit} {R} {m : ℝ}, letI c' l := c.along (π l) (h l)
      Matches (N := c.L) (fun i l => (c' l).lim A (a (n l) i)) (η * m) X Y R → Fintype.card κ ≤ k → (∀ l, n l ∈ s) → c.Within ρ ∧ 1 ≤ ρ * m ∧ cond small (m ≤ η) True → 0 < m → (∃ U, U.Countable ∧ c.based U R) →
      (∀ l, (V (n l)).IsLimit (c' l) (X l) ∧ (V (n l)).IsLimit (c' l) (Y l) ∧ X l ≤ Y l ∧ ∃ Z Z', c.Off B.sites Z ∧ c.Off B.sites Z' ∧ Y l ≤ Z' ∧ Y l ⊓ Z ≤ X l ∧ exc Z' Z ≤ m) →
      ∑ l, (rk (Y l) - rk (X l)) ≤ 2 * m → ∑ l, irregularity (N := c.L) ((c' l).lim A (V (n l)).d) (X l) (Y l) ≤ 2 * η * m →
      ∑ l, (t (n (.inr l))).on (c' (.inr l)) (X (.inr l)) (Y (.inr l)) ≤ ∑ l, (t (n (.inl l))).on (c' (.inl l)) (X (.inl l)) (Y (.inl l)) + α * m := by
  rintro I κ _ _ n 𝒰 c π h X Y R m rel few mem thick pos ⟨U, cU, R', sub, e⟩ good size reg
  choose x y le Z Z' z z' above using good
  choose X' x ex using x
  choose Y' y' le' ey using fun l => (y l).above (x l) ((ex l).trans_le (le l))
  choose T cT dT W w ew using z; choose T' cT' dT' W' w' ew' using z'
  obtain rfl := funext ex; obtain rfl := funext ey; obtain rfl := funext ew; obtain rfl := funext ew'; subst e
  simp only [Tuple.Test.on_limit _ (x _) (y' _) (le' _)]
  exact r n c π h X' Y' W W' R' ((⋃ l, T l) ∪ ⋃ l, T' l) U m few mem thick (fun l => ⟨x l, y' l, le' l⟩) (.union (Set.countable_iUnion cT) (Set.countable_iUnion cT'))
    (.union_right (Set.disjoint_iUnion_right.2 dT) (Set.disjoint_iUnion_right.2 dT'))
    (fun l => ⟨(w l).mono ((Set.subset_iUnion T l).trans Set.subset_union_left), (w' l).mono ((Set.subset_iUnion T' l).trans Set.subset_union_right), above l⟩) pos size reg cU sub rel

theorem exists_bad_cell (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] (one : 1 ≤ C) (pos : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ {B : Ground} {I J N : Type} [Countable I] [Countable J] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {V : N → Tuple A}
      {t : ∀ n, (V n).Test C} {α e τ w κ D : ℝ} {n} {F : Frame (V n)} {π} {h : 𝒰.map π = 𝒮} {c : B.Cell 𝒰} {f P}, AreDeterminedTests A t ι η α → Emb k₀ F.L → F.IsPure C (C * ε) →
      B.SplitsAt 𝒮 → B.HasPieces 𝒰 → IsConvex f e → (∀ c, |f c| ≤ D) → Peaks f τ c → 0 < w → 0 < κ → (V n).IsLift c h P →
      F.tilt (c.along π h) (limit P) + ε * ((t n).t (c.along π h) ⊥ P + κ + w * (τ + 2 * e)) < 0 → ∃ Y c', F.IsWild Y ∧ F.growth Y ≤ 2 * (C * ε) ∧ Peaks f (4 * C / w) c' ∧
      F.growth Y + ε * ((t n).val (c'.along π h) (F.j Y) + κ - α - C * η - C * (V n).err (F.j Y)) < 0 := by
  have cp : 0 < C := by linarith
  obtain ⟨n₀, γ₀, gp, H⟩ := exists_piece_uniform_bound k₀ ι cp pos
  refine ⟨γ₀ / C, by positivity, fun ε ⟨ep, el⟩ B I J N _ _ 𝒰 𝒮 A V t α e τ w κ D n F π h c f P robust hard pure splits pieces ⟨R, cR, conv⟩ bounded peak wp kp ⟨copies, U, cU, dU, sub, keeps⟩ bad => ?_⟩
  choose r within late using fun s : ℕ => (c.eventually_within.and (eventually_ge_atTop (s + 1 : ℝ))).exists
  choose a letters robust using fun s => robust n₀ {n} (r s)
  have rows := B.countable.mono Set.subset_union_left
  obtain ⟨W, _, i, φ, Q, eQ, acts, swaps, x⟩ := c.exists_wild F.j pure.const h (rows.union cU) sub copies
  have ei {ι} [Finite ι] := (@x ι _).1; have eqv {ι} [Finite ι] := (@x ι _).2.1; have based {ι} [Finite ι] := (@x ι _).2.2
  obtain ⟨Φ, ext⟩ := conv c
  let M := F.kron
  have val (x : Op F.L) : (x.map i.toHom).map φ.toHom = (c.along π h).act A (up F.j x) := by
    rw [← Ground.Cell.map_emb]; exact Op.graph_inj.1 (by simp only [Op.graph_map, ei]; exact ((Op.graph_map ..).trans (congrArg ((c.along π h).emb A ·) (Op.graph_map F.j.toHom x))).symm)
  have op {a} (m : a ∈ (V n).ops) : ((F.val a).map i.toHom).map φ.toHom = (c.along π h).lim A a := by rw [val, F.up_val m, ((V n).isLocal m).act_eq]
  have off {S} (k : S.Countable) {Z : W.Sub Unit} : On Sᶜ Z → c.Off S (φ Z) := fun ⟨S', out, k', fix⟩ => by
    obtain ⟨T, cT, X, x, e⟩ := based Z
    obtain ⟨g, f, d⟩ := exists_away k' k cT (Set.subset_compl_iff_disjoint_right.1 out)
    exact ⟨_, cT.image g, d, _, x.copy g, by rw [← fix g f, eqv, ← e]; exact ultralimit_perm ..⟩
  have wild {Y} (w : M.IsWild i (i Y)) : F.IsWild Y := Kron.isWild_emb (M := M) (i := .id _) |>.2 (Kron.isWild_emb.1 w)
  have same Y : M.growth i (i Y) = F.growth Y := (M.tilt_eq_growth' i (.id _) Y).symm
  have firm s : (F.withLetters (a s n) (letters s n)).IsFirm i (fun X => (V n).IsLimit (c.along π h) (φ X)) (F.val (V n).d) (fun X Y => ε * (t n).on (c.along π h) (φ X) (φ Y)) n₀ (C * ε) η (ε * (α + C * η))
      (1 / (s + 1)) := by
    refine ⟨fun {X Y} x y => φ.map_inf X Y ▸ x.inf y, fun {X Y} x y => φ.map_sup X Y ▸ x.sup y, fun o => ((off B.countable o).along h).isLimit, fun {Y} w => ei Y ▸ (wild w).isSub.isLimit splits,
      fun {g X} f x => eqv g X ▸ x.copy f, fun x y l => ?_, fun x y z l k => by nlinarith [((t n).on_add x y z (φ.mono l) (φ.mono k)).1], ?_⟩
    · rw [abs_mul, abs_of_pos ep]; exact mul_le_mul (by nlinarith) (((t n).abs_on x y (φ.mono l)).trans_eq (congrArg₂ _ (φ.rk_eq _) (φ.rk_eq _))) (abs_nonneg _) (by positivity)
    intro k X X' Θ m few big mono mono' x x' o o' reg reg' rel
    have mp := s.one_div_pos_of_nat.trans big
    have irr X Y := (op (V n).d_mem ▸ irregularity_map φ _ X Y :)
    have step {X : ℕ → W.Sub Unit} (mono : Monotone X) (l : Fin k) : M.Over m (X 0) (X k) →
        ∃ Z Z', c.Off B.sites Z ∧ c.Off B.sites Z' ∧ φ (X (l + 1)) ≤ Z' ∧ φ (X (l + 1)) ⊓ Z ≤ φ (X l) ∧ exc Z' Z ≤ m := fun ⟨Z, Z', z, z', a, b, s⟩ =>
      ⟨_, _, off B.countable z, off B.countable z', φ.mono ((mono l.2).trans a), φ.map_inf (X _) Z ▸ φ.mono (by grw [mono (show l + 1 ≤ k from l.2), b, mono (Nat.zero_le l)]), by simpa using s⟩
    have size {X : ℕ → W.Sub Unit} : M.Over m (X 0) (X k) → ∑ l : Fin k, (rk (φ (X (l + 1))) - rk (φ (X l))) ≤ m := fun ⟨Z, Z', _, _, a, b, s⟩ => by
      simp only [Emb.rk_eq, ← Finset.sum_range fun l => rk (X (l + 1)) - rk (X l), Finset.sum_range_sub (rk <| X ·)]
      linarith [rk_mono b, excess_eq_rank_sub_rank_inf₂ (X k) Z, excess_mono₃ a (le_refl Z)]
    replace rel := rel.map φ
    have prod (X Y : Fin k → c.L.Sub Unit) : box (Sum.elim X Y) = (box X).prod (box Y) := by ext; simp
    have := Decide.limit (robust s) (κ := Fin k) (fun _ => n) c (fun _ => π) (fun _ => h) (X := Sum.elim (φ <| X ·) (φ <| X' ·)) (Y := Sum.elim (fun l => φ (X (l + 1))) fun l => φ (X' (l + 1)))
      ⟨prod .. ▸ rel.low, prod .. ▸ rel.high, rel.total, rel.onto, rel.injective, rel.single, fun l => (rel.commutes l).imp fun _ => .imp_right fun k v m => by simp only [← op (letters s n l).1]; exact k v m⟩ (by simpa) (by simp)
      ⟨within s, by grw [← late]; exact (div_le_iff₀' (by positivity)).1 big.le, trivial⟩ mp (based Θ)
      (Sum.rec (fun l => ⟨x _, x _, φ.mono (mono (by omega)), step mono l o⟩) fun l => ⟨x' _, x' _, φ.mono (mono' (by omega)), step mono' l o'⟩)
      (by rw [Fintype.sum_sum_type, two_mul]; exact add_le_add (size o) (size o'))
      (by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, irr]; rw [Finset.sum_range] at reg reg'; linarith)
    have lo := ((t n).on_chain x (fun _ _ l => φ.mono (mono l)) k).1; have hi := ((t n).on_chain x' (fun _ _ l => φ.mono (mono' l)) k).2
    replace hi := hi.trans (mul_le_mul_of_nonneg_left ((Finset.sum_congr rfl fun _ _ => irr ..).trans_le reg') cp.le)
    simp only [Finset.sum_range, Sum.elim_inl, Sum.elim_inr] at lo hi this
    linear_combination ε * (lo + hi + this)
  have cU' := cU.union (cR.mono (Set.sdiff_subset (t := B.sites)))
  have out {Z} (o : On (B.sites ∪ (U ∪ R \ B.sites))ᶜ Z) : c.Off R (φ Z) := (off (B.countable.union cU') o).mono (by clear * -; grind)
  let b (Z Z' : W.Sub Unit) := ε * w * (Φ (φ Z) (φ Z') - (f c + τ + e) * (rk Z' - rk Z))
  have neg {Z Z' : W.Sub Unit} (z : On (B.sites ∪ (U ∪ R \ B.sites))ᶜ Z) (z' : On (B.sites ∪ (U ∪ R \ B.sites))ᶜ Z') (l : Z ≤ Z') : ∃ c', |Φ (φ Z) (φ Z') - (rk Z' - rk Z) * f c'| ≤ e * (rk Z' - rk Z) := by
    obtain k | k := le_or_gt (rk Z') (rk Z)
    · exact ⟨c, by simp [← eq_of_le_of_rk_le l k, ext.zero (out (Z := Z) z)]⟩
    obtain ⟨T, X, X', c', p, d, u, v⟩ := (out z).exists_piece pieces (φ.mono l) (by simpa) (out (Z := Z') z')
    exact ⟨c', by simpa [u, v] using ext.near p d⟩
  have ew := mul_pos ep wp
  have gain : IsGain (B.sites ∪ (U ∪ R \ B.sites)) b := ⟨⟨ε * w * (e + (D + |f c + τ + e|)), fun {Z Z'} z z' l => by
      obtain ⟨c', k⟩ := neg z z' l
      have s := sub_nonneg.2 (rk_mono l)
      rw [abs_mul, abs_of_pos ew, mul_assoc (ε * w)]; gcongr
      grw [abs_sub_le _ ((rk Z' - rk Z) * f c'), k, mul_comm _ (f c'), ← sub_mul, abs_mul, abs_of_nonneg s, abs_sub, bounded, ← add_mul]⟩,
    fun x y z l k => by simp only [b]; linear_combination ε * w * ext.add (out x) (out y) (out z) (φ.mono l) (φ.mono k)⟩
  have short : IsShort (fun X => (V n).IsLimit (c.along π h) (φ X)) ε fun X Y => ε * (t n).on (c.along π h) (φ X) (φ Y) := fun X Y X' Y' a b d e u v => by
    rw [← mul_add, ← φ.dist_eq (X := X), ← φ.dist_eq (X := Y), ← one_mul (dist _ _ + _)]; exact mul_le_mul_of_nonneg_left ((t n).on_short _ a b d e (φ.mono u) (φ.mono v)) ep.le
  obtain ⟨E, lip⟩ := ext.short
  have short' : IsShort (On (B.sites ∪ (U ∪ R \ B.sites))ᶜ ·) (ε * w * (E + |f c + τ + e|)) b := fun X Y X' Y' x y x' y' u v => by
    have p := lip (out x) (out y) (out x') (out y') (φ.mono u) (φ.mono v)
    have q : (f c + τ + e) * (rk X - rk X' - (rk Y - rk Y')) ≤ |f c + τ + e| * (dist X X' + dist Y Y') := (le_abs_self _).trans <| by
      have k (X Y : W.Sub Unit) : |rk X - rk Y| ≤ dist X Y := abs_le.2 ⟨by linarith [dist_eq_two_mul_excess X Y, exc_nonneg X Y], by linarith [dist_eq_two_mul_excess X Y, excess_le_dist₂ X Y]⟩
      grw [abs_mul, abs_sub, k, k]
    simp only [Emb.dist_eq] at p; simp only [b]; linear_combination ε * w * (p + q)
  have true : (V n).IsTrue (c.along π h) P := ⟨U, cU, dU, sub.along h, keeps⟩
  obtain ⟨Y, Z, Z', y, tight, ⟨l, S, big, oY, oZ, oZ'⟩, z, z', lt, low, g, fix, high⟩ := H (C * ε) ⟨by positivity, (le_div_iff₀' cp).1 el⟩ hard i pure.closed acts swaps M
    (fun s i => F.val (a s n i)) (fun _ _ => F.val_mem (letters ..).1) (fun _ _ => F.lies_val (letters ..).1 (letters ..).2) (P := Q) (c := ε * κ)
    (F.val_mem (V n).d_mem) (F.lies_val (V n).d_mem (V n).d_lies) ((up F.j).injective (by simp [F.up_val (V n).d_mem, (V n).d_sq]))
    (by simpa using (same ⊤).trans_le pure.top) (fun Y r => same Y ▸ pure.pure Y r) firm short cU' (dU.union_right Set.disjoint_sdiff_right) ⟨P, true, eQ.symm⟩
    ⟨B.rows ∪ U, Set.union_subset_union_right _ Set.subset_union_left, rows.union cU, fun g f => φ.eq_iff.1 (by
      simp only [eqv, eQ]; exact (on_even_iff (rows.union cU)).1 (on_ultralimit (.of_forall sub.lies)) g f)⟩
    (fun a m => φ.le_iff.1 (by
      rw [← img_map, val, eQ]; exact F.keeps cU (dU.mono_left Set.subset_union_left) (sub.along h) keeps ⟨m.1, m.2.mono (Set.compl_subset_compl.2 Set.subset_union_left)⟩))
    gain short' (fun Z Z' z z' l => let ⟨c', k⟩ := neg z z' l; mul_nonpos_of_nonneg_of_nonpos ew.le (by nlinarith [(abs_le.1 k).2, peak c', rk_mono l])) (by positivity) (by
      have k : |Φ ⊥ ⊤ - f c| ≤ e := by simpa using ext.near (c.isPiece_top .refl) (by simp)
      have r s : rk (img ((F.val (F.row s)).map i.toHom) Q) = rk (img ((c.along π h).lim A (F.row s)) (limit P)) := by rw [← φ.rk_eq, ← img_map, op (F.row_mem s).1, eQ]; rfl
      rw [show M.growth i Q = F.tilt (c.along π h) (limit P) from congrArg₂ (· - F.l * ·) (r _) (r _), emb_bot, eQ]
      simp only [b, emb_bot, emb_top, show rk (⊤ : W.Sub Unit) - rk (⊥ : W.Sub Unit) = 1 by simp]
      refine lt_of_eq_of_lt (congrArg (F.tilt (c.along π h) (limit P) + ε * · + ε * κ) ((t n).on_bot true)) ?_
      linear_combination bad + ε * w * (abs_le.1 k).1)
  obtain ⟨T, y'⟩ := (wild y).isSub
  replace y' := y'.inter (F.j.on (i.on_iff.1 oY)) (Set.subset_union_left.trans big)
  have far {Z} (o : On Sᶜ Z) (z : On (B.sites ∪ (U ∪ R \ B.sites))ᶜ Z) : c.Off (B.sites ∪ T ∩ S ∪ R) (φ Z) :=
    off ((B.countable.union y'.1).union cR) (On.mono (On.inter o z) fun _ ⟨x, y⟩ m => m.elim (x <| ·.elim (big ·) And.right) fun m => y (.inr (.inr ⟨m, (y <| .inl ·)⟩)))
  obtain ⟨T', X, X', c', p, d, u, v⟩ := (far oZ z).exists_piece pieces (φ.mono l) (by simpa) (far oZ' z')
  rw [Set.disjoint_union_left] at d
  refine ⟨Y, c', wild y, same Y ▸ tight, fun q => ?_, neg_of_mul_neg_left (lt_of_le_of_lt ?_ low) (sub_pos.2 lt).le⟩
  · have := (abs_le.1 (ext.near (p.copy g) (Set.disjoint_right.2 fun _ ⟨s, m, e⟩ k => Set.disjoint_right.1 d.2 m
      (g.injective (e.trans (fix _ (show _ ∈ B.sites ∪ _ by clear * - k; grind)).symm) ▸ k)))).2
    simp only [limit, ultralimit_perm] at this u v
    simp only [u, v, ← eqv, Emb.rk_eq] at this
    refine (peak q).trans (sub_le_iff_le_add'.1 ((le_div_iff₀ wp).2 (le_of_mul_le_mul_left ?_ (mul_pos ep (sub_pos.2 lt)))))
    simp only [b, Emb.rk_eq] at high; linear_combination high + ε * w * this
  have : |(t n).on (c.along π h) (φ (i Y ⊓ Z)) (φ (i Y ⊓ Z')) - (rk (φ Z') - rk (φ Z)) * (t n).val (c'.along π h) (F.j Y)| ≤ C * (V n).err (F.j Y) * (rk (φ Z') - rk (φ Z)) := by
    simp only [Hom.map_inf, ei, ← u, ← v]; exact (t n).on_piece splits y' (p.along h) d.1
  simp only [Emb.rk_eq, same] at this ⊢
  linear_combination ε * (abs_le.1 this).1

end FormsAsCovers.Summit.Prime
