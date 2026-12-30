import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.LocalRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.UltrapowerUniformity
import Gln.GaussianModel.FormsAsCovers.HallTheorem.NaturalSubspaces
import Gln.GaussianModel.FormsAsCovers.RankModules.WildCopies

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Maass
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)

section
variable {N : Lin} [Ranked N] {d : Op N} {X Y : N.Sub Unit}

theorem emb_bot {N' : Lin} [Ranked N'] (f : Emb N N') : f (⊥ : N.Sub Unit) = ⊥ := by simp
theorem emb_top {N' : Lin} [Ranked N'] (f : Emb N N') : f (⊤ : N.Sub Unit) = ⊤ := by simp

theorem irregularity_le_rk : irregularity d X Y ≤ rk Y - rk X := by have := exc_nonneg (img d Y) X; unfold irregularity; linarith

theorem irregularity_inf : irregularity d ⊥ (X ⊓ Y) ≤ irregularity d ⊥ X + (rk X - rk (X ⊓ Y)) := by
  unfold irregularity
  linarith [excess_triangle₄ (img d X) (img d (X ⊓ Y)) ⊥, Stable.exc_img_img_le d X (X ⊓ Y), excess_of_ge₂ (inf_le_left (a := X) (b := Y))]

variable {L : Lin} [Tensor L] [Complete L] [Products L]

theorem exists_ker {S : Set Site} (c : S.Countable) {Y : L.Sub Unit} (o : On Sᶜ Y) : ∃ x : Op L, x.ker = Y ∧ Lies Sᶜ x :=
  let ⟨p, i, e, l⟩ := exists_idem_off c o
  ⟨1 - p, by rw [← Op.range_one_sub (IsIdempotentElem.one_sub i), sub_sub_cancel, e], (lying _ _).sub_mem (one_mem _) l⟩

theorem ker_surjective : Function.Surjective (Op.ker (L := L)) := fun Y =>
  (exists_ker Set.countable_empty (let ⟨U, h⟩ := Sited.exists_fixed Y; ⟨U, by simp, h⟩)).imp fun _ => And.left

end

variable {B : Ground} {J ι : Type} [Finite ι] {𝒮 : Ultrafilter J} {T U : Set Site} {c : B.Cell 𝒮}

namespace Ground.Cell

variable (c) in
def subs (T : Set Site) (m : ℕ) : Class (c.Λ m).L where
  Mem X := On (.range odd ∪ even '' T) X ∧ ∀ a : B.seqs J, Lies Tᶜ a.1 → ∀ v ∈ X, (fun i => c.ρ m a (v i)) ∈ X
  top := ⟨by in_class, fun _ _ _ _ => mem_top⟩
  inf := fun ⟨a, b⟩ ⟨x, y⟩ => ⟨by in_class, fun s l v m => ⟨b s l v m.1, y s l v m.2⟩⟩
  map := fun ⟨a, b⟩ => ⟨by in_class, fun s l _ ⟨v, m, e⟩ => ⟨_, b s l v m, by rw [← e]; exact Labels.Copies.app_op ..⟩⟩
  comap := fun ⟨a, b⟩ => ⟨by in_class, fun s l v m => by simpa [Labels.Copies.app_op] using b s l _ (mem_comap.1 m)⟩

theorem isSub_iff {X : c.Sub ι} : c.IsSub T X ↔ ∀ m, c.subs T m (X m) := ⟨fun h m => ⟨h.lies m, fun _ => h.keeps m⟩, fun h => ⟨fun m => (h m).1, fun m => (h m).2 _⟩⟩

namespace IsSub
variable {X Y : c.Sub ι}

theorem mono (h : c.IsSub T X) (l : T ⊆ U) : c.IsSub U X :=
  ⟨fun m => On.mono (h.lies m) (Set.union_subset_union_right _ (Set.image_mono l)), fun m _ o => h.keeps m (o.mono (Set.compl_subset_compl.2 l))⟩

theorem inf (h : c.IsSub T X) (k : c.IsSub T Y) : c.IsSub T (X ⊓ Y) := isSub_iff.2 fun m => Class.inf _ (isSub_iff.1 h m) (isSub_iff.1 k m)
theorem sup (h : c.IsSub T X) (k : c.IsSub T Y) : c.IsSub T (X ⊔ Y) := isSub_iff.2 fun m => by
  have := isSub_iff.1 h m; have := isSub_iff.1 k m; rw [Pi.sup_apply]; in_class
theorem top : c.IsSub T (⊤ : c.Sub ι) := isSub_iff.2 fun _ => Class.top _
theorem bot : c.IsSub T (⊥ : c.Sub ι) := isSub_iff.2 fun _ => by rw [Pi.bot_apply]; in_class

theorem keeps' {X : c.Sub} (h : c.IsSub T X) {a : B.seqs J} (l : Lies Tᶜ a.1) (m) : Keeps (c.ρ m a) (X m) := keeps_iff.2 fun _ => h.keeps m l _

end IsSub

theorem keeps_copy {m X a} (g) (h : Keeps (c.ρ m (copy g⁻¹ a)) X) : Keeps (c.ρ m a) (perm (spare g) X) := by
  rw [c.smul m g (a := copy g⁻¹ a) (smul_inv_smul ..).symm, Keeps, img_smul]; exact (perm _).mono h

theorem lies_inv {α : Type} [MulAction Laurent.Sym α] {g : Laurent.Sym} {a : α} (l : Lies (g '' T)ᶜ a) : Lies Tᶜ (g⁻¹ • a) :=
  (l.image g⁻¹).mono (by rintro _ ⟨s, m, rfl⟩ n; exact m ⟨_, n, by simp⟩)

theorem lies_copy {g : Laurent.Sym} {a : B.seqs J} (l : Lies (g '' T)ᶜ a.1) : Lies Tᶜ (copy g⁻¹ a).1 := lies_inv l

theorem IsSub.copy {X : c.Sub ι} (h : c.IsSub T X) (g : Laurent.Sym) : c.IsSub (g '' T) fun m => perm (spare g) (X m) where
  lies m := On.mono (On.image (h.lies m) _) (by
    rintro _ ⟨_, ⟨s, rfl⟩ | ⟨s, n, rfl⟩, rfl⟩; exacts [.inl ⟨s, by simp⟩, .inr ⟨_, ⟨s, n, rfl⟩, by simp⟩])
  keeps m a l v n := by
    have := (perm (spare g)).mono (fun v n => mem_kept.2 (h.keeps m (lies_copy l) v n) : X m ≤ kept _ (X m)) n
    rwa [map_kept, ← Op.graph_smul, ← c.smul m g (b := a) (smul_inv_smul ..).symm, mem_kept] at this

theorem IsSub.keeps_loc [Countable J] {X : c.Sub} (h : c.IsSub T X) (k : T.Countable) {x} (a : B.IsLocal x) (l : Lies Tᶜ x) (m) : Keeps (c.loc m x) (X m) := by
  obtain ⟨s, cs, H⟩ := a.follows c m
  have := cs.to_subtype
  obtain ⟨U, -, cU, o⟩ := (Nominal.lies fun b : s => b.1.1).exists_countable
  obtain ⟨S, out, cS, l⟩ := l.exists_countable
  obtain ⟨g, f, d⟩ := exists_away cS k cU (Set.subset_compl_iff_disjoint_right.1 out)
  obtain ⟨e, -, q⟩ := exists_idem (X m)
  rw [← q, keeps_range, ← l.fixed f, a.loc_smul]
  simpa using map_dvd (MulSemiringAction.toRingHom _ _ (spare g)) (H ((spare g)⁻¹ • e) fun b n => by
    have := h.keeps' (a := Ground.copy g b) (((lies_pi.1 o ⟨b, n⟩).image g).mono d.subset_compl_left) m
    rw [← q, keeps_range, c.smul m g (a := b) rfl] at this
    simpa using map_dvd (MulSemiringAction.toRingHom _ _ (spare g)⁻¹) this)

variable [Countable J] (c) (A : B.Tame 𝒮)

def emb : Emb A.L c.L := (FormsAsCovers.Hall.Leibniz.exists_emb (c.act A)).choose

@[simp] theorem map_emb (x : Op A.L) : x.map (c.emb A).toHom = c.act A x := Op.graph_inj.1 ((Op.graph_map ..).trans ((FormsAsCovers.Hall.Leibniz.exists_emb (c.act A)).choose_spec x))

variable {A}

def part (Y : A.L.Sub Unit) : c.Sub := c.space (A.ι (ker_surjective Y).choose)

theorem space_mono {x y : Op A.L} (l : x.ker ≤ y.ker) : c.space (A.ι x) ≤ c.space (A.ι y) := fun m => space_le.2 fun a z => space_le.1 le_rfl a <| by
  obtain ⟨u, e⟩ := OpField.regular x
  have : y = y * u * x := Op.ext fun v => by simpa [sub_eq_zero] using @l (fun _ => v - u (x v)) (by simpa [sub_eq_zero] using congr($e v).symm)
  rw [this, map_mul, mul_assoc, z, mul_zero]

theorem part_ker (x : Op A.L) : c.part x.ker = c.space (A.ι x) :=
  have e := (ker_surjective x.ker).choose_spec; le_antisymm (c.space_mono e.le) (c.space_mono e.ge)

theorem part_mono : Monotone (c.part (A := A)) := ker_surjective.forall₂.2 fun x y l => by simpa only [part_ker] using c.space_mono l

theorem limit_part (s : B.SplitsAt 𝒮) (Y) : limit (c.part Y) = c.emb A Y := by
  obtain ⟨x, rfl⟩ := ker_surjective Y; rw [part_ker, limit_space A s, ← map_emb, Op.ker_map]

end Ground.Cell

namespace Tuple
variable [Countable J] {A : B.Tame 𝒮} (V : Tuple A) {C e : ℝ}

structure IsSubOn (T : Set Site) (Y : A.L.Sub Unit) : Prop where
  countable : T.Countable
  disjoint : Disjoint B.sites T
  lies : On (B.rows ∪ T) Y
  keeps : ∀ a ∈ V.ops, Lies Tᶜ a → Keeps a Y

def IsSub (Y : A.L.Sub Unit) : Prop := ∃ T, V.IsSubOn T Y

abbrev irr (Y : A.L.Sub Unit) : ℝ := irregularity V.d ⊥ Y

theorem err_eq (Y) : V.err Y = V.irr Y ⊔ V.irr ⊤ := rfl
theorem le_err (Y) : V.irr Y ≤ V.err Y := le_sup_left

variable (c) in
def IsLimit (X : c.L.Sub Unit) : Prop := ∃ Y, V.IsTrue c Y ∧ limit Y = X

variable {V}

theorem IsSubOn.mono {Y} (h : V.IsSubOn T Y) (k : U.Countable) (d : Disjoint B.sites U) : V.IsSubOn (T ∪ U) Y :=
  ⟨h.1.union k, h.2.union_right d, On.mono h.3 (by grind), fun a m l => h.4 a m (l.mono (by grind))⟩

theorem IsSubOn.inter {Y} (h : V.IsSubOn T Y) (o : On U Y) (l : B.rows ⊆ U) : V.IsSubOn (T ∩ U) Y := by
  have k := h.1.mono (Set.inter_subset_left (t := U))
  replace o : On (B.rows ∪ T ∩ U) Y := On.mono (On.inter h.lies o) (by grind)
  refine ⟨k, h.2.mono_right Set.inter_subset_left, o, fun a m n => ?_⟩
  obtain ⟨S, out, cS, n⟩ := n.exists_countable
  have rows := B.countable.mono Set.subset_union_left
  obtain ⟨g, f, d⟩ := exists_away (rows.union k) (cS.mono (Set.sdiff_subset (t := B.rows))) h.1 (Set.disjoint_sdiff_right.union_left (Set.disjoint_right.2 fun _ m => out m.1))
  have m' := V.copy (g := g⁻¹) (fun s m => g.inv_eq_iff_eq.2 (f s (.inl m)).symm) m
  have := (perm g).mono (h.keeps _ m' (Ground.Cell.lies_inv (n.mono fun s i ⟨u, j, e⟩ => Set.disjoint_left.1 d
    ⟨i, fun r => Set.disjoint_right.1 h.2 j (.inl (g.injective (e.trans (f s (.inl r)).symm) ▸ r))⟩ ⟨u, j, e⟩)))
  rwa [← img_smul, On.fixed o f, smul_inv_smul] at this

theorem IsSub.lattice {X Y} : V.IsSub X → V.IsSub Y → V.IsSub (X ⊓ Y) ∧ V.IsSub (X ⊔ Y)
  | ⟨T, a⟩, ⟨U, b⟩ =>
    have ⟨k, d, _, x⟩ := a.mono b.1 b.2; have ⟨_, _, _, y⟩ := Set.union_comm .. ▸ b.mono a.1 a.2
    ⟨⟨_, k, d, by in_class, fun a m l => (x a m l).inf (y a m l)⟩, _, k, d, by in_class, fun a m l => (x a m l).sup (y a m l)⟩

theorem IsSubOn.exists_kernel {Y} (h : V.IsSubOn T Y) (k : U.Countable) (d : Disjoint (B.sites ∪ T) U) : ∃ T x, x.ker = Y ∧ V.IsKernel T x ∧ Disjoint (B.sites ∪ T) U := by
  have d₁ := Set.disjoint_left.1 B.disjoint; have d₂ := Set.disjoint_left.1 h.2; have d₃ := Set.disjoint_left.1 d
  obtain ⟨x, rfl, l⟩ := exists_ker ((B.countable.mono Set.subset_union_right).union k) (On.mono h.lies (by clear * - d₁ d₂ d₃; grind))
  obtain ⟨S, sub, cS, l⟩ := l.exists_countable
  have := h.mono (cS.mono Set.sdiff_subset) Set.disjoint_sdiff_right
  exact ⟨_, x, rfl, ⟨this.1, this.2, l.mono (by clear * - sub; grind), this.4⟩, Set.union_assoc .. ▸ d.union_left (Set.disjoint_left.2 fun _ m n => sub m.1 (.inr n))⟩

theorem IsTrue.lattice {X Y} : V.IsTrue c X → V.IsTrue c Y → V.IsTrue c (X ⊓ Y) ∧ V.IsTrue c (X ⊔ Y)
  | ⟨T, a, b, x, p⟩, ⟨U, a', b', y, q⟩ =>
    have x := x.mono (U := B.rows ∪ (T ∪ U)) (by grind); have y := y.mono (U := B.rows ∪ (T ∪ U)) (by grind)
    have k a m (l : Lies (T ∪ U)ᶜ a) n := And.intro (p a m (l.mono (by grind)) n) (q a m (l.mono (by grind)) n)
    ⟨⟨_, a.union a', b.union_right b', x.inf y, fun a m l n => (k a m l n).elim .inf⟩, _, a.union a', b.union_right b', x.sup y, fun a m l n => (k a m l n).elim .sup⟩

theorem IsTrue.value {Z} (k : T.Countable) (d : Disjoint B.sites T) (h : c.IsSub T Z) : V.IsTrue c Z := ⟨T, k, d, h.mono Set.subset_union_right, fun _ m l => h.keeps_loc k (V.isLocal m) (A.ι.lies_iff.2 l)⟩

theorem IsTrue.bot : V.IsTrue c ⊥ := .value Set.countable_empty (by simp) .bot

theorem IsKernel.isSubOn {x} (h : V.IsKernel T x) : V.IsSubOn T x.ker := ⟨h.1, h.2, by have := Op.lies_iff.1 h.3; unfold Op.ker; in_class, h.4⟩

theorem IsSub.isTrue (s : B.SplitsAt 𝒮) {Y} : V.IsSub Y → V.IsTrue c (c.part Y)
  | ⟨_, h⟩ => by
    obtain ⟨T, x, rfl, h, -⟩ := h.exists_kernel Set.countable_empty (by simp)
    rw [c.part_ker]
    exact ⟨T, h.1, h.2, c.isSub_space ((B.countable.mono Set.subset_union_left).union h.1) (A.ι.lies_iff.2 h.3), fun a m l =>
      let ⟨z, e⟩ := keeps_ker.1 (h.4 a m l); (V.isLocal m).keeps_space s (y := A.ι z) (by rw [← map_mul, e, map_mul])⟩

namespace IsLimit
variable {X Y : c.L.Sub Unit}

theorem inf : V.IsLimit c X → V.IsLimit c Y → V.IsLimit c (X ⊓ Y) | ⟨_, a, p⟩, ⟨_, b, q⟩ => ⟨_, (a.lattice b).1, p ▸ q ▸ ultralimit_inf ..⟩
theorem sup : V.IsLimit c X → V.IsLimit c Y → V.IsLimit c (X ⊔ Y) | ⟨_, a, p⟩, ⟨_, b, q⟩ => ⟨_, (a.lattice b).2, p ▸ q ▸ ultralimit_sup ..⟩
theorem bot : V.IsLimit c ⊥ := ⟨_, .bot, ultralimit_bot ..⟩

theorem copy {g : Laurent.Sym} (f : ∀ s ∈ B.sites, g s = s) : V.IsLimit c X → V.IsLimit c (perm (spare g) X)
  | ⟨Y, ⟨T, k, d, h, p⟩, e⟩ => ⟨_, ⟨g '' T, k.image g, Set.disjoint_right.2 fun _ ⟨s, m, e⟩ n => Set.disjoint_right.1 d m (g.injective (e.trans (f _ n).symm) ▸ n),
    (h.copy g).mono (by rw [Set.image_union, Set.image_congr (g := id) fun s m => f s (.inl m), Set.image_id]), fun a m l n => (V.isLocal m).keeps_copy g <|
      p _ (V.copy (g := g⁻¹) (fun s m => g.inv_eq_iff_eq.2 (f s (.inl m)).symm) m) (Ground.Cell.lies_inv l) n⟩, e ▸ ultralimit_perm ..⟩

theorem above {X : c.Sub} (x : V.IsTrue c X) (l : limit X ≤ Y) : V.IsLimit c Y → ∃ Z, V.IsTrue c Z ∧ X ≤ Z ∧ limit Z = Y
  | ⟨_, b, q⟩ => ⟨_, (x.lattice b).2, le_sup_left, (ultralimit_sup ..).trans (sup_eq_right.2 (l.trans q.ge) |>.trans q)⟩

end IsLimit

theorem IsSub.isLimit (s : B.SplitsAt 𝒮) {Y} (h : V.IsSub Y) : V.IsLimit c (c.emb A Y) := ⟨_, h.isTrue s, c.limit_part s Y⟩

theorem op_eq {a} (m : a ∈ V.ops) : c.lim A a = a.map (c.emb A).toHom := by rw [c.map_emb, (V.isLocal m).act_eq]

@[simp] theorem irregularity_emb (X Y) : irregularity (c.lim A V.d) (c.emb A X) (c.emb A Y) = irregularity V.d X Y := by rw [op_eq V.d_mem, irregularity_map]

@[simp] theorem irregularity_emb' (Y) : irregularity (c.lim A V.d) ⊥ (c.emb A Y) = V.irr Y := by simpa using irregularity_emb (V := V) (c := c) ⊥ Y

namespace Test
variable (t : V.Test C)

variable (c) in
def on (X Y : c.L.Sub Unit) : ℝ := Classical.epsilon fun r => ∃ X' Y', V.IsTrue c X' ∧ V.IsTrue c Y' ∧ X' ≤ Y' ∧ limit X' = X ∧ limit Y' = Y ∧ r = t.t c X' Y'

variable (c) in
def val (Y : A.L.Sub Unit) : ℝ := t.on c ⊥ (c.emb A Y)

theorem on_limit {X Y} (x : V.IsTrue c X) (y : V.IsTrue c Y) (l : X ≤ Y) : t.on c (limit X) (limit Y) = t.t c X Y := by
  obtain ⟨_, _, a, b, k, p, q, e⟩ := Classical.epsilon_spec (p := fun r => ∃ X' Y', V.IsTrue c X' ∧ V.IsTrue c Y' ∧ X' ≤ Y' ∧ limit X' = limit X ∧ limit Y' = limit Y ∧
    r = t.t c X' Y') ⟨_, X, Y, x, y, l, rfl, rfl, rfl⟩
  exact e.trans (le_antisymm (by simpa [p, q] using t.near a b x y k l) (by simpa [p, q] using t.near x y a b l k))

theorem on_bot {Y} (y : V.IsTrue c Y) : t.on c ⊥ (limit Y) = t.t c ⊥ Y := by rw [← t.on_limit .bot y bot_le, show limit (⊥ : c.Sub) = ⊥ from ultralimit_bot ..]

theorem val_eq (s : B.SplitsAt 𝒮) {Y} (y : V.IsSub Y) : t.val c Y = t.t c ⊥ (c.part Y) := by rw [val, ← c.limit_part s, t.on_bot (y.isTrue s)]

section
variable {X Y Z : c.L.Sub Unit}

theorem abs_on (x : V.IsLimit c X) (y : V.IsLimit c Y) (l : X ≤ Y) : |t.on c X Y| ≤ rk Y - rk X := by
  obtain ⟨X, x, rfl⟩ := x; obtain ⟨Y, b, k, rfl⟩ := y.above x l
  rw [t.on_limit x b k]; exact t.bound x b k

theorem on_add (x : V.IsLimit c X) (y₀ : V.IsLimit c Y) (z₀ : V.IsLimit c Z) (l₀ : X ≤ Y) (k₀ : Y ≤ Z) :
    t.on c X Z - t.on c X Y - t.on c Y Z ∈ Set.Icc 0 (C * (irregularity (c.lim A V.d) X Y + irregularity (c.lim A V.d) Y Z)) := by
  obtain ⟨X, x, rfl⟩ := x; obtain ⟨Y, y, l, rfl⟩ := y₀.above x l₀; obtain ⟨Z, z, k, rfl⟩ := z₀.above y k₀
  obtain ⟨u, h⟩ := t.upper c
  rw [t.on_limit x y l, t.on_limit y z k, t.on_limit x z (l.trans k)]
  change _ ∈ Set.Icc 0 (C * (V.cellKoszulLength c X Y + V.cellKoszulLength c Y Z))
  exact ⟨by linarith [t.add x y z l k], by linarith [(h x y l).1.2, (h y z k).1.2, (h x z (l.trans k)).1.1, (h x y l).2.1 Z z k]⟩

theorem on_iso (x : V.IsLimit c X) (y : V.IsLimit c Y) : |t.on c (X ⊓ Y) X - t.on c Y (X ⊔ Y)| ≤ C * irregularity (c.lim A V.d) Y (X ⊔ Y) := by
  obtain ⟨X, x, rfl⟩ := x; obtain ⟨Y, y, rfl⟩ := y
  rw [← show limit (X ⊓ Y) = _ from ultralimit_inf .., ← show limit (X ⊔ Y) = _ from ultralimit_sup .., t.on_limit (x.lattice y).1 x inf_le_left,
    t.on_limit y (x.lattice y).2 le_sup_right]
  exact t.iso x y

theorem on_near (x : V.IsLimit c X) (y : V.IsLimit c Y) (pos : 0 ≤ C) : t.on c ⊥ X ≤ t.on c ⊥ Y + (1 + 2 * C) * dist X Y + C * irregularity (c.lim A V.d) ⊥ X := by
  have z := x.inf y
  have := irregularity_le_rk (d := c.lim A V.d) (X := X ⊓ Y) (Y := X)
  have d : dist X Y = rk X + rk Y - 2 * rk (X ⊓ Y) := by linarith [dist_eq_two_mul_excess X Y, excess_eq_rank_sub_rank_inf₂ X Y]
  nlinarith [(t.on_add .bot z x bot_le inf_le_left).2, (t.on_add .bot z y bot_le inf_le_right).1, abs_le.1 (t.abs_on z x inf_le_left),
    abs_le.1 (t.abs_on z y inf_le_right), rk_mono (inf_le_right (a := X) (b := Y)), rk_mono (inf_le_left (a := X) (b := Y)), irregularity_inf (d := c.lim A V.d) (X := X) (Y := Y)]

end

variable (c) in
theorem on_upper : ∃ u : _ → _ → ℝ, IsShort (V.IsLimit c) 1 u ∧ ∀ ⦃X Y⦄, V.IsLimit c X → V.IsLimit c Y → X ≤ Y →
    u X Y - t.on c X Y ∈ Set.Icc 0 (C * irregularity (c.lim A V.d) X Y) ∧ ∀ Z, V.IsLimit c Z → Y ≤ Z → u X Z ≤ u X Y + u Y Z := (t.upper c).imp fun u h => by
  refine ⟨fun X Y X' Y' x y x' y' l l' => ?_, fun X Y x y l => ?_⟩ <;> obtain ⟨X, a, rfl⟩ := x <;> obtain ⟨Y, b, k, rfl⟩ := y.above a l
  · obtain ⟨X', a', rfl⟩ := x'; obtain ⟨Y', b', k', rfl⟩ := y'.above a' l'
    rw [one_mul]; exact (h a b k).2.2 _ _ a' b' k'
  exact ⟨t.on_limit a b k ▸ (h a b k).1, fun Z z n => let ⟨Z, z, n, e⟩ := z.above b n; e ▸ (h a b k).2.1 Z z n⟩

variable (c) in
theorem on_short : IsShort (V.IsLimit c) 1 (t.on c) := by
  rintro _ Y _ Y' ⟨X, a, rfl⟩ y ⟨X', a', rfl⟩ y' l l'
  obtain ⟨Y, b, k, rfl⟩ := y.above a l; obtain ⟨Y', b', k', rfl⟩ := y'.above a' l'
  rw [one_mul, t.on_limit a b k, t.on_limit a' b' k']; exact t.near a b a' b' k k'

theorem on_chain {X : ℕ → c.L.Sub Unit} (x : ∀ l, V.IsLimit c (X l)) (m : Monotone X) (n) :
    t.on c (X 0) (X n) - ∑ l ∈ .range n, t.on c (X l) (X (l + 1)) ∈ Set.Icc 0 (C * ∑ l ∈ .range n, irregularity (c.lim A V.d) (X l) (X (l + 1))) := by
  obtain _ | n := n
  · simpa using t.abs_on (x 0) (x 0) le_rfl
  obtain ⟨u, -, h⟩ := t.on_upper c
  replace h {a b} (l : a ≤ b) := h (x a) (x b) (m l)
  suffices _ ∧ u (X 0) (X (n + 1)) - _ ≤ _ from ⟨this.1, (sub_le_sub_right (sub_nonneg.1 (h (n + 1).zero_le).1.1) _).trans this.2⟩
  induction n with
  | zero => simpa using (h zero_le_one).1.2
  | succ n ih =>
    simp only [Finset.sum_range_succ _ (n + 1)]
    constructor <;> linarith [ih.1, ih.2, (h (n + 1).zero_le).2 _ (x _) (m (n + 1).le_succ), (h (n + 1).le_succ).1.2,
      (t.on_add (x 0) (x (n + 1)) (x _) (m (Nat.zero_le _)) (m (n + 1).le_succ)).1]

theorem on_piece (s : B.SplitsAt 𝒮) {Y Z Z' c'} (y : V.IsSubOn T Y) (p : c.IsPiece U Z Z' c') (d : Disjoint (B.sites ∪ T) U) :
    |t.on c (c.emb A Y ⊓ limit Z) (c.emb A Y ⊓ limit Z') - (rk (limit Z') - rk (limit Z)) * t.val c' Y| ≤ C * V.err Y * (rk (limit Z') - rk (limit Z)) := by
  have k {Z} (z : c.IsSub U Z) := ((IsSub.isTrue s ⟨T, y⟩).lattice (.value p.1 (d.mono_left Set.subset_union_left) z)).1
  have e Z : limit (c.part Y ⊓ Z) = c.emb A Y ⊓ limit Z := c.limit_part s Y ▸ ultralimit_inf ..
  rw [← e, ← e, t.on_limit (k p.2) (k p.3) (inf_le_inf_left _ p.le), t.val_eq s ⟨T, y⟩]
  obtain ⟨_, x, rfl, h, d⟩ := y.exists_kernel p.1 d
  simpa only [Ground.Cell.part_ker] using t.piece p h d

variable (s : B.SplitsAt 𝒮) (pos : 0 ≤ C) {X Y Z : A.L.Sub Unit} (c)
include s

theorem abs_val (y : V.IsSub Y) : |t.val c Y| ≤ rk Y := by simpa [val] using t.abs_on .bot (y.isLimit (c := c) s) bot_le

theorem val_spectator (y : V.IsSubOn T Y) (o : On (B.sites ∪ T)ᶜ Z) : V.IsSub (Y ⊓ Z) ∧ |t.val c (Y ⊓ Z) - rk Z * t.val c Y| ≤ C * V.err Y * rk Z := by
  obtain ⟨z, rfl, l⟩ := exists_ker (B.countable.union y.1) o
  obtain ⟨U, sub, k, l⟩ := l.exists_countable
  have d := Set.subset_compl_iff_disjoint_left.1 sub
  have v : V.IsKernel U z := ⟨k, d.mono_left Set.subset_union_left, l.mono Set.subset_union_right, fun a m o =>
    keeps_ker.2 ⟨_, Apart.commute ⟨U, l, o⟩⟩⟩
  have both := (IsSub.lattice ⟨T, y⟩ ⟨U, v.isSubOn⟩).1
  obtain ⟨T', x, rfl, h, d⟩ := y.exists_kernel k d
  obtain ⟨w, e⟩ := ker_surjective (x.ker ⊓ z.ker)
  rw [t.val_eq s both, t.val_eq s ⟨T, y⟩, c.part_ker, Op.rk_ker]
  exact ⟨both, by rw [← e, c.part_ker]; exact t.spectator c h (l.mono d.subset_compl_left) e⟩

include pos

theorem val_near (x : V.IsSub X) (y : V.IsSub Y) : t.val c X ≤ t.val c Y + (1 + 2 * C) * dist X Y + C * V.irr X := by
  simpa [val] using t.on_near (x.isLimit (c := c) s) (y.isLimit s) pos

theorem val_step (x : V.IsSub X) (y : V.IsSub Y) (l : X ≤ Y) (a : V.irr X ≤ e) (b : V.irr Y ≤ e) :
    t.val c Y - t.val c X - t.on c (c.emb A X) (c.emb A Y) ∈ Set.Icc 0 (3 * C * e) := by
  obtain ⟨u, v⟩ := t.on_add .bot (x.isLimit (c := c) s) (y.isLimit s) bot_le ((c.emb A).mono l)
  exact ⟨u, v.trans (by simp only [irregularity_emb, irregularity_emb']; nlinarith [irregularity_le V.d_sq X Y])⟩

theorem val_modular (x : V.IsSub X) (y : V.IsSub Y) (a : V.irr X ≤ e) (b : V.irr Y ≤ e) (i : V.irr (X ⊓ Y) ≤ e) (j : V.irr (X ⊔ Y) ≤ e) :
    |t.val c X + t.val c Y - t.val c (X ⊓ Y) - t.val c (X ⊔ Y)| ≤ 5 * C * e := by
  obtain ⟨p, q⟩ := t.val_step c s pos (x.lattice y).1 x inf_le_left i a
  obtain ⟨u, v⟩ := t.val_step c s pos y (x.lattice y).2 le_sup_right b j
  have := t.on_iso (x.isLimit (c := c) s) (y.isLimit s)
  rw [← Hom.map_inf, ← Hom.map_sup, irregularity_emb, abs_le] at this
  rw [abs_le]; constructor <;> nlinarith [irregularity_le V.d_sq Y (X ⊔ Y)]

end Test
end Tuple
end FormsAsCovers.Summit.Prime
