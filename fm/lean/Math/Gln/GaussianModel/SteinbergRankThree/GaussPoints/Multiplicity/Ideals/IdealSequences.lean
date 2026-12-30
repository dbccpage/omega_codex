import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.SystemsWithIdeal
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Powers

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {P : Type} {S : P → Set Site} {N A : F.Sub Unit} {T : Set Site} {p : P}

namespace Marked

theorem layout_spec {X : Sys F} (l : Layout X T) (n : On T N) (a : On T A) (m) : On (l.S ∪ ⋃ i < m, l.g i '' T) (l.source m N) ∧
    On (l.S ∪ ⋃ i < m, l.g i '' T) (l.kernel m A) ∧ Maass.sys (l.source m N) (l.kernel m A) = X * Maass.sys N A ^ m := by
  induction m with
  | zero => simpa [Layout.source, Layout.kernel] using ⟨l.on_N, l.on_A, l.sys_eq⟩
  | succ m h =>
    have s : l.source (m + 1) N = l.source m N ⊓ perm (l.g m) N := by simp only [Layout.source, range_add_one, inf_insert]; ac_rfl
    have t : l.kernel (m + 1) A = l.kernel m A ⊔ perm (l.g m) A := by simp only [Layout.kernel, range_add_one, sup_insert]; ac_rfl
    rw [s, t, Set.biUnion_lt_succ, ← Set.union_assoc, ← sys_mul_of_disjoint _ h.1 h.2.1 (On.image n _) (On.image a _)]
    · exact ⟨Class.inf _ (On.inl h.1) (On.inr (On.image n _)), Class.sup _ (On.inl h.2.1) (On.inr (On.image a _)), by simp [h.2.2, pow_succ, mul_assoc]⟩
    · exact (l.copies.shared m).union_left (Set.disjoint_iUnion₂_left.2 fun i lt => l.copies.pairwise lt.ne)

variable (k S N A p) in
structure WordSiteData where
  T : Set Site
  l : Layout (1 : Sys F) T
  subset : S p ⊆ T
  on_N : On T N
  on_A : On T A
  «over» : (Maass.sys N A).Over k ⊤

theorem nonempty_parameterData (c : (S p).Countable) (n : k N) (pos : 0 < exc N A) : Nonempty (WordSiteData k S N A p) :=
  let ⟨_, t, u, v⟩ := Sys.exists_sites N A
  let ⟨g, h, _⟩ := exists_copies ℕ Set.countable_empty (c.union t) Set.countable_empty (by simp)
  ⟨_, ⟨⊤, ⊥, ∅, g, rfl, by simp, c.union t, Class.top _, Class.bot _, h⟩, Set.subset_union_left, On.inr u, On.inr v, Sys.over_sys.2 ⟨n, trivial, pos⟩⟩

namespace WordSiteData
variable (q : WordSiteData k S N A p)

theorem const : k q.l.N := (Sys.over_sys.1 (q.l.sys_eq ▸ Sys.Over.one (F := ⊤))).1

def words (m j : ℕ) : Marked k S :=
  have h := layout_spec q.l q.on_N q.on_A m
  have o := Sys.over_sys.1 (h.2.2 ▸ Sys.Over.one.mul (q.over.pow m))
  ⟨_, q.l.source m N, q.l.kernel m A, q.l.parametrisedWords N (fun _ y => y p) m j,
    q.l.countable.union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => q.l.countable'.image _), h.1, h.2.1, o.1, o.2.2,
    Poly.poly_parametrisedWords (by simpa using Poly.var (k := k) (S := S) (T := q.T) 1 p (by simpa using q.subset)) _ q.const (Sys.over_sys.1 q.over).1 q.on_N m j⟩

theorem sys_words (m j) : (q.words m j).sys = asSystem k (Maass.sys N A) ^ m :=
  Subtype.ext ((layout_spec q.l q.on_N q.on_A m).2.2.trans (by rw [asSystem_eq q.over, one_mul]; rfl))

theorem words_I {B : Fibre k} {y : P → B.κ.Sub Unit} (o : On (S p) (y p)) (l : y p ≤ B.c N) (m j) : (q.words m j).I B y = q.l.words m B N (y p) j :=
  q.l.specialised_ideal_words_eq_words (I := fun _ y => y p) q.const (Sys.over_sys.1 q.over).1 q.on_N (On.mono o q.subset) l m j

end WordSiteData
end Marked

variable (F P) in
inductive Term
  | zero
  | piece (N A : F.Sub Unit) (p : P) (r : ℝ)
  | add (t u : Term)
  | inf (a : Letters F) (t u : Term)
  | scale (c : ℝ≥0) (pos : 0 < c) (d : ℝ) (t : Term)

namespace Term

def smul (c : ℝ≥0) (t : Term F P) : Term F P := if h : 0 < c then scale c h 0 t else zero

def order (B : Fibre k) (y : P → B.κ.Sub Unit) : Term F P → B.Arc → ℝ≥0∞
  | zero => 0
  | piece N A p r => (·.ord r (N ⊓ A) (y p))
  | add t u => t.order B y + u.order B y
  | inf _ t u => t.order B y ⊓ u.order B y
  | scale c _ _ t => c • t.order B y

def Valid (B : Fibre k) (y : P → B.κ.Sub Unit) : Term F P → Prop
  | zero => True
  | piece N A p r => k N ∧ y p ≤ B.c N ∧ r ≤ exc N A
  | add t u | inf _ t u => t.Valid B y ∧ u.Valid B y
  | scale _ _ _ t => t.Valid B y

variable (k S) in
open Classical in
def ideal (δ : ℝ) : Term F P → ℝ → Marked k S
  | zero, _ => .whole 1
  | piece N A p r, s => if q : Nonempty (Marked.WordSiteData k S N A p) then q.some.words ⌊s * exc N A⌋₊ ⌈s * (r - δ)⌉₊ else .whole 1
  | add t u, s => (t.ideal δ s).mul (u.ideal δ s)
  | inf a t u, s => (t.ideal δ s).join (u.ideal δ s) (a.power k s)
  | scale c _ d t, s => t.ideal δ (s * c - d)

variable {B : Fibre k} {y : P → B.κ.Sub Unit} {t u : Term F P} {a b : Letters F} {r : ℝ}

theorem order_smul (c) : (t.smul c).order B y = c • t.order B y := by unfold smul; split_ifs <;> simp_all [order]

theorem Valid.smul (v : t.Valid B y) (c) : (t.smul c).Valid B y := by unfold Term.smul; split_ifs <;> trivial

theorem Valid.inside (v : t.Valid B y) (o : ∀ p, On (S p) (y p)) (δ s) : (t.ideal k S δ s).Inside y := by
  induction t generalizing s with
  | zero => exact Marked.inside_whole ..
  | piece => rw [ideal]; split_ifs with q; exacts [(q.some.words_I (o _) v.2.1 ..).trans_le inf_le_left, Marked.inside_whole ..]
  | add _ _ a b => exact (a v.1 s).mul (b v.2 s)
  | inf _ _ _ a b => exact (a v.1 s).join (b v.2 s)
  | scale _ _ _ _ a => exact a v _

variable (k) in
def Uses (t : Term F P) (a : Letters F) : Prop := ∀ S δ s, (t.ideal k S δ s).sys ∣ a.power k s

theorem uses_zero : (zero : Term F P).Uses k a := fun _ _ _ => by simp [ideal, Marked.sys_whole]

theorem uses_piece : (piece N A p r).Uses k (.single (sys N A) (exc N A).toNNReal) := fun _ _ _ => by
  rw [ideal]; split_ifs <;> simp [Marked.sys_whole, Marked.WordSiteData.sys_words]

namespace Uses
variable (h : t.Uses k a)
include h

theorem mono (l : a ≤ b) : t.Uses k b := fun S δ s => (h S δ s).trans (Letters.power_dvd l)

theorem add (g : u.Uses k b) : (t.add u).Uses k (a + b) := fun S δ s => by
  rw [ideal, Marked.sys_mul]; exact (mul_dvd_mul (h S δ s) (g S δ s)).trans Letters.power_mul_dvd

theorem inf (g : u.Uses k a) : (t.inf a u).Uses k a := fun S δ s => (Marked.sys_join (h S δ s) (g S δ s)).dvd

theorem smul (c) : (t.smul c).Uses k (c • a) := by
  unfold Term.smul; split_ifs
  exacts [fun S δ s => by rw [ideal, sub_zero, Letters.power_smul]; apply h, uses_zero]

end Uses
end Term

def Cell.term (π : F.Sub Unit → P) : Cell F → Term F P
  | piece N A C r => .piece N A (π C) r
  | add Γ Δ => .add (Γ.term π) (Δ.term π)
  | inf Γ Δ => .inf (Γ.letters + Δ.letters) (Γ.term π) (Δ.term π)
  | smul c Γ => (Γ.term π).smul c

theorem Cell.uses (π : F.Sub Unit → P) : ∀ Γ : Cell F, (Γ.term π).Uses k Γ.letters
  | piece .. => Term.uses_piece
  | add Γ Δ => (Γ.uses π).add (Δ.uses π)
  | inf Γ Δ => ((Γ.uses π).mono le_self_add).inf ((Δ.uses π).mono le_add_self)
  | smul c Γ => (Γ.uses π).smul c

theorem Cell.Valid.term {V : Hodge.Polarised F} {Γ : Cell F} (v : Γ.Valid V) {B : Fibre V.const} {x : B.Rat} {π} {y : P → B.κ.Sub Unit}
    (e : ∀ C ∈ Γ.params, y (π C) = x.x C) : (Γ.term π).Valid B y ∧ (Γ.term π).order B y = Γ.order x := by
  induction Γ with
  | piece _ _ C => exact ⟨⟨v.1, e C rfl ▸ x.const v.1 ▸ x.x.mono v.2.2.1, v.2.2.2.1⟩, by simp [Cell.term, Term.order, order, e C rfl, v.2.1]⟩
  | add _ _ a b | inf _ _ a b => simp [Cell.term, Term.order, Term.Valid, order, a v.1 fun C m => e C (.inl m), b v.2 fun C m => e C (.inr m)]
  | smul c _ a => exact (a v e).imp (·.smul c) fun e => by rw [Cell.term, Term.order_smul, e, order]

theorem Fibre.Order.exists_term {B : Fibre k} {a h} (o : B.Order a h) (π : B.κ.Sub Unit → P) : ∃ t : Term F P, t.Uses k a ∧
    ∀ (B' : Fibre k) (y : P → B'.κ.Sub Unit) (f : B'.Arc → B.Arc), (∀ N Y, k N → Y ≤ B.c N → y (π Y) ≤ B'.c N) →
      (∀ (w : B'.Arc) r A Y, w.ord r A (y (π Y)) = (f w).ord r A Y) → t.Valid B' y ∧ t.order B' y = h ∘ f := by
  induction o with
  | zero => exact ⟨.zero, Term.uses_zero, fun _ _ _ _ _ => ⟨trivial, rfl⟩⟩
  | @sub N A Y r n i le => exact ⟨.piece N A (π Y) r, Term.uses_piece, fun _ _ _ l e => ⟨⟨n, l N Y n i, le⟩, funext fun w => e w ..⟩⟩
  | add _ _ x z =>
    obtain ⟨t, a, x⟩ := x; obtain ⟨u, b, z⟩ := z
    exact ⟨_, a.add b, fun B y f l e => ⟨⟨(x B y f l e).1, (z B y f l e).1⟩, congrArg₂ (· + ·) (x B y f l e).2 (z B y f l e).2⟩⟩
  | inf _ _ x z =>
    obtain ⟨t, a, x⟩ := x; obtain ⟨u, b, z⟩ := z
    exact ⟨_, a.inf b, fun B y f l e => ⟨⟨(x B y f l e).1, (z B y f l e).1⟩, congrArg₂ (· ⊓ ·) (x B y f l e).2 (z B y f l e).2⟩⟩
  | smul c _ x =>
    obtain ⟨t, a, x⟩ := x
    exact ⟨_, a.smul c, fun B y f l e => (x B y f l e).imp (·.smul c) fun e => by rw [Term.order_smul, e]; rfl⟩
  | mono _ l x => exact x.imp fun _ => .imp_left (·.mono l)
  | @split _ _ _ c _ p q _ x =>
    obtain rfl | n := eq_or_ne c 0
    · simpa using x
    obtain ⟨t, a, x⟩ := x
    exact ⟨.scale 1 one_pos (c : ℝ)⁻¹ t, fun S δ s => by simpa [Term.ideal] using (a S δ _).trans (Letters.power_split p q n),
      by simpa only [Term.order, one_smul] using! x⟩

end SteinbergRankThree.Gauss
