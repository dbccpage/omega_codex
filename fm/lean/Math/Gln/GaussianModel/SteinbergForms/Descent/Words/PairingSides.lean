import Gln.GaussianModel.SteinbergForms.Descent.Words.Presentations

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Lin.Sub Finset
variable {Ω : Lin} [Tensor Ω] {I : Type} [Fintype I] [DecidableEq I] {ι : Type*} {η u v f g k : ι → ℝ} {R X Y M : ι → Obj Ω} {C : ι → Class Ω}
set_option linter.unusedSectionVars false

theorem Small.div (h : Small (fun i => v i * u i) f) (p : ∀ i, 0 < u i) : Small v fun i => f i / u i :=
  (h.mul (.of_le fun i => le_refl (u i)⁻¹) fun i => (inv_pos.2 (p i)).le).cast fun i => mul_inv_cancel_right₀ (p i).ne' _

theorem Small.small_mul_of_small_div (h : Small v fun i => f i / u i) (p : ∀ i, 0 < u i) : Small (fun i => v i * u i) f :=
  (h.mul (.of_le fun i => le_refl (u i)) (p · |>.le)).mono fun i => (div_mul_cancel₀ _ (p i).ne').ge

theorem Near.div (h : Near (fun i => v i * u i) f g) (p : ∀ i, 0 < u i) : Near v (fun i => f i / u i) fun i => g i / u i :=
  ⟨by simpa [sub_div] using h.le.div p, by simpa [sub_div] using h.ge.div p⟩

def Bounded (f : ι → ℝ) : Prop := Small (fun _ => 1) fun i => |f i|

theorem Near.bounded_mul (h : Near u f g) (b : Bounded k) : Near u (fun i => k i * f i) fun i => k i * g i :=
  .of_abs (by simpa [← mul_sub] using Small.mul b h.abs fun _ => abs_nonneg _)

variable (Ω I η) in
structure Stem where
  (priv mark : ι → Set Site)
  N : ι → Mod Ω I
  unit : ι → ℝ
  coins : Finset I
  d : ℕ
  unit_pos (i : ι) : 0 < unit i
  on_top (i : ι) (t : Finset I) : On (priv i) (N i t).top
  on_rel (i : ι) (t : Finset I) : On (priv i ∪ mark i) (N i t).rel
  bound (t : Finset I) : Small unit fun i => (N i t).dim
  vanish {t c : Finset I} : t ∪ c ⊆ coins → Disjoint t c → d < #c → Small (fun i => η i * unit i) fun i => ((N i).cut c t).dim

variable (Ω ι) in
structure Comb (α : Type) where
  (coeff unit : α → ι → ℝ)
  obj : α → ι → Obj Ω

variable {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

def Comb.on (A : Comb Ω ι α) (R : ι → Obj Ω) (i : ι) : ℝ := ∑ a, A.coeff a i * ((A.obj a i * R i).dim / A.unit a i)

def Comb.pair (A : Comb Ω ι α) (M : ι → Obj Ω) (B : Comb Ω ι β) (i : ι) : ℝ := ∑ b, B.coeff b i * (A.on (fun i => M i * B.obj b i) i / B.unit b i)

namespace Stem
variable (L : Stem Ω I η)

structure Holds (i : ι) (X : Obj Ω) : Prop where
  top : On (L.priv i) X.top
  rel : On (L.priv i ∪ L.mark i) X.rel

variable {L} in
theorem Holds.on {i X} (h : L.Holds i X) : X.In (On (L.priv i ∪ L.mark i)) := ⟨On.inl h.top, h.rel⟩

theorem holds (i t) : L.Holds i (L.N i t) := ⟨L.on_top i t, L.on_rel i t⟩
theorem holds_cut (i c t) : L.Holds i ((L.N i).cut c t) := ⟨L.on_top i t, (Mod.cut_in (L.holds i · |>.on)).rel⟩

variable (v R) in
structure IsRoot : Prop where
  top (i : ι) : On (L.priv i ∪ L.mark i)ᶜ (R i).top
  rel (i : ι) : On (L.priv i)ᶜ (R i).rel
  bound : ∃ Z : ι → Ω.Sub Unit, (∀ i, On (L.priv i ∪ L.mark i)ᶜ (Z i) ∧ Z i ≤ (R i).rel) ∧ Small v fun i => exc (R i).top (Z i)

variable (v R) in
structure IsRegular : Prop extends L.IsRoot v R where
  step {t c : Finset I} {k : I} : insert k (t ∪ c) ⊆ L.coins → Disjoint t c → k ∉ t → k ∉ c → Small (fun i => η i * (L.unit i * v i)) fun i =>
    ((L.N i).cut (insert k c) t * R i).dim + ((L.N i).cut c (insert k t) * R i).dim - ((L.N i).cut c t * R i).dim

variable (C u X) in
structure Flat : Prop where
  pos (i : ι) : 0 < u i
  holds (i : ι) : L.Holds i (X i)
  mem (i : ι) : (X i).In (C i)
  bound : Small u fun i => (X i).dim
  exact {v : ι → ℝ} {n : ℕ} (κ : Fin n → ℝ) (R : Fin n → ι → Obj Ω) : (∀ r, L.IsRegular v (R r) ∧ ∀ i, (R r i).In (C i)) →
    (∀ i Z, L.Holds i Z → 0 ≤ ∑ r, κ r * (Z * R r i).dim) →
    (∀ t ⊆ L.coins, Small (fun i => η i * (L.unit i * v i)) fun i => ∑ r, κ r * (L.N i t * R r i).dim) →
      Small (fun i => η i * (u i * v i)) fun i => ∑ r, κ r * (X i * R r i).dim

variable (C) in
def Good (A : Comb Ω ι α) : Prop := ∀ a, Bounded (A.coeff a) ∧ L.Flat (A.unit a) (A.obj a) C

variable (C) in
def Same (A : Comb Ω ι α) (B : Comb Ω ι β) : Prop := ∀ ⦃v R⦄, L.IsRegular v R → (∀ i, (R i).In (C i)) → Near (fun i => η i * v i) (A.on R) (B.on R)

def free (c : α → ι → ℝ) (t : α → Finset I) : Comb Ω ι α := ⟨c, fun _ => L.unit, fun a i => L.N i (t a ∩ L.coins)⟩

variable {L}

theorem IsRoot.under (h : L.IsRoot v R) {X Y : ι → Ω.Sub Unit} (l : Under u X Y) (x : ∀ i, On (L.priv i ∪ L.mark i) (X i))
    (y : ∀ i, On (L.priv i ∪ L.mark i) (Y i)) : Under (fun i => u i * v i) (fun i => X i ⊓ (R i).top) fun i => Y i ⊓ (R i).top ⊔ X i ⊓ (R i).rel := by
  obtain ⟨Z, z, b⟩ := h.bound
  refine (Small.mul l b (by simp)).mono fun i => ?_
  rw [← Obj.dim_of (X i), ← Obj.dim_of (R i).top, ← Obj.dim_mul (.of (x i) (y i)) (.of (h.top i) (z i).1)]
  exact excess_mono₃ le_rfl (sup_le_sup (inf_le_inf_right _ inf_le_right) (inf_le_inf_left _ (inf_le_right.trans (z i).2)))

theorem IsRoot.small (h : L.IsRoot v R) (x : ∀ i, L.Holds i (X i)) (b : Small u fun i => (X i).dim) : Small (fun i => u i * v i) fun i => (X i * R i).dim :=
  h.under b (x · |>.on.top) (x · |>.rel)

theorem IsRegular.regular (h : L.IsRegular v R) : Regular (fun i => η i * (L.unit i * v i)) (fun i => L.N i * .const (R i)) ∅ L.coins L.d := by
  have e (i t c) := Mod.cut_mul (t := t) (c := c) (L.holds i · |>.on) (h.top i)
  exact ⟨fun _ a b c d => by simpa only [e] using h.step a b c d,
    fun _ a b c => by simp only [e]; exact (h.small (L.holds_cut · _ _) (L.vanish a b c)).cast⟩

theorem good_free {c : α → ι → ℝ} {t} (b : ∀ a, Bounded (c a)) (m : ∀ i t, (L.N i t).In (C i)) : L.Good C (L.free c t) := fun a =>
  ⟨b a, L.unit_pos, (L.holds · _), (m · _), L.bound _, fun _ _ _ _ h => h _ inter_subset_right⟩

theorem Same.exact {A : Comb Ω ι α} {B : Comb Ω ι β} (h : L.Same C A B) (g : L.Good C B) {n : ℕ} (κ : Fin n → ℝ) (R : Fin n → ι → Obj Ω)
    (r : ∀ r, L.IsRegular v (R r) ∧ ∀ i, (R r i).In (C i)) (p : ∀ i Z, L.Holds i Z → 0 ≤ ∑ r, κ r * (Z * R r i).dim)
    (s : ∀ t ⊆ L.coins, Small (fun i => η i * (L.unit i * v i)) fun i => ∑ r, κ r * (L.N i t * R r i).dim) :
    Small (fun i => η i * v i) fun i => ∑ a, A.coeff a i * ((∑ r, κ r * (A.obj a i * R r i).dim) / A.unit a i) := by
  have e {α : Type} [Fintype α] (A : Comb Ω ι α) (i) : ∑ a, A.coeff a i * ((∑ r, κ r * (A.obj a i * R r i).dim) / A.unit a i) = ∑ r, κ r * A.on (R r) i := by
    simp only [Comb.on, sum_div, mul_sum]; rw [sum_comm]; congr! 2; ring
  refine ((Near.sum (s := univ) fun x _ => (h (r x).1 (r x).2).const_mul (κ x)).add (.sum (s := univ) fun b _ => (Near.div (g := fun _ => 0)
    ⟨by simp only [sub_zero]; exact ((g b).2.exact κ R r p s).cast, .of_nonpos fun i => sub_nonpos.2 (p i _ ((g b).2.holds i))⟩
      (g b).2.pos).bounded_mul (g b).1)).le.mono fun i => ?_
  simp [e]

variable (L) (L' : Stem Ω I η) in
structure Joins (M : ι → Obj Ω) : Prop where
  disjoint (i : ι) : Disjoint (L.priv i ∪ L.mark i) (L'.priv i ∪ L'.mark i)
  top (i : ι) : On (L.priv i ∪ L.mark i)ᶜ (M i).top
  rel (i : ι) : On (L.priv i)ᶜ (M i).rel
  step {t c t' c' : Finset I} {k : I} : t' ∪ c' ⊆ L'.coins → Disjoint t' c' → insert k (t ∪ c) ⊆ L.coins → Disjoint t c → k ∉ t → k ∉ c →
    Small (fun i => η i * (L.unit i * L'.unit i)) fun i => letI R := M i * (L'.N i).cut c' t'
      ((L.N i).cut (insert k c) t * R).dim + ((L.N i).cut c (insert k t) * R).dim - ((L.N i).cut c t * R).dim

variable {L' : Stem Ω I η}

theorem Joins.isRoot (h : L.Joins L' M) (y : ∀ i, L'.Holds i (Y i)) (b : Small v fun i => (Y i).dim) : L.IsRoot v fun i => M i * Y i := by
  have o (i) := (y i).on.on (h.disjoint i).subset_compl_left
  refine ⟨fun i => Class.inf _ (h.top i) (o i).top, fun i => ?_, _, fun i => ⟨Class.inf _ (h.top i) (o i).rel, le_sup_right⟩, b.mono fun i => ?_⟩
  · rw [Obj.mul_rel]; sites [h.top i, h.rel i, (o i).top, (o i).rel]
  · rw [Obj.mul_top, inf_comm, inf_comm (M i).top]; exact excess_inf_right_le ..

namespace Joins
variable (h : L.Joins L' M) (h' : L'.Joins L M)
include h h'

theorem swap {i X Y} (x : L.Holds i X) (y : L'.Holds i Y) : X * (M i * Y) = Y * (M i * X) := by
  have a {L L' : Stem Ω I η} (h : L.Joins L' M) {X} (x : L.Holds i X) : X.pair.Apart (M i).pair :=
    ⟨On.indep_compl x.on.top (h.top i), On.indep_compl x.rel (h.top i), On.indep_compl x.top (h.rel i)⟩
  rw [← Obj.mul_assoc (a h x) ((x.on.on (h.disjoint i).subset_compl_right).pair.apart y.on.pair) (a h' y).symm, mul_comm, mul_comm X]

theorem comm {A : Comb Ω ι α} {B : Comb Ω ι β} (a : ∀ a i, L.Holds i (A.obj a i)) (b : ∀ a i, L'.Holds i (B.obj a i)) : A.pair M B = B.pair M A := by
  ext i; simp only [Comb.pair, Comb.on, sum_div, mul_sum]; rw [sum_comm]; congr! 2; rw [h.swap h' (a ..) (b ..)]; ring

variable (m : ∀ i, (M i).In (C i)) (n : ∀ i t, (L.N i t).In (C i))
include m n

theorem isRegular (y : L'.Flat v Y C) : L.IsRegular v fun i => M i * Y i := by
  refine ⟨h.isRoot y.holds y.bound, fun {t c k} a b p q => ?_⟩
  have r {t c} (a : t ∪ c ⊆ L.coins) (b : Disjoint t c) : (L'.IsRegular L.unit fun i => M i * (L.N i).cut c t) ∧ ∀ i, (M i * (L.N i).cut c t).In (C i) :=
    ⟨⟨h'.isRoot (L.holds_cut · _ _) ((L.bound t).mono fun _ => Mod.dim_cut_le _), h'.step a b⟩, fun i => (m i).mul (Mod.cut_in (n i))⟩
  let R := ![fun i => M i * (L.N i).cut (insert k c) t, fun i => M i * (L.N i).cut c (insert k t), fun i => M i * (L.N i).cut c t]
  have e {i Z} (z : L'.Holds i Z) : ∑ r, ![1, 1, -1] r * (Z * R r i).dim = ((L.N i).cut (insert k c) t * (M i * Z)).dim +
      ((L.N i).cut c (insert k t) * (M i * Z)).dim - ((L.N i).cut c t * (M i * Z)).dim := by
    simp [Fin.sum_univ_three, R, h.swap h' (L.holds_cut ..) z, sub_eq_add_neg]
  refine Small.mono (y.exact (v := L.unit) ![1, 1, -1] R ?_ (fun i Z z => ?_) fun s l =>
    .mono (h.step (c' := ∅) (t' := s) (by simpa) (by simp) a b p q).cast fun i => ?_).cast fun i => (e (y.holds i)).ge
  · intro x; fin_cases x
    exacts [r (by rwa [union_insert]) (disjoint_insert_right.2 ⟨p, b⟩), r (by rwa [insert_union]) (disjoint_insert_left.2 ⟨q, b⟩), r ((subset_insert ..).trans a) b]
  · simp only [e z, ← Mod.cut_mul (R := M i * Z) (L.holds i · |>.on) (Class.inf _ (h.top i) (z.on.on (h.disjoint i).subset_compl_left).top),
      ← Mod.excess_kernel, exc_nonneg]
  · rw [e (L'.holds i s), Mod.cut_empty]

theorem same {A : Comb Ω ι α} {B : Comb Ω ι β} {D : Comb Ω ι α'} (s : L.Same C A B) (g : L'.Good C D) : Near η (A.pair M D) (B.pair M D) :=
  .sum fun b _ => ((s (h.isRegular h' m n (g b).2) fun i => (m i).mul ((g b).2.mem i)).div (g b).2.pos).bounded_mul (g b).1

theorem same₂ (n' : ∀ i t, (L'.N i t).In (C i)) {A : Comb Ω ι α} {B : Comb Ω ι β} {A' : Comb Ω ι α'} {B' : Comb Ω ι β'} (s : L.Same C A B)
    (s' : L'.Same C A' B') (g : L.Good C B) (g' : L'.Good C A') (b : ∀ a i, L'.Holds i (B'.obj a i)) : Near η (A.pair M A') (B.pair M B') := by
  refine (h.same h' m n s g').trans ?_
  rw [h.comm h' (g · |>.2.holds) (g' · |>.2.holds), h.comm h' (g · |>.2.holds) b]; exact h'.same h m n' s' g

end Joins

variable (L C α) in
structure Side where
  (coeff uf uw : α → ι → ℝ)
  (flat wild : α → ι → Obj Ω)
  ul : ι → ℝ
  limit : ι → Obj Ω
  bounded (a : α) : Bounded (coeff a)
  twigs (i : ι) (t : Finset I) : (L.N i t).In (C i)
  flat_spec (a : α) : (∀ i, 0 < uf a i ∧ L.Holds i (flat a i)) ∧ Small (uf a) fun i => (flat a i).dim
  wild_spec (a : α) : (∀ i, 0 < uw a i ∧ L.Holds i (wild a i) ∧ (wild a i).In (C i)) ∧ Small (uw a) fun i => (wild a i).dim
  limit_spec : (∀ i, 0 < ul i ∧ L.Holds i (limit i) ∧ (limit i).In (C i)) ∧ Small ul fun i => (limit i).dim
  partner (a : α) : ∃ (b : α) (c : Word I → ι → ℝ), (∀ w, Bounded (c w)) ∧
    L.Same (fun _ => ⊤) ⟨1, uf ∘ ![a, b], flat ∘ ![a, b]⟩ (L.free c (·.1.toFinset)) ∧ L.Same C ⟨1, uw ∘ ![a, b], wild ∘ ![a, b]⟩ (L.free c (·.1.toFinset))
  same : L.Same C ⟨1, fun _ : Unit => ul, fun _ => limit⟩ ⟨coeff, uw, wild⟩

theorem bounded_one : Bounded (1 : ι → ℝ) := Small.of_le (by simp)

theorem Same.flat {u : α → ι → ℝ} {X} {B : Comb Ω ι β} (h : L.Same C ⟨1, u, X⟩ B) (g : L.Good C B) (x : ∀ a i, 0 < u a i ∧ L.Holds i (X a i) ∧ (X a i).In (C i))
    (a) (b : Small (u a) fun i => (X a i).dim) : L.Flat (u a) (X a) C :=
  ⟨(x a · |>.1), (x a · |>.2.1), (x a · |>.2.2), b, fun κ R r p s => (((h.exact g κ R r p s).mono fun i => by
    simpa using single_le_sum (fun b _ => div_nonneg (p i _ (x b i).2.1) (x b i).1.le) (mem_univ a)).small_mul_of_small_div (x a · |>.1)).cast⟩

namespace Side
variable (A : L.Side C α) (B : L'.Side C β)

theorem flat_flat (a) : L.Flat (A.uf a) (A.flat a) fun _ => ⊤ :=
  have ⟨_, _, b, s, _⟩ := A.partner a
  s.flat (good_free b fun _ _ => ⟨trivial, trivial⟩) (fun _ i => ((A.flat_spec _).1 i).imp_right (⟨·, trivial, trivial⟩)) 0 (A.flat_spec a).2

theorem flat_wild (a) : L.Flat (A.uw a) (A.wild a) C :=
  have ⟨_, _, b, _, s⟩ := A.partner a; s.flat (good_free b A.twigs) (fun _ => (A.wild_spec _).1) 0 (A.wild_spec a).2

theorem flat_limit : L.Flat A.ul A.limit C := A.same.flat (fun a => ⟨A.bounded a, A.flat_wild a⟩) (fun _ => A.limit_spec.1) () A.limit_spec.2

theorem near (h : L.Joins L' M) (h' : L'.Joins L M) (m : ∀ i, (M i).In (C i))
    (le : ∀ a b i, (A.wild a i * (M i * B.wild b i)).dim / A.uw a i / B.uw b i ≤ (A.flat a i * (M i * B.flat b i)).dim / A.uf a i / B.uf b i) :
    Near η (fun i => ∑ a, ∑ b, A.coeff a i * (B.coeff b i * ((A.flat a i * (M i * B.flat b i)).dim / A.uf a i / B.uf b i)))
      fun i => (A.limit i * (M i * B.limit i)).dim / A.ul i / B.ul i := by
  refine .trans (g := fun i => ∑ a, ∑ b, A.coeff a i * (B.coeff b i * ((A.wild a i * (M i * B.wild b i)).dim / A.uw a i / B.uw b i)))
    (.sum fun a _ => .sum fun b _ => .bounded_mul (.bounded_mul ⟨?_, .of_nonpos fun i => sub_nonpos.2 (le a b i)⟩ (B.bounded b)) (A.bounded a))
    ((h.same₂ h' m A.twigs B.twigs A.same B.same (fun a => ⟨A.bounded a, A.flat_wild a⟩) (fun _ => ⟨bounded_one, B.flat_limit⟩)
      fun b => (B.flat_wild b).holds).symm.congr fun i => ?_)
  · obtain ⟨a', c, x, f, w⟩ := A.partner a
    obtain ⟨b', c', x', f', w'⟩ := B.partner b
    have t (X : Obj Ω) : X.In ⊤ := ⟨trivial, trivial⟩
    refine ((h.same₂ h' (fun _ => t _) (fun _ _ => t _) (fun _ _ => t _) f f' (good_free x fun _ _ => t _) (fun _ => ⟨bounded_one, B.flat_flat _⟩)
      fun _ _ => L'.holds ..).trans (h.same₂ h' m A.twigs B.twigs w w' (good_free x A.twigs) (fun _ => ⟨bounded_one, B.flat_wild _⟩)
        fun _ _ => L'.holds ..).symm).le.mono fun i => ?_
    simp only [Comb.pair, Comb.on, Fin.sum_univ_two, Pi.one_apply, one_mul, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_div]
    linarith [le a b' i, le a' b i, le a' b' i]
  simp only [Comb.pair, Comb.on, Fintype.sum_unique (ι := Unit), Pi.one_apply, one_mul, sum_div, mul_sum]; rw [sum_comm]; congr! 3; ring

theorem exact {n : ℕ} (κ : Fin n → ℝ) (M : Fin n → ι → Obj Ω) (h : ∀ r, L.Joins L' (M r)) (h' : ∀ r, L'.Joins L (M r))
    (p : ∀ i X Y, L.Holds i X → L'.Holds i Y → 0 ≤ ∑ r, κ r * (X * (M r i * Y)).dim)
    (s : ∀ t ⊆ L.coins, ∀ t' ⊆ L'.coins, Small (fun i => η i * (L.unit i * L'.unit i)) fun i => ∑ r, κ r * (L.N i t * (M r i * L'.N i t')).dim) (a b) :
    Small (fun i => η i * (A.uf a i * B.uf b i)) fun i => ∑ r, κ r * (A.flat a i * (M r i * B.flat b i)).dim := by
  have t (X : Obj Ω) : X.In ⊤ := ⟨trivial, trivial⟩
  have y := B.flat_flat b
  refine (A.flat_flat a).exact κ (fun r i => M r i * B.flat b i) (fun r => ⟨(h r).isRegular (h' r) (fun _ => t _) (fun _ _ => t _) y, fun _ => t _⟩)
    (fun i Z z => p i Z _ z (y.holds i)) fun c l => ?_
  have e {i Z} (z : L'.Holds i Z) (r) := (h r).swap (h' r) (L.holds i c) z
  simp only [e (y.holds _)]
  refine (y.exact (v := L.unit) κ (fun r i => M r i * L.N i c) (fun r => ⟨(h' r).isRegular (C := fun _ => ⊤) (h r) (fun _ => t _) (fun _ _ => t _)
    ⟨L.unit_pos, (L.holds · c), fun _ => t _, L.bound c, fun _ _ _ _ h => h c l⟩, fun _ => t _⟩) (fun i Z z => ?_) fun c' l' => ?_).cast
  · simp only [← e z]; exact p i _ _ (L.holds ..) z
  · simp only [← e (L'.holds ..)]; exact (s c l c' l').cast

end Side
end Stem
end SteinbergForms.ModuleWords
