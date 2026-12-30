import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.CubeSplitQuotients

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable [DecidableEq α] {a : ℕ} {x : ι × Fin 2 → ℝ} {η w : ℝ}
open Matrix (diagonal)

structure Pre (𝒜 : FormsOn K ι F) (α : Type) where
  (line line' : α → 𝒜.Line)
  q : ℕ → α → Op K
  d : ℕ → Matrix α α (Op K)

namespace Pre

structure Valid (Y : Pre 𝒜 α) (U : Set Site) : Prop where
  countable : U.Countable
  line : ∀ i, 𝒜.IsLine (Y.line i) ∧ 𝒜.sites (Y.line i) ⊆ U
  line' : ∀ i, 𝒜.IsLine (Y.line' i) ∧ 𝒜.sites (Y.line' i) ⊆ U
  width : ∀ i, 𝒜.width (Y.line i) ≤ 𝒜.width (Y.line' i)
  q : ∀ a i, Y.q a i ∈ 𝒜.Hom (Y.line i) (Y.line' i) ∧ On U (Y.q a i).graph
  d : ∀ a i j, Y.d a i j ∈ 𝒜.Hom (Y.line j) (Y.line i) ∧ On U (Y.d a i j).graph
  zero : Y.q 0 = 0
  ker : ∀ a, (mat (diagonal (Y.q a))).ker ≤ (mat (diagonal (Y.q (a - 1)) * Y.d a)).ker
  square : ∀ a, diagonal (Y.q (a - 1 - 1)) * (Y.d (a - 1) * Y.d a) = 0

def h (Y : Pre 𝒜 α) (E : 𝒜.Line) (a : ℕ) : ℝ :=
  𝒜.len (Y.line · * E) (diagonal (Y.q a)) - 𝒜.len (Y.line · * E) (diagonal (Y.q (a - 1)) * Y.d a) - 𝒜.len (Y.line · * E) (diagonal (Y.q a) * Y.d (a + 1))

def HomologyLe (Y : Pre 𝒜 α) (a : ℕ) (x : ι × Fin 2 → ℝ) (η : ℝ) : Prop := ∀ ⦃U E⦄, Y.Valid U → 𝒜.IsLine E → Disjoint U (𝒜.sites E) → 𝒜.width E = x → Y.h E a ≤ η

def Split (Y : Pre 𝒜 α) (U : Set Site) (w : ℝ) : Prop := ∀ a i, Splits 𝒜 (Y.q a i).ker (fun _ : Unit => (Y.q a i).ker) (U \ 𝒜.sites (Y.line i)) w

@[simps] def mul (Y : Pre 𝒜 α) (r : Op K) (E : 𝒜.Line) : Pre 𝒜 α := ⟨Y.line, (Y.line' · * E), (Y.q · · * r), Y.d⟩

variable {Y : Pre 𝒜 α} {r : Op K}

theorem HomologyLe.mono (h : Y.HomologyLe a x η) {δ} (l : η ≤ δ) : Y.HomologyLe a x δ := fun _ _ a b c d => (h a b c d).trans l

structure _root_.SteinbergForms.Cycle.Small.Cuts (r : Op K) (E : 𝒜.Line) (V : Set Site) : Prop where
  countable : V.Countable
  isLine : 𝒜.IsLine E
  nef : 0 ≤ 𝒜.width E
  sites : 𝒜.sites E ⊆ V
  mem : r ∈ 𝒜.Hom 1 E
  on : On V r.graph

theorem Split.mul (h : Y.Split U w) (y : Y.Valid U) {X : β → _} {w'} (s : Splits 𝒜 r.ker X V w') (o : On V r.graph) (d : Disjoint U V) (p : 0 ≤ w) (p' : 0 < w') :
    (Y.mul r E).Split (U ∪ V) (w + w') := fun a i => by
  rw [mul_q, ker_mul (y.q a i).2 (On.mono o d.subset_compl_left)]
  exact ((h a i).mul s (d.mono_left Set.sdiff_subset) p p').coarse.mono ((y.countable.union s.countable).mono Set.sdiff_subset) (by rw [mul_line]; sites [(y.line i).2]) le_rfl

namespace Valid
variable (y : Y.Valid U)
include y

theorem mono (c : V.Countable) (l : U ⊆ V) : Y.Valid V :=
  { y with countable := c, line i := (y.line i).imp_right l.trans', line' i := (y.line' i).imp_right l.trans', q a i := (y.q a i).imp_right (On.mono · l),
           d a i j := (y.d a i j).imp_right (On.mono · l) }

theorem diag (a i j) : diagonal (Y.q a) i j ∈ 𝒜.Hom (Y.line j) (Y.line' i) ∧ On U (diagonal (Y.q a) i j).graph := by
  obtain rfl | n := eq_or_ne i j; exacts [by simpa using y.q a i, by simp [n]]

theorem h_congr (h : 𝒜.IsLine E) (k : 𝒜.IsLine E') (d : Disjoint U (𝒜.sites E)) (d' : Disjoint U (𝒜.sites E')) (e : 𝒜.width E = 𝒜.width E') : Y.h E a = Y.h E' a := by
  have t {f : Matrix α α (Op K)} (m : ∀ i j, f i j ∈ 𝒜.Hom (Y.line j) (Y.line' i) ∧ On U (f i j).graph) :=
    len_twist (m · · |>.1) y.countable y.line (y.line' · |>.2) (m · · |>.2) h k d d' e
  have s (a b) := t (f := diagonal (Y.q a) * Y.d b) fun i j => by
    rw [Matrix.diagonal_mul]; exact ⟨𝒜.comp_mem (y.q ..).1 (y.d ..).1, op_mul (y.q ..).2 (y.d ..).2⟩
  rw [Pre.h, t (y.diag a), s, s, Pre.h]

theorem le (h : 𝒜.IsLine E) (d : Disjoint U (𝒜.sites E)) : Y.HomologyLe a (𝒜.width E) (Y.h E a) := fun V E' z k i e => by
  obtain ⟨L, l, w, o⟩ := 𝒜.exists_apart (𝒜.width E) (y.countable.union z.countable); rw [Set.disjoint_union_left] at o
  rw [← y.h_congr l h o.1 d w, z.h_congr l k o.2 i (w.trans e.symm)]

theorem mul (k : Cuts r E V) (d : Disjoint U V) : (Y.mul r E).Valid (U ∪ V) := by
  have c {z : Op K} (o : On U z.graph) := Twigs.commute o (On.mono k.on d.subset_compl_left)
  have e (a) : diagonal ((Y.mul r E).q a) = diagonal (Y.q a) * diagonal fun _ => r := by simp
  have f (a) : diagonal (fun _ => r) * Y.d a = Y.d a * diagonal fun _ => r := by ext1 i j; simp [(c (y.d a i j).2).eq]
  refine ⟨y.countable.union k.countable, fun i => (y.line i).imp_right Set.subset_union_left.trans',
    fun i => ⟨𝒜.isLine_mul.2 ⟨(y.line' i).1, k.isLine, d.mono (y.line' i).2 k.sites⟩, (𝒜.sites_mul ..).trans_subset (Set.union_subset_union (y.line' i).2 k.sites)⟩,
    fun i => (le_add_of_le_of_nonneg (y.width i) k.nef).trans (𝒜.width_mul ..).ge, fun a i => ⟨𝒜.comp_mem
      (twist_mem (y.q a i).1 k.isLine (by sites [(y.line i).2, (y.line' i).2, k.sites]) (by sites [(y.q a i).2, k.sites])) ?_, op_mul (On.inl (y.q a i).2) (On.inr k.on)⟩,
    fun a i j => (y.d a i j).imp_right On.inl, by ext1; simp [y.zero], fun a => ?_, fun a => ?_⟩
  · simpa [mul_comm E] using twist_mem k.mem (y.line i).1 (by rw [𝒜.sites_one]; sites [(y.line i).2, k.sites]) (by sites [k.on, (y.line i).2])
  · rw [e, e, mul_d, mul_assoc, f, ← mul_assoc, mat_mul _ (diagonal _), mat_mul _ (diagonal _)]
    exact fun v m => Small.mem_ker.2 (Small.mem_ker.1 (y.ker a (Small.mem_ker.2 (Small.mem_ker.1 m :))) :)
  · rw [e, mul_d, mul_d, mul_assoc, ← mul_assoc (diagonal fun _ => r), f, mul_assoc, f, ← mul_assoc (Y.d _), ← mul_assoc, y.square, zero_mul]

end Valid

variable {n : ℕ} {u : Fin n → ι × Fin 2 → ℝ} (C : Colours 𝒜 A u) (R : Real 𝒜)

def δ (Y : Pre 𝒜 α) (E : 𝒜.Line) (a : ℕ) := C.act R .univ (Y.line · * E) (Y.line · * E) (Y.d a)
def rels (Y : Pre 𝒜 α) (E : 𝒜.Line) (a : ℕ) := (C.act R .univ (Y.line · * E) (Y.line' · * E) (diagonal (Y.q a))).ker

structure Shows (Y : Pre 𝒜 α) (E : 𝒜.Line) (w : ℝ) : Prop where
  q : ∀ a, C.Base R (Y.line · * E) (Y.line' · * E) (diagonal (Y.q a))
  d : ∀ a, C.Base R (Y.line · * E) (Y.line · * E) (Y.d a)
  acts : ∀ s, Acts (Y.δ C R E) (C.cube R (Y.line · * E) s) (Y.rels C R E)
  zero : ∀ s, C.cube R (Y.line · * E) s ≤ Y.rels C R E 0
  eq : ∀ s a, hom (Y.δ C R E) (C.cube R (Y.line · * E) s) (Y.rels C R E) a = R.sec.scale * Y.h (E * C.line s) a
  injects : ∀ {p o}, dim G ι < Finset.card p → (∀ c ∈ insert o p, ∀ s, w ≤ u c s) → ∀ a s t c, p ⊆ s → o ∉ insert c s → t ⊆ s → c ∉ s →
    Injects (C.cube R (Y.line · * E)) (Y.rels C R E a) s t c

variable [Fact 𝒜.Tied] [IsRich Ω] (y : Y.Valid U) (split : Y.Split U w)
include y split

theorem Valid.shows (l : 𝒜.IsLine E) (d : Disjoint U (𝒜.sites E)) (sub : U ∪ 𝒜.sites E ⊆ A) (pos : ∀ i s, 0 < 𝒜.width (Y.line i) s + 𝒜.width E s) :
    ∀ᶠ R in large 𝒜 ∅, Y.Shows C R E w := by
  have cover {L} (h : 𝒜.IsLine L ∧ 𝒜.sites L ⊆ U) (p : ∀ s, 0 < 𝒜.width L s + 𝒜.width E s) := C.large (V := ∅) (E := L * E)
    ⟨𝒜.isLine_mul.2 ⟨h.1, l, d.mono_left h.2⟩, 𝒜.width_mul .. ▸ p, by simp⟩ (by rw [𝒜.sites_mul]; sites [h.2]) (by simp)
  choose p into kills tint using fun (c : {c // ∀ s, w ≤ u c s}) j => C.eventually_split_quotients_along_colour (split · j) (𝒜.countable (Y.line j * E)) (by rw [𝒜.sites_mul]; sites)
    (by rw [𝒜.sites_mul]; sites [(y.line j).2]) c.2
  filter_upwards [eventually_all.2 fun i => cover (y.line i) (pos i), eventually_all.2 fun i => cover (y.line' i) fun s => by linarith [pos i s, y.width i s],
    eventually_all.2 fun c => eventually_all.2 (tint c), large_subset y.countable (by simp)] with R r r' t big
  replace big := Set.subset_inter (Set.subset_union_left.trans sub) big
  have base {L : α → _} {f : Matrix α α _} (o : ∀ i, C.Over R (L i * E)) (s : ∀ i, 𝒜.sites (L i) ⊆ U) (m : ∀ i j, f i j ∈ 𝒜.Hom (Y.line j) (L i) ∧ On U (f i j).graph) :
      C.Base R (Y.line · * E) (L · * E) f := ⟨r, o, fun i j => twist_mem (m i j).1 l (d.mono_left (Set.union_subset (y.line j).2 (s i)))
    (On.mono (m i j).2 d.subset_compl_right), fun i j => On.mono (m i j).2 big⟩
  have q (a) := base r' (y.line' · |>.2) (y.diag a); have d (a) := base r (y.line · |>.2) (y.d a)
  have acts (s) : Acts (Y.δ C R E) (C.cube R (Y.line · * E) s) (Y.rels C R E) := ⟨(d _).mem_cube,
    fun {a x} m => Small.mem_ker.2 ((((d a).mat _).map_mul ((q _).mat _) x).trans (((q a).mat _).ker_le' (((d a).mat _).mul ((q _).mat _)) (y.ker a) (Small.mem_ker.1 m))),
    fun {a x} _ => Small.mem_ker.2 (by
      simp only [δ, Colours.act]; rw [((d a).mat _).map_mul ((d _).mat _), (((d a).mat _).mul ((d _).mat _)).map_mul ((q _).mat _), y.square]; simp)⟩
  refine ⟨q, d, acts, fun s x _ => by simp [rels, Colours.act, y.zero], fun s a => ?_, fun {P o} card wide a s v c i j k e => ?_⟩
  · have rank {f} (h : C.Base R (Y.line · * E) (Y.line · * E) f) (a) :
        exc ((C.act R .univ (Y.line · * E) (Y.line · * E) f).image (C.cube R (Y.line · * E) s)) (Y.rels C R E a) =
          R.sec.scale * 𝒜.len (Y.line · * E * C.line s) (diagonal (Y.q a) * f) := by
      have m := (h.mat s).mul ((q a).mat s)
      have e : (C.act R .univ (Y.line · * E) (Y.line' · * E) (diagonal (Y.q a))).image ((C.act R .univ (Y.line · * E) (Y.line · * E) f).image (C.cube R (Y.line · * E) s)) =
          (C.into R (Y.line' · * E) s fun _ => C.X sᶜ).image (R.map (Y.line · * E * C.line s) (Y.line' · * E * C.line s) (diagonal (Y.q a) * f)).range := by
        ext z; simp only [mem_image, Colours.mem_cube, exists_exists_eq_and, Lin.Sub.mem_top, true_and, h.act_into (r · |>.form s) (r · |>.form s) (h.commute _),
          (q a).act_into (r · |>.form s) (r' · |>.form s) ((q a).commute _), ← (h.mat s).map_mul ((q a).mat s)]; rfl
      rw [rels, ← Lin.Map.rk_image, e, ← m.rk_range, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, sub_eq_self, rk_eq_zero, eq_bot_iff]
      rintro _ ⟨i, j⟩; obtain ⟨v, -, rfl⟩ := mem_image.1 i
      exact Lin.Sub.mem_bot.2 ((Real.mat_diagonal (r' · |>.form s)).injOn C.unit_X (m.mem v) (zero_mem _) ((Small.mem_ker.1 j).trans (map_zero _).symm))
    have one := rank (base (f := diagonal fun _ => 1) r (y.line · |>.2) fun i j => by
      obtain rfl | n := eq_or_ne i j; exacts [by simpa using 𝒜.one_mem_iff.2 (y.line i).1, by simp [n]]) a
    rw [show Lin.Map.image _ _ = C.cube R (Y.line · * E) s by
      ext z; simp only [mem_image, Colours.mem_cube, exists_exists_eq_and, Colours.act, Colours.into,
        (Real.mat_diagonal (r · |>.form s)).map_mul (Real.mat_diagonal fun j => Real.form_one ((r j).mem .univ))]; simp] at one
    rw [(acts s).hom_eq, δ, δ, rank (d _), rank (d _), one]; simp only [Pre.h, mul_assoc, mul_sub, Matrix.diagonal_one, mul_one]
  have : Nonempty (Ω.Map α α) := ⟨0⟩
  choose! f z _ using fun c m => (q a).exists_lifts_bot (fun j => t ⟨c, wide c m⟩ j a ())
    (fun v => by rw [mat_diagonal]; exact funext fun j => Op.mem_ker.1 (into _ j a () (x := fun _ => _) (Op.mem_range.2 ⟨_, rfl⟩)))
    fun v e j => by rw [mat_diagonal] at e; simpa using kills ⟨c, wide c m⟩ j a (x := fun _ => v j) (Op.mem_ker.2 (congrFun e j))
  exact (IsCube.isCube_pi (r · |>.isCube)).injects_quotient (fun c m => z c (by simp [m])) card i (z o (by simp)) j k e

omit y split [Fact 𝒜.Tied] [IsRich Ω] in
theorem _root_.SteinbergForms.Cycle.Small.exists_parts (D : ℕ) : ∃ (n : ℕ) (p u : Finset (Fin n)) (o : Fin n), p.card = D + 1 ∧ u.card = D + 1 ∧ Disjoint p u ∧ o ∉ p ∪ u := by
  have c : ({0}ᶜ : Finset (Fin (2 * D + 3))).card = 2 * D + 2 := by simp [Finset.card_compl]
  obtain ⟨p, l, e⟩ := Finset.exists_subset_card_eq (n := D + 1) (c.ge.trans' (by omega))
  exact ⟨_, p, {0}ᶜ \ p, 0, e, by rw [Finset.card_sdiff_of_subset l]; omega, Finset.disjoint_sdiff, by rw [Finset.union_sdiff_of_subset l]; simp⟩

end Pre
end SteinbergForms.Cycle.Small
