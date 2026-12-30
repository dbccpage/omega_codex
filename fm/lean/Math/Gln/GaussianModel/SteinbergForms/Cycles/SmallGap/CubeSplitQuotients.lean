import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.RegularSequenceCube

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {γ : Type} [Fintype γ] [DecidableEq α] {n : ℕ} {u : Fin n → ι × Fin 2 → ℝ} {s t : Finset (Fin n)} {c : Fin n} {R : Real 𝒜} {C : Colours 𝒜 A u}
  {L : α → 𝒜.Line} {L' : β → 𝒜.Line} {L'' : γ → 𝒜.Line} {f : Matrix β α (Op K)} {g : Matrix γ α (Op K)} {z : Op K} {w : ℝ}
open Matrix (diagonal)

theorem mat_commute {N : Lin} {f : Matrix β α (Op N)} {z} (h : ∀ i j, Commute (f i j) z) (v : α → N.M) : mat f (z <| v ·) = (z <| mat f v ·) := by ext; simp only [mat_apply, map_sum, ← Op.mul_apply, (h _ _).eq]

namespace Colours
variable (C R)

def cube (L : α → 𝒜.Line) (s : Finset (Fin n)) : Ω.Sub α := directSumSub₄ fun j => C.corner R (L j) s
def into (L : α → 𝒜.Line) (s : Finset (Fin n)) (z : α → Op K) : Ω.Map α α := R.map (L · * C.line s) (L · * C.line .univ) (diagonal z)
def act (s : Finset (Fin n)) (L : α → 𝒜.Line) (L' : β → 𝒜.Line) (f : Matrix β α (Op K)) : Ω.Map α β := R.map (L · * C.line s) (L' · * C.line s) f

structure Base (L : α → 𝒜.Line) (L' : β → 𝒜.Line) (f : Matrix β α (Op K)) : Prop where
  source : ∀ j, C.Over R (L j)
  target : ∀ i, C.Over R (L' i)
  mem : 𝒜.IsMap L L' f
  on : ∀ i j, On (A ∩ R.U) (f i j).graph

structure IsFormOfColour (c : Fin n) (V : Set Site) (z : Op K) : Prop where
  mem : z ∈ 𝒜.Hom 1 (C.L c)
  off : On (V ∪ ⋃ i ≠ c, C.zone i)ᶜ z.graph
  on : On R.U z.graph

variable {C R}

theorem mem_cube {x} : x ∈ C.cube R L s ↔ ∃ v, C.into R L s (fun _ => C.X sᶜ) v = x := by
  simp only [cube, corner, mem_piSubspace, Op.mem_range, into, Real.map_diagonal, funext_iff, Classical.skolem]

namespace Base
variable (h : C.Base R L L' f)
include h

theorem mat (s) : R.Mat (L · * C.line s) (L' · * C.line s) f := ⟨(h.source · |>.mem s), (h.target · |>.mem s), fun i j => ⟨(h.source j).mem s, (h.target i).mem s,
  have d := C.off_line (s := s) fun i _ => C.off i
  twist_mem (h.mem i j) C.isLine_line (d.mono_left (Set.union_subset (h.source j).sites (h.target i).sites)) (On.mono (h.on i j) (Set.inter_subset_left.trans d.subset_compl_right)),
  On.mono (h.on i j) Set.inter_subset_right⟩⟩

theorem commute (s i j) : Commute (f i j) (C.X s) := C.commute (On.mono (h.on i j) Set.inter_subset_left)

theorem act_into [DecidableEq β] (a : ∀ j, R.Form (L j * C.line s) (L j * C.line .univ) z) (b : ∀ j, R.Form (L' j * C.line s) (L' j * C.line .univ) z)
    (k : ∀ i j, Commute (f i j) z) (v) : C.act R .univ L L' f (C.into R L s (fun _ => z) v) = C.into R L' s (fun _ => z) (C.act R s L L' f v) := by
  unfold act into; rw [(Real.mat_diagonal a).map_mul (h.mat _), (h.mat _).map_mul (Real.mat_diagonal b)]; congr 2; ext1; simp [(k _ _).eq]

theorem mem_cube [DecidableEq β] {x} (m : x ∈ C.cube R L s) : C.act R .univ L L' f x ∈ C.cube R L' s :=
  have ⟨v, e⟩ := Colours.mem_cube.1 m; Colours.mem_cube.2 ⟨_, e ▸ (h.act_into (h.source · |>.form s) (h.target · |>.form s) (h.commute _) v).symm⟩

variable [Fact 𝒜.Tied] [IsRich Ω]

theorem exists_lifts (k : C.Base R L L'' g) {p : α → Op K} (t : ∀ j, C.IsFormOfColour R c (𝒜.sites (L j)) (p j)) (a : ∀ v : α → K.M, Twigs.mat f (fun j => p j (v j)) = 0)
    (b : ∀ v, Twigs.mat f v = 0 → Twigs.mat g (fun j => (C.x c - p j) (v j)) = 0) :
    ∃ q, Lifts (C.cube R L) (C.act R .univ L L' f).ker (C.act R .univ L L'' g).ker c q ∧
      ∀ s, c ∉ s → ∀ v, q (C.into R L s (fun _ => C.X sᶜ) v) = C.into R L s (fun j => C.X (Insert.insert c s)ᶜ * (C.x c - p j)) v := by
  have X (s) := Real.mat_diagonal (h.source · |>.form s)
  have P {s} (i : c ∉ s) (j) := (h.source j).step i (t j).mem (t j).off (t j).on
  have Q {s} (i : c ∉ s) (j) := ((h.source j).form_x i).sub (P i j)
  have Z {s} (i : c ∉ s) := Real.mat_diagonal fun j => ((h.source j).form _).mul (Q i j)
  have inj (s) {x} (e : C.X s x = 0) : x = 0 := by simpa [← Op.mul_apply] using congr((C.unit_X (s := s)).unit⁻¹.1 $e)
  obtain ⟨r, -, m, -, e⟩ := (Split.roomy_top (Ω := Ω)).exists_section (f := C.into R L {c}ᶜ fun _ => C.X {c}ᶜᶜ) (A := R.space (L · * C.line {c}ᶜ)) (B := ⊥) trivial trivial trivial
  let q := (C.into R L {c}ᶜ fun j => C.X (Insert.insert c {c}ᶜ)ᶜ * (C.x c - p j)).comp r
  have key (s) (i : c ∉ s) (v) : q (C.into R L s (fun _ => C.X sᶜ) v) = C.into R L s (fun j => C.X (Insert.insert c s)ᶜ * (C.x c - p j)) v := by
    induction s using WellFoundedGT.induction generalizing v with | _ s ind =>
    by_cases! z : ∃ d, d ∉ Insert.insert c s
    · obtain ⟨d, z⟩ := z; have j : d ∉ s := by grind
      have x := Real.mat_diagonal (h.source · |>.form_x j); have i' : c ∉ Insert.insert d s := by grind
      have := ind _ (Finset.ssubset_insert j) i' (R.map (L · * C.line s) (L · * C.line (Insert.insert d s)) (diagonal fun _ => C.x d) v)
      simp only [into, x.map_mul (X _), x.map_mul (Z i'), Matrix.diagonal_mul_diagonal, ← C.X_compl j] at this
      refine this.trans ?_; unfold into; congr 3; ext1 j
      rw [C.X_compl z, Finset.insert_comm, mul_assoc, mul_assoc, (Twigs.commute (On.inr (On.mono (C.on d) (Set.subset_iUnion₂ (s := fun i (_ : i ≠ c) => C.zone i) d (by grind))))
        (op_sub (h.source j).on_x (t j).off)).eq]
    obtain rfl : s = {c}ᶜ := by ext d; have := z d; simp at this ⊢; grind
    have y := e (C.into R L {c}ᶜ (fun _ => C.X {c}ᶜᶜ) v) (inr ((X _).image.ge (mem_image.2 ⟨v, trivial, rfl⟩)))
    rw [Lin.Sub.mem_bot, ← map_sub] at y
    refine (sub_eq_zero.1 ((map_sub ..).symm.trans ((X _).ker_le' (Z i) (fun v m => ?_) y))).symm
    rw [show v = 0 from funext fun j => inj {c}ᶜᶜ (by simpa only [mat_diagonal, Pi.zero_apply] using congrFun (Small.mem_ker.1 m) j)]; exact zero_mem _
  refine ⟨q, ⟨fun {s x} i m => ?_, fun {s x} i m => ?_, fun {s x} i m z => ?_⟩, key⟩ <;> obtain ⟨v, rfl⟩ := Colours.mem_cube.1 m <;> rw [key s i]
  · exact Colours.mem_cube.2 ⟨_, ((Real.mat_diagonal (Q i)).map_mul (X _) v).trans (by rw [Matrix.diagonal_mul_diagonal]; rfl)⟩
  · rw [Small.mem_ker, into, into, ← (X _).map_sub (Z i), act, ((X _).sub (Z i)).map_mul (h.mat _), Twigs.mat_injective (a₂ := 0) (a₁ := f * _) (Lin.Map.ext fun v => ?_)]; simp
    simp only [mat_mul, Matrix.diagonal_sub, C.X_compl i, ← mul_sub, sub_sub_cancel, Lin.Map.comp_apply, mat_diagonal, Op.mul_apply, mat_commute (h.commute _), a]; ext; simp
  · rw [Small.mem_ker, act, into] at z ⊢; rw [(X _).map_mul (h.mat _)] at z; rw [(Z i).map_mul (k.mat _)]
    refine ((X _).mul (h.mat _)).ker_le' ((Z i).mul (k.mat _)) (fun v m => ?_) z
    simp only [Small.mem_ker, mat_mul, Lin.Map.comp_apply, mat_diagonal, Op.mul_apply, mat_commute (h.commute _), mat_commute (k.commute _)] at m ⊢
    rw [b v (funext fun j => inj _ (congrFun m j))]; ext; simp

theorem exists_lifts_bot {p : α → Op K} (t : ∀ j, C.IsFormOfColour R c (𝒜.sites (L j)) (p j)) (a : ∀ v : α → K.M, Twigs.mat f (fun j => p j (v j)) = 0)
    (b : ∀ v, Twigs.mat f v = 0 → ∀ j, (C.x c - p j) (v j) = 0) : ∃ q, Lifts (C.cube R L) (C.act R .univ L L' f).ker ⊥ c q ∧
      ∀ s, c ∉ s → ∀ v, q (C.into R L s (fun _ => C.X sᶜ) v) = C.into R L s (fun j => C.X (Insert.insert c s)ᶜ * (C.x c - p j)) v := by
  refine (h.exists_lifts (g := diagonal fun _ => 1) ⟨h.source, h.source, fun i j => ?_, fun i j => by rw [Matrix.diagonal_apply]; split <;> simp⟩ t a
    fun v e => by ext j; simp only [mat_diagonal]; exact b v e j).imp fun q => And.imp_left fun l => ⟨l.mem, l.sub, fun {s x} i m z => ?_⟩
  · rw [Matrix.diagonal_apply]; split; exacts [‹i = j› ▸ 𝒜.one_mem_iff.2 (𝒜.isLine_mul.1 (R.isLine _ ((h.source i).mem ∅))).1, zero_mem _]
  obtain ⟨v, e⟩ := Colours.mem_cube.1 (l.mem i m)
  have := Small.mem_ker.1 (l.kills i m z); rw [act, Real.map_diagonal] at this
  exact Lin.Sub.mem_bot.2 ((funext ((Real.mem_space (h.source · |>.mem _)).1 (e ▸ (Real.mat_diagonal (h.source · |>.form _)).mem v))).symm.trans this)

end Base

theorem eventually_split_quotients_along_colour {δ : Type} [Countable δ] {N : δ → K.Sub Unit} {X : δ → β → K.Sub Unit} (h : ∀ a, Splits 𝒜 (N a) (X a) U w) (v : V.Countable) (d : Disjoint U V)
    (l : U ∪ V ⊆ A) (b : ∀ s, w ≤ u c s) : ∃ p : δ → β → Op K, (∀ a i, (p a i).range ≤ X a i) ∧ (∀ a, N a ≤ (C.x c - ∑ i, p a i).ker) ∧
      ∀ᶠ R in Small.large 𝒜 ∅, ∀ a i, C.IsFormOfColour R c V (p a i) := by
  have o : Disjoint (U ∪ (V ∪ ⋃ i ≠ c, C.zone i)) (C.zone c) :=
    Set.union_assoc .. ▸ ((C.off c).mono_left l).union_left (Set.disjoint_iUnion₂_left.2 fun _ n => C.disjoint n)
  choose p k e using fun a => (h a).off (C.width c ▸ b) (C.mem c) (v.union (Set.countable_iUnion fun i => Set.countable_iUnion fun _ : i ≠ c => C.countable i))
    (d.union_right (Set.disjoint_iUnion₂_right.2 fun i _ => (C.off i).mono_left (Set.subset_union_left.trans l))) (o.mono_right (C.sites c)) (On.mono (C.on c) o.subset_compl_left)
  obtain ⟨W, c, on⟩ := exists_on_family fun i : δ × β => (p i.1 i.2).graph
  exact ⟨p, (k · · |>.2.1), e, (large_subset c (by simp)).mono fun R s a i => ⟨(k a i).1, (k a i).2.2, On.mono (on (a, i)) s⟩⟩

end Colours

theorem len_eq_of_iso {L' : α → 𝒜.Line} {E : β → 𝒜.Line} {E' : β → 𝒜.Line} {x y : Op K} [DecidableEq β] (m : 𝒜.IsMap L E f) (m' : 𝒜.IsMap L' E' f)
    (a : ∀ j, x ∈ 𝒜.Hom (L j) (L' j)) (i : y * x = 1) (c : ∀ i j, Commute (f i j) x) : 𝒜.len L f ≤ 𝒜.len L' f := by
  have e : diagonal (fun _ : β => y) * (f * diagonal fun _ : α => x) = f := by ext1; simp [(c _ _).eq, ← mul_assoc, i]
  have d : 𝒜.IsMap L L' (diagonal fun _ => x) := fun i j => by rw [Matrix.diagonal_apply]; split; exacts [‹i = j› ▸ a i, zero_mem _]
  have k := 𝒜.len_left (L := L) (L' := E') (L'' := E) (g := diagonal fun _ : β => y) (f := f * diagonal fun _ : α => x)
    (fun i j => by simpa using 𝒜.comp_mem (m' i j) (a j)) (by rwa [e])
  exact le_trans (by simpa only [e] using k) (𝒜.len_right d m')

theorem len_twist (m : 𝒜.IsMap L L' f) (c : U.Countable) (a : ∀ j, 𝒜.IsLine (L j) ∧ 𝒜.sites (L j) ⊆ U) (b : ∀ i, 𝒜.sites (L' i) ⊆ U) (o : ∀ i j, On U (f i j).graph)
    (h : 𝒜.IsLine E) (k : 𝒜.IsLine E') (d : Disjoint U (𝒜.sites E)) (d' : Disjoint U (𝒜.sites E')) (e : 𝒜.width E = 𝒜.width E') :
    𝒜.len (L · * E) f = 𝒜.len (L · * E') f := by
  classical
  have t {E} (h : 𝒜.IsLine E) (d : Disjoint U (𝒜.sites E)) : 𝒜.IsMap (L · * E) (L' · * E) f := fun i j =>
    twist_mem (m i j) h (d.mono_left (Set.union_subset (a j).2 (b i))) (On.mono (o i j) d.subset_compl_right)
  suffices ∀ {E E'}, 𝒜.IsLine E → 𝒜.IsLine E' → Disjoint U (𝒜.sites E) → Disjoint U (𝒜.sites E') → 𝒜.width E = 𝒜.width E' → 𝒜.len (L · * E) f ≤ 𝒜.len (L · * E') f from
    (this h k d d' e).antisymm (this k h d' d e.symm)
  intro E E' h k d d' e
  obtain ⟨x, mx, y, -, i, ox, -⟩ := exists_iso h k e c (d.union_right d')
  exact len_eq_of_iso (t h d) (t k d') (fun j => by
    simpa only [mul_comm] using twist_mem mx (a j).1 ((d.union_right d').symm.mono_right (a j).2) (On.mono ox (Set.compl_subset_compl.2 (a j).2))) i fun i j => Twigs.commute (o i j) ox

theorem Splits.exists_span [Fact 𝒜.Tied] [IsRich Ω] {q : Op K} {X : β → K.Sub Unit} (h : Splits 𝒜 q.ker X U w) (m : q ∈ 𝒜.Hom 1 E') (l : 𝒜.IsLine E')
    (nef : 0 ≤ 𝒜.width E') (sub : 𝒜.sites E' ⊆ U) (o : On U q.graph) (pos : 0 ≤ w) (line : 𝒜.IsLine E) (d : Disjoint U (𝒜.sites E))
    (b : ∀ s, (dim G ι + 1) * w < 𝒜.width E s) : ∃ (γ : Type) (_ : Fintype γ) (L : γ → 𝒜.Line) (p : γ → Op K),
      (∀ k, Ample ∅ (L k) ∧ p k ∈ 𝒜.Hom (L k) E ∧ ∃ i, (p k).range ≤ X i) ∧
        Forms.vol G.m (𝒜.width E) ≤ 𝒜.len (fun _ => E) (diagonal fun _ : Unit => q) + 𝒜.len L (Twigs.row p) := by
  obtain ⟨B, lB, wB, dB⟩ := 𝒜.exists_apart (𝒜.width E - fun _ => (dim G ι + 1) * w) h.countable
  obtain ⟨C⟩ := nonempty_colours (𝒜 := 𝒜) (n := dim G ι + 2) (u := fun _ _ => w) (h.countable.union (𝒜.countable B)) fun _ _ => pos
  have am : Ample ∅ B := ⟨lB, fun s => by simpa [wB] using b s, by simp⟩
  choose p into kills tint using fun c => C.eventually_split_quotients_along_colour (c := c) (fun _ : Unit => h) (𝒜.countable B) dB le_rfl fun _ => le_rfl
  let s : Finset (Fin (dim G ι + 2)) := {0}ᶜ
  have card : s.card = dim G ι + 1 := by simp [s, Finset.card_compl]
  have wide : 𝒜.width (B * C.line s) = 𝒜.width E := by ext; simp [𝒜.width_mul, C.width_line, wB, card]
  have ls := (C.ample (s := s) am Set.subset_union_right (by simp)).isLine
  have ds : Disjoint U (𝒜.sites (B * C.line s)) := 𝒜.sites_mul .. ▸ dB.union_right (C.off_line fun i _ => (C.off i).mono_left Set.subset_union_left)
  obtain ⟨R, r, r', t, big⟩ := ((C.large am Set.subset_union_right (by simp)).and ((C.large (E := E' * B) ⟨𝒜.isLine_mul.2 ⟨l, lB, dB.mono_left sub⟩,
    fun s => 𝒜.width_mul .. ▸ add_pos_of_nonneg_of_pos (nef s) (am.pos s), by simp⟩ (𝒜.sites_mul .. ▸ Set.union_subset_union_left _ sub) (by simp)).and
    ((eventually_all.2 tint).and (large_subset h.countable (by simp))))).exists
  have base : C.Base R (fun _ => B) (fun _ => E' * B) (diagonal fun _ : Unit => q) := ⟨fun _ => r, fun _ => r', fun _ _ => by
    simpa using twist_mem m lB (by rw [𝒜.sites_one]; sites) (by sites), fun _ _ => by simpa using On.mono o (Set.subset_inter Set.subset_union_left big)⟩
  choose f lifts eq using fun c => base.exists_lifts_bot (c := c) (p := fun _ => ∑ i, p c () i)
    (fun _ => ⟨sum_mem fun i _ => (t c () i).mem, op_sum (t c () · |>.off), op_sum (t c () · |>.on)⟩)
    (fun v => by rw [mat_diagonal]; exact funext fun j =>
      Op.mem_ker.1 (range_sum_le (s := .univ) (fun i => (into c () i).trans (h.le i)) (Op.mem_range (v := fun _ => (∑ i, p c () i) (v j)) |>.2 ⟨v j, rfl⟩)))
    fun v e _ => Op.mem_ker.1 (kills c () (x := v) (Op.mem_ker.2 (by rw [mat_diagonal] at e; exact congrFun e ())))
  have form (k : s × β) : R.Form (B * C.line (s.erase k.1)) (B * C.line s) (p k.1 () k.2) := by
    simpa [k.1.2] using r.step (Finset.notMem_erase k.1.1 s) (t _ () k.2).mem (t _ () _).off (t _ () _).on
  have row : R.Mat _ (fun _ => B * C.line s) (Twigs.row fun k : s × β => p k.1 () k.2) := ⟨(form · |>.1), fun _ => r.mem _, fun _ => form⟩
  have emb := Real.mat_diagonal fun _ : Unit => r.form s
  have le : R.space (fun _ => B * C.line s) ⊓ (R.map (fun _ => B * C.line s) (fun _ => E' * B * C.line s) (diagonal fun _ : Unit => q)).ker ≤
      (R.map (fun k : s × β => B * C.line (s.erase k.1)) (fun _ => B * C.line s) (Twigs.row fun k => p k.1 () k.2)).range := fun v i => by
    have mem := (Colours.mem_cube (C := C) (R := R) (L := fun _ => B) (s := s)).2 ⟨v, rfl⟩
    have := (IsCube.isCube_pi fun _ : Unit => r.isCube).mem_of_lift (P := s) (fun i _ => lifts i) (by omega) le_rfl (lifts 0) (by simp [s]) s.empty_subset mem
      ((lifts 0).kills (by simp [s]) mem (Small.mem_ker.2 ((base.act_into (fun _ => r.form s) (fun _ => r'.form s) (base.commute _) v).trans
        (by rw [Colours.act, Small.mem_ker.1 i.2, map_zero]))))
    obtain ⟨y, j, e⟩ := mem_image.1 (sup_le (c := (C.into R (fun _ => B) s fun _ => C.X sᶜ).image
      (R.map (fun k : s × β => B * C.line (s.erase k.1)) (fun _ => B * C.line s) (Twigs.row fun k => p k.1 () k.2)).range) (Finset.sup_le fun c k => image_le_iff.2 fun x m => by
        obtain ⟨x, rfl⟩ := Colours.mem_cube.1 m
        have n := Finset.notMem_erase c s; have x' := r.form_x n; have sum := Real.form_sum (x := p c ()) (r.mem (s.erase c)) (r.mem s) (fun i => form (⟨c, k⟩, i)) .univ
        rw [Finset.insert_erase k] at x'
        refine mem_preimage.2 (mem_image.2 ⟨∑ i, fun _ => R.op (B * C.line (s.erase c)) (B * C.line s) (p c () i) (x ()), sum_mem fun i _ => ?_, ?_⟩)
        · rw [Real.map, range_row]; exact Finset.le_sup (α := Ω.Sub Unit) (Finset.mem_univ ((⟨c, k⟩ : s), i)) (Op.mem_range.2 ⟨_, rfl⟩)
        rw [Lin.Map.sub_apply, eq c _ n, C.X_compl n, Finset.insert_erase k]; ext
        simp [Colours.into, Real.map_diagonal, (r.form s).op_mul x', (r.form s).op_mul (x'.sub sum.1), x'.op_sub sum.1, sum.2]) bot_le this)
    obtain ⟨z, -, rfl⟩ := mem_image.1 j
    rwa [← emb.injOn C.unit_X (row.mem z) i.1 e]
  have rank := (base.mat s).exc_ker_eq_scale_mul_len; replace le := rk_mono le
  rw [excess_eq_rank_sub_rank_inf₂, R.rk_space fun _ => r.mem s, Fintype.sum_unique, wide] at rank; rw [row.rk_range] at le
  obtain ⟨x, mx, y, -, inv, ox, -⟩ := exists_iso ls line wide h.countable (ds.union_right d)
  refine ⟨s × β, inferInstance, _, fun k => x * p k.1 () k.2,
    fun k => ⟨Real.ample (form k).1, 𝒜.comp_mem mx (form k).3, k.2, range_mul_le (h.on _) ox (into ..)⟩, ?_⟩
  have e : diagonal (fun _ : Unit => y) * Twigs.row (fun k : s × β => x * p k.1 () k.2) = Twigs.row fun k : s × β => p k.1 () k.2 := by ext1; simp [← mul_assoc, inv]
  have a₁ := 𝒜.len_left (L' := fun _ => E) (g := diagonal fun _ : Unit => y) (f := Twigs.row fun k : s × β => x * p k.1 () k.2) (fun _ k => 𝒜.comp_mem mx (form k).3)
    (L'' := fun _ => B * C.line s) (e ▸ fun _ k => (form k).3)
  have a₂ := len_twist (L := fun _ => 1) (L' := fun _ => E') (f := diagonal fun _ : Unit => q) (fun _ _ => by simpa) h.countable (by simp [𝒜.isLine_one, 𝒜.sites_one])
    (fun _ => sub) (by simpa) ls line ds d wide
  simp only [one_mul] at a₂; rw [e] at a₁; grw [← a₂, ← a₁]
  exact le_of_mul_le_mul_left (by linarith) R.sec.scale_pos

end SteinbergForms.Cycle.Small
