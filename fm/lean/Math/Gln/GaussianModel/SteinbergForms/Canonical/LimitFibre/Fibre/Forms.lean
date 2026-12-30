import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Basic

noncomputable section
namespace SteinbergForms.Filling.Fibre.Keeps
open GaussianFoundations Maass RankTwoForms Filter
open SteinbergRankThree.Bop (Deep deep_iff)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {m m' : Y.Pt → Y.Pt}

protected theorem id : Y.Keeps id := ⟨tendsto_id, (·), fun _ _ _ => rfl⟩

theorem comp (h : Y.Keeps m) (k : Y.Keeps m') : Y.Keeps (m ∘ m') :=
  ⟨h.1.comp k.1, fun a => k.mem (h.mem a), fun s t a => (k.length s t (h.mem a)).trans (h.length s t a)⟩

theorem deep (h : Y.Keeps m) {D a t} (f : a ∈ Y.forms D) (l : ∀ᶠ y in Y.gauss.mean.ae, Deep t (a y)) : ∀ᶠ y in Y.gauss.mean.ae, Deep t (a (m y)) := by
  have e {a} (f : a ∈ Y.forms D) := (Y.gauss.vanishes_iff_ae (t := t + Y.gauss.height D) f).symm.trans (Y.gauss.vanishes_iff_length f)
  simp only [add_sub_cancel_right, ← deep_iff] at e
  exact (e (h.mem f)).2 fun s => (h.length _ _ f).trans ((e f).1 l s)
end SteinbergForms.Filling.Fibre.Keeps

namespace SteinbergForms.Canonical.Sequence
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.Limit Canonical.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
variable [SteinbergRankThree.Datum] {n : ℕ} {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} (𝒴 : Sequence n V) {D E : Divisor n} {s t : ℝ} {S : Set Site}

abbrev Pt := ∀ i, (𝒴.Y i).Pt
abbrev mean : Weight 𝒴.Pt := .ulim 𝒰 fun i => (𝒴.Y i).gauss.mean
def sites : Set Site := ⋃ i, (𝒴.Y i).sites

theorem countable_sites : 𝒴.sites.Countable := have := 𝒴.countable; Set.countable_iUnion fun i => (𝒴.Y i).countable
theorem subset_sites (i) : (𝒴.Y i).sites ⊆ 𝒴.sites := Set.subset_iUnion (fun i => (𝒴.Y i).sites) i
include 𝒴 in
theorem pos (i) : 0 < M i := 𝒴.scaled.pos i
include 𝒴 in
theorem neZero : NeZero n := (nonempty_of_neBot (𝒰 : Filter I)).elim fun i => (𝒴.Y i).gauss.neZero

structure Null (f : ∀ i, (𝒴.Y i).Pt → ℝ) : Prop where
  bdd : ∃ C, ∀ i y, f i y ∈ Set.Icc 0 C
  tendsto {m : ∀ i, _} : (∀ i, (𝒴.Y i).Keeps (m i)) → Tendsto (fun i => (𝒴.Y i).gauss.mean fun y => f i (m i y)) 𝒰 (𝓝 0)

def large : Filter 𝒴.Pt := .countableGenerate ((fun f => {x | Tendsto (fun i => f i (x i)) 𝒰 (𝓝 0)}) '' {f | 𝒴.Null f}) deriving CountableInterFilter

def Conv (a : 𝒴.Fun) (f : 𝒴.Pt → Bop V.K) : Prop := ∀ᶠ x in 𝒴.large, Goes V (fun i => a i (x i)) (f x)

variable {𝒴} {a b : 𝒴.Fun} {f g : 𝒴.Pt → Bop V.K} {m : ∀ i, (𝒴.Y i).Pt → (𝒴.Y i).Pt}

theorem Null.large {f} (h : 𝒴.Null f) : ∀ᶠ x in 𝒴.large, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 0) := CountableGenerateSets.basic ⟨f, h, rfl⟩

theorem ae_le : 𝒴.mean.ae ≤ 𝒴.large := fun s h => by
  obtain ⟨T, l, c, sub⟩ := mem_countableGenerate_iff.1 h
  choose f h e using fun k : T => l k.2
  choose C b using fun k => (h k).bdd
  have := c.to_subtype; have := 𝒴.unbounded
  have B (k i y) : |f k i y| ≤ C k := (abs_of_nonneg (b k i y).1).trans_le (b k i y).2
  have L (k) (x : 𝒴.Pt) := tendsto_ultrafilterLimitMean_of_le (𝒰 := 𝒰) (.of_forall fun i => B k i (x i))
  have bd (k) : Bdd fun x : 𝒴.Pt => ultrafilterLimitMean 𝒰 fun i => f k i (x i) := .of_abs_le (g := fun _ => C k) fun _ => Weight.abs_le_const _ fun _ => B ..
  exact (ae_forall_eq_zero (fun k => .of_tendsto (L k) (bd k)) (fun k x => ge_of_tendsto' (L k x) fun _ => (b ..).1)
    fun k => tendsto_nhds_unique (Weight.tendsto_ultralimit₃ _ (L k) (bd k)) ((h k).tendsto fun _ => .id)).mono fun x z =>
      sub fun t m => (e ⟨t, m⟩).le (z ⟨t, m⟩ ▸ L ⟨t, m⟩ x)

theorem tendsto_move (k : ∀ i, (𝒴.Y i).Keeps (m i)) : Tendsto (fun (x : 𝒴.Pt) i => m i (x i)) 𝒴.large 𝒴.large :=
  le_countableGenerate_iff_of_countableInterFilter.2 <| Set.forall_mem_image.2 fun f h =>
    Null.large (f := fun i y => f i (m i y)) ⟨h.bdd.imp fun _ h _ _ => h _ _, fun l => h.tendsto fun i => (k i).comp (l i)⟩

theorem large_of {p : ∀ i, (𝒴.Y i).Pt → Prop} (h : ∀ m : ∀ i, _, (∀ i, (𝒴.Y i).Keeps (m i)) → ∀ i, ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, p i (m i y)) :
    ∀ᶠ x in 𝒴.large, ∀ᶠ i in 𝒰, p i (x i) := by
  classical
  refine (Null.large (f := fun i y => if ¬p i y then 1 else 0) ⟨⟨1, fun _ _ => by split <;> simp⟩, fun k => tendsto_const_nhds.congr fun i => ?_⟩).mono
    fun x h => (h.eventually_lt_const one_pos).mono fun i l => by_contra fun z => by simp [z] at l
  rw [Weight.ite_const, mul_one]; exact ((Weight.ae_iff _).1 (h _ k i)).symm

theorem tendsto_mean {f : ∀ i, (𝒴.Y i).Pt → ℝ} {F : 𝒴.Pt → ℝ} {C} (b : ∀ i y, |f i y| ≤ C) (t : ∀ᶠ x in 𝒴.mean.ae, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x)))
    (B : Bdd F := by fun_prop) : Tendsto (fun i => (𝒴.Y i).gauss.mean (f i)) 𝒰 (𝓝 (𝒴.mean F)) := by
  have bd : Bdd fun x : 𝒴.Pt => ultrafilterLimitMean 𝒰 fun i => f i (x i) := .of_abs_le (g := fun _ => C) fun _ => Weight.abs_le_const _ fun _ => b ..
  rw [← 𝒴.mean.congr_ae (t.mono fun _ => ultrafilterLimitMean_eq) bd B]
  exact Weight.tendsto_ultralimit₃ _ (fun x => tendsto_ultrafilterLimitMean_of_le (.of_forall fun i => b i (x i))) bd

include 𝒴 in
theorem lenIn_div (s t) {i} (a : Bop (K i)) : lenIn (s * M i) (t * M i) a / M i ∈ Set.Icc 0 |t - s| := by
  have p := 𝒴.pos i
  exact ⟨div_nonneg (lenIn_mem ..).1 p.le, (div_le_iff₀ p).2 ((lenIn_mem ..).2.trans (by rw [← sub_mul, abs_mul, abs_of_pos p]))⟩

theorem mean_div {i} (s t a) : ((𝒴.Y i).gauss.mean fun y => lenIn s t (a y) / M i) = (𝒴.Y i).gauss.length s t a / M i := by simp [Frames.List.length]

theorem tendsto_length (h : ∀ᶠ x in 𝒴.mean.ae, Goes V (fun i => a i (x i)) (f x)) (s t) :
    Tendsto (fun i => (𝒴.Y i).gauss.length (s * M i) (t * M i) (a i) / M i) 𝒰 (𝓝 (𝒴.mean fun x => lenIn s t (f x))) := by
  simp only [← mean_div]
  exact tendsto_mean (fun i y => (abs_of_nonneg (𝒴.lenIn_div s t _).1).trans_le (𝒴.lenIn_div s t _).2) (h.mono fun _ h => h.tendsto 𝒴.scaled s t)

namespace Regular
theorem of_mem (h : ∀ i, a i ∈ (𝒴.Y i).forms D) (l : ∀ i, ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, Deep (t * M i) (a i y)) : 𝒴.Regular D t a :=
  ⟨⟨_, fun i => ⟨le_rfl, h i⟩, tendsto_const_nhds⟩, l⟩

theorem const {c : ∀ i, Bop (K i)} (l : ∀ i, Deep (t * M i) (c i)) : 𝒴.Regular 0 t fun i _ => c i :=
  of_mem (fun i => (𝒴.Y i).const_mem _) fun i => .of_forall fun _ => l i

theorem zero : 𝒴.Regular D t 0 := of_mem (fun _ => zero_mem _) fun _ => .of_forall fun _ => .zero

theorem mono (h : 𝒴.Regular D t a) (l : s ≤ t) : 𝒴.Regular D s a := ⟨h.1, fun i => (h.2 i).mono fun _ h => h.mono (mul_le_mul_of_nonneg_right l (𝒴.pos i).le)⟩

theorem widen (l : D ≤ E) : 𝒴.Regular D t a → 𝒴.Regular E t a
  | ⟨⟨F, h, t⟩, d⟩ => ⟨⟨fun i => F i + (E - D), fun i => ⟨by dsimp only; grw [← (h i).1]; simp, (𝒴.Y i).forms_mono (by simpa) (h i).2⟩, by
    simpa using t.add_const (Divisor.deg (E - D))⟩, d⟩

theorem add : 𝒴.Regular D t a → 𝒴.Regular D t b → 𝒴.Regular D t (a + b)
  | ⟨⟨E, h, s⟩, p⟩, ⟨⟨F, k, t⟩, q⟩ => ⟨⟨fun i => E i + F i - D, fun i => ⟨by dsimp only; grw [← (h i).1, ← (k i).1]; simp,
    add_mem ((𝒴.Y i).forms_mono (by dsimp only; grw [← (k i).1]; simp) (h i).2) ((𝒴.Y i).forms_mono (by dsimp only; grw [← (h i).1]; simp) (k i).2)⟩,
      by simpa using (s.add t).sub_const (Divisor.deg D)⟩, fun i => by filter_upwards [p i, q i] with _ using .add⟩

theorem mul : 𝒴.Regular D s a → 𝒴.Regular E t b → 𝒴.Regular (D + E) (s + t) (a * b)
  | ⟨⟨_, h, s⟩, p⟩, ⟨⟨_, k, t⟩, q⟩ => ⟨⟨_, fun i => ⟨add_le_add (h i).1 (k i).1, (𝒴.Y i).mul_mem (h i).2 (k i).2⟩, by simpa using s.add t⟩,
    fun i => by filter_upwards [p i, q i] with _ p q using p.mul q⟩

theorem neg (h : 𝒴.Regular D t a) : 𝒴.Regular D t (-a) := ⟨h.1.imp fun _ h => ⟨fun i => (h.1 i).imp_right neg_mem, h.2⟩, fun i => (h.2 i).mono fun _ => .neg⟩

protected theorem perm (h : 𝒴.Regular D t a) (g : Equiv.Perm Site) : 𝒴.Regular D t (g • a) :=
  ⟨h.1.imp fun _ h => ⟨fun i => (h.1 i).imp_right ((𝒴.Y i).perm_mem g), h.2⟩, fun i => (h.2 i).mono fun _ h => h.perm g⟩

protected theorem move (h : 𝒴.Regular D t a) (k : ∀ i, (𝒴.Y i).Keeps (m i)) : 𝒴.Regular D t fun i => a i ∘ m i :=
  ⟨h.1.imp fun _ h => ⟨fun i => (h.1 i).imp_right (k i).mem, h.2⟩, fun i => (k i).deep (h.1.choose_spec.1 i).2 (h.2 i)⟩

theorem ring (h : 𝒴.Regular D t a) (i) : a i ∈ (𝒴.Y i).ring := ⟨_, (h.1.choose_spec.1 i).2⟩

theorem exists_on (h : 𝒴.Regular D t a) : ∃ S : Set Site, S.Countable ∧ ∀ i y, (a i y).On S := by
  have := 𝒴.countable
  choose S c o using fun i => (𝒴.Y i).exists_on (h.ring i).choose_spec
  exact ⟨_, Set.countable_iUnion c, fun i y => (o i y).mono (Set.subset_iUnion S i)⟩

theorem large (h : 𝒴.Regular D t a) : ∀ᶠ x in 𝒴.large, ∀ᶠ i in 𝒰, Deep (t * M i) (a i (x i)) :=
  large_of (p := fun i y => Deep (t * M i) (a i y)) fun _ k => (h.move k).deep

theorem extreme (h : 𝒴.Regular D t a) (k : 𝒴.Conv a f) {r s c : ℝ} (σ : ℝ) (p : ∀ x ∈ Set.Icc 0 |s - r|, σ * (x - c) ∈ Set.Icc 0 |s - r|)
    (e : (𝒴.mean fun x => lenIn r s (f x)) = c) : ∀ᶠ x in 𝒴.large, σ * (lenIn r s (f x) - c) = 0 := by
  have : 𝒴.Null fun i y => σ * (lenIn (r * M i) (s * M i) (a i y) / M i - c) := ⟨⟨_, fun _ _ => p _ (𝒴.lenIn_div ..)⟩, fun m => by
    have := ((tendsto_length (ae_le k) r s).sub_const c).const_mul σ
    rw [e, sub_self, mul_zero] at this
    exact this.congr fun i => by rw [← (m i).length _ _ (h.ring i).choose_spec]; simp [Frames.List.length]⟩
  filter_upwards [this.large, k] with x z k using tendsto_nhds_unique (((k.tendsto 𝒴.scaled r s).sub_const c).const_mul σ) z
end Regular

namespace Conv
theorem add (h : 𝒴.Conv a f) (k : 𝒴.Conv b g) : 𝒴.Conv (a + b) (f + g) := (h.and k).mono fun _ h => h.1.add h.2
theorem mul (h : 𝒴.Conv a f) (k : 𝒴.Conv b g) : 𝒴.Conv (a * b) (f * g) := (h.and k).mono fun _ h => h.1.mul h.2
theorem neg (h : 𝒴.Conv a f) : 𝒴.Conv (-a) (-f) := h.mono fun _ => .neg
theorem zero : 𝒴.Conv 0 0 := .of_forall fun _ => Goes.zero
theorem one : 𝒴.Conv 1 1 := .of_forall fun _ => Goes.one
protected theorem perm (h : 𝒴.Conv a f) (g : Equiv.Perm Site) : 𝒴.Conv (g • a) (g • f) := h.mono fun _ h => h.perm g

theorem sum {α : Type*} (u : Finset α) {a : α → 𝒴.Fun} {f : α → _} (h : ∀ j, 𝒴.Conv (a j) (f j)) : 𝒴.Conv (∑ j ∈ u, a j) (∑ j ∈ u, f j) := by
  induction u using Finset.cons_induction with
  | empty => exact zero
  | cons j u _ k => simpa only [Finset.sum_cons] using (h j).add k
end Conv

theorem exists_conv {T : Set Site} (h : ∀ᶠ x in 𝒴.large, ∀ᶠ i in 𝒰, Deep (t * M i) (a i (x i))) (o : ∀ i y, (a i y).On T) : ∃ f, 𝒴.Conv a f ∧ ∀ x, (f x).On T := by
  classical
  have := 𝒴.countable
  refine ⟨fun x => if h : ∃ b, Goes V (fun i => a i (x i)) b then h.choose else 0, h.mono fun x h => ?_, fun x => ?_⟩ <;> dsimp only
  · rw [dite_eq_left (exists_goes 𝒴.scaled h)]; exact Exists.choose_spec _
  · split; exacts [Goes.lies (Exists.choose_spec ‹_›) fun _ => o .., .zero]

variable (𝒴) in
abbrev forms : Forms n V.K where
  Pt := 𝒴.Pt
  large := 𝒴.large
  ord := 0
  ord_coord := have := 𝒴.neZero; .of_forall fun _ _ => by simp
  forms D := {
    carrier := {f | (∃ S : Set Site, S.Countable ∧ ∀ x, (f x).On S) ∧ ∃ t a, 𝒴.Regular D t a ∧ 𝒴.Conv a f}
    zero_mem' := ⟨⟨∅, by simp⟩, 0, 0, .zero, .zero⟩
    add_mem' := fun ⟨⟨_, c, o⟩, _, _, h, x⟩ ⟨⟨_, d, p⟩, _, _, k, y⟩ => ⟨⟨_, c.union d, fun x => ((o x).mono (by simp)).add ((p x).mono (by simp))⟩, _, _,
      (h.mono inf_le_left).add (k.mono inf_le_right), x.add y⟩
    neg_mem' := fun ⟨⟨_, c, o⟩, _, _, h, x⟩ => ⟨⟨_, c, fun x => (o x).neg⟩, _, _, h.neg, x.neg⟩ }
  forms_mono := fun _ _ l _ ⟨s, _, _, h, x⟩ => ⟨s, _, _, h.widen l, x⟩
  const_mem c := have := 𝒴.countable; let ⟨_, _, l, g⟩ := exists_goes_to 𝒴.scaled c
    ⟨c.exists_on.imp fun _ h => ⟨h.1, fun _ => h.2⟩, _, _, .const l, .of_forall fun _ => g⟩
  mul_mem := fun ⟨⟨_, c, o⟩, _, _, h, x⟩ ⟨⟨_, d, p⟩, _, _, k, y⟩ => ⟨⟨_, c.union d, fun x => ((o x).mono (by simp)).mul ((p x).mono (by simp))⟩, _, _, h.mul k, x.mul y⟩
  perm_mem := fun g ⟨⟨_, c, o⟩, _, _, h, x⟩ => ⟨⟨_, c.image g, fun x => (o x).perm g⟩, _, _, h.perm g, x.perm g⟩
  exists_on h := h.1
  bounded := fun ⟨_, t, _, h, k⟩ => ⟨-t, by
    filter_upwards [h.large, k] with x h k; simpa [Finsupp.linearCombination_apply, Deep] using k.deep 𝒴.scaled h⟩

theorem Regular.exists_form (h : 𝒴.Regular D t a) (o : ∀ i, Off S (a i)) : ∃ f ∈ 𝒴.forms.forms D, Off S f ∧ 𝒴.Conv a f :=
  let ⟨T, c, p⟩ := h.exists_on; let ⟨f, k, q⟩ := exists_conv h.large fun i y => (p i y).inter (o i y)
  ⟨f, ⟨⟨T, c, fun x => (q x).mono Set.inter_subset_left⟩, t, a, h, k⟩, fun x => (q x).mono Set.inter_subset_right, k⟩

theorem Regular.exists_off (h : 𝒴.Regular D t a) (k : 𝒴.Conv a f) (c : S.Countable) (m : f ∈ 𝒴.forms.forms E) (o : Off S f) :
    ∃ a, 𝒴.Regular D t a ∧ 𝒴.Conv a f ∧ ∀ i, Off S (a i) := by
  obtain ⟨T, d, p⟩ := m.1
  obtain ⟨R, r, q⟩ := h.exists_on
  obtain ⟨g, e, l⟩ := exists_perm_away (A := T ∩ Sᶜ) (d.mono Set.inter_subset_left) r c Set.inter_subset_right
  exact ⟨_, h.perm g, (funext fun x => ((p x).inter (o x)).fixed e : g • f = f) ▸ k.perm g, fun i y => ((q i y).perm g).mono l⟩

theorem exists_regular (c : S.Countable) (h : f ∈ 𝒴.forms.forms D) (o : Off S f) : ∃ t a, 𝒴.Regular D t a ∧ 𝒴.Conv a f ∧ ∀ i, Off S (a i) :=
  h.2.imp fun _ ⟨_, r, k⟩ => r.exists_off k c h o

theorem maximum (h : f ∈ 𝒴.forms.forms D) (z : ∀ s, (𝒴.mean fun x => lenIn s t (f x)) = 0) : ∀ᶠ x in 𝒴.large, Deep t (f x) := by
  obtain ⟨-, s, a, h, k⟩ := h
  filter_upwards [h.extreme k 1 (by simp) (z s), h.large, k] with x e h k
  exact Bop.len_eq_zero_iff.1 (by simpa [FilledFibreForms.lenIn_eq (Bop.deep_iff.1 (k.deep 𝒴.scaled h))] using! e)

variable (𝒴) in
def value (f : 𝒴.Pt → Bop V.K) : Bop V.K := Classical.epsilon fun b =>
  ∀ D t a, 𝒴.Regular D t a → 𝒴.Conv a f → (∀ i, Off 𝒴.sites (a i)) → Goes V (fun i => (𝒴.Y i).gauss.value (a i)) b

theorem Regular.deep_value (h : 𝒴.Regular D t a) (o : ∀ i, Off 𝒴.sites (a i)) (i) : Deep (t * M i) ((𝒴.Y i).gauss.value (a i)) :=
  deep_of_lenIn fun s => (((𝒴.Y i).gauss.lenIn_value _ _ (h.ring i).choose_spec ((o i).mono (𝒴.subset_sites i))).trans
    ((𝒴.Y i).gauss.length_eq_zero ((h.deep i).mono fun _ => Bop.deep_iff.1) s)).le

theorem Regular.exists_value (h : 𝒴.Regular D t a) (k : 𝒴.Conv a f) (o : ∀ i, Off 𝒴.sites (a i)) :
    ∃ b, Goes V (fun i => (𝒴.Y i).gauss.value (a i)) b ∧ ∀ s t, lenIn s t b = 𝒴.mean fun x => lenIn s t (f x) :=
  have := 𝒴.countable
  (exists_goes 𝒴.scaled (.of_forall (h.deep_value o))).imp fun _ g => ⟨g, fun s t => tendsto_nhds_unique (g.tendsto 𝒴.scaled s t) <|
    (tendsto_length (ae_le k) s t).congr fun i => by rw [(𝒴.Y i).gauss.lenIn_value _ _ (h.ring i).choose_spec ((o i).mono (𝒴.subset_sites i))]⟩

theorem Regular.value_add (h : 𝒴.Regular D s a) (k : 𝒴.Regular E t b) (o : ∀ i, Off 𝒴.sites (a i)) (p : ∀ i, Off 𝒴.sites (b i)) (i) :
    (𝒴.Y i).gauss.value ((a + b) i) = (𝒴.Y i).gauss.value (a i) + (𝒴.Y i).gauss.value (b i) :=
  (𝒴.Y i).gauss.value_add ((𝒴.Y i).forms_mono le_sup_left (h.ring i).choose_spec) ((𝒴.Y i).forms_mono le_sup_right (k.ring i).choose_spec)
    ((o i).mono (𝒴.subset_sites i)) ((p i).mono (𝒴.subset_sites i))

theorem Regular.add' (h : 𝒴.Regular D s a) (k : 𝒴.Regular E t b) : 𝒴.Regular (D ⊔ E) (s ⊓ t) (a + b) :=
  ((h.mono inf_le_left).widen le_sup_left).add ((k.mono inf_le_right).widen le_sup_right)

theorem Regular.goes (h : 𝒴.Regular D t a) (k : 𝒴.Conv a f) (o : ∀ i, Off 𝒴.sites (a i)) : Goes V (fun i => (𝒴.Y i).gauss.value (a i)) (𝒴.value f) := by
  obtain ⟨c, g, -⟩ := h.neg.exists_value k.neg (o · |>.neg)
  refine Classical.epsilon_spec (p := fun b => ∀ D t a, 𝒴.Regular D t a → 𝒴.Conv a f → (∀ i, Off 𝒴.sites (a i)) →
    Goes V (fun i => (𝒴.Y i).gauss.value (a i)) b) ⟨-c, fun E s b h' k' p => ?_⟩ D t a h k o
  obtain ⟨⟨d, g', -⟩, e, u, z⟩ := And.intro (h'.exists_value k' p) ((h.neg.add' h').exists_value (k.neg.add k') fun i => (o i).neg.add (p i))
  have : e = 0 := Bop.ext (SteinbergRankThree.Divisible.eq_zero fun t => Bop.deep_iff.1 (deep_of_lenIn fun s => by rw [z]; simp [lenIn]))
  rwa [neg_eq_of_add_eq_zero_right ((u.unique (g.add g') (.of_forall (h.neg.value_add h' (o · |>.neg) p))).symm.trans this)]

theorem lenIn_value (h : f ∈ 𝒴.forms.forms D) (o : Off 𝒴.sites f) (s t) : lenIn s t (𝒴.value f) = 𝒴.mean fun x => lenIn s t (f x) :=
  let ⟨_, _, h, k, o⟩ := exists_regular 𝒴.countable_sites h o; let ⟨_, g, e⟩ := h.exists_value k o; g.unique (h.goes k o) ▸ e s t

theorem _root_.SteinbergForms.Canonical.Limit.tendsto_rank {L : Lin} [Tensor L] [ValuedField L] {a : Bop L} (h : Deep t a) :
    Tendsto (fun m : ℕ => lenIn t (m + t) a / m) atTop (𝓝 a.rank) := by
  have l := Bop.deep_iff.1 h
  have := (tendsto_len_ball (A := twist (-t) a.lattice) (by simpa using (twist (-t)).mono l)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, FilledFibreForms.lenIn_eq l, len_twist_left _ _ _ (within_ball l _), add_comm, Bop.rank] using this

theorem rank_value (h : f ∈ 𝒴.forms.forms D) (o : Off 𝒴.sites f) : (𝒴.value f).rank = 𝒴.mean fun x => (f x).rank := by
  classical
  obtain ⟨t, a, r, k, p⟩ := exists_regular 𝒴.countable_sites h o
  have := 𝒴.countable; have := 𝒴.unbounded
  let b (i y) := if Deep (t * M i) (a i y) then a i y else 0
  have d (i y) : Deep (t * M i) (b i y) := by unfold b; split; exacts [‹_›, .zero]
  choose g G using fun x : 𝒴.Pt => exists_goes 𝒴.scaled (.of_forall fun i => d i (x i))
  have e : ∀ᶠ x in 𝒴.mean.ae, g x = f x := ae_le (by filter_upwards [r.large, k] with x l k using (G x).unique k (l.mono fun _ l => ite_eq_left l))
  rw [← 𝒴.mean.congr_ae (e.mono fun _ => congrArg Bop.rank)]
  refine tendsto_nhds_unique (tendsto_rank ((r.goes k p).deep 𝒴.scaled (.of_forall (r.deep_value p))))
    (((Weight.isSigma_ulim_isLoeb 𝒰 _).lim (C := 1) (fun m => ?_) (fun m x => ?_) fun x => tendsto_rank ((G x).deep 𝒴.scaled (.of_forall fun _ => d ..))).2.congr fun m => ?_)
  · exact .of_tendsto (f := fun i y => lenIn (t * M i) ((m + t) * M i) (b i y) / M i / m) fun x => ((G x).tendsto 𝒴.scaled ..).div_const _
  · rw [abs_of_nonneg (div_nonneg (lenIn_mem ..).1 m.cast_nonneg)]; exact div_le_one_of_le₀ ((lenIn_mem ..).2.trans (by simp)) m.cast_nonneg
  · rw [lenIn_value h o, ← 𝒴.mean.congr_ae (e.mono fun _ => congrArg (lenIn _ _))]; simp

end SteinbergForms.Canonical.Sequence
