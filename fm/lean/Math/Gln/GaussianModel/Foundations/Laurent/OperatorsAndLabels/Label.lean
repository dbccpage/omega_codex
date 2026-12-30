import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.OperatorField

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology MeasureTheory
open scoped symmDiff
variable {R R' R'' : Type} [OpField R] [OpField R'] [OpField R''] {T U V ι γ : Type*} [mT : MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSpace V] [MulAction Sym γ]

structure Label (R : Type) [OpField R] (T : Type*) [MeasurableSpace T] where
  toFun : Set T → R
  law : Measure T
  mul {A B} : MeasurableSet A → MeasurableSet B → toFun A * toFun B = toFun (A ∩ B)
  compl {A} : MeasurableSet A → toFun Aᶜ = 1 - toFun A
  rank {A} : MeasurableSet A → ‖toFun A‖ = law.real A
  junk {A} : ¬MeasurableSet A → toFun A = 0

namespace Label

instance : CoeFun (Label R T) fun _ => Set T → R := ⟨toFun⟩

variable (u : Label R T) {A B : Set T}

@[simp] theorem idem (A) : u A * u A = u A := by by_cases h : MeasurableSet A <;> simp [u.mul, u.junk, h]
@[simp] theorem empty : u ∅ = 0 := by rw [← inter_compl_self univ, ← u.mul .univ (.compl .univ), u.compl .univ]; simp [mul_sub]
@[simp] protected theorem univ : u univ = 1 := by simpa using u.compl .empty

instance : IsProbabilityMeasure u.law := isProbabilityMeasure_iff_real.2 (by simp [← u.rank .univ])

theorem nonempty (u : Label R T) : Nonempty T := nonempty_of_isProbabilityMeasure u.law

@[simp] theorem commute_apply (A B) : Commute (u A) (u B) := by
  by_cases a : MeasurableSet A; swap; · simp [u.junk a]
  by_cases b : MeasurableSet B; swap; · simp [u.junk b]
  rw [commute_iff_eq, u.mul a b, u.mul b a, inter_comm]

@[ext] theorem ext {u v : Label R T} (h : ∀ A, MeasurableSet A → u A = v A) : u = v := by
  have e : u.law = v.law := Measure.ext fun A a => by rw [← measureReal_eq_measureReal_iff, ← u.rank a, ← v.rank a, h A a]
  have f : u.toFun = v.toFun := funext fun A => by by_cases a : MeasurableSet A <;> simp [h, junk, a]
  cases u; cases v; congr

theorem diff (a : MeasurableSet A) (b : MeasurableSet B) : u (A \ B) = u A - u (A ∩ B) := by
  rw [sdiff_eq, ← u.mul a b.compl, u.compl b, mul_one_sub, u.mul a b]

theorem union (a : MeasurableSet A) (b : MeasurableSet B) : u (A ∪ B) = u A + u B - u A * u B := by
  rw [← compl_compl (A ∪ B), u.compl (a.union b).compl, compl_union, ← u.mul a.compl b.compl, u.compl a, u.compl b]; noncomm_ring

theorem add (a : MeasurableSet A) (b : MeasurableSet B) (d : Disjoint A B) : u A + u B = u (A ∪ B) := by simp [u.union a b, u.mul a b, d.inter_eq]

theorem sum {s : Finset ι} {A : ι → Set T} (m : ∀ i ∈ s, MeasurableSet (A i)) (d : (s : Set ι).PairwiseDisjoint A) :
    ∑ i ∈ s, u (A i) = u (⋃ i ∈ s, A i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert i s n h =>
    rw [Finset.forall_mem_insert] at m
    rw [Finset.sum_insert n, h m.2 (d.subset (by simp)), Finset.set_biUnion_insert, u.add m.1 (s.measurableSet_biUnion m.2)]
    exact disjoint_iUnion₂_right.2 fun j k => d (by simp) (by simp [k]) (by grind)

theorem sum_fibres [Fintype ι] {f : T → ι} (m : ∀ i, MeasurableSet (f ⁻¹' {i})) : ∑ i, u (f ⁻¹' {i}) = 1 := by
  rw [u.sum (fun i _ => m i) (pairwiseDisjoint_fiber ..), ← u.univ]; congr; ext; simp

theorem rank_sub (a : MeasurableSet A) (b : MeasurableSet B) : ‖u A - u B‖ = u.law.real (A ∆ B) := by
  refine le_antisymm ?_ ?_
  · rw [measureReal_symmDiff_eq a b, ← u.rank (a.diff b), ← u.rank (b.diff a)]
    refine le_trans (le_of_eq ?_) (norm_sub_le ..)
    rw [u.diff a b, u.diff b a, inter_comm]; simp
  · rw [← u.rank (a.symmDiff b)]; convert rank_mul_le_left (u A - u B) (u A - u B)
    rw [Set.symmDiff_def, ← u.add (a.diff b) (b.diff a) disjoint_sdiff_sdiff, u.diff a b, u.diff b a]
    simp only [mul_sub, sub_mul, idem, u.mul a b, u.mul b a]; abel

theorem eq_iff_ae (a : MeasurableSet A) (b : MeasurableSet B) : u A = u B ↔ ∀ᵐ t ∂u.law, t ∈ A ↔ t ∈ B := by
  rw [← sub_eq_zero, ← norm_eq_zero, u.rank_sub a b, measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff, eventuallyEqSet_iff]

theorem eq_zero_iff (a : MeasurableSet A) : u A = 0 ↔ u.law A = 0 := by rw [← norm_eq_zero, u.rank a, measureReal_eq_zero_iff]

theorem tendsto {B : ℕ → Set T} (b : ∀ n, MeasurableSet (B n)) (a : MeasurableSet A) (h : ∀ᵐ t ∂u.law, ∀ᶠ n in atTop, t ∈ B n ↔ t ∈ A) :
    Tendsto (fun n => u (B n)) atTop (𝓝 (u A)) := by
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := u.law) .empty (fun n => (b n).symmDiff a)
    (h.mono fun t k => k.mono fun n e => by simp [mem_symmDiff, e])
  simpa [tendsto_iff_norm_sub_tendsto_zero (b := u A), u.rank_sub (b _) a] using! (ENNReal.tendsto_toReal (by simp)).comp this

theorem tendsto_iUnion {B : ℕ → Set T} (b : ∀ n, MeasurableSet (B n)) : Tendsto (fun n => u (⋃ i ∈ Finset.range n, B i)) atTop (𝓝 (u (⋃ i, B i))) :=
  u.tendsto (fun _ => Finset.measurableSet_biUnion _ fun i _ => b i) (.iUnion b) <| .of_forall fun t => by
    by_cases! h : ∃ i, t ∈ B i
    · obtain ⟨i, h⟩ := h; filter_upwards [eventually_gt_atTop i]; simp; grind
    · simp [h]

def In (S : Set R) : Prop := ∀ B, u B ∈ S

theorem in_of_generators {𝒜 : Set (Set T)} (gen : mT = .generateFrom 𝒜) (pi : IsPiSystem 𝒜) {S : AddSubgroup R} (cl : IsClosed (S : Set R))
    (one : 1 ∈ S) (h : ∀ A ∈ 𝒜, u A ∈ S) : u.In S := fun A => by
  by_cases a : MeasurableSet A; swap; · simp [u.junk a]
  induction A, a using MeasurableSpace.induction_on_inter gen pi with
  | empty => simp
  | basic A m => exact h A m
  | compl A a k => rw [u.compl a]; exact S.sub_mem one k
  | iUnion B d b k => exact cl.mem_of_tendsto (u.tendsto_iUnion b) (.of_forall fun n => u.sum (fun i _ => b i) (d.set_pairwise _) ▸ S.sum_mem fun i _ => k i)

theorem mem_of_local [TopologicalSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T] {S : AddSubgroup R} (cl : IsClosed (S : Set R))
    (h : ∀ t ∈ A, ∃ N ∈ 𝓝 t, ∀ B ⊆ A ∩ N, MeasurableSet B → u B ∈ S) : u A ∈ S := by
  by_cases a : MeasurableSet A; swap; · simp [u.junk a]
  refine (HereditarilyLindelofSpace.isLindelof A).induction_on (p := fun N => ∃ C, MeasurableSet C ∧ N ⊆ C ∧ ∀ B ⊆ C, MeasurableSet B → u B ∈ S)
    (fun _ _ s => .imp fun _ k => ⟨k.1, s.trans k.2.1, k.2.2⟩) (fun F c k => ?_) (fun t m => ?_) |>.elim fun C k => k.2.2 A k.2.1 a
  · obtain rfl | n := F.eq_empty_or_nonempty
    · exact ⟨∅, by simp⟩
    obtain ⟨N, rfl⟩ := c.exists_eq_range n
    choose C m s k using forall_mem_range.1 k
    refine ⟨⋃ i, C i, .iUnion m, by simpa only [sUnion_range] using iUnion_mono s, fun B l b => ?_⟩
    have d i := b.inter (MeasurableSet.disjointed m i)
    rw [← inter_eq_left.2 l, ← iUnion_disjointed, inter_iUnion]
    refine cl.mem_of_tendsto (u.tendsto_iUnion d) (.of_forall fun n => ?_)
    rw [← u.sum (fun i _ => d i) fun i _ j _ e => (disjoint_disjointed C e).mono inter_subset_right inter_subset_right]
    exact S.sum_mem fun i _ => k i _ (inter_subset_right.trans (disjointed_subset ..)) (d i)
  · obtain ⟨N, n, k⟩ := h t m
    exact ⟨_, inter_mem_nhdsWithin A (interior_mem_nhds.2 n), _, a.inter measurableSet_interior, .rfl,
      fun B s => k B (s.trans (inter_subset_inter_right _ interior_subset))⟩

open Classical in
def map (f : T → U) (m : Measurable f := by fun_prop) : Label R U where
  toFun B := if MeasurableSet B then u (f ⁻¹' B) else 0
  law := u.law.map f
  mul a b := by simp [a, b, u.mul (m a) (m b)]
  compl a := by simp [a, u.compl (m a)]
  rank a := by simp [a, u.rank (m a), map_measureReal_apply m a]
  junk a := by simp [a]

def image (φ : R →ₒ R') : Label R' T :=
  ⟨fun B => φ (u B), u.law, fun a b => by simp [← u.mul a b], fun a => by simp [u.compl a], fun a => by simp [u.rank a], fun a => by simp [u.junk a]⟩

open Classical in
variable (R) in
def const (t : T) : Label R T where
  toFun B := if MeasurableSet B ∧ t ∈ B then 1 else 0
  law := .dirac t
  mul a b := by simp [a, b]; grind
  compl {A} a := by by_cases t ∈ A <;> simp [*]
  rank {A} a := by by_cases t ∈ A <;> simp [*, Measure.real]
  junk a := by simp [a]

instance : SMul Sym (Label R T) := ⟨fun g u => ⟨fun B => g • u B, u.law, fun a b => by simp [← u.mul a b],
  fun a => by simp [u.compl a, smul_sub], fun a => by simp [u.rank a], fun a => by simp [u.junk a]⟩⟩

variable {f : T → U} {m : Measurable f} (φ : R →ₒ R') {g : Sym} {S : Set Site} {z : γ}

@[simp] theorem map_apply {B} (b : MeasurableSet B) : u.map f m B = u (f ⁻¹' B) := by simp [map, b]
@[simp] theorem image_apply (B) : u.image φ B = φ (u B) := rfl
@[simp] theorem smul_apply (B) : (g • u) B = g • u B := rfl
theorem const_apply {t} [Decidable (t ∈ B)] (b : MeasurableSet B) : const R t B = if t ∈ B then 1 else 0 := by simp [const, b]
@[simp] theorem law_map : (u.map f m).law = u.law.map f := rfl
@[simp] theorem law_image : (u.image φ).law = u.law := rfl
@[simp] theorem law_smul : (g • u).law = u.law := rfl
@[simp] theorem law_const (t : T) : (const R t).law = .dirac t := rfl

instance : MulAction Sym (Label R T) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]

@[simp] theorem map_id {m} : u.map (fun t => t) m = u := by ext B b; simp [b]
@[simp] theorem map_map {h : U → V} {k} : (u.map f m).map h k = u.map (fun t => h (f t)) (k.comp m) := by ext B b; simp [b, k b, preimage_preimage]
@[simp] theorem const_map (t) : (const R t).map f m = const R (f t) := by classical ext B b; simp [b, m b, const_apply]
theorem map_const (c : U) {m} : u.map (fun _ => c) m = const R c := by classical ext B b; by_cases c ∈ B <;> simp [*, const_apply]
@[simp] theorem image_map : (u.map f m).image φ = (u.image φ).map f m := by ext B b; simp [b]
@[simp] theorem smul_map : g • u.map f m = (g • u).map f m := by ext B b; simp [b]
@[simp] theorem smul_image : g • u.image φ = (g • u).image φ := by ext; simp
@[simp] theorem image_id : u.image (.id R) = u := rfl
@[simp] theorem image_image (ψ : R' →ₒ R'') : (u.image φ).image ψ = u.image (ψ.comp φ) := rfl
@[simp] theorem image_const (t : T) : (const R t).image φ = const R' t := by classical ext B b; simp [b, const_apply]
@[simp] theorem smul_const (t : T) : g • const R t = const R t := by classical ext B b; simp [b, const_apply]
@[simp] theorem image_inj {u v : Label R T} : u.image φ = v.image φ ↔ u = v := by simp [Label.ext_iff, φ.injective.eq_iff]

theorem map_congr {f' : T → U} {m'} (h : ∀ᵐ t ∂u.law, f t = f' t) : u.map f m = u.map f' m' := by
  ext B b; simpa [b, u.eq_iff_ae (m b) (m' b)] using h.mono fun t e => by rw [e]

theorem map_eq_map [MeasurableSpace.CountablySeparated U] {f' : T → U} {m'} : u.map f m = u.map f' m' ↔ ∀ᵐ t ∂u.law, f t = f' t :=
  ⟨fun e => EventuallyEq.of_forall_separating_mem_iff MeasurableSet fun B b => (u.eq_iff_ae (m b) (m' b)).1 (by simpa [b] using congrArg (· B) e),
    u.map_congr⟩

variable {u}

theorem In.mono {S S' : Set R} (h : u.In S) (s : S ⊆ S') : u.In S' := fun B => s (h B)

theorem In.map {S : Set R} (h : u.In S) : (u.map f m).In S := fun B => by
  by_cases b : MeasurableSet B
  exacts [u.map_apply b ▸ h _, by simpa [junk _ b] using h ∅]

theorem in_const {S : Set R} (z : 0 ∈ S) (o : 1 ∈ S) (t : T) : (const R t).In S := fun B => by dsimp [const]; split <;> assumption

theorem lies_iff [MeasurableSpace.CountablyGenerated T] : Lies S u ↔ ∀ B, Lies S (u B) := by
  refine ⟨fun l B => l.of fun _ e => congrArg (· B) e, fun l => ?_⟩
  obtain ⟨𝒜, c, gen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := T)
  have := (countable_generateSetAlgebra c).to_subtype
  refine ((lies_pi (x := fun B : generateSetAlgebra 𝒜 => u B)).2 fun _ => l _).of fun g e => ext fun B _ => ?_
  exact u.in_of_generators (𝒜 := generateSetAlgebra 𝒜) (by simpa) (fun _ a _ b _ => isSetAlgebra_generateSetAlgebra.inter_mem a b)
    (S := (DistribSMul.toAddMonoidHom R g).eqLocus (.id R)) (isClosed_eq (continuous_const_smul g) continuous_id) (smul_one g)
    (fun A a => congrFun e ⟨A, a⟩) B

instance [MeasurableSpace.CountablyGenerated T] : Nominal (Label R T) := ⟨fun _ => lies_iff.2 fun _ => Nominal.lies _⟩

theorem apply_apart (h : u ⫫ z) : u B ⫫ z := h.of fun _ e => congrArg (· B) e
theorem map_apart (h : u ⫫ z) : u.map f m ⫫ z := h.of (by simp +contextual)
@[simp] theorem image_apart_iff : u.image φ ⫫ z ↔ u ⫫ z := ⟨fun h => h.of (by simp), fun h => h.of (by simp)⟩
theorem image_apart (h : u ⫫ z) : u.image φ ⫫ z := by simpa
@[simp] theorem const_apart [Nominal γ] {t : T} : const R t ⫫ z := .of_fixed (by simp)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first
  | exact Label.const_apart | apply Label.apply_apart | apply Label.map_apart | apply Label.image_apart)

theorem exists_const [StandardBorelSpace T] (h : ∀ g : Sym, g • u = u) : ∃ t, u = const R t := by
  classical
  have k B : u B = 0 ∨ u B = 1 := by
    obtain ⟨a, e⟩ := exists_scalar (x := u B) fun g => congrArg (· B) (h g)
    simpa [← e] using (IsIdempotentElem.iff_eq_zero_or_one (p := a)).1 ((algebraMap _ R).injective (by simp [e]))
  have : IsZeroOneMeasure u.law := ⟨fun B b => (k B).imp (u.eq_zero_iff b).1 fun e => by
    simpa [e, Measure.real, ENNReal.toReal_eq_one_iff] using (u.rank b).symm⟩
  obtain ⟨t, e⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := u.law)
  refine ⟨t, ext fun B b => ?_⟩
  have := u.eq_zero_iff b
  by_cases m : t ∈ B <;> cases k B <;> simp_all [const_apply]

end Label
end GaussianFoundations.Laurent
