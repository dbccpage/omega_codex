import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Motives.Readings.Probabilities

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {ℓ : ℕ} {Z : Flow}

structure RealShift (δ : Z → Controls ℓ → ℝ) : Prop where
  measurable (x) : Measurable (δ · x)
  finitary : ∃ K : Finset ℕ, ∀ ζ, DependsOn (δ ζ) K

namespace RealShift
variable {δ δ' : Z → Controls ℓ → ℝ} {u : Controls ℓ → ℝ} {φ : Z → ℝ}

theorem of_finitary (m : ∀ x, Measurable (δ · x)) (f : Finitary fun x ζ => δ ζ x) : RealShift δ :=
  ⟨m, f.imp fun _ h ζ _ _ e => congrFun (h e) ζ⟩

theorem finitary' (h : RealShift δ) : Finitary fun x ζ => δ ζ x := h.finitary.imp fun _ h _ _ e => funext (h · e)

theorem mul (h : Finitary u) (m : Measurable φ) : RealShift fun ζ x => u x * φ ζ :=
  of_finitary (fun _ => m.const_mul _) (h.map fun a ζ => a * φ ζ)

theorem zero : RealShift (0 : Z → Controls ℓ → ℝ) := ⟨fun _ => measurable_const, ∅, fun _ _ _ _ => rfl⟩

theorem add (h : RealShift δ) (k : RealShift δ') : RealShift (δ + δ') :=
  of_finitary (fun x => (h.1 x).add (k.1 x)) ((h.finitary'.pair k.finitary').map fun a => a.1 + a.2)

theorem neg (h : RealShift δ) : RealShift (-δ) := of_finitary (fun x => (h.1 x).neg) (h.finitary'.map fun a => -a)

theorem smul (h : RealShift δ) (a : ℝ) : RealShift (a • δ) := of_finitary (fun x => (h.1 x).const_mul a) (h.finitary'.map (a • ·))

theorem comp (h : RealShift δ) {f : Z → Z} (m : Measurable f) : RealShift fun ζ => δ (f ζ) :=
  ⟨fun x => (h.1 x).comp m, h.2.imp fun _ h _ => h _⟩

theorem sum {ι : Type*} (s : Finset ι) {δ : ι → Z → Controls ℓ → ℝ} (h : ∀ i ∈ s, RealShift (δ i)) :
    RealShift fun ζ x => ∑ i ∈ s, δ i ζ x := by
  convert s.sum_induction δ RealShift (fun _ _ => add) zero h; simp

end RealShift

variable [Fact ℓ.Prime] {M : Coefs ℓ}

attribute [ext] Style

namespace Style
variable (A A' : Style M Z) {B B' : ℝ} {n n' : ℕ}

theorem nonneg (ζ) : 0 ≤ A.strength ζ := A.narrow.nonneg ζ

theorem measurableSet_marked : MeasurableSet {ζ | A.strength ζ ≠ 0} := A.narrow.1 (measurableSet_singleton 0).compl

theorem measurable_ofType {β : Type*} [MeasurableSpace β] {φ : M.TypeIndex → Z → β} (h : ∀ i, Measurable (φ i)) :
    Measurable fun ζ => φ (A.type ζ) ζ :=
  (measurable_from_prod_countable_right (f := Function.uncurry φ) h).comp (A.measurable_type.prodMk measurable_id)

@[simps -fullyApplied] def ofStrength (κ : Z → ℝ) (i : M.TypeIndex) (m : Measurable κ) (p : ∀ ζ, 0 ≤ κ ζ) (b : ∃ B, ∀ ζ, κ ζ ≤ B ∧ (κ ζ ≠ 0 → |Z.pos ζ| ≤ B)) :
    Style M Z :=
  ⟨κ, fun _ => i, 0, ⟨m, p, b, fun _ => measurable_const, ∅, fun _ _ _ _ => rfl⟩, measurable_const⟩

@[simps! -fullyApplied] def ofSet (S : Set Z) (a : ℝ) (i : M.TypeIndex) (m : MeasurableSet S) (p : 0 ≤ a) (b : ∃ B, ∀ ζ ∈ S, |Z.pos ζ| ≤ B) : Style M Z :=
  ofStrength (S.indicator fun _ => a) i (measurable_const.indicator m) (indicator_nonneg fun _ _ => p) <| b.elim fun B h =>
    ⟨max a B, fun ζ => ⟨(indicator_le_self' (fun _ _ => p) ζ).trans (le_max_left ..),
      fun e => (h ζ (mem_of_indicator_ne_zero e)).trans (le_max_right ..)⟩⟩

@[simps -fullyApplied] def unshift : Style M Z :=
  { A with shift := 0, narrow := { A.narrow with measurable_shift := fun _ => measurable_const, finitary := ⟨∅, fun _ _ _ _ => rfl⟩ } }

@[simps -fullyApplied] def addShift (δ : M.TypeIndex → Z → Controls ℓ → ℝ) (h : ∀ i, RealShift (δ i)) : Style M Z where
  __ := A
  shift ζ x := A.shift ζ x + ↑(δ (A.type ζ) ζ x)
  narrow := { A.narrow with
    measurable_shift := fun x => (A.narrow.measurable_shift x).add
      (AddCircle.measurable_mk'.comp (A.measurable_ofType fun i => (h i).1 x))
    finitary := by
      choose K hK using fun i => (h i).2
      obtain ⟨J, hJ⟩ := A.narrow.finitary
      refine ⟨J ∪ Finset.univ.biUnion K, fun ζ x y e => ?_⟩
      dsimp only
      rw [hJ ζ fun i m => e i (by simp_all), hK (A.type ζ) ζ fun i m => e i (by simp; exact .inr ⟨_, m⟩)] }

@[simps -fullyApplied] def translate (z : Z) : Style M Z where
  strength ζ := A.strength (ζ * z)
  type ζ := A.type (ζ * z)
  shift ζ := A.shift (ζ * z)
  measurable_type := A.measurable_type.comp (measurable_mul_const z)
  narrow := ⟨A.narrow.1.comp (measurable_mul_const z), fun _ => A.nonneg _, A.narrow.bounded.elim fun B h => ⟨B + |Z.pos z|, fun ζ =>
    ⟨(h _).1.trans (by simp), fun e => by have := (h _).2 e; rw [Z.pos_mul] at this; grind⟩⟩,
    fun x => (A.narrow.measurable_shift x).comp (measurable_mul_const z), A.narrow.finitary.imp fun _ h _ => h _⟩

@[simps -fullyApplied] def scale (g : Z → ℝ) (m : Measurable g) (b : ∃ C, ∀ ζ, g ζ ∈ Icc 0 C) : Style M Z where
  __ := A
  strength ζ := g ζ * A.strength ζ
  narrow := { A.narrow with
    measurable_strength := m.mul A.narrow.1
    nonneg := fun ζ => b.elim fun _ h => mul_nonneg (h ζ).1 (A.nonneg ζ)
    bounded := b.elim fun C k => A.narrow.bounded.elim fun B h => ⟨max (C * B) B, fun ζ =>
      ⟨le_max_of_le_left (mul_le_mul (k ζ).2 (h ζ).1 (A.nonneg ζ) ((k ζ).1.trans (k ζ).2)),
        fun e => le_max_of_le_right ((h ζ).2 (right_ne_zero_of_mul e))⟩⟩ }

@[simps! -fullyApplied type shift] def restrict (S : Set Z) (m : MeasurableSet S) : Style M Z :=
  A.scale (S.indicator 1) (measurable_const.indicator m) ⟨1, fun ζ => by by_cases h : ζ ∈ S <;> simp [h]⟩

@[simp] theorem restrict_strength (S m) : (A.restrict S m).strength = S.indicator A.strength :=
  funext fun ζ => by by_cases h : ζ ∈ S <;> simp [restrict, h]

open Classical in
@[simps -fullyApplied] def piecewise (S : Set Z) (m : MeasurableSet S) : Style M Z where
  strength ζ := if ζ ∈ S then A.strength ζ else A'.strength ζ
  type ζ := if ζ ∈ S then A.type ζ else A'.type ζ
  shift ζ := if ζ ∈ S then A.shift ζ else A'.shift ζ
  measurable_type := .ite m A.measurable_type A'.measurable_type
  narrow := by
    obtain ⟨a, b, ⟨B, c⟩, d, K, e⟩ := A.narrow
    obtain ⟨a', b', ⟨B', c'⟩, d', K', e'⟩ := A'.narrow
    refine ⟨.ite m a a', by grind, ⟨max B B', by grind⟩, fun x => ?_, K ∪ K', fun ζ => ?_⟩
    · simpa only [ite_apply] using Measurable.ite (p := (· ∈ S)) m (d x) (d' x)
    · split_ifs; exacts [(e ζ).mono (by simp), (e' ζ).mono (by simp)]

def join : Style M Z := A.piecewise A' {ζ | A.strength ζ ≠ 0} A.measurableSet_marked

theorem join_apply (ζ) : (A.join A').strength ζ = (if A.strength ζ = 0 then A'.strength ζ else A.strength ζ) ∧
    (A.join A').type ζ = (if A.strength ζ = 0 then A'.type ζ else A.type ζ) ∧
    (A.join A').shift ζ = if A.strength ζ = 0 then A'.shift ζ else A.shift ζ := by simp [join]

variable {A A'}

theorem join_strength (d : ∀ ζ, A.strength ζ = 0 ∨ A'.strength ζ = 0) : (A.join A').strength = A.strength + A'.strength := by
  ext ζ; by_cases h : A.strength ζ = 0 <;> simp [join_apply, h, (d ζ).resolve_left]

theorem join_shift (h : A.shift = 0) (h' : A'.shift = 0) : (A.join A').shift = 0 := by ext; simp [join_apply, h, h']

section
variable {L : Lin} [World L] {R : Digits L ℓ} (c : Lead R) (N n : ℕ) (γ : Z → GalQ)

theorem marks_of_zero {ζ} (h : A.strength ζ = 0) : A.marks c N n γ ζ = 0 := by simp [marks, h]

open Classical in
theorem marks_piecewise (S m ζ) : (A.piecewise A' S m).marks c N n γ ζ = if ζ ∈ S then A.marks c N n γ ζ else A'.marks c N n γ ζ := by
  by_cases h : ζ ∈ S <;> simp [marks, piecewise, h]

theorem marks_join (d : ∀ ζ, A.strength ζ = 0 ∨ A'.strength ζ = 0) (ζ) :
    (A.join A').marks c N n γ ζ = A.marks c N n γ ζ + A'.marks c N n γ ζ := by
  by_cases h : A.strength ζ = 0 <;> simp [join, marks_piecewise, marks_of_zero, h, (d ζ).resolve_left]

theorem marks_restrict (S m) : (A.restrict S m).marks c N n γ = S.indicator (A.marks c N n γ) := by
  funext ζ; by_cases h : ζ ∈ S <;> simp [marks, restrict, scale, h]

theorem marks_scale (g m b ζ) : (A.scale g m b).marks c N n γ ζ = g ζ • A.marks c N n γ ζ :=
  (Flag.smul_smul _ (b.choose_spec ζ).1 (A.nonneg ζ)).symm

end

variable {A'' : Style M Z} {δ δ' : M.TypeIndex → Z → Controls ℓ → ℝ}

theorem shifted_addShift (A : Style M Z) (h : ∀ i, RealShift (δ i)) : A.Shifted (A.addShift δ h) δ := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem shifted_unshift (h : ∀ ζ x, A.shift ζ x = ↑(δ (A.type ζ) ζ x)) : A.unshift.Shifted A δ := ⟨rfl, rfl, by simpa⟩

namespace Shifted

theorem refl (A : Style M Z) : A.Shifted A 0 := ⟨rfl, rfl, by simp⟩

theorem unique (h : A.Shifted A' δ) (k : A.Shifted A'' δ) : A' = A'' := by ext <;> simp [h.1, h.2, h.3, k.1, k.2, k.3]

theorem symm (h : A.Shifted A' δ) : A'.Shifted A (-δ) := ⟨h.1.symm, h.2.symm, by simp [h.2, h.3]⟩

theorem trans (h : A.Shifted A' δ) (k : A'.Shifted A'' δ') : A.Shifted A'' (δ + δ') :=
  ⟨k.1.trans h.1, k.2.trans h.2, by simp [k.3, h.2, h.3, add_assoc]⟩

theorem congr (h : A.Shifted A' δ) (e : ∀ ζ x, δ (A.type ζ) ζ x = δ' (A.type ζ) ζ x) : A.Shifted A' δ' := ⟨h.1, h.2, by simp [h.3, e]⟩

theorem translate (h : A.Shifted A' δ) (z) : (A.translate z).Shifted (A'.translate z) fun i ζ => δ i (ζ * z) :=
  ⟨funext fun _ => congrFun h.1 _, funext fun _ => congrFun h.2 _, fun _ => h.3 _⟩

theorem join {A₁ A₁' : Style M Z} (h : A.Shifted A' δ) (k : A₁.Shifted A₁' δ) : (A.join A₁).Shifted (A'.join A₁') δ := by
  refine ⟨funext fun ζ => ?_, funext fun ζ => ?_, fun ζ x => ?_⟩ <;>
    by_cases e : A.strength ζ = 0 <;> simp [join_apply, h.1, h.2, h.3, k.1, k.2, k.3, e]

theorem scale (h : A.Shifted A' δ) (g m b) : (A.scale g m b).Shifted (A'.scale g m b) δ := ⟨funext fun _ => by simp [h.1], h.2, h.3⟩

theorem restrict (h : A.Shifted A' δ) (S m) : (A.restrict S m).Shifted (A'.restrict S m) δ := h.scale ..

end Shifted

namespace Fits

theorem nonneg (h : A.Fits B n) : 0 ≤ B := (A.nonneg 1).trans (h.le 1)

theorem mono (h : A.Fits B n) (b : B ≤ B') (l : n ≤ n') : A.Fits B' n' :=
  ⟨fun ζ => (h.le ζ).trans b, fun e => (h.near e).trans (by gcongr), h.few.imp fun _ k => ⟨k.1.trans b, k.2⟩⟩

theorem of_le (h : A.Fits B n) (l : ∀ ζ, A'.strength ζ ≤ A.strength ζ) : A'.Fits B n :=
  have k {ζ} (e : A'.strength ζ ≠ 0) := (((A'.nonneg ζ).lt_of_ne' e).trans_le (l ζ)).ne'
  ⟨fun ζ => (l ζ).trans (h.le ζ), fun e => h.near (k e), h.few.imp fun _ i => ⟨i.1, fun ζ e => i.2 ζ (k e)⟩⟩

theorem congr (h : A.Fits B n) (e : A'.strength = A.strength) : A'.Fits B n := h.of_le e.le

theorem restrict (h : A.Fits B n) (S m) : (A.restrict S m).Fits B n :=
  h.of_le (A.restrict_strength S m ▸ indicator_le_self' fun ζ _ => A.nonneg ζ)

theorem piecewise (h : A.Fits B n) (k : A'.Fits B' n) (S m) : (A.piecewise A' S m).Fits (B + B') n := by
  have := h.nonneg; have := k.nonneg
  obtain ⟨a, b, I, c, d⟩ := h
  obtain ⟨a', b', I', c', d'⟩ := k
  refine ⟨?_, ?_, I ∪ I', le_trans (mod_cast I.card_union_le I') (add_le_add c c'), ?_⟩ <;> simp only [piecewise_strength] <;> grind

theorem join (h : A.Fits B n) (k : A'.Fits B' n) : (A.join A').Fits (B + B') n := h.piecewise k ..

theorem of_bounded (h : ∀ ζ, A.strength ζ ≤ B ∧ (A.strength ζ ≠ 0 → |Z.pos ζ| ≤ B)) (l : B ≤ (n : ℝ) ^ (1 / 20 : ℝ)) : A.Fits (2 * B + 1) n := by
  have p := (A.nonneg 1).trans (h 1).1
  refine ⟨fun ζ => by linarith [(h ζ).1], fun e => ((h _).2 e).trans l, (Finset.range (⌊2 * B⌋₊ + 1)).image fun k : ℕ => k - B, ?_, fun ζ e => ?_⟩
  · grw [Finset.card_image_le]; simpa using Nat.floor_le (by positivity)
  · have := abs_le.1 ((h ζ).2 e)
    refine ⟨_, Finset.mem_image_of_mem _ (a := ⌊Z.pos ζ + B⌋₊) (Finset.mem_range_succ_iff.2 (Nat.floor_mono (by linarith))), ?_, ?_⟩
    · linarith [Nat.floor_le (a := Z.pos ζ + B) (by linarith)]
    · linarith [Nat.lt_floor_add_one (Z.pos ζ + B)]

theorem volume_le (h : A.Fits B n) : volume {ζ | A.strength ζ ≠ 0} ≤ .ofReal B := by
  obtain ⟨I, c, d⟩ := h.few
  grw [show {ζ | A.strength ζ ≠ 0} ⊆ ⋃ ξ ∈ I, unitBand Z ξ from fun ζ e => by simpa using d ζ e, measure_biUnion_finset_le, ← c]
  simp [unitBand, Z.volume_preimage_pos]

end Fits

theorem Shifted.fits (h : A.Shifted A' δ) (k : A.Fits B n) : A'.Fits B n := k.congr h.1

theorem eventually_fits (B : ℝ) : ∀ᶠ n in atTop, ∀ A : Style M Z,
    (∀ ζ, A.strength ζ ≤ B ∧ (A.strength ζ ≠ 0 → |Z.pos ζ| ≤ B)) → A.Fits (2 * B + 1) n :=
  (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B).mono fun _ l _ h => .of_bounded h l

theorem exists_fits (A : Style M Z) : ∃ B, ∀ᶠ n in atTop, A.Fits B n :=
  A.narrow.bounded.elim fun B h => ⟨_, (eventually_fits B).mono fun _ k => k A h⟩

end GaussianFoundations.SlidingFunctions.Style
