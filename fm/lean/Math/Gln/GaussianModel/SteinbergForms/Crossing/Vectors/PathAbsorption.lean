import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.FrameAbsorption02
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.Egorov

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass Filter Filling Sections Finset Lifting.Nets
open RankTwoForms (ValuedField)
open Filling.Divisor (poles deg)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {S : Bool → Set Site} {q : Bool → ℕ}
  [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool} {A : ∀ c, Acting (S c) (q c) Y (Z c)} {μ : Mapping G Y} {V k r : ℕ} {v : ℝ} {β β' : ℕ → Cell G}
set_option linter.unusedSectionVars false

theorem inf_sup_off {ι : Type} {U : Set Site} {C : K.Sub Unit} {X : ι → K.Sub Unit} {s : Finset ι} (c : On U C) (h : ∀ i ∈ s, On Uᶜ (X i)) : C ⊓ s.sup X = s.sup (C ⊓ X ·) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [forall_mem_cons] at h
    rw [sup_cons, sup_cons, Lifting.Field.inf_sup_off c h.1 (sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) h.2), ih h.2]

variable (μ V k v) in
structure Zip (B : ScaledJetEmbedding A) where
  T : ℕ → Frame K G μ.P
  D : ℕ → Filling.Divisor n
  c : ℕ → Bool
  succ (r : ℕ) : c (r + 1) = !c r
  mem (r : ℕ) : T r ∈ μ.var.frames
  width (r : ℕ) (a) : (T r).width a ∈ Set.Icc 1 v
  off (r : ℕ) : Disjoint B.sites (T r).sites
  apart {s r : ℕ} : s < r + 2 → Disjoint (T s).sites (T (r + 2)).sites
  base : Disjoint (T 0).sites (T 1).sites ∨ (T 0).space = (T 1).space
  step {r : ℕ} : r < k → D r = D (r + 2) + poles n (μ.Φ (T (r + 2)).width)
  wide (r : ℕ) : μ.Wide (D r)
  bears (r : ℕ) : B.Bears μ (c r) V (D r) v

variable (μ β) in
def Slender : Prop := ∀ t, Cyc.FitsUnitWidthFrames μ.V (β t) ∧ Cyc.FitsUnitWidthFrames μ.V (β t).star ∧ β t ≠ 0

namespace Zip
variable {B : ScaledJetEmbedding A} (z : Zip μ V k v B)

def space (r : ℕ) : K.Sub Unit := (range (r + 2)).inf (z.T · |>.space)

variable (β) in
def rel (r : ℕ) : K.Sub Unit := (range r).sup fun t => z.space r ⊓ (z.T (t + 2)).D (z.T t) (β t)

def whole (r : ℕ) := B.whole (z.c r) (z.D r) (z.D (r + 1)) (z.space r)

variable (β) in
def null (r : ℕ) := B.null μ (z.c r) (z.D r) (z.D (r + 1)) (z.space r) (z.rel β r) (z.T r) (z.T (r + 1)) (β r) (β (r + 1))

variable (β) in
def area (r : ℕ) : ℝ := (β 0).area * (β 1).area * ∏ t ∈ range r, (z.T (t + 2)).unit * (β (t + 2)).area

theorem area_pos (h : Slender μ β) : 0 < z.area β r :=
  have p (t) := Cell.area_pos.2 (h t).2.2; mul_pos (mul_pos (p 0) (p 1)) (prod_pos fun _ _ => mul_pos (Frame.unit_pos _) (p _))

theorem area_succ : z.area β (r + 1) = (z.T (r + 2)).unit * (β (r + 2)).area * z.area β r := by simp only [area, prod_range_succ]; ring

theorem congr (h : ∀ t < r + 2, β' t = β t) : z.area β' r = z.area β r ∧ z.rel β' r = z.rel β r ∧ z.null β' r = z.null β r :=
  have e : z.rel β' r = z.rel β r := sup_congr rfl fun t m => by rw [h t (by grind)]
  ⟨congrArg₂ _ (by simp [h]) (prod_congr rfl fun t m => by rw [h _ (by grind)]), e, by simp [null, e, h]⟩

theorem swap (c D D' C Γ T T' α α') : B.whole (!c) D' D C = B.whole c D D' C ∧ B.null μ (!c) D' D C Γ T' T α' α = B.null μ c D D' C Γ T T' α α' := by
  have (d : Bool × Fin 2 → ℕ) : (B.E !!c).R (B.div (!!c) D d) = (B.E c).R (B.div c D d) ∧ (B.E !!c).packedFrameDiagonal μ.φ.pt (B.div (!!c) D d) T α = (B.E c).packedFrameDiagonal μ.φ.pt (B.div c D d) T α := by
    cases c <;> exact ⟨rfl, rfl⟩
  constructor <;> funext d <;> simp only [ScaledJetEmbedding.null, ScaledJetEmbedding.whole] <;> rw [(this d).1] <;> (try rw [(this d).2]) <;> ac_rfl

theorem on_inf {s : Finset ℕ} {U : Set Site} (h : ∀ t ∈ s, Disjoint U (z.T t).sites) : On Uᶜ (s.inf (z.T · |>.space)) :=
  inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun t m => On.compl (z.T t).on_space (h t m)

theorem exists_rest (r) : ∃ C, On (B.sites ∪ (z.T (r + 2)).sites ∪ (z.T r).sites)ᶜ C ∧ C ⊓ (z.T r).space = z.space r := by
  classical
  refine ⟨{t ∈ range (r + 2) | Disjoint (z.T r).sites (z.T t).sites}.inf (z.T · |>.space), z.on_inf fun t m =>
    ((z.off t).union_left (z.apart (by grind)).symm).union_left (mem_filter.1 m).2, le_antisymm (Finset.le_inf fun t m => ?_) (le_inf (inf_mono (filter_subset ..)) (inf_le (by simp)))⟩
  have : Disjoint (z.T r).sites (z.T t).sites ∨ (z.T r).space = (z.T t).space := by
    have k {s t} (l : s < t) : Disjoint (z.T s).sites (z.T t).sites ∨ (z.T s).space = (z.T t).space :=
      match t, l with | 1, l => Nat.lt_one_iff.1 l ▸ z.base | _ + 2, l => .inl (z.apart l)
    obtain l | rfl | l := lt_trichotomy r t
    exacts [k l, .inr rfl, (k l).imp (·.symm) .symm]
  exact this.elim (fun d => inf_le_of_left_le (inf_le (mem_filter.2 ⟨m, d⟩))) (inf_le_of_right_le ·.le)

theorem rel_succ : On (B.sites ∪ (z.T (r + 2)).sites)ᶜ (z.rel β r) ∧ z.space (r + 1) = z.space r ⊓ (z.T (r + 2)).space ∧
    z.rel β (r + 1) = z.space (r + 1) ⊓ z.rel β r ⊔ z.space (r + 1) ⊓ (z.T (r + 2)).D (z.T r) (β r) := by
  have d {t} (l : t < r + 2) := (z.off t).union_left (z.apart l).symm
  have o (t) (m : t ∈ range r) := Class.inf _ (z.on_inf fun t m => d (mem_range.1 m))
    (On.compl ((z.T (t + 2)).on_D (z.T t) (β t)) ((d (by grind)).union_right (d (by grind))))
  have e : z.space (r + 1) = z.space r ⊓ (z.T (r + 2)).space := by rw [space, range_add_one, inf_insert, inf_comm]; rfl
  refine ⟨sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) o, e, ?_⟩
  rw [rel, range_add_one, sup_insert, sup_comm, e, inf_comm (z.space r), inf_assoc _ _ (z.rel β r), inf_eq_right.2 (show z.rel β r ≤ _ from Finset.sup_le fun _ _ => inf_le_left)]
  congr 1; simp only [inf_assoc]
  exact (inf_sup_off (z.T (r + 2)).on_space fun t m => On.mono (o t m) (by simp)).symm

abbrev tail (z : Zip μ V (k + 1) v B) : Zip μ V k v B :=
  ⟨fun r => z.T (r + 1), fun r => z.D (r + 1), fun r => z.c (r + 1), fun _ => z.succ _, fun _ => z.mem _, fun _ => z.width _, fun _ => z.off _,
    fun l => z.apart (Nat.succ_lt_succ l), .inl (z.apart (r := 0) one_lt_two), fun l => z.step (Nat.succ_lt_succ l), fun _ => z.wide _, fun _ => z.bears _⟩

theorem excess_whole_null_succ_le_tail (z : Zip μ V (k + 1) v B) (e : (z.T 0).space = (z.T 1).space) (d) :
    exc (z.whole (r + 1) d) (z.null β (r + 1) d) ≤ exc (z.tail.whole r d) (z.tail.null (fun t => β (t + 1)) r d) := by
  have s : z.tail.space r = z.space (r + 1) := by
    rw [space, space, range_add_one' (r + 2), inf_insert, inf_map, e]; exact (inf_eq_right.2 (inf_le (b := 0) (by simp))).symm
  have : z.tail.rel (fun t => β (t + 1)) r ≤ z.rel β (r + 1) := by
    rw [rel, rel, s]; exact Finset.sup_le fun t m => Finset.le_sup_of_le (b := t + 1) (by simpa using m) le_rfl
  simp only [whole, null, ScaledJetEmbedding.null, s]
  grw [this]

end Zip

variable (A μ) in
theorem eventually_chain : ∀ᶠ V in atTop, ∃ b > (0 : ℝ), ∀ {B : ScaledJetEmbedding A} {k v} (z : Zip μ V k v B) (x), ∀ δ > 0, ∀ᶠ β in soon G.thin 2 (k + 2), Slender μ β →
    (B.Holds V (z.whole 0) (z.null β 0) (z.area β 0 * x) (z.area β 0 * δ) → B.Holds V (z.whole k) (z.null β k) (z.area β k * x) (z.area β k * (b ^ k * δ))) ∧
      ∀ d ∈ window _ (V + n), ∀ C, exc (z.whole 0 d) (z.null β 0 d) ≤ C * z.area β 0 → exc (z.whole k d) (z.null β k d) ≤ (C + k) * z.area β k := by
  filter_upwards [eventually_step A μ] with V ⟨b, one, step⟩
  refine ⟨b, by positivity, fun {B k v} z x δ pos => ?_⟩
  suffices ∀ r ≤ k, ∀ᶠ β in soon G.thin 2 (k + 2), Slender μ β →
    (B.Holds V (z.whole 0) (z.null β 0) (z.area β 0 * x) (z.area β 0 * δ) → B.Holds V (z.whole r) (z.null β r) (z.area β r * x) (z.area β r * (b ^ r * δ))) ∧
      ∀ d ∈ window _ (V + n), ∀ C, exc (z.whole 0 d) (z.null β 0 d) ≤ C * z.area β 0 → exc (z.whole r d) (z.null β r d) ≤ (C + r) * z.area β r from this k le_rfl
  intro r le
  induction r with
  | zero => simp
  | succ r ih =>
  suffices ∀ᶠ β in next G.thin (r + 2), Slender μ β → (B.Holds V (z.whole r) (z.null β r) (z.area β r * x) (z.area β r * (b ^ r * δ)) →
      B.Holds V (z.whole (r + 1)) (z.null β (r + 1)) (z.area β (r + 1) * x) (z.area β (r + 1) * (b ^ (r + 1) * δ))) ∧ ∀ d ∈ window _ (V + n),
        exc (z.whole (r + 1) d) (z.null β (r + 1) d) ≤ (exc (z.whole r d) (z.null β r d) + z.area β r) * ((z.T (r + 2)).unit * (β (r + 2)).area) by
    filter_upwards [ih (by omega), soon_le (by omega) (by omega) this] with β ih h s
    refine ⟨(h s).1 ∘ (ih s).1, fun d m C l => ?_⟩
    have := (z.T (r + 2)).unit_pos; have := Cell.area_pos.2 (s (r + 2)).2.2
    grw [(h s).2 d m, (ih s).2 d m C l, z.area_succ]; push_cast; linarith
  refine eventually_next.2 fun β => ?_
  by_cases s : Cyc.FitsUnitWidthFrames μ.V (β r) ∧ 0 < z.area β r; swap
  · exact .of_forall fun _ β' _ e h => (s ⟨e r (by omega) ▸ (h r).1, (z.congr e).1 ▸ z.area_pos h⟩).elim
  obtain ⟨C, o, eq⟩ := z.exists_rest r
  have k {δ} := step B (z.c r) (D' := z.D (r + 1)) (α' := β (r + 1)) (x := z.area β r * x) (δ := δ) (z.wide (r + 2)).le (z.step le ▸ z.bears r) (z.mem _) (z.mem r) (z.mem (r + 1))
    (z.width r) (z.width _ · |>.1) s.1 ((z.off _).union_right ((z.off _).union_right (z.off _))) ((z.apart (by omega)).union_left (z.apart (by omega))).symm o (z.rel_succ (β := β)).1
  have e : C ⊓ (z.T (r + 2)).D (z.T r) (β r) = z.space (r + 1) ⊓ (z.T (r + 2)).D (z.T r) (β r) := by
    rw [(z.rel_succ (β := β)).2.1, ← eq, inf_assoc, inf_assoc, inf_eq_right.2 (Frame.D_le_left ..), inf_eq_right.2 (Frame.D_le_right ..)]
  simp only [← z.step le, eq, e, ← (z.rel_succ (β := β)).2.1] at k
  filter_upwards [eventually_imp_distrib_left.2 (k (δ := z.area β r * (b ^ r * δ)) (mul_pos s.2 (by positivity))).1, (eventually_all_finset _).2 (k s.2).2] with γ h count β' last same _
  have c := z.congr same
  rw [c.1, c.2.2, z.area_succ, c.1, Zip.whole.eq_1 z (r + 1), Zip.null.eq_1 β' z (r + 1), z.succ, (Zip.swap ..).2, (Zip.swap (μ := μ) _ _ _ _ ⊥ (z.T 0) (z.T 0) 0 0).1,
    z.rel_succ.2.2, c.2.1, last, same r (by omega), same (r + 1) (by omega)]
  exact ⟨fun k => by convert h k using 1 <;> ring, count⟩

end SteinbergForms.Crossing.Diagonal
