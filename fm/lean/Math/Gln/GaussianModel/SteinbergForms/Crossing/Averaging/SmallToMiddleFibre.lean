import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.CycleTerms
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.EquicontinuousSums

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling MeasureTheory
open Filling.Divisor (std)

variable {G : DimGroup} {Φ X : Type} [Group Φ] [TopologicalSpace Φ] [Nonempty X] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] [IsRich Fn]
  {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed} {𝒰 : Ultrafilter ℕ} {size : ℝ} {n : ℕ} [n.AtLeastTwo] {S : Set Site} {d : Width}

abbrev ends (j : ℕ) : Fin 2 → Option ℕ := ![j, none]

variable (𝓜 n S) in
structure Track where
  [datum : SteinbergRankThree.Datum]
  K : Option ℕ → Lin
  [tensor : ∀ a, Tensor (K a)]
  [valued : ∀ a, ValuedField (K a)]
  [rat : ∀ a, HasRationals (K a)]
  Y (a) : Fibre n (K a)
  map (a) : (Y a).Pt → SitedFieldEmbedding Fn (K a)
  off (a) : S ⊆ (Y a).sitesᶜ
  κ : Width
  pos : κ.Pos
  covers (a) : Covers 𝓜 κ (Y a) (map a)
  q : ℕ
  [neZero : NeZero q]
  Z (a) : (Y a).Pt → Bool
  𝒜 (j) : Annulus fun k => Y (ends j k)
  stokes (j) : (𝒜 j).DeepStokes
  rich (j) : (𝒜 j).Rich
  cuts (j) : (𝒜 j).Cuts (fun k => Z (ends j k)) q

variable (𝓜 𝒰 size S) in
structure Conjugates (B : ℕ → X → Fn.Sub Unit) (y : (ℕ → X) → Terms 𝓜 𝒰 size) : Prop where
  countable : S.Countable
  on (i x) : On S (B i x)
  lies (x) : (y x).LiesOn S
  near (x) : Tendsto (fun i => dist (B i (x i)) ((y x).fn i)) 𝒰 (𝓝 0)
  slow (g) : ∀ δ > 0, ∀ᶠ h in 𝓝 g, ∀ i x, dist (𝓕.translate h (B i x)) (𝓕.translate g (B i x)) ≤ δ

namespace Track
attribute [instance] tensor valued rat neZero
variable (T : Track 𝓜 n S) {B : ℕ → X → Fn.Sub Unit} {y : (ℕ → X) → Terms 𝓜 𝒰 size}

variable (size d) in
def far (a : Option ℕ) (B : Fn.Sub Unit) : ℝ := letI := T.datum; (T.Y a).far T.q (std n d) (std n d + std n (reach size n T.κ + 1)) (T.map a · B) (T.Z a)

variable (d) in
def number (y : Terms 𝓜 𝒰 size) (g : G) : ℝ := limUnder 𝒰 fun i => T.far size d none (𝓕.translate g (y.fn i))

def Mixes {α : Type} [Fintype α] (r : α → ℝ) (B : α → Fn.Sub Unit) (ε : ℝ) : Prop := letI := T.datum
  ∀ j, ∃ Q : ∀ k, Partition (T.K (ends j k)) α, (∀ k e, rk (Q k e) = r e ∧ On (S ∪ ⋃ a, (T.Y a).sites)ᶜ (Q k e)) ∧
    (T.𝒜 j).Meets (fun k x => (Q k).mix fun e => T.map _ x (B e)) ε

variable (size d) in
def Wide : Prop := 2 < n ∧ n ^ 3 • reach size n T.κ ≤ d

variable (size d) in
abbrev Shows {Λ : Type} (l : Filter Λ) (a : Λ → Option ℕ) (B : Λ → Fn.Sub Unit) : Prop := letI := T.datum
  Presented T.q (std n d) (std n d + std n (reach size n T.κ + 1)) l (T.Y <| a ·) (T.Z <| a ·) fun j x => T.map _ x (B j)

omit [IsRich Fn] in
theorem hasCut (a) : letI := T.datum; (T.Y a).HasCut (T.Z a) T.q := letI := T.datum; match a with | none => (T.cuts 0).hasCut 1 | some j => (T.cuts j).hasCut 0

variable {T} [𝓜.S.Smooth] [Unbounded (𝒰 : Filter ℕ)] (w : T.Wide size d)
include w

theorem Wide.shows {y : Terms 𝓜 𝒰 size} (on : y.LiesOn S) {Λ : Type} {l : Filter Λ} {i} (t : Tendsto i l 𝒰) (a) (g : Λ → G) :
    T.Shows size d l a fun j => 𝓕.translate (g j) (y.fn (i j)) := letI := T.datum
  Covers.presented (fun j => T.covers (a j)) w.1 T.pos (fun j => T.hasCut (a j))
    (fun _ => ⟨on.1.trans (T.off _), fun i => On.mono (on.2 i) (T.off _)⟩) w.2 t g

theorem Wide.tendsto {y : Terms 𝓜 𝒰 size} (on : y.LiesOn S) (g) : Tendsto (fun i => T.far size d none (𝓕.translate g (y.fn i))) 𝒰 (𝓝 (T.number d y g)) :=
  letI := T.datum; tendsto_nhds_limUnder <| (isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => T.far size d none (𝓕.translate g (y.fn i)))
    ((w.shows on tendsto_id (fun _ => none) fun _ => g).bounded.mono fun _ => abs_le.1)).imp fun _ => And.right

variable (c : Conjugates 𝓜 𝒰 size S B y)
include c

theorem Wide.uniform : T.Shows size d (Filter.comap Prod.fst 𝒰) (·.2.1) fun j : ℕ × _ × X × G => 𝓕.translate j.2.2.2 (B j.1 j.2.2.1) := letI := T.datum
  Presented.of_choices (Y := fun x : _ × X × G => T.Y x.1) (Z := (T.Z ·.1)) (A := fun i x p => T.map _ p (𝓕.translate x.2.2 (B i x.2.1))) fun x =>
    (w.shows (c.lies fun i => (x i).2.1) tendsto_id (fun i => (x i).1) fun i => (x i).2.2).of_near (by simpa using c.near _)

theorem Wide.near (x : ℕ → X) (g) {Λ : Type} {l : Filter Λ} {i} (t : Tendsto i l 𝒰) (a : Λ → _) :
    Tendsto (fun j => T.far size d (a j) (𝓕.translate g (B (i j) (x (i j)))) - T.far size d (a j) (𝓕.translate g ((y x).fn (i j)))) l (𝓝 0) := letI := T.datum
  (w.shows (c.lies x) t a fun _ => g).near ((w.uniform c).comp (f := fun j => (i j, a j, x (i j), g)) (tendsto_comap_iff.2 t)) (by simpa using! (c.near x).comp t)

theorem Wide.limit (x : ℕ → X) (g) : Tendsto (fun i => T.far size d none (𝓕.translate g (B i (x i)))) 𝒰 (𝓝 (T.number d (y x) g)) := by
  simpa using (w.near c x g tendsto_id fun _ => none).add (w.tendsto (c.lies x) g)

theorem Wide.bounded : ∃ C, ∀ x g, |T.number d (y x) g| ≤ C := letI := T.datum
  ⟨_, fun x g => le_of_tendsto (w.tendsto (c.lies x) g).abs (w.shows (c.lies x) tendsto_id (fun _ => none) fun _ => g).bounded⟩

theorem Wide.equicontinuous (g) : Tendsto (fun p : G × _ => T.number d (y p.2) p.1 - T.number d (y p.2) g) ((𝓝 g).comap Prod.fst) (𝓝 0) := by
  let := T.datum
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨δ, pos, h⟩ := Presented.uniform (l := 𝒰) (Y := fun _ => T.Y none) (Z := fun _ => T.Z none)
    (A := fun i (x : X × G) p => T.map _ p (𝓕.translate x.2 (B i x.1)))
    ((w.uniform c).comp (f := fun j : ℕ × X × G => (j.1, none, j.2)) (tendsto_comap_iff.2 tendsto_comap)) p
  exact ((c.slow g δ pos).comap _).mono fun x l => mem_closedBall_zero_iff.2 <| le_of_tendsto ((w.limit c ..).sub (w.limit c ..)).abs <|
    h.mono fun i h => h (x.2 i, x.1) (x.2 i, g) fun _ => ((T.map ..).dist_eq ..).trans_le (l ..)

theorem Wide.mean {α : ℕ → Type} [∀ i, Fintype (α i)] {r : ∀ i, α i → ℝ} {x : ∀ i, α i → X} {g} (free : (𝒰 : Filter ℕ) ≤ atTop)
    (h : ∀ i, T.Mixes (r i) (fun k => 𝓕.translate g (B i (x i k))) (1 / (i + 1))) : Tendsto (fun j : ℕ × ℕ => ∑ k, r j.1 k *
      (T.far size d none (𝓕.translate g (B j.1 (x j.1 k))) - T.far size d j.2 (𝓕.translate g (B j.1 (x j.1 k))))) (Filter.comap Prod.fst 𝒰) (𝓝 0) := by
  let := T.datum
  choose Q k meets using h
  have := (Annulus.tendsto_far (l := .comap Prod.fst 𝒰) (𝒜 := fun j : ℕ × ℕ => T.𝒜 j.2) (A := fun j k x p => T.map _ p (𝓕.translate g (B j.1 x))) (T.stokes ·.2) (T.rich ·.2)
    (T.cuts ·.2) (fun k => (w.uniform c).comp (f := fun j : (ℕ × ℕ) × X => (j.1.1, ends j.1.2 k, j.2, g)) (tendsto_comap_iff.2
      ((tendsto_comap (f := Prod.fst) (x := (𝒰 : Filter ℕ))).comp (tendsto_comap (f := @Prod.fst (ℕ × ℕ) X)) :)))
    (fun _ => c.countable.union (Set.countable_iUnion fun a => (T.Y a).countable)) (fun _ _ _ m => .inr (Set.mem_iUnion_of_mem _ m))
    (fun _ _ _ p => On.mono ((T.map _ p).on ((𝓕.translate g).on (c.on ..))) Set.subset_union_left)
    ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left free).comp tendsto_comap) (fun _ => div_le_one_of_le₀ (by simp) (by positivity))
    (Q := fun j => Q j.1 j.2) (x := (x ·.1)) (fun _ _ _ => (k ..).2) fun j => meets j.1 j.2).neg
  simp only [neg_sub, neg_zero] at this
  simp only [fun i j a e => (k i j a e).1, ← Finset.sum_sub_distrib, ← mul_sub] at this
  exact this

theorem Wide.proportional {T' : Track 𝓜 n S} {size' d' B'} {y' : (ℕ → X) → Terms 𝓜 𝒰 size'} (w' : T'.Wide size' d') (c' : Conjugates 𝓜 𝒰 size' S B' y')
    (free : (𝒰 : Filter ℕ) ≤ atTop) {e : G → ℝ} (int : Integrable e) {a a' t} (same : ∀ x, ∫ g, e g * T.number d (y x) g = a)
    (same' : ∀ x, ∫ g, e g * T'.number d' (y' x) g = a') {𝒱 : Ultrafilter ℕ}
    (σ : Scaling G) (keeps : ∀ g, e (σ.aut g) = e g) (small : ∀ x g, Tendsto (fun j : ℕ × ℕ => T.far size d j.2 (𝓕.translate (σ.aut g) ((y x).fn j.1)) -
      t * T'.far size' d' j.2 (𝓕.translate g ((y' x).fn j.1))) (Filter.curry 𝒰 (𝒱 : Filter ℕ)) (𝓝 0))
    (mix : ∀ (s : Finset G) i, ∀ ε > 0, ∃ (α : Type) (_ : Fintype α) (r : α → ℝ) (x : α → X), (0 ≤ r ∧ ∑ k, r k = 1) ∧
      ∀ g ∈ s, T.Mixes r (fun k => 𝓕.translate (σ.aut g) (B i (x k))) ε ∧ T'.Mixes r (fun k => 𝓕.translate g (B' i (x k))) ε) : a = t * a' := by
  obtain ⟨C, b⟩ := w.bounded c
  obtain ⟨C', b'⟩ := w'.bounded c'
  have fst : Tendsto Prod.fst (Filter.curry 𝒰 (𝒱 : Filter ℕ)) (𝒰 : Filter ℕ) := tendsto_fst.mono_left curry_le_prod
  have equi {h : (ℕ → X) → G → ℝ} (k : ∀ g, Tendsto (fun p : G × _ => h p.2 p.1 - h p.2 g) ((𝓝 g).comap Prod.fst) (𝓝 0)) : Equicontinuous h := fun g =>
    Metric.equicontinuousAt_iff_right.2 fun ε p => (eventually_comap.1 (Metric.tendsto_nhds.1 (k g) ε p)).mono fun u k x => by simpa [Real.dist_eq, abs_sub_comm] using k (u, x) rfl
  refine sub_eq_zero.1 <| eq_zero_of_means (m := (𝒱 : Filter ℕ)) (B := C + |t| * C') int
    (f := fun i x g => T.far size d none (𝓕.translate (σ.aut g) (B i x)) - t * T'.far size' d' none (𝓕.translate g (B' i x)))
    (s := fun (j : ℕ × ℕ) x g => T.far size d j.2 (𝓕.translate (σ.aut g) (B j.1 x)) - t * T'.far size' d' j.2 (𝓕.translate g (B' j.1 x)))
    (fun x g => (w.limit c x _).sub ((w'.limit c' x g).const_mul t)) (equi fun g => ?_) (fun x g => by grw [abs_sub, abs_mul, b, b']) (fun x => ?_) (fun x g => ?_) fun s => ?_
  · convert ((w.equicontinuous c (σ.aut g)).comp (f := Prod.map σ.aut id) (tendsto_comap_iff.2 (((map_continuous σ.aut).tendsto g).comp tendsto_comap))).sub
      ((w'.equicontinuous c' g).const_mul t) using 2 <;> (try dsimp) <;> ring
  · have i := σ.4.integrable_comp_of_integrable (int.mul_bdd ((equi (h := fun x => T.number d (y x)) (w.equicontinuous c)).continuous x).aestronglyMeasurable (.of_forall (b x)))
    rw [← same x, ← same' x, ← integral_const_mul, ← σ.4.integral_comp σ.aut.toHomeomorph.measurableEmbedding fun g => e g * T.number d (y x) g]
    refine .trans (congrArg _ (funext fun g => ?_))
      (integral_sub i ((int.mul_bdd ((equi (h := fun x => T'.number d' (y' x)) (w'.equicontinuous c')).continuous x).aestronglyMeasurable (.of_forall (b' x))).const_mul t))
    simp only [Function.comp, keeps]; ring
  · convert ((w.near c x (σ.aut g) fst (·.2)).add (small x g)).sub ((w'.near c' x g fst (·.2)).const_mul t) using 2 <;> ring
  · choose α _ r x one p q using fun i => mix s i _ (Nat.one_div_pos_of_nat (n := i))
    refine ⟨α, _, r, x, one, fun g m => ?_⟩
    convert ((w.mean c free (p · g m)).sub ((w'.mean c' free (q · g m)).const_mul t)).mono_left fst.le_comap using 2
    · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    · simp

end Track
end SteinbergForms.Crossing
