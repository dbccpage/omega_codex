import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.DepthFiltration
noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {B : Banded k Z G} {ρ : B.ring →+* Op L} {r ε c : ℝ} {m n : ℕ} {t δ C : ℝ≥0}
  {ι : Type} [Fintype ι] {ν : Measure Z} [IsFiniteMeasure ν] {a : B.ring} {f : Z → ℝ}

theorem integral_le_mul (l : ν ≤ C • B.μ) (p : 0 ≤ f) (i : Integrable f B.μ) : integral ν f ≤ C * integral B.μ f :=
  (integral_mono_measure l (.of_forall p) i.smul_measure_nnreal).trans_eq (integral_smul_nnreal_measure ..)

theorem miss_le_add {u v} (a) (l : ν ≤ C • B.μ) (p : IsUnit u.1) (q : IsUnit v.1) (e : integral B.μ (B.miss u v) ≤ ε) :
    integral ν (B.miss a v) ≤ integral ν (B.miss a u) + C * ε := by
  grw [integral_le (miss_triangle a p q), integral_add (by fun_prop) (by fun_prop), ← e, ← integral_le_mul l (fun _ => miss_mem.1) (by fun_prop)]

namespace Below
variable (h : B.Below r m (‖ρ ·‖))
include h

theorem eventually_corank (s t δ a) (p : 0 < ε) : ∀ᶠ u in B.eqs t, ∀ g j, a * g = u * j → corankAt ρ s (t + δ) a ≤ corankAt ρ s t a + corankAt ρ s δ j + ε := by
  filter_upwards [((tendsto_excess₂ (tendsto_const_nhds (x := tail ρ (s + t))) (h.tendsto_shift s t)).add
    (tendsto_excess₂ (h.tendsto_shift (s + δ) t) (tendsto_const_nhds (x := tail ρ (s + δ + t))))).eventually_le_const (u := ε) (by simpa)] with u l g j e
  set Y := img (ρ a) (tail ρ s)
  have x := Stable.exc_img_img_le (ρ u) (tail ρ s) (img (ρ j) (tail ρ s) ⊔ tail ρ (s + δ))
  rw [img_sup, ← img_mul, ← map_mul, ← e, map_mul, img_mul] at x
  have y := excess_sup_sup (img (ρ a) (img (ρ g) (tail ρ s))) (img (ρ u) (tail ρ (s + δ))) Y (tail ρ (s + δ + t))
  rw [excess_eq_zero₂.2 (img_mono (h.keeps g s))] at y
  simp only [corankAt, add_comm t, ← add_assoc]
  grw [excess_triangle₄ _ (Y ⊔ tail ρ (s + t)), excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left (a := Y)), excess_triangle₄ (tail ρ (s + t)) (img (ρ u) (tail ρ s)),
    excess_triangle₄ (img (ρ u) (tail ρ s)) (_ ⊔ _), x, y]
  linarith

theorem eventually_rank (s t δ a) (p : 0 < ε) : ∀ᶠ u in B.eqs (t + δ), ∀ g j, a * g = u * j → rankAt ρ s (t + δ) a ≤ rankAt ρ (s + δ) t a + corankAt ρ s δ g + ε := by
  filter_upwards [(tendsto_excess₂ (h.tendsto_shift s (t + δ)) (tendsto_const_nhds (x := tail ρ (s + (t + δ))))).eventually_le_const (u := ε) (by simpa)] with u l g j e
  have x := Stable.exc_img_img_le (ρ a) (tail ρ s) (img (ρ g) (tail ρ s) ⊔ tail ρ (s + δ))
  rw [img_sup, ← img_mul, ← map_mul, e, map_mul, img_mul] at x
  simp only [rankAt, corankAt, add_assoc s, add_comm δ]
  grw [excess_triangle₄ _ (_ ⊔ _), x, excess_sup_le₂, show img (ρ j) _ ≤ _ from h.keeps j s]
  linarith

variable {s : ι → ℝ≥0} (le : ν ≤ C • B.μ) (c0 : 0 ≤ c) (dom : ∀ x, ∑ i, corankAt ρ (s i) δ x ≤ c * lack ν x)
include le c0 dom

theorem corank_succ {v} (unit : IsUnit v.1) (near : ∀ᶠ u in B.eqs t, integral B.μ (B.miss u v) ≤ ε) :
    ∑ i, corankAt ρ (s i) (t + δ) a ≤ ∑ i, corankAt ρ (s i) t a + c * (ν.real .univ - integral ν (B.miss a v) + C * ε) := le_of_forall_pos_le_add fun _ p => by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (Fintype.card ι)
  obtain ⟨u, inv, near, l⟩ := (eventually_unit.and (near.and (eventually_all.2 fun i => h.eventually_corank (s i) t δ a q))).exists
  obtain ⟨j, e, big⟩ := exists_solution a inv
  grw [sum_le_sum fun i _ => l i _ _ e, sum_add_distrib, sum_add_distrib, dom, ← small, lack_eq, ← integral_le big, sum_const, nsmul_eq_mul, card_univ]
  gcongr; linarith [miss_le_add a le inv unit near]

theorem rank_succ {v} (unit : IsUnit v.1) (near : ∀ᶠ u in B.eqs (t + δ), integral B.μ (B.miss v u) ≤ ε) :
    ∑ i, rankAt ρ (s i) (t + δ) a ≤ ∑ i, rankAt ρ (s i + δ) t a + c * (integral ν (B.miss a v) + C * ε) := le_of_forall_pos_le_add fun _ p => by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (Fintype.card ι)
  obtain ⟨u, inv, near, l⟩ := (eventually_unit.and (near.and (eventually_all.2 fun i => h.eventually_rank (s i) t δ a q))).exists
  obtain ⟨j, e, -⟩ := exists_solution a inv
  grw [sum_le_sum fun i _ => l i _ _ e, sum_add_distrib, sum_add_distrib, dom, ← small, ← miss_le_add a le unit inv near, sum_const, nsmul_eq_mul]
  rfl

end Below

variable (B) in
def IsLadder (δ : ℝ≥0) (ε : ℝ) (v : ℕ → B.ring) : Prop := ∀ i, IsUnit (v i).1 ∧ (∀ᶠ u in B.eqs (i * δ + δ), integral B.μ (B.miss u (v i)) ≤ ε) ∧
  (i ≠ 0 → ∀ᶠ u in B.eqs ((i - 1 : ℕ) * δ), integral B.μ (B.miss (v i) u) ≤ ε)

theorem exists_ladder (g) (pos : 0 < δ) (p : 0 < ε) : ∃ v, B.IsLadder δ ε v ∧ B.IsLadder δ ε (B.conj g <| v ·) := by
  have key (t) := (eventually_miss (B := B) t pos p).mono fun u l => one_mul u.1 ▸ l 1
  have all (i : ℕ) := eventually_unit.and <| (tendsto_prod_swap.eventually (key (i * δ))).curry.and <|
    show ∀ᶠ v in B.eqs (i * δ), i ≠ 0 → ∀ᶠ u in B.eqs ((i - 1 : ℕ) * δ), integral B.μ (B.miss v u) ≤ ε by
      obtain _ | i := i; exacts [by simp, by simpa [add_mul] using (key (i * δ)).curry]
  choose u a b using fun i : ℕ => B.exists_seq_tendsto_localEquations g (i * δ)
  choose j a b using fun i => (((a i).eventually (all i)).and ((b i).eventually (all i))).exists
  exact ⟨fun i => u i (j i), a, b⟩

variable (B) in
def density (v : ℕ → B.ring) (n : ℕ) (a : B.ring) (σ : Z) : ℝ := (∑ i ∈ range n, B.miss a (v i) σ) / (n + 1)

variable {v : ℕ → B.ring}

@[fun_prop] theorem continuous_density : Continuous (B.density v n a) := by unfold density; fun_prop

theorem density_mem (σ) : B.density v n a σ ∈ Set.Icc 0 1 := ⟨div_nonneg (sum_nonneg fun _ _ => miss_mem.1) (by positivity),
  div_le_one_of_le₀ ((sum_le_sum fun _ _ => miss_mem.2).trans (by simp)) (by positivity)⟩

theorem IsLadder.bounds (l : B.IsLadder δ ε v) (e0 : 0 ≤ ε) (h : B.Below r m (‖ρ ·‖)) (le : ν ≤ C • B.μ) {s : ι → ℝ≥0}
    (dom : ∀ x, ∑ i, corankAt ρ (s i) δ x ≤ (n + 1 : ℝ)⁻¹ * lack ν x) (a) :
    ∑ i, rankAt ρ (s i) ((n + 1) * δ) a ≤ integral ν (B.density v n a) + C * (3 / (n + 1) + ε) ∧
    ∑ i, corankAt ρ (s i) ((n + 1) * δ) a ≤ ν.real .univ - integral ν (B.density v n a) + C * (3 / (n + 1) + ε) := by
  obtain ⟨c, eq, c0, one⟩ : ∃ c, (n + 1 : ℝ)⁻¹ = c ∧ 0 ≤ c ∧ c * (n + 1) = 1 := ⟨_, rfl, by positivity, inv_mul_cancel₀ (by positivity)⟩
  rw [show integral ν (B.density v n a) = c * ∑ i ∈ range n, integral ν (B.miss a (v i)) from
    (integral_div ..).trans (by rw [integral_finsetSum _ fun _ _ => by fun_prop, div_eq_inv_mul, eq]), div_eq_mul_inv]
  rw [eq] at dom ⊢
  have mass : ν.real .univ ≤ C := by simpa using integral_le_mul le (f := fun _ => 1) zero_le_one (integrable_const _)
  constructor
  · have key (n : ℕ) : ∑ i, rankAt ρ (s i) (n * δ) a ≤ c * (∑ i ∈ range (n + 2), integral ν (B.miss a (v i)) + n * (C * ε)) := by
      induction n generalizing s with
      | zero => simpa [rankAt, excess_eq_zero₂.2 (h.keeps ..)] using
          mul_nonneg c0 (sum_nonneg (s := range 2) fun i _ => integral_nonneg (μ := ν) (f := B.miss a (v i)) fun _ => miss_mem.1)
      | succ n ih =>
        have x := ih (s := (s · + δ)) fun x => (sum_le_sum fun _ _ => h.corank_anti δ x le_self_add).trans (dom x)
        have y := h.rank_succ le c0 dom (a := a) (t := n * δ) (ε := ε) (l (n + 2)).1 (by simpa [add_mul] using (l (n + 2)).2.2)
        rw [sum_range_succ]; push_cast; rw [add_one_mul]; linarith
    have top (i) : integral ν (B.miss a (v i)) ≤ C := (integral_le fun _ => miss_mem.2).trans (by simpa)
    have := key (n + 1)
    grw [sum_range_succ, sum_range_succ, sum_range_succ, top n, top (n + 1), top (n + 2)] at this
    push_cast at this; linear_combination this + C * ε * one
  have key (n : ℕ) : ∑ i, corankAt ρ (s i) (n * δ + δ) a ≤ c * ((n + 1) * (ν.real .univ + C * ε) - ∑ i ∈ range n, integral ν (B.miss a (v i))) := by
    induction n with
    | zero => simpa using (dom a).trans (mul_le_mul_of_nonneg_left (show _ ≤ ν.real .univ + C * ε by
        rw [lack_eq]; linarith [show 0 ≤ integral ν (‖B.res · a‖) + C * ε from add_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)]) c0)
    | succ n ih => rw [sum_range_succ]; push_cast; rw [add_one_mul]; linarith [h.corank_succ le c0 dom (a := a) (l n).1 (l n).2.1]
  rw [add_one_mul]; linear_combination key n + (ν.real .univ + C * ε) * one + 3 * mul_nonneg C.coe_nonneg c0

theorem miss_conj (g a) {u : B.ring} (unit : IsUnit u.1) (σ) : B.miss (B.conj g a) (B.conj g u) (g • σ) ≤ B.miss a u σ :=
  let ⟨h, e, _⟩ := exists_solution a unit
  (miss_le (v := B.conj g u) (unit.map (B.act g)) (x := B.conj g (colon a u)) ⟨B.conj g h, by simp only [← map_mul, e]⟩).trans_eq (congrArg _ (B.res_act ..))

@[simp] theorem conj_conj (g h x) : B.conj g (B.conj h x) = B.conj (g * h) x := Subtype.ext (B.act_mul ..).symm
@[simp] theorem conj_one (x) : B.conj 1 x = x := Subtype.ext (B.act_one _)

theorem IsLadder.uniform (l : B.IsLadder δ ε v) (e0 : 0 ≤ ε) (h : B.Below r m (‖ρ ·‖)) {b : ℕ} (eq : (n + 1) * δ = b + 1) (le : b ≤ m) (s a) :
    rankAt ρ s (b + 1) a ≤ r * (b + 1) / (m + 1) * (integral B.μ (B.density v n a) + (3 / (n + 1) + ε)) ∧
    corankAt ρ s (b + 1) a ≤ r * (b + 1) / (m + 1) * (1 - integral B.μ (B.density v n a) + (3 / (n + 1) + ε)) := by
  have r0 := zero_le_one.trans h.one_le
  obtain ⟨C, e⟩ : ∃ C : ℝ≥0, C = r * (b + 1) / (m + 1) := ⟨⟨_, by positivity⟩, rfl⟩
  have := l.bounds e0 h (ν := C • B.μ) (n := n) le_rfl (s := fun _ : Unit => s) (fun x => by
    rw [Fintype.sum_unique, lack, integral_smul_nnreal_measure, NNReal.smul_def, e, show (b + 1 : ℝ) = (n + 1) * δ from congrArg NNReal.toReal eq.symm]
    exact (h.corankAt_le s x ((le_mul_of_one_le_left zero_le (by simp)).trans (eq.trans_le (by gcongr)))).trans_eq (by simp only [lack, smul_eq_mul]; field_simp)) a
  rw [eq, integral_smul_nnreal_measure] at this
  simpa [NNReal.smul_def, e, mul_add _ (_ - _), mul_add _ (integral ..), mul_one_sub] using this

theorem IsLadder.depth (l : B.IsLadder δ ε v) (e0 : 0 ≤ ε) (eq : (n + 1) * δ = m + 1) (a) : |B.depth m a - integral B.μ (B.density v n a)| ≤ 3 / (n + 1) + ε := by
  have h := B.below_box m
  have x := l.uniform e0 h eq le_rfl 0 a
  have y := h.rank_add_corank 0 (m + 1) a
  simp [rankAt, h.tail_zero, h.tail_last, div_self (Nat.cast_add_one_ne_zero (R := ℝ) m)] at x y
  rw [abs_le]; constructor <;> linarith

theorem exists_fine (b : ℕ) (p : 0 < ε) : ∃ (n : ℕ) (δ : ℝ≥0) (η : ℝ), 0 < δ ∧ 0 < η ∧ (n + 1) * δ = b + 1 ∧ 3 / (n + 1) + η = ε :=
  let ⟨n, l⟩ := exists_nat_one_div_lt (div_pos p three_pos)
  ⟨n, (b + 1) / (n + 1), ε - 3 / (n + 1), by positivity, by rw [← mul_one_div]; linarith, by field_simp, by ring⟩

variable [ContinuousConstSMul G Z]

theorem integral_act (g : G) (f : Z → ℝ) : integral B.μ (f <| g • ·) = integral B.μ f := (B.invariant g).integral_comp (Homeomorph.smul g).measurableEmbedding f

theorem depth_conj (m g a) : B.depth m (B.conj g a) = B.depth m a := by
  suffices ∀ g a, B.depth m (B.conj g a) ≤ B.depth m a from (this ..).antisymm (by simpa using this g⁻¹ (B.conj g a))
  refine fun g a => le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨n, δ, η, pos, q, eq, e⟩ := exists_fine m (half_pos p)
  obtain ⟨v, x, y⟩ := exists_ladder (B := B) g pos q
  have := (integral_act g (B.density (B.conj g <| v ·) n (B.conj g a))).ge.trans (integral_le (ν := B.μ) (g := B.density v n a) fun σ => by
    unfold density; gcongr with i; exact miss_conj g a (x i).1 σ)
  linarith [abs_le.1 (x.depth q.le eq a), abs_le.1 (y.depth q.le eq (B.conj g a))]

omit [ContinuousConstSMul G Z] in
theorem Below.layer (h : B.Below r m (‖ρ ·‖)) {b : ℕ} (le : b ≤ m) (s a) :
    rankAt ρ s (b + 1) a ≤ r * (b + 1) / (m + 1) * B.depth b a ∧ corankAt ρ s (b + 1) a ≤ r * (b + 1) / (m + 1) * (1 - B.depth b a) := by
  have z : 0 ≤ r * (b + 1) / (m + 1) := by have := zero_le_one.trans h.one_le; positivity
  constructor <;> refine le_of_forall_pos_le_add fun _ p => ?_ <;>
  · obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p (2 * (r * (b + 1) / (m + 1)))
    obtain ⟨n, δ, η, pos, q, eq, rfl⟩ := exists_fine b p
    obtain ⟨v, l, -⟩ := exists_ladder (B := B) 1 pos q
    have := abs_le.1 (l.depth q.le eq a)
    linarith [l.uniform q.le h eq le s a, mul_le_mul_of_nonneg_left this.1 z, mul_le_mul_of_nonneg_left this.2 z]

end FormsAsCovers.Summit.Prime.Banded
