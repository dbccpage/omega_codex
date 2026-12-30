import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GridBarrier
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Basic
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericCorners

noncomputable section

namespace SteinbergForms.Leaf.Setting

open GaussianFoundations Maass RankTwoForms Filter Topology MeasureTheory Finset Grids
open Potential (lg log_negPower powNeg_neg_log log_le_log₂ log_le_iff_le_powNeg neg_le_log₂ NearPsh close)
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open MvPolynomial (aeval)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G) (v : Vertex m) {V : Finset Rim} {c : Rim} {F₀ : MvPolynomial (Colour m) ℤ}

private theorem eventually_degree {ι : Type} (F : MvPolynomial ι ℤ) :
    ∀ᶠ C in atTop, ∀ (t : ι → ℂ_[ℓ]), ∀ R ≥ 0, (∀ i, ‖t i‖₊ ≤ pw (-R)) → ‖aeval t F‖₊ ≤ pw (-(C * R)) := by
  induction F using MvPolynomial.induction_on with
  | C a => exact (eventually_ge_atTop 0).mono fun C p t R q _ => le_trans (b := pw 0) (by simpa using IsUltrametricDist.nnnorm_intCast_le_one ..) (negPower_anti (by nlinarith))
  | add _ _ a b => filter_upwards [a, b] with C a b t R p h; rw [map_add]; exact nn_add_le (a t R p h) (b t R p h)
  | mul_X _ i a =>
    filter_upwards [(tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually a] with C a t R p h
    grw [map_mul, MvPolynomial.aeval_X, nnnorm_mul, a t R p h, h, ← pw_add]; exact negPower_anti (by dsimp; linarith)

theorem exists_chambers (h : c ∈ V) (p : Primitive F₀) : ∃ F, Primitive F ∧ F₀ ∣ F ∧ ∀ μ > 0, ∃ C ≥ 0, ∀ᶠ X in L.long v V,
    ∀ (ν e : Option (Fin 2) → ℝ) (d : Side → ℝ), ∀ l > 0, ∀ t > 0, ∀ δ ≥ 0, (∀ k, 0 < ν k) → (∀ k, 0 < d k) → (∀ k, e k + (C + 2 / ν k) * δ < l * d (c.side k)) →
    ∃ (Φ : Pt (m + 1) → ℝ) (P : Option (Colour m) → Set (Pt (m + 1))) (B : ℝ), (∀ z ∈ (v.over c).piece F 0, Φ z ≤ 0 ∧ ∃ i, z ∈ P i) ∧
      ∀ i, (∀ z ∈ P i, B ≤ Φ z ∧ ∀ k, lg (growth v (c.side k) z) ≤ ν k) ∧ Φ ∈ flat (v.over c) F (P i) ∧ Chamber (v.over c) F μ (P i)
        {z | z ∈ (v.over c).piece F 0 ∩ X.tubes d t ∧ -(l * t) ≤ Φ z ∨ δ + ∑ k, e k * lg (growth v (c.side k) z) ≤ Φ z} := by
  obtain ⟨F, p, dvd, H⟩ : ∃ F, Primitive F ∧ F₀ ∣ F ∧ ∀ j, .X j ∣ F :=
    ⟨F₀ * ∏ j, .X j, p.mul (by simp [Primitive, prod_eq_zero_iff]), dvd_mul_right .., fun j => (dvd_prod_of_mem _ (mem_univ j)).mul_left _⟩
  choose H E using H
  obtain ⟨C, C₀, b⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => eventually_degree (H j))).exists
  refine ⟨F, p, dvd, fun μ o => ⟨(C + 2) / μ, by positivity, ?_⟩⟩
  filter_upwards [eventually_class (p := fun c z => z ∈ (v.over c).piece F 0) fun _ _ => piece_mem p] with X gen ν e d l l₀ t t₀ δ δ₀ ν₀ d₀ lt
  replace gen {z} : z ∈ X.classes c → z ∈ (v.over c).piece F 0 := fun ⟨u, e, i⟩ => e ▸ gen u z i
  choose q ql qu using fun k => exists_rat_btwn (half_lt_self (ν₀ k))
  have q₀ (k) := (half_pos (ν₀ k)).trans (ql k)
  choose a am ae using show ∀ j, ∃ g ∈ (v.over c).monomials F, ∀ z : Pt (m + 1), Roots.log z.base ≠ 0 → g z = ‖(v.over c).coord j z‖₊ from fun
    | none => ⟨_, mul_mem (Submonoid.subset_closure (.inr (.inr (.inl ⟨c.centre, rfl⟩)))) (Submonoid.subset_closure (.inl ⟨-c.depth, rfl⟩)),
      fun z _ => .trans (by simp [negPower_neg, div_eq_mul_inv]) (nnnorm_place c z.base).symm⟩
    | some (k, i) => ⟨_, Submonoid.subset_closure (.inr (.inl ⟨k, (v.over c).row k i.succ, rfl⟩)), fun z o => by simp [Vertex.coord, nnnorm_row o]⟩
  obtain ⟨Φ, P, cover, zero, low, high, k⟩ := X.exists_barrier (F := F) (μ := μ) (a := a) (b := fun j _ => pw (-q (j.map Prod.fst) : ℚ)) h d₀ l₀ t₀ lt rfl
    fun j => ⟨am j, Submonoid.subset_closure (.inl ⟨_, rfl⟩), .const (negPower_pos _)⟩
  let R (k z) := lg (growth v (c.side k) z)
  let f (z) := lg ‖aeval ((v.over c).coord · z) F‖₊
  have R₀ {z μ} (i : z ∈ (v.over c).piece F μ) (k) : 0 ≤ R k z := by simpa using log_le_log₂ one_pos (one_le_growth i k)
  have pos {z μ} (i : z ∈ (v.over c).piece F μ) (j) := (negPower_pos _).trans_le (i.2.1 j).1
  have RR {z μ} (i : z ∈ (v.over c).piece F μ) (j) : lg ‖(v.over c).coord j z‖₊ ≤ R (j.map Prod.fst) z := log_le_log₂ (pos i j) (((growth_le i).1 le_rfl).2 j rfl)
  have RS {z μ} (i : z ∈ (v.over c).piece F μ) (j) := (RR i j).trans (single_le_sum (f := (R · z)) (fun k _ => R₀ i k) (mem_univ _))
  have fR {z μ} (i : z ∈ (v.over c).piece F μ) (j) : f z ≤ lg ‖(v.over c).coord j z‖₊ + C * ∑ k, R k z := by
    grw [log_le_iff_le_powNeg ((negPower_pos _).trans_le i.2.2).ne', E j, map_mul, MvPolynomial.aeval_X, nnnorm_mul, neg_add, pw_add, powNeg_neg_log (pos i j).ne',
      b j _ _ (sum_nonneg fun k _ => R₀ i k) fun j => (log_le_iff_le_powNeg (pos i j).ne').1 (RS i j)]
  have f₀ {z} (i : z ∈ (v.over c).piece F 0) : f z = 0 :=
    le_antisymm (by grw [fR i none, RS i]; simp [-Fintype.sum_option, R, growth_eq i]) (by simpa using neg_le_log₂ i.2.2)
  have fence {z i} (j : z ∈ P i) (s) : R s z ≤ ν s := by
    obtain ⟨i, l⟩ := (k i).1 j
    grw [← qu, log_le_iff_le_powNeg (one_pos.trans_le (one_le_growth i s)).ne', growth_le i, ← negPower_zero, negPower_le_negPower]
    exact ⟨by linarith [q₀ s], fun j e => by simpa [ae j z i.1, e] using l j⟩
  obtain ⟨η, η₀, rfl⟩ : ∃ η ≥ 0, δ = η * μ := ⟨δ / μ, by positivity, by field_simp⟩
  refine ⟨fun z => Φ z - η * f z, P, -(l * t) - η * (∑ k, ν k + C * ∑ k, ν k), fun z i => ⟨by simp [f₀ i, zero z i], cover z ⟨⟨i.1, fun j =>
    Set.Icc_subset_Icc (negPower_anti o.le) (negPower_anti (by linarith)) (i.2.1 j), (negPower_anti o.le).trans i.2.2⟩, fun j => ?_⟩⟩, fun i => ⟨fun z j => ⟨?_, fence j⟩,
    sub_mem (k i).2.1 (Submodule.smul_mem _ η (log_monomial_mem_flat (Submonoid.subset_closure (.inr (.inr (.inr rfl)))) ⟨_, negPower_pos μ, fun z j => ((k i).1 j).1.2.2⟩)),
    (k i).2.2.mono fun z j B => ?_⟩⟩
  · grw [ae j z i.1, (i.2.1 j).2, negPower_le_negPower]; simpa using (q₀ _).le
  · have i := ((k i).1 j).1
    dsimp only; grw [← low, fR i none, RS i, sum_le_sum fun s _ => fence j s]
  have A := high z ((k i).1 j)
  replace j := ((k i).1 j).1
  by_cases n : z ∈ X.classes c
  · have i := gen n
    refine .inl ⟨⟨i, (B.resolve_right ?_).2⟩, by simp [f₀ i, low]⟩
    rintro (B | ⟨s, B⟩)
    · exact B 0 o i
    · exact (q₀ (s.map Prod.fst)).not_ge (by simpa using negPower_le_negPower.1 (B.ge.trans ((ae s z i.1).trans_le (i.2.1 s).2)))
  replace A : ∑ k, e k * R k z + η * ((C + 2) * ∑ k, R k z + μ * ∑ k, R k z / (ν k / 2)) ≤ Φ z :=
    le_of_eq_of_le (by simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by simp [R, field]) (A.resolve_left n)
  suffices μ + f z ≤ (C + 2) * ∑ k, R k z + μ * ∑ k, R k z / (ν k / 2) from .inr (by dsimp only [R] at A this ⊢; nlinarith)
  have T (k) (_ : k ∈ univ) := div_nonneg (R₀ j k) (half_pos (ν₀ k)).le
  obtain B | ⟨s, B⟩ := B.resolve_left (n ·.1)
  · grw [← sum_nonneg T]; by_contra! N
    have S := sum_nonneg (s := univ) fun k _ => R₀ j k
    obtain ⟨r, a, b, e⟩ := ((eventually_ge_nhds (show -f z < μ by nlinarith)).and (eventually_all.2 fun s =>
      eventually_ge_nhds (abs_lt (a := lg ‖(v.over c).coord s z‖₊) (b := μ) |>.2 (by constructor <;> linarith [fR j s, RS j s])))).exists_lt
    exact B r a ⟨j.1, fun s => by rw [← powNeg_neg_log (pos j s).ne']; simpa [abs_le, neg_le] using e s, by rwa [← powNeg_neg_log ((negPower_pos _).trans_le j.2.2).ne', negPower_le_negPower]⟩
  · have : q (s.map Prod.fst) ≤ R (s.map Prod.fst) z := by simpa [← ae s z j.1, B] using RR j s
    grw [← single_le_sum T (mem_univ (s.map Prod.fst)), ← (one_le_div (half_pos (ν₀ _))).2 ((ql _).le.trans this), fR j s, RS j]
    linarith [sum_nonneg (s := univ) fun k _ => R₀ j k]

theorem eventually_schwarz (h : c ∈ V) {Y N T} (b : Bounded Y) (n : N ∈ close Y) (near : T ∈ margin (v.over c)) : ∃ F, Primitive F ∧ ∃ C ≥ 0, ∀ᶠ X in L.long v V,
    ∀ (ν e : Option (Fin 2) → ℝ) (d : Side → ℝ), ∀ l > 0, ∀ t > 0, ∀ δ ≥ 0, (∀ k, 0 < ν k) → (∀ k, 0 < d k) → (∀ k, e k + (C + 2 / ν k) * δ < l * d (c.side k)) →
    ∀ (τ : Pt (m + 1) → ℝ) (E M : ℝ), (∀ P ⊆ T, Affinoid P → (∃ x ∈ Y, ∀ z ∈ P, (x, z) ∈ N) → (∀ z ∈ P, ∀ k, lg (growth v (c.side k) z) ∈ Set.Icc 0 (ν k)) →
      NearPsh P τ E ∧ ∀ z ∈ P, τ z ≤ M + ∑ k, e k * lg (growth v (c.side k) z) ∧ (z ∈ (v.over c).piece F 0 ∩ X.tubes d t → τ z ≤ M - δ - l * t)) →
    ∀ z ∈ Y ∩ (v.over c).piece F 0, τ z ≤ M - δ + 2 * E := by
  obtain ⟨⟨F₀, p, H⟩, F₁, q, sub⟩ := And.intro ((v.over c).exists_corners b n) near
  obtain ⟨F, p, dvd, k⟩ := L.exists_chambers v h (Primitive.mul p q)
  obtain ⟨μ, o, H, sub⟩ := (eventually_mem_nhdsWithin.and <| (H F (dvd_of_mul_right_dvd dvd)).and <|
    ((Rat.continuous_coe_real.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually (sub F (dvd_of_mul_left_dvd dvd))).exists
  obtain ⟨C, C₀, k⟩ := k μ (mod_cast o)
  refine ⟨F, p, C, C₀, k.mono fun X k ν e d l l₀ t t₀ δ δ₀ ν₀ d₀ lt τ E M psh z ⟨y, j⟩ => le_of_forall_pos_le_add fun ε ε₀ => ?_⟩
  obtain ⟨Φ, P, _, cover, k⟩ := k ν e d l l₀ t t₀ δ δ₀ ν₀ d₀ lt
  obtain ⟨zero, i, j⟩ := cover z j
  obtain ⟨fence, ⟨Ψ, span, eq⟩, ch⟩ := k i
  have ⟨ι, _, a, b, u, mon, corner⟩ := ch
  obtain ⟨s, cover, H⟩ := H ι a b _ u mon
  obtain ⟨Q, mem, j⟩ := cover ⟨y, j⟩
  obtain ⟨aff, le, small, har, peak⟩ := H Q mem
  obtain ⟨⟨φ, psh, near⟩, bd⟩ := psh Q (le.trans (ch.subset.trans sub)) aff small fun z j k =>
    ⟨by simpa using log_le_log₂ one_pos (one_le_growth (ch.subset (le j)) k), (fence z (le j)).2 k⟩
  obtain ⟨x, ⟨j', top⟩, l⟩ := peak _ (psh.add (G := -Ψ) (Submodule.span_induction (by rintro _ ⟨g, k, rfl⟩; exact har g k.1 (k.2.subset le)) (.const 0)
    (fun _ _ _ _ => .add) (fun r _ _ k => k.const_mul r) (neg_mem span))) z j ε ε₀
  simp only [Pi.neg_apply, ← eq z (le j), ← eq x (le j')] at l
  have := (abs_le.1 (near z j)).2; have := (abs_le.1 (near x j')).1
  obtain k | k := corner x (le j') top; exacts [by linarith [k.2, (bd x j').2 k.1], by linarith [(bd x j').1]]

end SteinbergForms.Leaf.Setting
