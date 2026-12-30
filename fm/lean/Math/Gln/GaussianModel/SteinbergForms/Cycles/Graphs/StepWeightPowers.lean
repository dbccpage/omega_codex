import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.ComponentSeries
import Gln.GaussianModel.SteinbergForms.Minors.Nets.PartialKoszulComplex
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.KernelProductsGenerate

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard (IsTimes IsNet Line IsSemiample)
open Minors (canonicalPowerProduct₂ PiLine piPolar spare isMetric_spare)

noncomputable section

def total (τ a : Width) : ℝ := a 0 / τ 0 + a 1 / τ 1

theorem total_add (τ a b) : total τ (a + b) = total τ a + total τ b := by simp only [total, Pi.add_apply]; ring

theorem total_pos {τ a : Width} (p : τ.Pos) (q : a.Pos) : 0 < total τ a := add_pos (div_pos (q 0) (p 0)) (div_pos (q 1) (p 1))

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V V' : Type} {e : Edge V} {p : Fin 2 → ℕ} {a b : V}

theorem eq_of_near {U g z δ ε} (s : Sparse graphSpread U) (x : e.addr δ g ∈ U) (y : e.addr ε g ∈ U) (l : ∀ j, e.dist δ j z < 1) (k : ∀ j, e.dist ε j z < 1) : δ = ε :=
  by_contra fun n => let ⟨j, far⟩ := s _ _ x y n (e.start.elim z Prod.snd); ((lt_add_one _).trans_le (le_sup_right.trans far)).not_ge
    (spread_le_of_gap ((gap_triangle _ (z e.tip j) _).trans_lt (max_lt (l j) ((gap_comm ..).trans_lt (k j)))))

variable (e p) in
def stepWeightPower (U : ℕ → Set Gd) (N : ℕ) (g : V → LeafGroup) (z : V → Hs₂) : ℝ≥0 := ∏ k ∈ range N, spanWeight p (e.leaves (U k)) .univ g z

variable [Fintype V] [Fintype V']

variable (σ a b) in
structure Powers (n : V → Fin 2 → ℕ) (r : (V → LeafGroup) → (V → Hs₂) → ℝ≥0) (μ : PiLine V) : Prop extends HasIdeal σ μ n r where
  isWeight : IsWeight fun _ : σ => r
  le_one (g z) : r g z ≤ 1
  congr (g) {y z : V → Hs₂} : y a = z a → y b = z b → r g y = r g z
  net : ∀ u > 0, ∃ (l : ℕ) (q : Fin l → σ → _), (∀ c, IsTimes (q c)) ∧ IsNet μ u fun c i g z => q c i (g ∘ ![a, b]) (z ∘ ![a, b])

section

variable {U : ℕ → Set Gd} {N : ℕ} (pos : ∀ j, 0 < p j) (c : ∀ k, IsCompact (U k)) (s : ∀ k, Sparse graphSpread (U k))
include pos c s

theorem stepWeightPower_le_stepWeightPower {e' : Edge V'} {g g' z z'} (x : ∀ δ, e.addr δ g = e'.addr δ g') (y : ∀ δ j, e.dist δ j z = e'.dist δ j z') :
    stepWeightPower e p U N g z ≤ stepWeightPower e' p U N g' z' := Finset.prod_le_prod fun k _ => by
  obtain h | ⟨δ, m, l⟩ := e'.weight_of_sparse (s k) p g' z'
  · exact ((alone pos (c k) (s k)).weight_le_one () ..).trans h.ge
  · exact ((alone (e := e) pos (c k) (s k)).weight_le (v := ()) (Set.mem_univ _) ⟨δ, rfl, x δ ▸ m⟩ z).trans (Finset.sup_le fun j _ => y δ j ▸ l j)

theorem stepWeightPower_twist_bound : IsSemiAfterTwist σ (fun z => ∏ _ ∈ range N, e.twist p z ^ 1) (stepWeightPower e p U N) := .prod fun k _ => (alone (e := e) pos (c k) (s k)).isSemiAfterTwist_twist_weight () .univ

theorem stepWeightPower_le {δ g k} (l : k < N) (h : ∀ i ≤ k, e.addr δ g ∈ U i) (z) : stepWeightPower e p U N g z ≤ (univ.sup fun j => e.dist δ j z ^ p j) ^ (k + 1) :=
  (prod_le_prod_of_subset_of_le_one (range_mono l) fun k _ _ => (alone (e := e) pos (c k) (s k)).weight_le_one () ..).trans <| (prod_le_pow_card _ _ _ fun i m =>
    (alone (e := e) pos (c i) (s i)).weight_le (v := ()) (Set.mem_univ _) ⟨δ, rfl, h i (mem_range_succ_iff.1 m)⟩ z).trans (by rw [card_range])

theorem le_stepWeightPower (anti : Antitone U) (g z) : stepWeightPower e p U N g z ⊓ spanWeight p (e.leaves (U N)) .univ g z ^ (N + 1) ≤ stepWeightPower e p U (N + 1) g z := by
  have one (k) : spanWeight p (e.leaves (U k)) .univ g z ≤ 1 := (alone pos (c k) (s k)).weight_le_one () ..
  have near {k δ} (n : spanWeight p (e.leaves (U k)) .univ g z ≠ 1) (l : ∀ j, e.dist δ j z ^ p j ≤ spanWeight p (e.leaves (U k)) .univ g z) (j) : e.dist δ j z < 1 :=
    not_le.1 fun h => n ((one k).antisymm ((one_le_pow₀ h).trans (l j)))
  by_cases n : spanWeight p (e.leaves (U N)) .univ g z = 1
  · exact inf_le_of_left_le (by simp [stepWeightPower, prod_range_succ, n])
  obtain ⟨δ, x, l⟩ := (e.weight_of_sparse (s N) p g z).resolve_left n
  refine inf_le_of_right_le (le_trans (by rw [card_range]) (pow_card_le_prod _ _ (spanWeight p (e.leaves (U N)) .univ g z) fun k m => ?_))
  by_cases n' : spanWeight p (e.leaves (U k)) .univ g z = 1; exact (one N).trans n'.ge
  obtain ⟨ε, y, l'⟩ := (e.weight_of_sparse (s k) p g z).resolve_left n'
  obtain rfl := eq_of_near (s k) (anti (mem_range_succ_iff.1 m) x) y (near n l) (near n' l')
  exact ((alone (e := e) pos (c N) (s N)).weight_le (v := ()) (Set.mem_univ _) ⟨δ, rfl, x⟩ z).trans (Finset.sup_le fun j _ => l' j)

variable [DecidableEq V]

theorem mem_vanish_stepWeightPower (n : a ≠ b) (anti : Antitone U) {u v : ℝ} (o : 0 ≤ u) (lt : u < v) {ψ : Cell 𝔾} {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {w x}
    (sec : x ∈ L.sections (bundle w)) (ker : x ∈ Edge.ker ⟨.inl a, b⟩ L.toCuts ψ)
    (h : ∀ k < N, ∀ y ∈ U k, ∀ β : Width, β.Pos → β 0 + β 1 = (k + 3) * v → (y, fun j => p j * β j) ∈ ψ) :
    x ∈ L.vanish fun i g z => stepWeightPower ⟨.inl a, b⟩ p U N g z ^ expo u i := by
  let e : Edge V := ⟨.inl a, b⟩
  have forest : IsForest fun _ : Unit => e := ⟨fun _ _ _ => rfl, fun v => if v = b then 1 else 0, by simp [e, n]⟩
  obtain ⟨C, l⟩ : ∃ C, ∀ η > 0, L.Le x fun i g z => size C i * spare w i g z * (stepWeightPower e p U N g z ⊔ η) ^ expo v i := by
    induction N with
    | zero => exact (Label.exists_le_of_mem sec (isMetric_spare w) (keeps_bundle w)).imp fun _ l _ _ => l.trans fun _ _ _ => le_mul_of_one_le_right' (one_le_pow₀ le_sup_left)
    | succ N ih =>
      obtain ⟨C, l⟩ := ih fun k l => h k (by omega)
      let X := alone (e := e) pos (c N) (s N)
      obtain ⟨D, k⟩ := Cross.exists_le_mixed (X := X) (M := N + 3) (N := N + 1) (ρ := fun (_ : σ) _ _ => 1) (t := (N + 3) * v) (L := L) (j := bundle w) (s := x)
        (forest.across _ _ _ (by simp)) (o.trans_lt lt) (.inr (le_of_eq (by simp only [Fintype.card_unit, Fintype.card_fin]; push_cast; ring))) (isMetric_spare w)
        (IsMetric.const one_pos).isSchwarz (by simpa using keeps_bundle w) (by simpa using (L.T_eq_sections (isMetric_spare w) (keeps_bundle w)).ge sec) <| by
          refine Cross.ker_anti (fun y g has lt _ => ?_) (localSum_le_ker (forest.le_localSum (fun (_ : Unit) _ => ψ) () ((Submodule.mem_iInf _).2 fun _ => ker)))
          simp only [Test.order, univ_unique, sum_singleton, Fin.sum_univ_two] at lt
          split_ifs at lt with m; swap; · simp at lt
          obtain ⟨δ, d, mem⟩ := has.2 _ m
          have o := half_pos (sub_pos.2 lt)
          exact ⟨_, m, δ, _, ⟨d, fun j => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right o.le) (by simp)⟩,
            h N N.lt_succ_self _ mem (y.β default · + _) (fun j => add_pos_of_nonneg_of_pos (has.1 _ j) o) (by ring)⟩
      refine ⟨C ⊔ D, fun η o => ((k η o).inf (l η o) (((IsMetric.size _).1.mul ((isMetric_spare w).1.mul (.const 1))).mul (((X.controlled_mixed_weight _ _ _).1.sup (.const η)).power (.expo v)))
        (((IsMetric.size C).mul (isMetric_spare w)).mul (((IsMetric.const o).sup_left (stepWeightPower_twist_bound pos c s).1).power (.expo v)))).trans fun i g z => ?_⟩
      obtain l | l := inf_le_iff.1 (le_stepWeightPower (e := e) (N := N) pos c s anti g z)
      · exact inf_le_of_right_le (by beta_reduce; grw [l, ← le_max_left C])
      replace l := le_trans (a := X.mixed (N + 3) (N + 1) (fun _ => .univ) g z) (Finset.sup_le fun k _ => (Fintype.prod_unique _).trans_le
        (pow_le_pow_right_of_le_one' (X.weight_le_one ..) (by simpa using (mem_mixes.1 k.2).2))) l
      exact inf_le_of_left_le (by beta_reduce; grw [l, ← le_max_right C, mul_one])
  have met : IsMetric fun (_ : σ) (_ : V → LeafGroup) z => ∏ _ ∈ range N, e.twist p z ^ 1 :=
    .prod fun _ _ => .pow (by
      simpa only [← funext₂ (twist_eq (e := e) rfl p)] using Line.isMetric_ω (σ := σ) _ (Minors.canons_pos fun v j => e.deg v * (graphTwist * p j))) 1
  obtain ⟨ν, nef, big⟩ := exists_nef_ge (((IsMetric.size C).mul (isMetric_spare w)).1.div (met.power (.expo v))) L.bounded
  have pay := IsNefTimesTwistPower.of_nef nef (IsNef.prod (s := range N) fun _ _ => ((alone (e := e) pos (c 0) (s 0)).nef_twist ()).choose_spec.isNef) v
  refine ⟨_, pay.1, pay.le_of_approx (stepWeightPower_twist_bound pos c s) o lt fun η o => (l η o).mono fun R => ?_⟩
  filter_upwards [big R, (met.power (.expo v)).eventually_pos R L.bounded] with i big pos g m z r
  exact mul_le_mul_left ((div_le_iff₀ (pos g (subset_closure m) z r)).1 (big g (subset_closure m) z r)) _

variable (σ N) in
theorem exists_line (start : e.start = .inl a) : ∃ μ : PiLine V, μ.Wide (piPolar V) ∧
    HasIdeal σ μ (N • (fun v j => e.deg v * (graphTwist * p j)) + 1) (stepWeightPower e p U N) := by
  have same := canons_same (σ := σ) (N • (fun v j => e.deg v * (graphTwist * p j)) + 1)
  have met := (canonicalPowerProduct₂ V _).1.isMetric_ω (σ := σ) (Minors.canons_pos (N • (fun v j => e.deg v * (graphTwist * p j)) + 1))
  rw [map_add, map_nsmul, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul] at same met
  have wide := Minors.wide_canons (ι := V) le_rfl
  have eq (g z) := (Line.nsmul_ω _ g z N).trans (congrArg (· ^ N) (twist_eq start p g z).symm)
  generalize (canonicalPowerProduct₂ V 1).1 = μ, N • (canonicalPowerProduct₂ V fun v j => e.deg v * (graphTwist * p j)).1 = ν at *
  obtain ⟨i, -⟩ := σ.𝒰.nonempty_of_mem univ_mem
  let ξ : PiLine V := { ν with
    ω g z := ν.ω g z * stepWeightPower e p U N g z
    keeps γ g z := by rw [← mul_assoc, ν.keeps]; exact congrArg _ (prod_congr rfl fun k _ => (alone (e := e) pos (c k) (s k)).weight_smul () _ g z)
    step R := (ν.step R).map₂ ((stepWeightPower_twist_bound (σ := σ) pos c s).1.step R) (· * · i)
    nef g := by
      convert Finset.prod_induction (s := range N) _ IsSemiample (fun _ _ => .mul) Nef.one.semiample fun k _ => semiample start pos (s k) .univ g
      simp [eq, stepWeightPower, prod_mul_distrib] }
  exact ⟨ξ + μ, wide.add_left ξ, same, _, met, fun _ _ => mul_right_comm ..⟩

variable (σ N) in
theorem exists_powers_stepWeightPower (n : a ≠ b) :
    ∃ μ, Powers σ a b (fun v j => Edge.deg ⟨.inl a, b⟩ v * (N * (graphTwist * p j) + 1)) (stepWeightPower ⟨.inl a, b⟩ p U N) μ := by
  obtain ⟨μ, wide, same, ω, met, eq⟩ := exists_line σ (e := (⟨.inl 0, 1⟩ : Edge (Fin 2))) N pos c s rfl
  let π := Minors.Stars.restrict ![a, b]
  obtain ⟨l, net⟩ := wide.exists_isNet σ
  refine ⟨μ.comap π, ⟨fun t γ => (same t (γ ∘ ![a, b])).mono fun i e => funext fun z => (congrFun e (z ∘ ![a, b])).trans ?_, fun g z => ω (π.base g) (π.leaf z),
    met.comp π.continuous π.measurable π.isFn, fun g z => (eq _ _).trans (congrArg _ ?_)⟩, (stepWeightPower_twist_bound pos c s).1, (stepWeightPower_twist_bound (σ := σ) pos c s).2,
    fun g y z h k => ?_, fun u o => ⟨l, (net u o).imp fun q h => ⟨(h.power · |>.1.1), h.comap π⟩⟩⟩
  · refine (Fin.prod_univ_two _).trans (.trans ?_ (Fintype.prod_eq_mul a b n fun v h => ?_).symm)
    · simp [Edge.deg, n, n.symm]
    · simp [Edge.deg, h.1.symm, h.2.symm]
  · apply le_antisymm <;> exact stepWeightPower_le_stepWeightPower pos c s (fun _ => rfl) fun _ _ => rfl
  · apply le_antisymm <;> exact stepWeightPower_le_stepWeightPower pos c s (fun _ => rfl) (by simp [Edge.dist, Edge.base, h, k])

end

theorem exists_powers [DecidableEq V] (L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)) (ne : a ≠ b) {β : Gd → ℝ} (cont : Continuous β) (compact : IsCompact {u | 0 ≤ β u})
    (sparse : Sparse graphSpread {u | 0 ≤ β u}) (one : ∀ u, β u ≤ 1) {N : ℕ} (big : 0 < N) {τ : Width} (τ₀ : τ.Pos) : ∃ n r μ, Powers σ a b n r μ ∧ ∃ c > (0 : ℝ),
      (∀ v j, n v j * c ≤ Edge.deg ⟨.inl a, b⟩ v * (3 * graphTwist * τ j)) ∧ ∀ t > 0, ∀ ψ : Cell 𝔾, letI I := L.vanish fun i g z => r g z ^ expo (t * c) i
        ((∀ u x, (u, x) ∈ ψ → total τ x < t * β u) → I ≤ Edge.ker ⟨.inl a, b⟩ L.toCuts ψ) ∧
        ((∀ u (x : Width), x.Pos → 0 ≤ β u → total τ x ≤ t * (β u + 15 / N) → (u, x) ∈ ψ) → ∀ w, L.sections (bundle w) ⊓ Edge.ker ⟨.inl a, b⟩ L.toCuts ψ ≤ I) := by
  obtain ⟨δ, δ₀, δ₁, inv⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ N * δ = 1 := ⟨(N : ℝ)⁻¹, by positivity, Nat.cast_inv_le_one N, by field_simp⟩
  obtain ⟨q, q₀, small⟩ := (eventually_all.2 fun j => ge_mem_nhds (mul_pos δ₀ (τ₀ j))).exists_gt
  obtain ⟨p, pos, lo, hi⟩ := exists_round (fun _ : Unit => τ) (fun _ j => (τ₀ j).le) q₀
  let U (k : ℕ) := {u | k * δ ≤ β u}
  have sub (k) : U k ⊆ {u | 0 ≤ β u} := fun _ => le_trans (α := ℝ) (by positivity)
  have c (k) := compact.of_isClosed_subset (isClosed_le continuous_const cont) (sub k)
  have s (k) := sparse.mono le_rfl (sub k)
  have anti : Antitone U := fun _ _ l _ => le_trans (α := ℝ) (by gcongr)
  obtain ⟨μ, h⟩ := exists_powers_stepWeightPower σ N (pos ()) c s ne
  refine ⟨_, _, μ, h, q * δ, by positivity, fun v j => ?_, fun t t₀ ψ => ⟨fun l x m => Edge.mem_ker.2 fun ε y Z z mem => ?_, fun l w x m => ?_⟩⟩
  · have x : q ≤ τ j := (small j).trans (mul_le_of_le_one_left (τ₀ j).le δ₁)
    have y : (1 : ℝ) ≤ graphTwist := by simp [graphTwist]
    push_cast; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc _ = graphTwist * (p () j * q) + q * δ := by linear_combination graphTwist * (p () j * q) * inv
      _ ≤ _ := by grw [δ₁, hi, x]; nlinarith [τ₀ j]
  · obtain rfl | ⟨g, o⟩ := Z.eq_empty_or_nonempty; simp
    obtain ⟨k, low, high⟩ : ∃ k : ℕ, k * (t * δ) ≤ total τ y ∧ total τ y < (k + 1) * (t * δ) := have p := mul_pos t₀ δ₀
      ⟨_, (le_div_iff₀ p).1 (Nat.floor_le (div_pos (total_pos τ₀ (Cell.pos (mem g o))) p).le), (div_lt_iff₀ p).1 (Nat.lt_floor_add_one _)⟩
    have lt (g o) : k * δ < β (Edge.addr ⟨.inl a, b⟩ ε g) := lt_of_mul_lt_mul_left (by linarith [l _ _ (mem g o)]) t₀.le
    have p₀ (j) : (0 : ℝ) < p () j := mod_cast pos () j
    have le (j) : y j / p () j ≤ y j / τ j * q := by
      have := Cell.pos (mem g o) j; have := τ₀ j; have := p₀ j; field_simp; exact lo () j
    refine (vanishTo_sup (t := fun j => y j / p () j) (w := (k + 1 : ℕ) * (t * (q * δ))) (fun j => (Edge.isIdeal ⟨.inl a, b⟩ ε j).pow (p () j)) (by positivity) ?_).trans
      (iSup_mono fun j => by rw [vanishTo_pow, mul_div_cancel₀ _ (p₀ j).ne']) ?_
    · rw [Fin.sum_univ_two]; have := mul_lt_mul_of_pos_right high q₀; unfold total at this; push_cast; linarith [le 0, le 1]
    rw [← vanishTo_pow]
    exact only_mem_vanish_of_le z m (.of_forall fun i g o z => pow_le_pow_left' (stepWeightPower_le (pos ()) c s
      (Nat.cast_lt.1 (lt_of_mul_lt_mul_right ((lt g o).trans_le ((one _).trans inv.ge)) δ₀.le)) (fun i l => anti l (lt g o).le) z) _)
  refine mem_vanish_stepWeightPower (v := t * (q * δ) * (1 + δ)) (pos ()) c s ne anti (by positivity) (lt_mul_of_one_lt_right (by positivity) (by linarith)) m.1 m.2
    fun k lt u (m : _ ≤ β u) y y₀ eq => l u _ (fun j => mul_pos (mod_cast pos () j) (y₀ j)) (sub k m) ?_
  have le (j) : p () j * y j / τ j ≤ y j * (1 + δ) / q := by have := y₀ j; have := τ₀ j; field_simp; linarith [hi () j, small j]
  have : k * δ ≤ 1 := by rw [← inv]; gcongr
  calc _ ≤ (y 0 + y 1) * (1 + δ) / q := (add_le_add (le 0) (le 1)).trans_eq (by ring)
    _ = t * (k * δ + (k * δ * (2 + δ) + 3 * (1 + δ) ^ 2) * δ) := by rw [eq]; field
    _ ≤ t * (β u + (1 * (2 + 1) + 3 * (1 + 1) ^ 2) * δ) := by gcongr
    _ = _ := by rw [eq_inv_of_mul_eq_one_right inv]; ring

end

end SteinbergForms.Lam.Graphs
