import Gln.GaussianModel.TensorProducts.Hodge.BoundedDivisor

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Real Filter Theory Finset

variable {I P ι J K : Type} {n : I → ℕ} [Fintype I] [Setting I n P] [Fintype J] {R T : ι → ℝ} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {ρ : ℝ} {N q C : ℕ}
  {β : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ}

theorem linear_flow {u : ι → P → ℝ} (b : Bounded R fun i => exp |T i|) : IsLinear R u → IsLinear R fun i p => u i (flow (T i) p)
  | ⟨s, _, _, x, y, m⟩ => ⟨size_flow s b, _, _, x, y.mul (Width.exp (a := (-T ·)) b (by simp)).bounded, fun i => by
    simpa [z'_flow, mul_assoc] using (isMap_flow P (T i)).unit (m i)⟩

theorem abs_roof_le_mul_strip {p : P} {A : Set ℕ} {S : Finset ℕ} {a l L : ℝ} (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (o : p ∈ placesOver A) (m : p ∈ near ρ a) (z : 0 ≤ l)
    (deep : zs S p < strip ρ a p / 2) (le : l ≤ log (big L)) (le' : |a| + 2 ≤ log (big L)) (all : ∀ q : ℕ, q.Prime → q ∈ A → q ≤ big L ^ 2 → q ∈ S) :
    |GaussianTensorProducts.baseUpperBound l p| ≤ 2 * (4 * l + 5) * (strip ρ a p / 2) := by
  obtain ⟨σ, near, ne⟩ := m
  obtain ⟨q, mem, pr, pos⟩ := o
  rw [strip_eq r r' ne near] at deep ⊢
  rw [abs_of_nonneg (baseUpperBound_nonneg z p), roof_eq_ceiling_of_tau_ne_zero ne]
  refine (ceiling_le_of_deep z (deep.trans_le (half_le_self (tau_nonneg p σ))) fun k pr' pos' h => ?_).trans_eq (by ring)
  obtain rfl : k = q := by_contra fun e => pos'.ne' (primeFibre_eq_zero_of_ne pr pos pr' e)
  refine all k pr mem ((log_le_log_iff (mod_cast pr.pos) (pow_pos (big_pos L) 2)).1 ?_)
  rw [log_pow]; push_cast; linarith [abs_sub_abs_le_abs_sub σ a]

variable [Nonempty I]

structure Mild.Large {f : Fixed P F β ρ N q C} {α : J → ℝ} (m : Mild R f α) {χ : J → ι → ℝ → ℂ} (pr : ∀ j, IsProfile R (fun _ => α j) (χ j))
    (t : Bool → ι → ℝ) (γ : K → ι → ℝ) (C₀ : ℝ) (L : ι → ℝ) (𝒮 : Theory R P) : Prop where
  good : 𝒮.good = places P N q C R
  roofed : 𝒮.HasVerticalGraphs fun i => log (big (L i))
  inside {a i p} : p ∈ core F ρ (R i) (γ a i) → 𝒮.roof i p = GaussianTensorProducts.baseUpperBound (log (big (L i))) p
  outside {i p} : (∀ a, p ∉ core F ρ (R i) (γ a i)) → 𝒮.roof i p = majorant p
  cycle (σ j) : ∃ X, 𝒮.full.IsProduct F ρ (fun i => α j + t σ i) X ∧ ∀ {χ}, IsProfile R (fun i => α j + t σ i) χ →
    𝒮.IsCycle (fun i p => strip ρ (α j + t σ i) p / 2) (fun i p => actual ρ (α j) (badPrimes N q C (R i)) (flow (t σ i) p) / 2)
      (fun i => core F ρ (R i) (α j + t σ i)) (fun i => cycleAt ρ (α j + t σ i) (χ i) (X i)) ∧
    𝒮.full.Lives (fun i => core F ρ (R i) (α j + t σ i)) fun i => cycleAt ρ (α j + t σ i) (χ i) (X i)
  apart {S : ι → Finset ℕ} {Q ω : ι → ℝ} : Bounded R Q → (∀ i, ∀ a ∈ S i, a.Prime ∧ a ≤ Q i ∧ a ∈ goodPrimes N q C (R i)) →
    (∀ i (a : ℕ), a.Prime → a ∈ goodPrimes N q C (R i) → a ≤ big (L i) ^ 2 → a ∈ S i) → Bounded R ω → (∀ i, C₀ ≤ ω i) →
      (m.seed pr).Apart 𝒮 t fun i p => ω i * zs (S i) p

theorem Fixed.exists_large (f : Fixed P F β ρ N q C) (α : J → ℝ) : ∃ C₀ ≥ (1 : ℝ), ∀ {ι K : Type} [Fintype K] {R : ι → ℝ} (m : Mild R f α)
    {χ : J → ι → ℝ → ℂ} (pr : ∀ j, IsProfile R (fun _ => α j) (χ j)) {t : Bool → ι → ℝ} {γ : K → ι → ℝ}, (∀ σ, Bounded R fun i => exp |t σ i|) →
    (∀ i, C₀ ≤ |t true i - t false i|) → (∀ a, Bounded R fun i => exp |γ a i|) → (∀ σ j, ∃ a, ∀ i, γ a i = α j + t σ i) →
      ∀ᶠ L in wide R, ∃ 𝒮, m.Large pr t γ C₀ L 𝒮 := by
  classical
  have := Factors.neZero P
  obtain ⟨C₀, z, separate⟩ := separate P f.pos f.eighth α
  refine ⟨C₀ + 1, by linarith, fun {ι K _ R} m χ pr t γ bt far bγ pick => ?_⟩
  have bt' (σ) : Bounded R fun i => exp |-t σ i| := by simpa using bt σ
  have low (σ) : ∀ᶠ B in wide R, ∀ k i, ∀ p ∈ places P N q C R i ∩ {p | ∃ a, flow (-t σ i) p ∈ core F ρ (R i) (γ a i)}, ∃ s, Reaches (B i) (chain k p) s := by
    filter_upwards [eventually_all.2 fun k => eventually_all.2 fun a => wide_height (weights (α := fun i => γ a i + -t σ i) (S := ⊤) (f.vector k) contDiff_factorCutoff
      (factorCutoff_short f.pos f.eighth) (((bγ a).mul (bt' σ)).of_nonneg (fun _ => (exp_pos _).le) fun i => by grw [abs_add_le, exp_add]) (by simp))]
      with B h k i p ⟨mem, a, core⟩
    obtain ⟨g, at', ne⟩ := exists_of_weight_ne_zero ((flow_mem_core f.vector f.pos f.eighth (places_le i mem) ..).1 core k)
    exact ⟨_, (h k a i).reaches (q := mem.choose) (by simpa using mem.choose_spec.2.2) at' ne⟩
  obtain ⟨T, bT, t1, lT⟩ := exists_wide (eventually_all.2 fun σ => wide_ge (bt' σ))
  obtain ⟨B, -, cycles⟩ := f.cycles bγ
  obtain ⟨M, bM, one, cycles, fits⟩ := exists_wide (cycles.and (eventually_all.2 fun σ => m.fits pr (low σ)))
  choose e we pair using fun k => exists_pair (chains P k) (bT.mul bM) fun i => one_le_mul_of_one_le_of_one_le (t1 i) (one i)
  obtain ⟨Q₀, bQ₀, pair⟩ := eventually_all.2 pair
  obtain ⟨Q, bQ, q1, lQ, fits⟩ := exists_wide ((wide_ge bQ₀).and (eventually_all.2 fun σ => fits σ fun k => (Width.of_one_le bT t1).mul (we k)))
  choose D₁ D₂ pair order using pair _ (bT.mul bQ) fun i => (lQ i).trans (le_mul_of_one_le_left (zero_le_one.trans (q1 i)) (t1 i))
  have lM (i) := le_mul_of_one_le_left (zero_le_one.trans (one i)) (t1 i)
  let D (k b) := bif b then D₂ k else D₁ k
  obtain ⟨H, d⟩ := exists_hodge (G := places P N q C R) (D := D) places_le fun k =>
    Bool.forall_bool.2 ⟨(pair k).first.mono one lM, (pair k).second.mono one fun i => (lM i).trans ((pair k).le i)⟩
  have moved (σ k) := (pair k).flow (chain_flow k) bT (lT σ) one
  choose L₀ bL₀ _ fits using fun σ => exists_wide <| @fits σ (fun k b => (D k b).flow (chain k) (-t σ ·)) (fun i p => H i (flow (-t σ i) p)) (moved σ)
    ⟨fun k => Bool.forall_bool.2 ⟨(moved σ k).first, (moved σ k).second.mono one (moved σ k).le⟩, fun i => (isMap_flow P _).convex (d.convex i),
      size_flow d.size (bt' σ), NegligibleOn.congr (NegligibleOn.mono (IsNegligibleAtGoodPlaces.flow (bt' σ) d.near) fun _ => (preimage_over _).ge) fun i p mem => by
        simp only [(d.datum _ _).value_flow (chain_flow _) ((chain_z _ p).trans (z_of_over mem))]⟩
  choose x E _ cycles using cycles false d fun k => Bool.forall_bool.2 ⟨fun _ _ _ => le_rfl, fun i p z => order k i p (by simpa)⟩
  have sum {a b : ι → ℝ} (x : Bounded R fun i => exp (a i)) (y : Bounded R fun i => exp (b i)) :=
    wide_log (a := fun i => a i + b i) (by simpa only [exp_add] using x.mul y)
  filter_upwards [wide_bounded, eventually_all.2 cycles, eventually_all.2 fun σ => sum (bounded_top (bL₀ σ)) (bt' σ),
    eventually_all.2 fun σ => sum (bounded_top m.bL) (bt σ), eventually_all.2 fun σ => sum (bt σ) (bounded_top .self),
    eventually_all.2 fun a => wide_strip (bγ a) 2, eventually_all.2 fun j => wide_strip (α := fun _ => α j) (.const _) 2,
    wide_ge (((bt true).mul (bt false)).mul Bounded.self.big)] with L bL cycles l₀ l₁ l₂ l₃ l₄ l₅
  let 𝒮 : Theory R P := ⟨places P N q C R, H, fun i p => if ∃ a, p ∈ core F ρ (R i) (γ a i) then top L i p else majorant p⟩
  have roofed : 𝒮.HasVerticalGraphs fun i => log (big (L i)) := hasVerticalGraphs_of_le (fun _ _ => z_of_over) (fun _ => log_big_nonneg _) (bounded_top bL)
    fun i p _ => (em _).imp (fun h => (ite_eq_left h).ge) fun h => (ite_eq_right h).ge
  have full : 𝒮.TheoryLe 𝒮.full := le_full (Cvx.good_hodge (𝒯 := 𝒮) d.cvx) <| (roofed.slim_ceilingFunction.good.size.add .refl).of_le fun i p _ => by
    have a := ceiling_nonneg (log_big_nonneg (L i)) p; have b := (majorant_pos p).le
    simp only [𝒮, top, GaussianTensorProducts.baseUpperBound]; split_ifs <;> simp [abs_of_nonneg, a, b]
  refine ⟨𝒮, rfl, roofed, fun h => ite_eq_left ⟨_, h⟩, fun h => ite_eq_right (not_exists.2 h), fun σ j => ?_, fun {S A ω} bA hS all bω lω => ?_⟩
  · obtain ⟨a, e⟩ := pick σ j
    have c := cycles a roofed
    rw [funext e] at c
    have a : 𝒮.Actual fun i p => actual ρ (α j) (badPrimes N q C (R i)) (flow (t σ i) p) :=
      (((plain_roofed (G := places P N q C R) (H := fun _ _ => 0) places_le m.bL).actual_band_of_bounded_primes (Q := fun i => 6 * N + big (R i) ^ C) f.pos (m.range j) (by bounded)
        fun _ _ h => (badPrimes_le h).imp_right And.left).flow (bt σ)).le ⟨fun _ => (preimage_over _).ge, by
          have := (Base.roofed_flow (t := (-t σ ·)) roofed (fun i => log_big_nonneg (m.L i)) (by simpa using l₁ σ)).vertical.flow (bt σ)
          simpa [flow_flow, flow_zero, Theory.flow, Set.preimage, top] using this, .zero⟩
    obtain ⟨u, lin, le⟩ := actual_linear P (α j) R f.pos fun i => badPrimes N q C (R i)
    exact ⟨_, (isProduct c.killed).le full, fun pr => ⟨c.isCycle pr a (fun _ _ => actual_nonneg _) (fun i p mem =>
      (actual_of_good f.pos (fun _ h => (badPrimes_le h).imp_right And.right) ((flow_mem_over _).2 mem)).trans (strip_flow ..))
        ⟨_, linear_flow (bt σ) lin, fun i _ => le i _⟩, (c.lives pr).le full⟩⟩
  have le (i) (p : P) : zs (S i) p ≤ ω i * zs (S i) p := le_mul_of_one_le_left (setFibre_nonneg ..) (by linarith [lω i])
  have cover (i) (a : ℕ) (pr : a.Prime) (l : a ≤ exp |t true i - t false i| * big (R i)) : a ∈ S i ∨ a ∈ badPrimes N q C (R i) :=
    (em _).imp (all i a pr · <| by
      have := big_pos (R i)
      grw [l, abs_sub, exp_add, l₅ i]; exact (le_big _).trans (le_self_pow₀ (one_le_big _) two_ne_zero)) (mem_badPrimes (f.vector (Classical.arbitrary I)).level_ne pr)
  obtain ⟨U, δ, lin, vertical, bδ, separate⟩ := separate bt (fun i => by linarith [far i]) cover
  have logs : Bounded R fun i => ∑ a ∈ S i, log a := ((Base.bounded_card bA fun i a h => (hS i a h).2.1).mul bA).of_nonneg
    (fun _ => sum_nonneg fun _ _ => log_natCast_nonneg _) fun i => by
      simpa using sum_le_card_nsmul _ _ _ fun a h => (log_le_self a.cast_nonneg).trans (hS i a h).2.1
  refine ⟨bt, d.convex, d.size, ⟨(boundedSize_zs bA fun i a h => (hS i a h).2.1).mul bω, _, _, bω.mul logs, .const 0, fun i => ?_⟩, fun i p => (setFibre_nonneg ..).trans (le i p),
    fun i p out => ?_, by simp, fun σ => ⟨_, fits σ (funext fun _ => preimage_over _) rfl (Base.roofed_flow roofed (fun _ => log_big_nonneg _) (l₀ σ)) ?_ ?_⟩,
    U, δ, lin, vertical roofed l₂, bδ, fun σ j i p h => ?_⟩
  · convert Submodule.smul_mem _ (ω i) (setFibre_sub_sum_log_mul_mem_units (P := P) fun a h => (hS i a h).1.ne_zero) using 1; ext; simp [mul_sub, mul_assoc]
  · obtain ⟨-, e⟩ | ⟨a, h, pos, -⟩ := setFibre_eq_zero_or_eq_primeFibre (fun a h => (hS i a h).1) p
    exacts [by simp [e], (out ⟨a, (hS i a h).2.2, (hS i a h).1, pos⟩).elim]
  · obtain ⟨c, bc, l⟩ := size_flow (P := P) ⟨_, .const 1, fun _ => sizeLE_majorant⟩ (bt σ)
    refine .of_le_mul bc fun i p _ => ?_
    by_cases h : ∃ a, flow (-t σ i) p ∈ core F ρ (R i) (γ a i)
    · simpa [𝒮, h] using mul_nonneg (l i).nonneg (top_nonneg i _)
    simpa [𝒮, h, flow_flow, flow_zero] using l i (flow (-t σ i) p)
  · obtain := bL.big.log fun _ => one_le_big _
    refine ⟨fun i => 2 * (4 * log (big (L i)) + 5), by bounded, fun j i p mem tube deep => ?_⟩
    obtain ⟨a, e⟩ := pick σ j
    have near := core_near f.pos mem.choose_spec.2.2 tube
    have back : flow (-t σ i) p ∈ core F ρ (R i) (γ a i) := (flow_mem_core f.vector f.pos f.eighth (places_le i mem) ..).2 (by simpa [e])
    refine ⟨abs_roof_le_mul_strip f.pos f.eighth mem near (log_big_nonneg _) ((le i p).trans_lt deep) (by linarith [l₁ σ i, abs_nonneg (t σ i)]) (l₄ j i) (all i), ?_⟩
    rw [Theory.flow_roof, show 𝒮.roof i _ = _ from ite_eq_left ⟨a, back⟩]
    simpa [strip_flow, e, top] using abs_roof_le_mul_strip f.pos f.eighth ((flow_mem_over (-t σ i)).2 mem) (by simpa [flow_mem_near, e]) (log_big_nonneg _)
      (by simpa [strip_flow, e] using (le i p).trans_lt deep) le_rfl (l₃ a i) (all i)
  have := actual_nonneg (ρ := ρ) (α := α j) (T := badPrimes N q C (R i)) (flow (t σ i) p)
  exact (half_le_self this).trans (separate σ j i p (by rw [Mild.seed_B] at h; nlinarith [lω i, setFibre_nonneg (S i) p]))

end GaussianTensorProducts.Hodge
