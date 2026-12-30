import Gln.GaussianModel.TensorProducts.WeilInequality.Profiles
import Gln.GaussianModel.TensorProducts.Hodge.Main
import Gln.GaussianModel.TensorProducts.Polarisation.Main
import Gln.GaussianModel.TensorProducts.Base.Main
import Gln.GaussianModel.TensorProducts.Base.IntervalClusters

noncomputable section
namespace GaussianTensorProducts.WeilInequalityCycles
open Grand Grand.Limit Real Theory Finset Filter Number
open Hodge hiding Cycles

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [DecidableEq I] [Setting I n P] [Nonempty I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ C₀ : ℝ} {q M c : ℕ} {R L Q ω : ι → ℝ} {φ : Bool → ι → ℝ → ℝ} {t : Bool → ι → ℝ} {𝒮 : Theory R P}

instance {Λ : Type} [Fintype Λ] : NeZero (count Λ) := ⟨Nat.succ_ne_zero _⟩

open Classical in
def primes (M q c : ℕ) (r l : ℝ) : Finset ℕ := {a ∈ Iic ⌊big l ^ 2⌋₊ | a.Prime ∧ a ∈ goodPrimes M q c r}

theorem mem_primes {r l} {a : ℕ} : a ∈ primes M q c r l ↔ a.Prime ∧ a ≤ big l ^ 2 ∧ a ∈ goodPrimes M q c r := by
  simp [primes, Nat.le_floor_iff (sq_nonneg (big l)), and_left_comm]

theorem le_big_sq (l : ℝ) : l ≤ big l ^ 2 := (le_big l).trans (le_self_pow₀ (one_le_big l) two_ne_zero)

omit [Nonempty I] in
theorem bounded_site (bt : ∀ σ, Bounded R fun i => exp |t σ i|) (a) : Bounded R fun i => exp |site n q t i a| :=
  bounded_exp (bt a.1) 1 |a.2 * log q| fun _ => (abs_add_le ..).trans (by simp)

variable {f : Fixed P F A ρ M q c} {m : Mild R f fun j : Bool × Slot n => j.2 * log q} {χ : Bool × Slot n → ι → ℝ → ℂ}
  {pr : ∀ j : Bool × Slot n, IsProfile R (fun _ => j.2 * log q) (χ j)}

theorem sits (l : m.Large pr t (fun a i => site n q t i a) C₀ L 𝒮) (bt : ∀ σ, Bounded R fun i => exp |t σ i|) (bL : Bounded R L) (bQ : Bounded R Q) (bω : Bounded R ω)
    (range : ∀ a i, |site n q t i a| + 1 ≤ log (big (L i))) (mem : ∀ i, q ∈ primes M q c (R i) (L i)) (large : ∀ i, exp (log (big (L i)) + 1) ≤ Q i)
    (le : ∀ i, Q i ≤ ω i) (far : ∀ i, 2 * C₀ ≤ ω i) (st : ∀ i, Stumps P ρ (site n q t i) (log (big (L i))) (primes M q c (R i) (L i)) (Q i) (ω i)) :
    (m.seed pr).Sits 𝒮 t st (fun _ => q) (fun i => 2 * Q i) (fun σ j => (σ, j.2)) (fun a i p => actual ρ (a.2 * log q) (badPrimes M q c (R i)) (flow (t a.1 i) p))
      fun a i => core F ρ (R i) (site n q t i a) := by
  have r := f.pos
  have good (i) : 𝒮.good i = _ := congrFun l.good i
  have near {i p a} (h : p ∈ 𝒮.good i) : p ∈ core F ρ (R i) a → p ∈ near ρ a := let ⟨_, _, _, z⟩ := good i ▸ h; core_near r z
  refine ⟨?_, ⟨l.roofed, fun i => good i ▸ (places_le i).trans five_le, fun i a => by linarith [range a i, f.small], fun _ _ _ => near, fun i a p g h => ?_,
    fun _ _ _ h => (l.outside h).ge⟩, fun a => ⟨?_, fun i => by linarith [range a i], large, le, fun _ => le_rfl, bω, by bounded, mem⟩,
    fun _ _ _ _ => by simp [strip_flow, site, add_comm], fun _ _ _ _ => rfl, fun σ j i p g h => ?_⟩
  · simpa only [div_mul_eq_mul_div] using l.apart (bL.big.pow 2) (fun _ _ => mem_primes.1) (fun _ _ a b d => mem_primes.2 ⟨a, d, b⟩) (bω.div_const 2)
      fun i => by linarith [far i]
  · obtain ⟨_, -, k⟩ := near g h
    rw [l.inside h, roof_eq_ceiling_of_tau_ne_zero k, abs_of_nonneg (ceiling_nonneg (l.roofed.nonneg i) _)]
  · simpa only [add_comm _ (t _ _)] using Base.site_actual (Q' := fun i => 6 * M + big (R i) ^ c) (a.2 * log q) r f.eighth good (bt a.1) (bL.big.pow 2)
      (fun _ _ => mem_primes.1) (by bounded) fun _ _ => badPrimes_le
  · simpa only [flow_mem_near, add_comm _ (t _ _)] using near (i := i) (by simpa [good] using g) h

variable (P) in
theorem exists_cycles (vec : ∀ k, IsVector M (A k) (F k)) (r : 0 < ρ) (r' : ρ ≤ 1 / 10) (small : 12 * ρ * (Fintype.card (Bool × Slot n) + 1) ≤ 1) (prime : q.Prime)
    (out : ¬q ∣ 6 * M) (rough : ∀ σ, Rough R (φ σ)) :
    ∃ (C : ι → ℝ) (C₀ : ℝ), Bounded R C ∧ ∀ t : Bool → ι → ℝ, (∀ σ, Bounded R fun i => exp |t σ i|) → (∀ i, t false i = 0) → (∀ i, C₀ ≤ t true i) →
      ∃ (𝒯 : Theory R P) (S B y : _), (∀ i, 𝒯.good i ⊆ placesOver {p | ¬p ∣ 6 * M}) ∧ Cycles F A ρ q C 𝒯 S t φ B y ∧
        Primes 𝒯 {p | ∀ _ : I, ¬p ∣ M} S ∧ (∀ i, q ∈ S i) ∧ ∀ i (p : ℕ), p.Prime → C i < p → p ≤ exp (2 * t true i) → p ∈ S i := by
  obtain ⟨c, f⟩ := exists_fixed P vec r r' prime fun h => out (h.mul_left 6)
  obtain ⟨m⟩ := f.nonempty_mild R fun j : Bool × Slot n => j.2 * log q
  have pr (j : Bool × Slot n) := ((rough j.1).shift fun _ => j.2 * log q).lifted (α := fun _ => j.2 * log q) n (.const _)
  obtain ⟨y, C, bC, hy, sign⟩ := (m.seed pr).sign
  obtain ⟨C₀, -, large⟩ := f.exists_large fun j : Bool × Slot n => j.2 * log q
  obtain ⟨C₁, -, apart⟩ := deep_apart P r f.eighth fun j : Slot n => j * log q
  obtain ⟨κ, norm, turn⟩ := exists_turn P vec r f.eighth
  have sq (t) : ‖κ t‖ ^ 2 = exp (half n * t) := by rw [norm, ← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨ε, pos, tiny⟩ := exists_pos_mul_lt one_half_pos (∑ j : Slot n, ‖coef q (eigen A q) j‖)
  obtain ⟨D, bD, hD⟩ := (wide_bounded.and <| (wide_ge (R := R) (K := fun i => 6 * M + big (R i) ^ c) (by bounded)).and <| (wide_ge (bC.abs.div_const (ε ^ 2))).and <|
    eventually_all.2 fun σ => wide_ge (bounded_combine (A := A) (q := q) fun j => ((hy (σ, j)).1.smul (.const 2)).bdd).norm).exists
  refine ⟨D, max C₀ C₁, bD, fun t bt zero far => ?_⟩
  have far (i) := max_le_iff.1 ((far i).trans (le_abs_self _))
  have bs := bounded_site (n := n) (q := q) bt
  obtain ⟨L, bL, ⟨𝒮, l⟩, lq, lt, lR, range⟩ := (wide_bounded.and <| (large m pr bt (fun i => by simpa [zero] using (far i).1) bs fun σ j => ⟨(σ, j.2), fun _ => add_comm ..⟩).and <|
    (wide_ge (.const (q : ℝ))).and <| (wide_ge ((bt true).pow 2)).and <| (wide_ge ((bt true).mul Bounded.self.big)).and <|
      eventually_all.2 fun a => wide_ge ((bs a).mul (.const (exp 1)))).exists
  have range (a i) : |site n q t i a| + 1 ≤ log (big (L i)) := (le_log_iff_exp_le (big_pos _)).2 (exp_add .. ▸ (range a i).trans (le_big _))
  have good (i) : 𝒮.good i = _ := congrFun l.good i
  have legs (i) : 𝒮.good i ⊆ placesOver {p | ¬p ∣ 6 * M} := good i ▸ places_le i
  have mem {i} {p : ℕ} (a : p.Prime) (b : p ≤ L i) (g) : p ∈ primes M q c (R i) (L i) := mem_primes.2 ⟨a, b.trans (le_big_sq _), g⟩
  have hq (i) := mem prime (lq i) ⟨out, .inl rfl⟩
  have S : Primes 𝒮 {p | ∀ _ : I, ¬p ∣ M} fun i => primes M q c (R i) (L i) := ⟨⟨_, bL.big.pow 2, fun _ _ h => (mem_primes.1 h).2.1⟩, fun _ _ h => (mem_primes.1 h).1,
    fun _ _ h _ d => (mem_primes.1 h).2.2.1 (d.mul_left 6), fun i a h p z => good i ▸ ⟨a, (mem_primes.1 h).2.2, (mem_primes.1 h).1, z⟩⟩
  obtain ⟨Q, bQ, hQ⟩ := exists_stumps (α := site n q t) (S := fun i => primes M q c (R i) (L i)) P r small l.roofed.bounded l.roofed.nonneg
    (fun i a => by linarith [range a i]) (bL.big.pow 2) fun _ _ h => (mem_primes.1 h).imp_right And.left
  have sit := (wide_bounded.and ((wide_ge bQ).and (wide_ge (.const (2 * C₀))))).mono fun ω h =>
    Exists.intro (p := fun st => (m.seed pr).Sits 𝒮 t st _ _ _ _ _) (fun i => ((hQ i).2 _ (h.2.1 i)).some) (sits l bt bL bQ h.1 range hq (hQ · |>.1) h.2.1 h.2.2 _)
  obtain ⟨_, _, s₀⟩ := sit.exists
  have bκ (σ) : Bounded R fun i => κ (t σ i) := .of_le (bounded_exp (x := fun i => half n / 2 * t σ i) (bt σ) (half n / 2) 0 fun _ => by
    grw [add_zero, ← le_abs_self]) fun _ => (norm _).le
  have tests (σ) (j : Bool × Slot n) : ∃ X, 𝒮.full.IsProduct F ρ (site n q t · (σ, j.2)) X ∧ ∀ {a : ι → ℝ → ℝ},
      IsProfile R (site n q t · (σ, j.2)) (fun i => lifted n (a i)) →
      𝒮.IsUpright ρ (site n q t · (σ, j.2)) (fun i => core F ρ (R i) (site n q t i (σ, j.2))) fun i => shaped ρ (site n q t i (σ, j.2)) (a i) (X i) := by
    obtain ⟨X, x, h⟩ := l.cycle σ j
    simp only [add_comm _ (t _ _)] at x h
    exact ⟨X, x, fun p => ⟨(h p).2, fun _ => by rw [shaped, ← mul_assoc, cut_mul_self], _, _, (h p).1, by simpa [shaped_eq] using Null.zero⟩⟩
  choose X hX up using tests
  have ro (σ) (j : Bool × Slot n) := (rough j.1).shift (site n q t · (σ, j.2))
  have u (σ j) := up σ j ((ro σ j).lifted n (bs _))
  have u' (σ j) := up σ j ((ro σ j).tilted n (bs _) (s₀.ready (σ, j.2)).bc)
  have full : m.theory.TheoryLe 𝒮.full := ⟨fun i => (good i).le, (hasVerticalGraphs_full l.roofed.sharp m.roofed.nonneg m.roofed.bounded).vertical,
    (Normed.actual (.of_convex m.hodge.convex m.hodge.size) _).good⟩
  have null (σ) (j : Bool × Slot n) := turn (α := fun _ => j.2 * log q) (fun _ => add_comm ..) (bt σ) (bs (σ, j.2)) (by simp [good]) legs (rough j.1)
    ((isProduct (m.cycles j).killed).le full) (hX σ j)
  have tilted (α a i) (X : Loc P) : lab (fun p => tilt (2 * Q i) α p) * shaped ρ α a X = _ := label_mul_shaped (fun s => -2 * (2 * Q i) * (1 + exp (-s))) α a X
  have car {a Y} (h : 𝒮.IsUpright ρ (site n q t · a) (fun i => core F ρ (R i) (site n q t i a)) Y) :
    Base.Carried 𝒮 (fun i => strip ρ (site n q t i a)) (fun i => near ρ (site n q t i a)) Y := ⟨h.carried.test, h.lives.mono (s₀.banded.near a)⟩
  choose x hx using fun σ (j : Bool × Slot n) => have h := s₀.ready (σ, j.2); (car (u' σ j)).exists_evals h.fit_strip_near_bridge h.normed_bridge (.of_le h.bridge_le)
  refine ⟨𝒮, _, fun σ j i p => actual ρ (j * log q) (badPrimes M q c (R i)) (flow (t σ i) p), fun σ j i => (2 * κ (t σ i)) • (isMap_flow P (t σ i)).pull (y (σ, j) i), legs,
    ⟨fun σ j => ⟨_, hX σ (σ, j), s₀.move (σ := σ) (hy (σ, j)).1 (bκ σ) (u σ (σ, j)) (null σ (σ, j)) (.of_le fun _ _ => ?_) fun i p _ => ?_⟩,
    fun σ j => have h := (s₀.ready (σ, j)).site; ⟨h.normed, h.nonneg, .of_eq fun i p m => (h.eq i p m).symm⟩, ?_, fun σ i => ?_,
    fun i => log (big (L i)), Q, fun i => 2 * Q i, fun σ j => x σ (σ, j), bQ, fun i => one_le_two.trans ((s₀.ready (true, 0)).two_le i), by bounded,
      fun a => (s₀.ready a).first, fun σ j => ⟨_, hX σ (σ, j), hx σ (σ, j)⟩, ?_⟩, S, hq, fun i p pr a b => mem pr (b.trans (le_trans (by grw [← exp_nat_mul, ← le_abs_self]; rfl) (lt i)))
    (mem_goodPrimes (vec (Classical.arbitrary I)).level_ne ((hD.1 i).trans_lt a))⟩
  · exact (abs_of_nonneg (div_nonneg (actual_nonneg _) zero_le_two)).trans_le (half_le_self (actual_nonneg _))
  · exact ⟨by simp [strip_flow, add_comm, mul_div_cancel₀], (abs_of_nonneg (strip_nonneg r p)).le⟩
  · obtain ⟨δ, nδ, h⟩ := apart (S := fun i => primes M q c (R i) (L i)) (T := fun i => badPrimes M q c (R i)) (bt true) (far · |>.2) fun i p pr le =>
      (em _).imp (mem pr (le.trans (lR i))) (mem_badPrimes (vec (Classical.arbitrary I)).level_ne pr)
    exact (wide_ge (.const C₁)).mono fun ω le j k => ⟨δ, nδ, fun i => by simpa only [zero, flow_zero, min_comm] using h k j i _ (le i)⟩
  · have := deg_combine_flow (A := A) (q := q) (fun j => (grade P _).smul_mem 2 ((hy (σ, j)).2 i)) (sq (t σ i))
    simp only [map_smul, smul_smul, mul_comm (κ _)] at this
    exact this ▸ hD.2.2 σ i
  filter_upwards [sit] with ω ⟨st, s⟩
  choose e he using fun σ (j : Bool × Slot n) => have h := s.ready (σ, j.2)
    (car (u σ j)).exists_evals h.fit_strip_polarisationPart h.normed_stump (.of_le_mul ((h.bω.add bQ).add (.const 1)) h.stump_le)
  have (σ) (j : Bool × Slot n) : ∃ o, Evals R 𝒮.good (fun i => zs (primes M q c (R i) (L i))) _
      (fun i => own (primes M q c (R i) (L i)) (ω i) (strip ρ (site n q t i (σ, j.2)))) o :=
    have h := s.ready (σ, j.2)
    have b : Number.IsBand 𝒮 ρ _ _ := ⟨h.site.normed, h.site.nonneg, .of_eq fun i p m => (h.site.eq i p m).symm⟩
    have k := h.site.normed.min (S.normed.const_mul h.bω)
    ((car (u σ j)).exists_evals (h.site.fits_of_abs_le_mul_tau k (.const 1) fun i p _ _ _ e =>
      (b.abs_own_eq_self (S := fun i => primes M q c (R i) (L i)) h.one_le i p).trans_le ((min_le_left ..).trans_eq (e.trans (one_mul _).symm))) k
      (b.under_own_zs h.bω h.one_le)).imp fun _ y => y.congr (fun _ => rfl) (fun i p m => congrArg (min · _) (h.site.eq i p m)) fun _ => rfl
  choose o ho using this
  refine ⟨st, fun σ j => o σ (σ, j), fun σ j => e σ (σ, j), fun σ j => ⟨(s.ready _).normed_stump, ⟨_, hX σ (σ, j), ho σ (σ, j)⟩, _, hX σ (σ, j), he σ (σ, j)⟩,
    (cauchy (C := C) pos fun w one => ?_).mono fun i h => h.trans (by grw [hD.2.1 i])⟩
  let a (σ) (j : Bool × Slot n) (i) : ℂ := if j.1 = σ then ε * (bif σ then 1 else w i) * coef q (eigen A q) j.2 else 0
  have le (σ j i) : ‖a σ j i‖ ≤ 1 / 2 := by
    have := single_le_sum (f := fun j : Slot n => ‖coef q (eigen A q) j‖) (by simp) (mem_univ j.2)
    simp only [a]; split_ifs
    · cases σ <;> simp only [cond, norm_mul, one, norm_one, Complex.norm_real, norm_of_nonneg pos.le] <;> nlinarith
    simp
  refine sign s (a := a) (κ := fun σ _ i => κ (t σ i)) (r := fun σ j i => e σ j i - o σ j i + x σ j i) (fun σ j => .of_le_const _ (le σ j)) (fun σ _ => bκ σ)
    (fun σ j i => ?_) (fun σ j => ⟨_, _, _, x σ j, u σ j, by simpa only [tilted] using u' σ j, null σ j, ho σ j, he σ j, by simpa only [tilted] using hx σ j, fun _ => rfl⟩) fun i => ?_
  · grw [← sq, norm_mul, le]; simp
  simp only [a, Fintype.sum_prod_type, Fintype.sum_bool, combine, smul_add, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, cond]
  module

end GaussianTensorProducts.WeilInequalityCycles
