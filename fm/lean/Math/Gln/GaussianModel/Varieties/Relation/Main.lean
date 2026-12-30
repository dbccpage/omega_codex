import Gln.GaussianModel.Varieties.Relation.JetLimit
import Gln.GaussianModel.Varieties.Relation.RelationVanishing
import Gln.GaussianModel.Varieties.Relation.BoundedGeneration

noncomputable section
namespace GaussianVarieties.Germs
open Filter Topology GaussianCohomology GaussianFoundations.Laurent Omega
open RamanujanBound (IsHard)
variable {S : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} [Fintype α] [DecidableEq α] {W : Problem S F α} {a₀ a b : ℕ}
  {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ}

variable (γ μ) in
def subDimensions (L : List (ℝ × ℕ)) ⦃α : Type⦄ [Fintype α] (W : Problem S F α) : ℝ := μ W - (L.map fun p => p.1 * γ.dim W fun _ => p.2).sum

theorem Test.test_subDimensions (t : γ.Test b μ) {L : List (ℝ × ℕ)} (h : ∀ p ∈ L, b ≤ p.2) : γ.Test b (γ.subDimensions μ L) := by
  induction L with
  | nil => convert t; funext; simp [Germs.subDimensions]
  | cons p L ih => convert (ih (by grind)).sub_dim p.1 (b := fun _ => p.2) (by simp [h p]); simp [Germs.subDimensions]; ring

theorem Built.pos {steps N W'} (h : γ.Built a₀ W steps N W') : 0 < N := by
  induction steps generalizing N W' with
  | nil => exact h.1.ge
  | cons _ _ ih => obtain ⟨_, _, _, rfl, b, -, -, -, _, _, m, -⟩ := h; exact mul_pos (ih b) (Nat.cast_pos.1 m.1)

theorem IsSmoothed.isOmega {s N W'} (h : γ.IsSmoothed a₀ W [s] N W') : γ.IsOmega W s N W' ∧ γ.RegularFrom a₀ W' := by
  obtain ⟨_, _, _, rfl, ⟨rfl, rfl⟩, -, -, -, o⟩ := h.built; exact ⟨by rwa [one_mul], h.1⟩

variable [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections]

theorem RegularFrom.tendsto_jets (h : γ.RegularFrom a₀ W) (l : a₀ + S.room ≤ a) (_ : 2 * S.room ≤ a) {μ grid C} (t : γ.IsTest (S := S) μ grid C)
    (high : ∀ b ∈ grid, ∀ k, (a + S.room : ℝ) ≤ b k) {N : ℝ → ℕ} {W' : ℝ → Problem S F α} (s : ∀ δ ∈ Set.Ioc 0 1, γ.IsSmoothed S.room W [(a, δ)] (N δ) (W' δ)) :
    letI ν {α : Type} [Fintype α] (W : Problem S F α) := limUnder atTop fun s => μ (W.part s)
    Tendsto (fun δ => (γ.dim W (fun _ => a) * ν (.shift a (∅ : Problem S F Unit)) - N δ * ν ((W' δ).shift a)) / S.jetRank δ) (𝓝[>] 0) (𝓝 (ν W)) := by
  rw [← Nat.cast_add] at high
  obtain ⟨ν, t, e⟩ := t.exists_test high
  replace e {α : Type} [Fintype α] {W : Problem S F α} (r : γ.RegularFrom (a + S.room) W) := e W fun b m => r.2 b (high b m)
  dsimp only; rw [e (h.mono (by omega)), e ((γ.regular_empty S).shift a)]
  exact (t.tendsto_jets h l fun δ d => (s δ d).isOmega).congr' (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun δ d => by dsimp only; rw [e ((s δ d).1.shift a)])

variable {K : Type} [Fintype K] {α : K → Type} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] {c : K → ℝ} {W : ∀ k, Problem S F (α k)}

variable (α) in
theorem Test.remove (t : γ.Test (a + b) μ) (le : S.room ≤ b) {L : List (ℝ × ℕ)} (high : ∀ p ∈ L, S.room ≤ p.2) : ∃ M : List (ℝ × ℕ), (∀ p ∈ M, a ≤ p.2) ∧
    ∀ {a₀} (c : K → ℝ) {W : ∀ k, Problem S F (α k)}, a₀ + S.room ≤ a → 2 * S.room ≤ a → (∀ k, γ.RegularFrom a₀ (W k)) →
      (∀ δ ∈ Set.Ioc 0 1, ∀ (N : K → ℕ) (Z : ∀ k, _), (∀ k, γ.IsSmoothed S.room (W k) [(a, δ)] (N k) (Z k)) →
        ∑ k, c k * N k * γ.subDimensions (fun _ _ W => μ (W.shift a)) L (Z k) = 0) → ∑ k, c k * γ.subDimensions μ M (W k) = 0 := by
  let M := L.map (Prod.map id (· + a))
  let x := γ.subDimensions μ M (.shift a (∅ : Problem S F Unit))
  refine ⟨(x / S.jetRank 0, a) :: M, by simp [M]; grind, fun c W l l' reg h => ?_⟩
  choose! N _ Z s using fun δ (d : δ ∈ Set.Ioc 0 1) k => (reg k).exists_smoothed (steps := [(a, δ)]) (by simp) l (by simpa [l'] using d)
  have lim := (tendsto_finsetSum .univ fun k _ => (((t.mono (b := a + S.room) (by omega)).test_subDimensions (L := M) (by simp [M]; grind)).tendsto_jets (reg k) l
    fun δ d => (s δ d k).isOmega).const_mul (c k)).congr' (f₂ := fun δ => (∑ k, c k * γ.dim (W k) fun _ => a) * x / S.jetRank δ) <|
      eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun δ d => by
    dsimp only; rw [← sub_zero (_ * x), ← h δ d _ _ (s δ d), Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show γ.subDimensions μ M ((Z δ k).shift a) = γ.subDimensions (fun _ _ W => μ (W.shift a)) L (Z δ k) from congrArg (_ - List.sum ·) ((List.map_map ..).trans
      (List.map_congr_left fun p m => by simp [(γ.shift_eq (Z δ k) (Z δ k) 0 (fun _ => p.2) S.divides_room (by simp [high p m]) a).1]))]; ring
  have rank : Tendsto S.jetRank (𝓝[>] 0) (𝓝 (S.jetRank 0)) := (continuous_finsetProd _ fun _ _ => by split_ifs <;> fun_prop : Continuous S.jetRank).continuousWithinAt
  have eq := tendsto_nhds_unique (lim.mul rank) (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun _ p => (div_mul_cancel₀ _ (S.jetRank_pos p).ne').symm))
  replace eq : ∑ k, c k * γ.subDimensions μ M (W k) = (∑ k, c k * γ.dim (W k) fun _ => a) * x / S.jetRank 0 := by
    by_cases z : S.jetRank 0 = 0; exacts [tendsto_nhds_unique lim (by simp [← eq, z]), (eq_div_iff z).2 eq]
  refine .trans ?_ (sub_eq_zero.2 eq)
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [Germs.subDimensions]; ring

theorem killed_of_block (cycle : ∀ k, γ.RegularFrom a₀ (W k)) (dims : ∀ᶠ a : ℕ in atTop, ∑ k, c k * γ.dim (W k) (fun _ => a) = 0)
    (h : AfterBlock fun steps => ∀ (N : K → ℕ) (W' : ∀ k, _), (∀ k, γ.IsSmoothed S.room (W k) steps (N k) (W' k)) → ∀ a ≥ 2 * S.room, ∀ δ ∈ Set.Ioc 0 1, ∀ (M : K → ℕ) (Z : ∀ k, _),
      (∀ k, γ.IsSmoothed S.room (W' k) [(a, δ)] (M k) (Z k)) → ∀ μ, γ.Test (S := S) (2 * S.room) μ → ∑ k, c k * N k * (M k * μ (Z k)) = 0) : ∃ b, γ.Killed c W b := by
  obtain ⟨a, h, ha⟩ := (h.and_eventually (eventually_ge_atTop S.room)).exists
  obtain ⟨l, h⟩ := h.exists
  obtain ⟨g, h, dims, hg⟩ := (h.and_eventually ((eventually_forall_ge_atTop.2 dims).and (eventually_ge_atTop (a₀ + 2 * S.room)))).exists
  have key (j : ℕ) : ∃ b ≥ S.room, ∀ μ, γ.Test (S := S) b μ → ∃ L : List (ℝ × ℕ), (∀ p ∈ L, a + a ≤ p.2) ∧ ∀ d (δ : List ℝ), δ.length + j = l → (∀ x ∈ d :: δ, 0 < x ∧ x ≤ 1) →
      ∀ (N : K → ℕ) (W' : ∀ k, _), (∀ k, γ.IsSmoothed S.room (W k) (δ.map (a + a, ·) ++ [(g, d)]) (N k) (W' k)) → ∑ k, c k * N k * γ.subDimensions μ L (W' k) = 0 := by
    induction j with
    | zero =>
      exact ⟨a + a + 2 * S.room, by omega, fun μ t => (t.remove α (L := []) (by omega) (by simp)).imp fun _ => And.imp_right fun k d δ len m N W' s =>
        k _ (by omega) (by omega) (s · |>.1) fun x i M Z o => by
          simpa [subDimensions, mul_assoc] using h d δ len m N W' s _ (by omega) x i M Z o _ (t.shift (by omega))⟩
    | succ j ih =>
      obtain ⟨b, le, ih⟩ := ih
      refine ⟨a + a + b, by omega, fun μ t => ?_⟩
      obtain ⟨L, high, ih⟩ := ih _ (t.shift le)
      exact (t.remove α le (L := L) (by grind)).imp fun _ => And.imp_right fun k d δ len m N W' s => k _ (by omega) (by omega) (s · |>.1) fun x i M Z o => by
        simpa [mul_assoc] using ih d (x :: δ) (by simp; omega) (by grind) _ Z fun k => (s k).trans (o k)
  obtain ⟨b, le, key⟩ := key l
  refine ⟨g + b, fun μ grid C t high => ?_⟩
  obtain ⟨ν, t, e⟩ := t.exists_test high
  obtain ⟨L, big, key⟩ := key _ (t.shift le)
  obtain ⟨M, big, last⟩ := t.remove α le (L := L) (by grind)
  rw [← last c (by omega) (by omega) cycle fun d i => key d [] (by simp) (by simpa using i)]
  simp only [fun k => e (W k) fun x m => ((cycle k).mono (b := g + b) (by omega)).2 x (high x m), subDimensions, mul_sub, Finset.sum_sub_distrib]
  refine (sub_eq_self.2 ?_).symm; clear last
  induction M with
  | nil => simp
  | cons p M ih => simp [mul_add, Finset.sum_add_distrib, ih (by grind), mul_left_comm _ p.1, ← Finset.mul_sum, dims _ (big p (by simp))]

theorem NullAfter.sum_eq_zero {steps} (h : γ.NullAfter c W steps) (gen : ∀ k, γ.Generated (W k) steps) (ne : steps ≠ []) {N M : K → ℕ} {W' Z : ∀ k, Problem S F (α k)}
    (s : ∀ k, γ.IsSmoothed S.room (W k) steps (N k) (W' k)) (high : 2 * S.room ≤ a) {δ} (d : δ ∈ Set.Ioc 0 1) (o : ∀ k, γ.IsSmoothed S.room (W' k) [(a, δ)] (M k) (Z k))
    (t : γ.Test (2 * S.room) μ) : ∑ k, c k * N k * (M k * μ (Z k)) = 0 :=
  Germs.sum_eq_zero (s · |>.1) (((h.balanced s).and (eventually_all.2 fun k => (s k).lipschitz (s k).built.pos (gen k))).mono fun _ h =>
    h.1.and (eventually_all.2 fun k => (h.2 k).and (tendsto_natCast_atTop_atTop.eventually ((s k).isKernel ne)))) t d high (o · |>.isOmega)

theorem Negligible.killed [AlgClosed R] (h : γ.Negligible c W) (cycle : ∀ k, γ.RegularFrom a₀ (W k)) (dims : ∀ᶠ a : ℕ in atTop, ∑ k, c k * γ.dim (W k) (fun _ => a) = 0) :
    ∃ b, γ.Killed c W b := killed_of_block cycle dims <| Frequently.mp h <| (eventually_all.2 (cycle · |>.generated)).mono fun _ gen h =>
  h.mp <| (eventually_all.2 gen).mono fun _ gen h => h.mp <| (eventually_all.2 gen).mono fun _ gen h d δ len m _ _ s _ high _ i _ _ o _ =>
    (h d δ len m).sum_eq_zero (gen · d δ len m) (by simp) s high i o

end GaussianVarieties.Germs
