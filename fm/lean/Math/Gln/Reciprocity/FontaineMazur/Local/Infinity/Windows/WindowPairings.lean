import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.IdealBoxes
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PlacesOverPrime

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

variable {I : Type} {S : Scale I} {A B C : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)]
  [∀ i, Finite (B i)] [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)] (β : I → G.points.Pairing) [∀ i, (β i).IsLocal]

theorem pair_le_of_arrow [S.Moderate A] {y : ∀ i, G.points.Point (B i)} {z : ∀ i, G.points.Point (C i)} (ι : ∀ i, A i →+ B i)
    (θ : ∀ i, B i →+ C i) (inj : ∀ i, Function.Injective ((θ i).comp (ι i))) (hy : S.IsCrudeSubgroup₂ (P := fun _ => G.points) y)
    (hz : S.IsCrudeSubgroup₂ (P := fun _ => G.points) z) (arrow : S.Arrow (P := fun _ => G.points) (fun i x => θ i x) y z) :
    S.Small fun i => (β i).pair (G.points.subgroupPointNoise (ι i).range) (y i) - (β i).pair (G.points.subgroupPointNoise ((θ i).comp (ι i)).range) (z i) := by
  refine Scale.small_of_elements (P := fun _ => G.points) β fun E => ?_
  have h₁ := hy.on ι
  have h₂ := hz.on fun i => (θ i).comp (ι i)
  rw [E.value_sub, sub_nonpos, ← E.dim_groupOn h₁ fun i => Function.Injective.of_comp (f := θ i) (inj i), ← E.dim_groupOn h₂ inj]
  refine E.dim_mono fun x mem => ?_
  rw [E.mem_groupOn] at mem ⊢
  rw [← E.map_map (f := ι) (g := θ) (fun i => (θ i).comp (ι i)) fun _ _ => rfl]
  exact arrow.map_mem θ mem

theorem noise_small_pair_lowInfoSubWhole_iff [S.Moderate A] [S.Moderate B] {y : ∀ i, G.points.Point (A i × B i)}
    (crude : S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => y i ∔ G.points.neg _) :
    (S.Small fun i => -(β i).pair (negFirstVariableNoise G _ _) (y i)) ↔
      ∀ (E : Elements S (P := fun _ => G.points) β) (x), E.pair x 0 ∈ E.group fun i => y i ∔ G.points.neg _ := by
  have sharp : S.IsSharp (P := fun _ => G.points) fun i => negFirstVariableNoise G (A i) (B i) := sharp_sum sharp_neg sharp_zero
  have := sharp.isCrudeSubgroup
  have key (E : Elements S (P := fun _ => G.points) β) : (E.value fun i => -(β i).pair (negFirstVariableNoise G _ _) (y i)) ≤ 0 ↔
      ∀ x, E.pair x 0 ∈ E.group fun i => y i ∔ G.points.neg _ := by
    have h := E.le_iff_dim_le (E.group fun i => negFirstVariableNoise G (A i) (B i)) (E.group fun i => y i ∔ G.points.neg _)
    rw [sharp.dim_inf, E.dim_group] at h
    have eq : (E.group fun i => negFirstVariableNoise G (A i) (B i)) = E.prod ⊤ ⊥ :=
      (E.group_sum (Z := fun i => G.points.neg (A i)) (W := fun _ => 0)).trans (by rw [E.group_neg, E.group_zero])
    simp only [eq, (β _).pair_coneAdd_neg, E.value_sub] at h
    rw [E.value_neg]
    refine Iff.trans (by constructor <;> intro <;> linarith) (h.symm.trans ?_)
    simp [SetLike.le_def, E.forall_pair]
  exact ⟨fun h E => (key E).1 (E.value_nonpos h), fun h => Scale.small_of_elements β fun E => (key E).2 (h E)⟩

theorem group_sup_eq_top [S.Moderate A] {y z : ∀ i, G.points.Point (A i)}
    (hy : S.IsSharp (P := fun _ => G.points) fun i => y i ∔ G.points.neg _)
    (hz : S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => z i ∔ G.points.neg _) (apart : S.Small fun i => (β i).pair (y i) (z i))
    (E : Elements S (P := fun _ => G.points) β) :
    (E.group fun i => y i ∔ G.points.neg _) ⊔ (E.group fun i => z i ∔ G.points.neg _) = ⊤ := by
  have := hy.isCrudeSubgroup
  have h := E.dim_sup_add_dim_inf (E.group fun i => y i ∔ G.points.neg _) (E.group fun i => z i ∔ G.points.neg _)
  rw [hy.dim_inf, E.dim_group, E.dim_group] at h
  simp only [(β _).pair_coneAdd_neg, (β _).coneAdd_neg_pair, G.points.mass_coneAdd, G.points.mass_neg, E.value_sub, E.value_add,
    E.value_neg] at h
  rw [← E.le_dim_iff, Elements.entropy]
  linarith [E.value_nonpos apart]

theorem moderate_of_bounded {n : I → ℕ} (h : S.Bounded fun i => n i) : S.Moderate fun i => Ball (n i) :=
  ⟨inferInstance, (h.const_mul (log 2)).mono fun i => by simp [mul_comm]⟩

theorem wide_spaced_low {n : ℕ} {l : ℝ} (nonneg : 0 ≤ l) (le : l ≤ n * log 2) (N R : ℕ) : Wide X l (spaced n N R) :=
  (wide_value nonneg le).add_right fun x => R * value N x

theorem group_ideal_add {n w R : I → ℕ} {a l l' : I → ℝ} (bounded : S.Bounded fun i => w i) (nw : ∀ i, n i ≤ w i) (ne : ∀ i, R i ≠ 0)
    (l0 : ∀ i, 0 ≤ l i) (l0' : ∀ i, 0 ≤ l' i) (le : ∀ i, l i + l' i ≤ n i * log 2)
    (blind : S.Small fun i => -(β i).pair (negFirstVariableNoise G _ _) (legs W (a i + l i) (l' i) (spaced (n i) (w i) (R i))))
    (apart : S.Small fun i => (β i).pair (legs W (a i) (l i) (value (w i))) (legs W (a i + l i) (l' i) (value (w i))))
    (E : Elements S (P := fun _ => G.points) β) {x}
    (mem : E.pair x 0 ∈ E.group fun i => ideal W (a i) (l i) (spaced (n i) (w i) (R i))) :
    E.pair x 0 ∈ E.group fun i => ideal W (a i) (l i + l' i) (spaced (n i) (w i) (R i)) := by
  have := moderate_of_bounded bounded
  have := moderate_of_bounded (bounded.mono fun i => Nat.cast_le.2 (nw i))
  have wide (i) : Wide X _ (spaced (n i) (w i) (R i)) := wide_spaced_low (add_nonneg (l0 i) (l0' i)) (le i) _ _
  have wideU (i) : Wide X _ (value (w i)) := wide_value (add_nonneg (l0 i) (l0' i)) ((le i).trans (by grw [nw i]))
  have part (a t : I → ℝ) (t0 : ∀ i, 0 ≤ t i) (le : ∀ i, t i ≤ l i + l' i) :
      (S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => ideal W (a i) (t i) (spaced (n i) (w i) (R i))) ∧
      (S.IsSharp (P := fun _ => G.points) fun i => ideal W (a i) (t i) (value (w i))) ∧
      ∀ y ∈ E.group fun i => ideal W (a i) (t i) (value (w i)),
        E.pair 0 y ∈ E.group fun i => ideal W (a i) (t i) (spaced (n i) (w i) (R i)) := by
    have h₁ (i) := (wide i).mono (t0 i) (le i)
    have h₂ (i) := (wideU i).mono (t0 i) (le i)
    refine ⟨(isSharp_ideal W h₁ (fun _ => carries_spaced ..) a).isCrudeSubgroup, isSharp_ideal W h₂ (fun _ => carries_value _) a, fun y mem => ?_⟩
    simpa using (arrow_ideal W (a := a) (θ := fun _ y => (0, y)) h₂ h₁ (fun _ => carries_spaced ..) (fun _ => le_rfl) (fun _ => le_rfl)
      fun i => ⟨R i, Nat.cast_ne_zero.2 (ne i), by simp [spaced, value]⟩).map_mem (fun _ => .inr _ _) mem
  obtain ⟨c₁, s₁, m₁⟩ := part a l l0 (by simpa)
  obtain ⟨c₂, s₂, m₂⟩ := part (fun i => a i + l i) l' l0' (by simpa)
  have all := (noise_small_pair_lowInfoSubWhole_iff β c₂).1 blind E
  rw [(isMeet_ideal W wide (fun _ => carries_spaced ..) l0 l0' a).group_eq E ((AddSubgroup.eq_top_iff' _).2 (E.forall_pair.2 fun x y => ?_))]
  · exact ⟨mem, all x⟩
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := AddSubgroup.mem_sup.1 ((group_sup_eq_top β s₁ s₂.isCrudeSubgroup apart E).ge (AddSubgroup.mem_top y))
  exact AddSubgroup.mem_sup.2 ⟨_, m₁ y₁ h₁, _, add_mem (m₂ y₂ h₂) (all x), by simp [E.pair_add_pair]⟩

end FontaineMazurTheory.Local.Infinity.Legs
