import Gln.GaussianModel.Foundations.Nullstellensatz.CavityMethod.Energy
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Limit

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Cavity
open Galois GaussianFoundations.Flag Finset Equiv Filter Topology MeasureTheory

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] {L : Lin} [Tensor L] {P : Spins} {α β δ r : ℝ} {N l : ℕ}

theorem Mass.entropy_nonpos {ρ : RankOneConstantFlag L} (h : Mass ρ) (m : ρ.mean = 1) : entropy ρ ≤ 0 := by
  obtain ⟨b, s⟩ := id h
  refine (integral_mono_ae (g := fun x => 1 - x) h.integrable ((integrable_const 1).sub ρ.integrable)
    (Eventually.mono s fun x m => Real.negMulLog_le_one_sub_self m.1)).trans ?_
  rw [integral_sub (integrable_const 1) ρ.integrable, ← mean, m]; simp

theorem mean_offDiag {A : Finset ℕ} (two : 2 ≤ #A) (c : ℝ) : β / (#A - 1) * ∑ _p ∈ A.offDiag, c = #A * (c * β) := by
  have p : (0 : ℝ) < #A - 1 := by linarith [show (2 : ℝ) ≤ #A from mod_cast two]
  rw [sum_const, offDiag_card, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; field_simp

theorem ordered_of_event {Z : ℕ → ℕ → ℕ → L.Sub Unit} {A : Finset ℕ} {X} (two : 2 ≤ #A) (β0 : 0 ≤ β) (δ0 : 0 ≤ δ)
    (h : ∀ j ∈ A.offDiag ×ˢ Ico 1 N, X ≤ Z j.1.1 j.1.2 j.2) (big : 1 < β * (#A * (α - δ) * rk X)) : Ordered β δ N Z (α * β) A := by
  have p : (0 : ℝ) < #A - 1 := by linarith [show (2 : ℝ) ≤ #A from mod_cast two]
  have pos : 0 < (ind X).mean := (mean_ind X).symm ▸ (rk_nonneg X).lt_of_ne fun e => by norm_num [← e] at big
  have m : Mass (ind X) := ⟨1, Shadow.lawSupportedIn_ind X⟩
  refine ⟨_, m.smul (inv_pos.2 pos).le, by rw [mean_smul _ (inv_pos.2 pos).le, inv_mul_cancel₀ pos.ne'], le_of_mul_le_mul_left ?_ pos⟩
  have e : 0 ≤ entropy (ind X) := integral_nonneg_of_ae (Eventually.mono (Shadow.lawSupportedIn_ind X) fun x m => Real.negMulLog_nonneg m.1 m.2)
  have c : ∀ p ∈ A.offDiag, cost δ N (Z p.1 p.2) (ind X).meanOn ⊤ ≤ δ * rk X := fun p a => mul_le_mul_of_nonneg_left (by
    obtain _ | N := N; · simp
    rw [sum_range_succ', sum_eq_zero fun k b => by simp [inf_eq_left.2 (h (p, k + 1) (by grind))]]; simp) δ0
  rw [Ψ, m.value_normal pos, ← Ψ, Ψ_eq, mean_ind]
  grw [sum_le_sum c, mean_offDiag two]
  linarith [Real.negMulLog_le_one_sub_self (rk_nonneg X), rk_nonneg X]

variable [∀ i, Complete (K i)] [∀ i, ComplementedLattice ((K i).Sub Unit)] (Λ : SitedUltraproduct 𝒰 K L) [Λ.Termwise]
  {Z : ∀ i, ℕ → ℕ → ℕ → (K i).Sub Unit} (z : ∀ i, Edges P (Z i))
include z

omit [∀ i, Complete (K i)] [∀ i, ComplementedLattice ((K i).Sub Unit)] [Λ.Termwise] in
theorem Splits.nearly {Y : ℕ → ℕ → ℕ → L.Sub Unit} {X X'} (h : Splits P Y l (Λ.lim X) (Λ.lim X')) (lim : ∀ v w k, v ≠ w → Λ.lim (Z · v w k) = Y v w k)
    (x : ∀ i, On (P.sites (.Iic l)) (X i)) (y : ∀ i, On (P.sites (.Iic l)) (X' i)) (N) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ i in 𝒰, NearlySplits P (Z i) N l η (X i) (X' i) := by
  have s {X : ∀ i, (K i).Sub Unit} {A} (h : ∀ i, On (P.sites A) (X i)) := supported_of_on (P.countable_sites _) h
  have a := ((((Λ.tendsto_rk (Families.inf _ (s x) (s y))).const_mul 2).add_const 1).sub (Λ.tendsto_rk (s x))).sub (Λ.tendsto_rk (s y))
  rw [sub_sub, ← rk_sup_add_inf, Λ.lim_inf (s x) (s y), h.isCompl.inf_eq_bot, h.isCompl.sup_eq_top] at a
  have b j (m : j ∈ (range (l + 3)).offDiag ×ˢ range N) : ∀ᶠ i in 𝒰, dist (Z i j.1.1 j.1.2 j.2) (split (X i) (X' i) (Z i j.1.1 j.1.2 j.2)) ≤ η := by
    have p := s fun i => (z i).on j.1.1 j.1.2 j.2
    have p₁ := Families.inf _ p (s x); have p₂ := Families.inf _ p (s y)
    refine (Λ.tendsto_dist p (Families.sup _ p₁ p₂)).eventually_le_const ?_
    rwa [Λ.lim_sup p₁ p₂, Λ.lim_inf p (s x), Λ.lim_inf p (s y), lim _ _ _ (by grind), ← split, split_le.antisymm (h.le ..), dist_self]
  filter_upwards [a.eventually_le_const (u := η) (by simpa), (eventually_all_finset _).2 b] with i a b using ⟨x i, y i, a, b⟩

theorem exists_law {Y : ℕ → ℕ → ℕ → L.Sub Unit} (lim : ∀ v w k, v ≠ w → Λ.lim (Z · v w k) = Y v w k) (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) {n : I → ℕ} {σ : ∀ i, RankOneConstantFlag (K i)}
    (two : ∀ i, 2 ≤ n i) (g : ∀ i, IsGibbs P β δ N (Z i) (Ioc 0 (n i)) (σ i)) (l : ℕ) : ∃ Pr, IsLaw P Y l Pr ∧
      ∀ {X : ∀ i, (K i).Sub Unit}, (∀ i, On (P.sites (.Iic l)) (X i)) → Tendsto (fun i => (σ i).meanOn (X i)) 𝒰 (𝓝 (Pr (Λ.lim X))) := by
  have s {X : ∀ i, (K i).Sub Unit} {A} (h : ∀ i, On (P.sites A) (X i)) := supported_of_on (P.countable_sites _) h
  have lip i {X X'} (x : On (P.sites (.Iic l)) X) (x' : On (P.sites (.Iic l)) X') := (g i).lipschitz (B := Iic l) le_rfl (P.on_compl x) (P.on_compl x')
  have rep {Y : L.Sub Unit} (o : On (P.sites (.Iic l)) Y) := (Λ.exists_lim_on_sites o).imp fun _ h => h.2
  have ex (Y : L.Sub Unit) (o : On (P.sites (.Iic l)) Y) : ∃ p, ∀ X : ∀ i, (K i).Sub Unit, (∀ i, On (P.sites (.Iic l)) (X i)) → Λ.lim X = Y →
      Tendsto (fun i => (σ i).meanOn (X i)) 𝒰 (𝓝 p) := by
    obtain ⟨Y, y, rfl⟩ := rep o
    obtain ⟨p, -, t⟩ := (isCompact_Icc (a := 0) (b := 1)).ultrafilter_le_nhds' (𝒰.map fun i => (σ i).meanOn (Y i))
      (univ_mem' (f := (𝒰 : Filter I)) fun i => ⟨(g i).mass.nonneg _, ((g i).mass.le_mean _).trans (g i).mean.le⟩)
    refine ⟨p, fun X x e => Tendsto.congr_dist t (squeeze_zero (fun _ => dist_nonneg) (fun i => abs_sub_le_iff.2
      ⟨lip i (y i) (x i), dist_comm (X i) _ ▸ lip i (x i) (y i)⟩) ?_)⟩
    simpa using ((Λ.lim_eq_iff (s y) (s x)).1 e.symm).const_mul _
  choose! Pr t using ex
  replace t {X : ∀ i, (K i).Sub Unit} (x : ∀ i, On (P.sites (.Iic l)) (X i)) := t _ (Λ.on_lim (s x) (.of_forall x)) X x rfl
  refine ⟨Pr, ⟨?_, ⟨Real.exp (4 * β * δ * N * #(Iic l)), fun X a => ?_⟩, fun a b => ?_, fun h => ?_, fun {D _ _} a b => ?_⟩, t⟩
  · simpa [(g _).mean, eq_comm] using t fun _ => Class.top _
  · obtain ⟨X, x, rfl⟩ := rep a
    exact ⟨ge_of_tendsto' (t x) fun i => (g i).mass.nonneg _, le_of_tendsto_of_tendsto' (t x) ((Λ.tendsto_rk (s x)).const_mul _) fun i => by
      simpa [GaussianFoundations.dist_eq_rk] using lip i (x i) (Class.bot _)⟩
  · obtain ⟨X, x, rfl⟩ := rep a; obtain ⟨Y, y, rfl⟩ := rep b
    rw [← Λ.lim_sup (s x) (s y), ← Λ.lim_inf (s x) (s y)]
    exact le_of_tendsto_of_tendsto' ((t x).add (t y)) ((t fun i => Class.sup _ (x i) (y i)).add (t fun i => Class.inf _ (x i) (y i))) fun _ => supermodular ..
  · obtain ⟨X, x, rfl⟩ := rep h.left; obtain ⟨X', y, rfl⟩ := rep h.right
    refine le_of_forall_pos_le_add fun ε ε0 => ge_of_tendsto (((t x).add (t y)).add_const ε) ?_
    obtain ⟨η, η0, k⟩ := exists_tolerance β0 δ0 N l ε0
    exact (h.nearly Λ z lim x y N η0).mono fun i h => by linarith [(k (z i) (by simpa using two i) (g i) h).1]
  · obtain ⟨X, p, x, rfl⟩ := Λ.exists_lim_on_sites a; obtain ⟨Y, q, y, rfl⟩ := Λ.exists_lim_on_sites b
    have x' i := On.mono (x i) Set.inter_subset_left; have y' i := On.mono (y i) Set.inter_subset_left
    rw [← Λ.lim_inf p q]
    exact tendsto_nhds_unique ((t fun i => Class.inf _ (P.on_mono (x' i)) (y' i)).congr fun i => meanOn_indep (g i).mass fun t =>
      (P.indep (x' i) ((g i).on t)).inf_right (On.indep (x i) (y i) (by grind))) ((Λ.tendsto_rk p).mul (t y'))

variable [Complete L] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {M : MatrixGroup G} {y : ℕ → Label L G} {A : Finset G} (d : Dials P y) (c : Choices M y α N l A r)
  (lim : ∀ v w k, v ≠ w → Λ.lim (Z · v w k) = near M y (α ^ 2) v w k)
include d c lim

theorem eventually_add_spin (β0 : 0 < β) (gap : (price M + 1) * α ^ 2 ≤ α) (big : 2 < β * ((α - (price M + 1) * α ^ 2) * (r * (5 * #A : ℝ)⁻¹))) :
    ∀ᶠ i in 𝒰, ∀ n ≥ 4 * l * N + 2 * l, Ordered β (α ^ 2) N (Z i) (α * β) (Ioc 0 n) → Ordered β (α ^ 2) N (Z i) (α * β) (Iic n) := by
  suffices h : ∀ n : I → ℕ, (∀ i, 4 * l * N + 2 * l ≤ n i) → (∀ᶠ i in 𝒰, Ordered β (α ^ 2) N (Z i) (α * β) (Ioc 0 (n i))) →
      ∀ᶠ i in 𝒰, Ordered β (α ^ 2) N (Z i) (α * β) (Iic (n i)) by
    by_contra k
    rw [← Ultrafilter.eventually_not] at k; simp only [not_forall, exists_prop] at k
    obtain ⟨n, k⟩ := k.choice
    obtain ⟨i, a, b⟩ := ((h (fun i => max (n i) _) (fun _ => le_max_right ..) (k.mono fun i k => by simpa [k.1] using k.2.1)).and k).exists
    exact b.2.2 (by simpa [b.1] using a)
  intro n large ord
  have l2 := c.two
  have two i : 2 ≤ n i := by grind
  choose σ g using fun i => (z i).exists_gibbs (A := Ioc 0 (n i)) β0.le (sq_nonneg α) N (by simpa using two i)
  obtain ⟨Pr, law, t⟩ := exists_law Λ z lim β0.le (sq_nonneg α) two g (2 * l)
  have tc {X : ∀ i, (K i).Sub Unit} (x : ∀ i, On (P.sites (.Iic (2 * l))) (X i)) v w (h : v ≠ w ∧ v ≤ 2 * l ∧ w ≤ 2 * l) :
      Tendsto (fun i => cost (α ^ 2) N (Z i v w) (σ i).meanOn (X i)) 𝒰 (𝓝 (cost (α ^ 2) N (near M y (α ^ 2) v w) Pr (Λ.lim X))) :=
    (tendsto_finsetSum _ fun k _ => (t x).sub (by
      rw [← lim v w k h.1, ← Λ.lim_inf ⟨_, by simp, x⟩ ⟨_, by simp, fun i => (z i).on v w k⟩]
      exact t fun i => Class.inf _ (x i) (P.on_mono ((z i).on ..)))).const_mul _
  have same i : ∀ p ∈ (Ioc 0 (n i)).offDiag, cost (α ^ 2) N (Z i p.1 p.2) (σ i).meanOn ⊤ = cost (α ^ 2) N (Z i 1 2) (σ i).meanOn ⊤ := fun p m => by
    obtain ⟨π, a, b, f⟩ := exists_perm_pair (by simp : 1 ≠ 2) (mem_offDiag.1 m).2.2
    rw [← a, ← b]; exact (g i).cost (z i) (by grind) (by simp) 1 2
  have top := tc fun _ => Class.top _
  rw [Λ.lim_top] at top
  obtain ⟨X, X', s, likely, p, m, cheap⟩ := law.exists_event d c
    (ge_of_tendsto' (top 1 2 (by omega)) fun i => mul_nonneg (sq_nonneg α) (sum_nonneg fun _ _ => sub_nonneg.2 ((g i).mass.mono le_top)))
    (le_of_tendsto (top 1 2 (by omega)) (ord.mono fun i h => by
      replace h := h.le (g i)
      rw [Ψ_eq, sum_congr rfl (same i), mean_offDiag (by simpa using two i)] at h
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_left (by linarith [(g i).mass.entropy_nonpos (g i).mean])
        (Nat.cast_pos.2 (by simp; grind) : (0 : ℝ) < #(Ioc 0 (n i)))) β0))
    fun p m => tendsto_nhds_unique ((top _ _ (by grind)).congr fun i => same i p (by grind)) (top 1 2 (by omega))
  obtain ⟨X, -, x, rfl⟩ := Λ.exists_lim_on_sites s.left; obtain ⟨X', -, x', rfl⟩ := Λ.exists_lim_on_sites s.right
  have o i : On (P.sites (.Iic (2 * l))) (X i) := P.on_mono (x i)
  obtain ⟨η, η0, k⟩ := exists_tolerance β0.le (sq_nonneg α) N l one_pos
  replace gap := sub_nonneg.2 gap
  grw [likely] at big
  filter_upwards [ord, s.nearly Λ z lim x x' N η0, (t o).eventually_const_lt (pos_of_mul_pos_right (pos_of_mul_pos_right (two_pos.trans big) β0.le) gap),
    (((((tc o p.1 0 (by grind)).add (tc o 0 p.2 (by grind))).sub (tc o p.1 p.2 (by grind))).const_mul β).const_add 2).eventually_lt
      ((t o).const_mul (α * β - β * α ^ 2)) (by linear_combination big + β * cheap)] with i ord s pos small
  obtain ⟨-, τ, cut, cond⟩ := k (z i) (by simpa using two i) (g i) s
  exact (g i).add_spin (z i) β0.le (sq_nonneg α) ord (x i) (by grind) (by grind) cut cond pos small

theorem eventually_ordered (gap : (price M + 1) * α ^ 2 < α) :
    ∀ᶠ β in atTop, ∀ᶠ i in 𝒰, ∀ n ≥ 4 * l * N + 2 * l, Ordered β (α ^ 2) N (Z i) (α * β) (range n) := by
  have l2 := c.two; have r0 := c.r_pos; have α0 := c.pos
  have a0 : A.Nonempty := (c.net 1).imp fun _ h => h.1
  have g0 := sub_pos.2 gap
  have g1 : 0 < α - α ^ 2 := by linarith [show 0 ≤ price M * α ^ 2 by unfold price; positivity]
  let X i := ((range (4 * l * N + 2 * l)).offDiag ×ˢ Ico 1 N).inf fun j => Z i j.1.1 j.1.2 j.2
  have s v w k : Families.supported K (Z · v w k) := ⟨_, by simp, fun i => (z i).on v w k⟩
  have x0 : 0 < rk (Λ.lim X) := by
    refine (rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 (ne_bot_of_le_ne_bot (d.parallel (V := {g | ‖M g - 1‖ ^ 2 < α ^ 2})
      ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp [α0])) (measurableSet_lt (by fun_prop) (by fun_prop)) (4 * l * N + 2 * l)) ?_))
    rw [Λ.lim_finsetInf fun _ _ => s ..]
    refine Finset.le_inf fun j m => (Finset.inf_le (mem_product.1 m).1).trans ?_
    rw [lim _ _ _ (by grind)]
    exact Label.mono _ (measurableSet_le (by fun_prop) (by fun_prop)) fun g h =>
      (le_of_lt (α := ℝ) h).trans (le_mul_of_one_le_left (sq_nonneg α) (mod_cast by grind))
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.atTop_mul_const (by positivity : 0 < (α - (price M + 1) * α ^ 2) * (r * (5 * #A : ℝ)⁻¹))).eventually_gt_atTop 2,
    (tendsto_id.atTop_mul_const (by rw [card_range]; positivity : 0 < #(range (4 * l * N + 2 * l)) * (α - α ^ 2) * rk (Λ.lim X))).eventually_gt_atTop 1] with β β0 b₁ b₂
  filter_upwards [eventually_add_spin Λ z d c lim β0 gap.le b₁,
    (((Λ.tendsto_rk (X := X) (Families.finsetInf _ fun _ _ => s ..)).const_mul _).const_mul β).eventually_const_lt b₂] with i step base n le
  induction n, le using Nat.le_induction with
  | base => exact ordered_of_event (by simp; omega) β0.le (sq_nonneg α) (fun _ => Finset.inf_le) base
  | succ n le h => exact (step n le (h.of_card (z i) (by simp))).of_card (z i) (by simp)

end GaussianFoundations.Nullstellensatz.Cavity
