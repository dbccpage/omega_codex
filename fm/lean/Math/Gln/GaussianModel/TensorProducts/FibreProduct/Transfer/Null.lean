import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.SiuInequality

noncomputable section
namespace GaussianTensorProducts.Product.Transfer
open Grand Grand.Toric Grand.Place FormsAsCovers.Graph Filter Topology
open Chow (of map)

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {a d : ℕ} {f : E →+ E'} {Z : Numbers E (a + 1)} {Y : Numbers E' (d + 1)} {φ : ℕ → E}
  {D Q : Val E → ℝ} {Q' : Val E' → ℝ} {S : Set (Val E)} {S' : Set (Val E')}

def partialSum (φ : ℕ → E) (k : ℕ) (G : Val E) : ℝ := ∑ i ∈ .range k, |G (φ i)|

theorem isPolytope_partialSum (φ : ℕ → E) (k) : IsPolytope (partialSum φ k) := .fun_sum fun _ _ => isPolytope_abs _

theorem exists_top_le (j : IsMajorant Z a Q φ) {X} (h : IsFree X) : ∃ K, ∀ k, top Z (of (partialSum φ k) + X) ≤ K := by
  obtain ⟨⟨q, N, s, b⟩, X, x, x0, rfl⟩ := j, h
  obtain ⟨K, -, bound⟩ := Below.exists_bound Z a (q.add x) (∑' i, |N i| + 1)
  refine ⟨(∑' i, |N i| + 1) * K, fun k => ?_⟩
  have sum : Below Z a Q (partialSum φ k) (∑ i ∈ .range k, |N i|) := by
    induction k with
    | zero => exact .zero
    | succ k ih => unfold partialSum; simp only [Finset.sum_range_succ]; exact ih.add ((b k).mono q (le_abs_self _))
  have p := isPolytope_partialSum φ k
  have p0 : 0 ≤ partialSum φ k := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have : Below Z a (Q + X) (partialSum φ k + X) (∑' i, |N i| + 1) := ⟨(p.add x).toric, fun h => by
    have le := (sum.mono q (s.abs.sum_le_tsum _ fun _ _ => abs_nonneg _)).le h
    have n := pow_mem (of_mem_nef h) a
    rw [posPart_eq_self.2 p0] at le
    rw [posPart_eq_self.2 (add_nonneg p0 x0), Chow.of_add p.toric x.toric, Chow.of_add q.toric x.toric]
    simp only [add_mul, map_add]
    linarith [num_nonneg' Z q n, mul_nonneg (tsum_nonneg (L := .unconditional _) fun i => abs_nonneg (N i)) (num_nonneg' Z x n)]⟩
  rw [top, pow_succ', ← Chow.of_add p.toric x.toric]
  exact bound (p.add x) this this (by positivity) (.refl (pow_mem (of_mem_nef (p.add x)) a))

theorem exists_tail (j : IsMajorant Z a Q φ) (lives : LivesOn Z S) (t : IsToric D) (le : ∀ G ∈ S, ∀ u, HasSum (fun i => |G (φ i)|) u → D G ≤ u) :
    ∃ M : ℕ → ℝ, 0 ≤ M ∧ Tendsto M atTop (𝓝 0) ∧ ∀ k H, IsFree H → Z.num (of (D - partialSum φ k)⁺ * H ^ a) ≤ M k * Z.num (of Q * H ^ a) := by
  obtain ⟨q, N, s, b⟩ := j
  refine ⟨fun k => ∑' i, |N (i + k)|, fun _ => tsum_nonneg fun _ => abs_nonneg _, tendsto_sum_nat_add (|N ·|), ?_⟩
  rintro k _ ⟨H, h, -, rfl⟩
  refine le_of_forall_gt fun M lt => (lives.eventually_lt (D := fun _ => (D - partialSum φ k)⁺) (T := fun i G => |G (φ (i + k))|)
    (fun _ => (t.sub (isPolytope_partialSum φ k).toric).posPart) antitone_const (fun _ => (isPolytope_abs _).toric) (fun _ _ => abs_nonneg _)
    (pow_mem (of_mem_nef h) a) (fun i => ?_) (((summable_nat_add_iff k).2 s.abs).hasSum.mul_right _) (fun G m u e v l => ⟨0, ?_⟩) lt).exists.choose_spec
  · have := ((b (i + k)).mono q (le_abs_self _)).le h
    rwa [(posPart_eq_self (a := fun G : Val E => |G (φ (i + k))|)).2 fun _ => abs_nonneg _] at this
  exact (max_le (sub_le_iff_le_add.2 (le G m _ ((hasSum_nat_add_iff k).1 e))) (e.nonneg fun _ => abs_nonneg _)).trans l.le

variable [Module ℚ E] (s : SiuInequalityTransfer Z Y f) (big : ∃ A, IsFree A ∧ 0 < top Z A) (lives : LivesOn Z S) (j : IsMajorant Z a Q φ) (j' : IsMajorant Y d Q' (f ∘ φ))

include s big lives j j' in
theorem SiuInequalityTransfer.tendsto (t : IsToric D) (le : ∀ G ∈ S, ∀ u, HasSum (fun i => |G (φ i)|) u → D G ≤ u) {X} (hX : IsFree X) {η : ℝ} (η0 : 0 < η) :
    ∃ k, Y.num (map f (of (D - partialSum φ k)⁺) * X ^ d) ≤ η := by
  obtain ⟨M, M0, lim, tail⟩ := exists_tail j lives t le
  obtain ⟨⟨A, hA, big⟩, P', P, p', p, rfl⟩ := big, t
  have u := isPolytope_partialSum φ
  have hB := free_of (p.sup p')
  have hQ := free_of j.polytope
  obtain ⟨K, bound⟩ := exists_top_le j' (X := map f (of (P ⊔ P') + A + A) + X) (by free)
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt η0 ((1 + (d + 1) * 2 ^ d) * K)
  obtain ⟨δ, δ0, δ1⟩ := exists_pos_rat_lt (lt_min ε0 one_pos)
  obtain ⟨θ, θ0, s⟩ := s ε ε0
  obtain ⟨K', bound'⟩ := exists_top_le j (X := of (P ⊔ P') + (δ : ℝ) • A + of Q) (by free)
  obtain ⟨k, late⟩ := ((lim.mul_const ((a + 1) * 2 ^ a * K')).eventually_lt_const (u := θ * top Z ((δ : ℝ) • A)) (by rw [zero_mul, top_smul]; positivity)).exists
  refine ⟨k, ?_⟩
  obtain ⟨x, y, h, up, e⟩ : ∃ x y, NestedPolytopeClasses x y ∧ NestedPolytopeClasses y (of (partialSum φ k) + of (P ⊔ P')) ∧ y - x = of (P' - P - partialSum φ k)⁺ := by
    have lo := (u k).add p
    refine ⟨_, _, ⟨_, _, lo, lo.sup p', le_sup_left, rfl, rfl⟩, ⟨_, _, lo.sup p', (u k).add (p.sup p'), ?_, rfl, Chow.of_add (u k).toric (p.sup p').toric⟩, ?_⟩
    · exact sup_le (by simp) (le_add_of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) le_sup_right)
    rw [← Chow.of_sub (lo.sup p').toric lo.toric, sup_sub, sub_self, sup_comm, sub_sub, add_comm]; rfl
  replace bound : top Y (map f (of (partialSum φ k)) + _) ≤ K := Chow.map_of f (u k).toric ▸ bound k
  have hw := up.right
  have hδ := hA.rat δ0
  replace s := s h hδ (sub_lt_iff_lt_add'.1 <| ((h.add hδ.le).top_sub_le_mul (up.add hδ.le) hQ Z (M0 k) (by simpa [e] using tail k)).trans_lt <|
    late.trans_le' (by have : 0 ≤ M k := M0 k; grw [← bound' k]; exact le_of_eq (by congr 3; ring))) hX
  have below : NestedPolytopeClasses ((δ : ℝ) • A) A := by simpa [sub_smul] using hδ.le_add (hA.rat (t := 1 - δ) (sub_pos.2 (mod_cast (lt_min_iff.1 δ1).2)))
  have step := (((h.left.le_add hδ).map f).add hX.le).top_sub_le_mul (((h.left.add hδ).map f).add hX).le (hA.map f) Y (M := δ) (by positivity) (by simp)
  have one : top Y (map f A + (map f (x + (δ : ℝ) • A) + X)) ≤ K := by
    refine (((hA.map f).le.add (((h.add below).map f).add hX.le)).top_le Y).trans ((((hA.map f).le.add (((up.add hA.le).map f).add hX.le)).top_le Y).trans ?_)
    convert bound using 2; simp only [map_add]; ring
  have two : top Y (map f y + X) ≤ K := by
    refine (((up.map f).add (hX.le_add ((hA.add hA).map f))).top_le Y).trans ?_
    convert bound using 2; simp only [map_add]; ring
  have K0 := (((h.right.map f).add hX).top_nonneg Y).trans two
  grw [one] at step
  nth_grw 2 [(lt_min_iff.1 δ1).1] at step
  rw [← e, map_sub]
  linear_combination (h.map f).le_top_sub Y hX + s + step + ε * two + small.le

omit [Module ℚ E] in
theorem livesOn_inter (h : LivesOn Z S) {ι : Type*} [Countable ι] {T : ι → ℕ → Val E → ℝ} (t : ∀ i k, IsToric (T i k)) (pos : 0 ≤ T)
    (null : ∀ i H, IsFree H → ∀ η > 0, ∃ k, Z.num (of (T i k) * H ^ a) ≤ η) : LivesOn Z {G ∈ S | ∀ i, ∀ η > 0, ∃ k, T i k G < η} := by
  cases isEmpty_or_nonempty ι
  · simpa using h
  obtain ⟨e, onto⟩ := exists_surjective_nat ι
  refine .of_prod rfl fun D toric z anti lim Δ p => tendsto_order.2
    ⟨fun _ l => .of_forall fun k => l.trans_le (Z.nonneg (z k) p), fun η η0 => ?_⟩
  have hH := free_of (.sum (s := .univ) fun i _ => p i)
  choose k small using fun n : ℕ => null (e n.unpair.1) _ hH (η / 2 / 2 / 2 ^ n) (by positivity)
  refine (h.eventually_lt toric anti (fun _ => t _ _) (fun _ => pos _ _) (pow_mem hH.nef a) small (hasSum_geometric_two' _) (fun G m u s v l => ?_)
    (half_lt_self η0)).mono fun k => ((under_sum p).le Z (z k)).trans_lt
  refine ((lim G ⟨m, onto.forall.2 fun i ε ε0 => ?_⟩).eventually_le_const ((s.nonneg fun _ => pos _ _ _).trans_lt l)).exists
  obtain ⟨n, l⟩ := (s.summable.tendsto_atTop_zero.eventually_lt_const ε0).exists_forall_of_atTop
  exact ⟨k (i.pair n), by simpa using l _ (Nat.right_le_pair i n)⟩

include s big lives j j' in
theorem SiuInequalityTransfer.livesOn (h : LivesOn Y S') {T : Set ((Val E → ℝ) × ℝ)} (count : T.Countable)
    (le : ∀ x ∈ T, IsToric x.1 ∧ 0 < x.2 ∧ ∀ G ∈ S, ∀ u, HasSum (fun i => |G (φ i)|) u → x.1 G ≤ x.2 * u) :
    LivesOn Y {G ∈ S' | ∃ u, HasSum (fun i => |G.comp f (φ i)|) u ∧ ∀ x ∈ T, x.1 (G.comp f) ≤ x.2 * u} := by
  have := count.to_subtype
  have toric (x : T) (t : ℚ) (k) := (((le x x.2).1.ratCast_smul t⁻¹).sub (isPolytope_partialSum φ k).toric).posPart
  refine (livesOn_inter (h.summable j' rfl) (ι := Σ x : T, {t : ℚ // x.1.2 < t}) (fun i k => (toric i.1 i.2 k).comp f) (fun _ _ _ => le_max_right ..) ?_).mono ?_
  · rintro ⟨x, t, lt⟩ H hH η η0
    obtain ⟨a, pos, le⟩ := le x x.2
    refine (s.tendsto big lives j j' (a.ratCast_smul t⁻¹) (fun G m u e => ?_) hH η0).imp fun k l => by rwa [Chow.map_of f (toric x t k)] at l
    rw [Pi.smul_apply, smul_eq_mul, Rat.cast_inv, inv_mul_le_iff₀ (pos.trans lt)]
    exact (le G m u e).trans (mul_le_mul_of_nonneg_right lt.le (e.nonneg fun _ => abs_nonneg _))
  rintro G ⟨⟨m, -, u, e⟩, null⟩
  refine ⟨m, u, e, fun x mem => ge_of_tendsto (x := 𝓝[>] x.2) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const u) (eventually_mem_nhdsWithin.mono fun v (lt : _ < v) => ?_)⟩
  obtain ⟨t, lo, hi⟩ := exists_rat_btwn lt
  refine le_trans ((inv_mul_le_iff₀ ((le x mem).2.1.trans lo)).1 (le_of_forall_pos_le_add fun η η0 => ?_)) (mul_le_mul_of_nonneg_right hi.le (e.nonneg fun _ => abs_nonneg _))
  obtain ⟨k, l⟩ := null ⟨⟨x, mem⟩, t, lo⟩ η η0
  replace l : ((t⁻¹ : ℚ) : ℝ) * x.1 (G.comp f) - partialSum φ k (G.comp f) < η := (le_max_left ..).trans_lt l
  have : partialSum φ k (G.comp f) ≤ u := sum_le_hasSum _ (fun _ _ => abs_nonneg _) e
  push_cast at l; linarith

end GaussianTensorProducts.Product.Transfer
