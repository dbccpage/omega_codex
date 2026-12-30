import Gln.GaussianModel.Foundations.Laurent.Clifford.LocalEstimates

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie Mean
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] {j : Irrep G → ℂ}

noncomputable def Rule.const : Rule j := ⟨0, default, 0, by simp⟩

noncomputable def Rule.half : Rule j := ⟨2⁻¹, default, 0, fun a _ s => by simp; linarith⟩

theorem exists_small (ρ : Irrep G) (l : Mat ρ →ₗ[ℝ] ℝ) : ∃ t > (0 : ℝ), ∀ (a : ℝ) g, |a| ≤ 1 / 4 → |0 * a + (t • l) (minus j ρ a g)| < 1 / 4 := by
  obtain ⟨C, c, h⟩ := tilt_le (A := Mat ρ) (-j ρ)
  obtain ⟨t, p, k⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / 4 by simp) (‖l.toContinuousLinearMap‖ * (C * (1 / 4) + 2))
  refine ⟨t, p, fun a g s => lt_of_le_of_lt ?_ k⟩
  have b := (norm_star _).trans_le (norm_sub_one_le ρ g)
  rw [zero_mul, zero_add, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos p, mul_comm]
  exact mul_le_mul_of_nonneg_right (l.toContinuousLinearMap.le_opNorm_of_le ((h a _ s b).trans (by gcongr))) p.le

def OccursInfinitelyOften (k : ℕ → ℕ) (r : ℕ → Rule j) (q : Rule j) : Prop := ∀ i N, ∃ m ≥ N, k m = i ∧ r m = q

theorem exists_recurs {s : Set (Rule j)} (c : s.Countable) : ∃ k r, (∀ i, k i ≤ i) ∧ ∀ q ∈ s, OccursInfinitelyOften k r q := by
  have : Nonempty (Rule j) := ⟨.const⟩
  obtain ⟨f, h⟩ := Set.countable_iff_exists_subset_range.1 c
  refine ⟨fun i => i.unpair.1, fun i => f i.unpair.2.unpair.1, Nat.unpair_left_le, fun q m i N => ?_⟩
  obtain ⟨t, rfl⟩ := h m
  exact ⟨i.pair (t.pair N), (Nat.right_le_pair ..).trans (Nat.right_le_pair ..), by simp⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

structure Full (k : ℕ → ℕ) (r : ℕ → Rule j) {Ω : Type} (M : Mean Ω) (a : ℕ → Ω → ℝ) (ℓ : ℕ → Ω → G) : Prop extends Law k r M a ℓ where
  centre : Subgroup.center G = ⊥
  const : OccursInfinitelyOften k r .const
  half : OccursInfinitelyOften k r .half
  spans (X : Alg G) : (∀ q, OccursInfinitelyOften k r q → q.form (diff q.rep.hom X) = 0) → X = 0

theorem exists_full (z : Subgroup.center G = ⊥) (t : Towers G j) :
    ∃ (k : _) (r : ℕ → Rule j) (Ω : Type) (M : Mean Ω) (a ℓ : _), Full k r M a ℓ := by
  obtain ⟨s, c, e⟩ := TopologicalSpace.isOpen_iUnion_countable (fun q : Rule j => {X : Alg G | q.form (diff q.rep.hom X) ≠ 0}) fun q =>
    isOpen_ne_fun (q.form.continuous_of_finiteDimensional.comp (diff _).continuous) continuous_const
  obtain ⟨k, r, l, h⟩ := exists_recurs ((c.insert .const).insert .half)
  obtain ⟨Ω, M, a, ℓ, w⟩ := exists_law k r t l
  refine ⟨k, r, Ω, M, a, ℓ, w, z, h _ (by simp), h _ (by simp), fun X n => eq_zero_of_diff fun ρ =>
    (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun l => by_contra fun x => ?_⟩
  obtain ⟨t, p, b⟩ := exists_small (j := j) ρ l
  obtain ⟨q, m, y⟩ := Set.mem_iUnion₂.1 ((Set.ext_iff.1 e X).2 (Set.mem_iUnion.2 ⟨⟨0, ρ, t • l, b⟩, mul_ne_zero p.ne' x⟩))
  exact y (n q (h q (by simp [m])))

namespace Full
variable {k : ℕ → ℕ} {r : ℕ → Rule j} {Ω : Type} {M : Mean Ω} {a : ℕ → Ω → ℝ} {ℓ : ℕ → Ω → G} (F : Full k r M a ℓ) {i l : ℕ}
include F

theorem walk (ρ) (d : HasSecondFourthMomentBounds M (a i)) : Walk M (trace ρ) (j ρ) (a i) fun x => ρ.hom (ℓ i x) - 1 where
  small := F.small i
  mean := F.mean i
  momentBounds := d
  unitary x := by simp [mul_sub, sub_mul, ρ.star_eq, ← map_mul]; abel
  bounded x := norm_sub_one_le ..
  traceless := (traceless F.centre ρ).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩
  harmonic := F.harmonic ρ i

theorem exists_half (d : HasSecondFourthMomentBounds M (a i)) (N) : ∃ m > N, HasSecondFourthMomentBounds M (a m) ∧ ∀ x, a m x = 2⁻¹ * a i x := by
  obtain ⟨m, l, rfl, e⟩ := F.half i N
  have h (x) : a (m + 1) x = 2⁻¹ * a (k m) x := by rw [F.succ, e]; exact add_zero _
  exact ⟨m + 1, by omega, d.of_le d 4⁻¹ fun x => by simp [h]; linarith, h⟩

theorem product (ρ) (d : HasSecondFourthMomentBounds M (a l)) (lt : l < i) : M.Zero fun x => minus j ρ (a i x) (ℓ i x) * plus j ρ (a l x) (ℓ l x) := by
  obtain ⟨m, le, -, e⟩ := F.const 0 l
  have h : a (m + 1) = 0 := funext fun x => by rw [F.succ, e]; exact (add_zero _).trans (zero_mul _)
  have z := Zero.mul_left ((F.walk (i := m + 1) ρ (d.of_le d 0 (by simp [h]))).const h) (F.walk ρ d).two_plus
  exact (((F.pair ρ lt).sub (F.harmonic ρ i)).sub (((F.pair ρ (Nat.lt_add_one_of_le le)).sub (F.harmonic ρ (m + 1))).sub z)).congr fun x => by
    unfold minus plus; abel

theorem near_half (ρ : Irrep G) (c : HasSecondFourthMomentBounds M (a i)) (d : HasSecondFourthMomentBounds M (a l)) (lt : l < i) (e : ∀ x, a i x = 2⁻¹ * a l x) :
    M.null.NormSqMem fun x => ρ.hom (ℓ i x) - 1 - (2⁻¹ : ℝ) • (ρ.hom (ℓ l x) - 1) :=
  (F.walk ρ c).half (F.walk ρ d) e ((F.walk ρ c).covariance (F.walk ρ d) (F.product ρ d lt))

theorem no_jump (ρ : Irrep G) (d : HasSecondFourthMomentBounds M (a i)) : HasSecondFourthMomentBounds M fun x => ρ.hom (ℓ i x) - 1 :=
  have ⟨_, l, c, e⟩ := F.exists_half d i
  (F.walk ρ c).no_jump (F.walk ρ d) (F.near_half ρ c d l e)

theorem momentBounds (i) : HasSecondFourthMomentBounds M (a i) := by
  induction i using Nat.strong_induction_on with | _ i ih
  rcases i with _ | i
  · exact F.first
  have d := ih _ (Nat.lt_add_one_of_le (F.le i))
  obtain ⟨C, c, h⟩ := tilt_le (A := Mat (r i).rep) (-j (r i).rep)
  obtain ⟨D, p, b⟩ := (r i).form.toContinuousLinearMap.bound
  refine d.of_le (F.no_jump (r i).rep d) (|(r i).c| + D * C + D) fun x => ?_
  have b (X) : |(r i).form X| ≤ D * ‖X‖ := b X
  grw [F.succ, Rule.eval, abs_add_le, b, minus, h _ _ (F.small ..) ((norm_star _).trans_le (norm_sub_one_le ..)), norm_star, abs_mul, Real.norm_eq_abs]
  linarith [show 0 ≤ (|(r i).c| + D * C) * ‖(r i).rep.hom (ℓ (k i) x) - 1‖ + D * |a (k i) x| by positivity]

theorem covariance (ρ : Irrep G) (i l) :
    M.Zero fun x => (star (ρ.hom (ℓ i x) - 1) + a i x • (-j ρ) • 1) * (ρ.hom (ℓ l x) - 1 + a l x • (1 + j ρ) • 1) := by
  obtain ⟨m, lt, d, e⟩ := F.exists_half (F.momentBounds i) (i + l)
  have w (i) := F.walk ρ (F.momentBounds i)
  have := ((w m).covariance (w l) (F.product ρ (F.momentBounds l) (by omega))).congr_mul
    (f' := fun x => (2⁻¹ : ℝ) • (star (ρ.hom (ℓ i x) - 1) + a i x • (-j ρ) • 1))
    ((w m).two_star.add (d.two.smul_const _)) ((w l).two.add ((F.momentBounds l).two.smul_const _))
    ((F.near_half ρ d (F.momentBounds i) (by omega) e).of_le 1 fun x => by rw [one_mul, ← norm_star (_ - _ • (_ - _))]; simp [e, mul_smul])
    (Solid.NormSqMem.zero.congr fun _ => (sub_self _).symm)
  exact (this.smul 2).congr fun x => by rw [smul_mul_assoc, smul_inv_smul₀ two_ne_zero]

theorem near_log (ρ : Irrep G) (i) : M.null.NormSqMem fun x => ρ.hom (ℓ i x) - 1 - diff ρ.hom (Log (ℓ i x)) :=
  have ⟨s, C, h⟩ := exists_remainder ρ
  (Solid.NormSqMem.sum s fun σ => (F.no_jump σ (F.momentBounds i)).four).of_le C fun _ => h _

theorem exists_conjugate (i) (u : Alg G) : ∃ v : ℕ →₀ ℝ, M.null.NormSqMem fun x => ⟪u, Log (ℓ i x)⟫ - v.linearCombination ℝ a x := by
  let P : Submodule ℝ (Alg G) :=
    { carrier := {u | ∃ v : ℕ →₀ ℝ, M.null.NormSqMem fun x => ⟪u, Log (ℓ i x)⟫ - v.linearCombination ℝ a x}
      zero_mem' := ⟨0, Solid.NormSqMem.zero.congr (by simp)⟩
      add_mem' := fun ⟨v, a⟩ ⟨w, b⟩ => ⟨v + w, (a.add b).congr fun _ => by simp [inner_add_left]; ring⟩
      smul_mem' := fun c _ ⟨v, a⟩ => ⟨c • v, (a.smul c).congr fun _ => by simp [inner_smul_left]; ring⟩ }
  refine P.eq_top_iff'.1 (P.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun X h => F.spans X fun q e => ?_)) u
  obtain ⟨Y, y⟩ : ∃ Y, ∀ X, ⟪Y, X⟫ = q.form (diff q.rep.hom X) :=
    ⟨(InnerProductSpace.toDual ℝ _).symm (q.form ∘ₗ (diff q.rep.hom).toLinearMap).toContinuousLinearMap, by simp⟩
  obtain ⟨m, -, p, e⟩ := e i 0
  refine (y X).symm.trans (h Y ⟨.single i (q.c + q.form ((-j q.rep) • 1)) - .single (m + 1) 1, ?_⟩)
  refine (((F.walk q.rep (F.momentBounds i)).minus.add ((F.near_log q.rep i).of_le 1 fun x => ((norm_star _).trans (one_mul _).symm).le)).map q.form).congr fun x => ?_
  simp [y, F.succ, p, e]
  simp [Rule.eval, minus]; ring

theorem equation (ρ : Irrep G) {X Y : Ω → Alg G} (x : M.null.NormSqMem fun x => Log (ℓ i x) - X x) (y : M.null.NormSqMem fun x => Log (ℓ l x) - Y x) :
    M.Zero fun x => (a i x • j ρ • 1 + diff ρ.hom (X x)) * (a l x • (1 + j ρ) • 1 + diff ρ.hom (Y x)) := by
  have w (i) := F.walk ρ (F.momentBounds i)
  have := (F.covariance ρ i l).congr_mul (f' := fun x => -(a i x • j ρ • 1 + diff ρ.hom (X x))) (g' := fun x => a l x • (1 + j ρ) • 1 + diff ρ.hom (Y x))
    ((w i).two_star.add ((F.momentBounds i).two.smul_const _)) ((w l).two.add ((F.momentBounds l).two.smul_const _))
    ((((F.near_log ρ i).add (x.map (diff ρ.hom).toLinearMap)).of_le 1 fun x => ((norm_star _).trans (one_mul _).symm).le).congr fun x => by simp)
    (((F.near_log ρ l).add (y.map (diff ρ.hom).toLinearMap)).congr fun x => by simp; abel)
  exact (this.smul (-1)).congr fun x => by rw [neg_mul, neg_smul_neg, one_smul]

end Full

structure Conjugates (j : Irrep G → ℂ) {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (e : OrthonormalBasis ι ℝ (Alg G))
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : Alg G →ₗ[ℝ] V →ₗ[ℝ] V) : Prop where
  symm (v w) : B v w = B w v
  unit : ∃ v, B v v = 1
  eq (ρ : Irrep G) (v w) : ∑ p, ∑ q, B (J (e p) v) (J (e q) w) • (diff ρ.hom (e p) * diff ρ.hom (e q)) +
    (1 + j ρ) • diff ρ.hom (∑ p, B (J (e p) v) w • e p) + j ρ • diff ρ.hom (∑ p, B v (J (e p) w) • e p) + B v w • (j ρ * (1 + j ρ)) • 1 = 0

theorem exists_conjugates (z : Subgroup.center G = ⊥) (t : Towers G j) {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (Alg G)) :
    ∃ B J, Conjugates (V := ℕ →₀ ℝ) j e B J := by
  obtain ⟨k, r, Ω, M, a, ℓ, F⟩ := exists_full z t
  choose c h using F.exists_conjugate
  obtain ⟨B, b⟩ : ∃ B : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ, ∀ v w, B v w = M.E (v.linearCombination ℝ a * w.linearCombination ℝ a) :=
    ⟨((LinearMap.mul ℝ _).compl₁₂ (Finsupp.linearCombination ℝ a) (Finsupp.linearCombination ℝ a)).compr₂ M.E, fun _ _ => rfl⟩
  obtain ⟨J, s⟩ : ∃ J : Alg G →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℝ, ∀ p i, J (e p) (.single i 1) = c i (e p) :=
    ⟨e.toBasis.constr ℝ fun p => Finsupp.linearCombination ℝ (c · (e p)), fun p i => by rw [← e.coe_toBasis, Module.Basis.constr_basis]; simp⟩
  refine ⟨B, J, fun v w => by rw [b, b, mul_comm], ⟨.single 0 1, by simpa [b] using F.unit⟩, fun ρ v w => ?_⟩
  have n (i) : M.null.NormSqMem fun x => Log (ℓ i x) - ∑ p, (c i (e p)).linearCombination ℝ a x • e p :=
    (Solid.NormSqMem.sum .univ fun p => (h i (e p)).smul_const (e p)).congr fun x => by simp [sub_smul, e.sum_repr']
  let K (p : Option ι) := p.elim .id fun p => J (e p)
  let P (z : ℂ) (p : Option ι) : Mat ρ := p.elim (z • 1) fun p => diff ρ.hom (e p)
  have : ∑ p : Option ι × Option ι, (B.compl₁₂ (K p.1) (K p.2)).compr₂ (LinearMap.toSpanSingleton ℝ _ (P (j ρ) p.1 * P (1 + j ρ) p.2)) = 0 := by
    ext i l : 4
    suffices ∑ p : Option ι × Option ι, B (K p.1 (.single i 1)) (K p.2 (.single l 1)) • (P (j ρ) p.1 * P (1 + j ρ) p.2) = 0 by simpa
    simp only [b]
    refine ((F.equation ρ (n i) (n l)).congr fun x => ?_).sum_eq
    simp only [Pi.mul_apply, ← smul_mul_smul, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    simp [K, P, s]
  refine .trans ?_ congr($this v w)
  simp [Fintype.sum_prod_type, K, P, Finset.sum_add_distrib, Finset.smul_sum, smul_comm (j ρ) (_ : ℝ), smul_comm (1 + j ρ) (_ : ℝ)]
  module

end GaussianFoundations.Laurent.Clifford
