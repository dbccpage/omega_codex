import Gln.GaussianModel.Foundations.Zeros.EulerProduct.UnitaryEulerFactor

noncomputable section
namespace GaussianFoundations.Motives.Induction
open Polynomial Set

def geom : ℂ →* ℕ → ℂ := MonoidHom.pi fun k => powMonoidHom (k + 1)

@[simp] theorem geom_apply (z k) : geom z k = z ^ (k + 1) := rfl

def sums : Subring (ℕ → ℂ) := .closure (MonoidHom.mrange geom)

theorem geom_mem (z) : geom z ∈ sums := Subring.subset_closure ⟨z, rfl⟩

@[elab_as_elim] theorem sums_induction {P : ∀ u, u ∈ sums → Prop} (gen : ∀ z, P (geom z) (geom_mem z))
    (sub : ∀ u v a b, P u a → P v b → P (u - v) (sub_mem a b)) {u} (m : u ∈ sums) : P u m := by
  let S : AddSubgroup (ℕ → ℂ) := .ofSub {u | ∃ m, P u m} ⟨_, _, gen 0⟩ fun u ⟨a, p⟩ v ⟨b, q⟩ => ⟨_, sub u v a b p q⟩
  have := Subring.mem_closure_iff.1 m
  rw [Submonoid.closure_eq] at this
  exact ((AddSubgroup.closure_le S).2 (range_subset_iff.2 fun z => ⟨_, gen z⟩) this).2

theorem powerSum_mem (s : Multiset ℂ) : (fun k => (s.map (· ^ (k + 1))).sum) ∈ sums := by
  induction s using Multiset.induction with
  | empty => exact sums.zero_mem
  | cons z s h => simp only [Multiset.map_cons, Multiset.sum_cons]; exact sums.add_mem (geom_mem z) h

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)

theorem trace_pow (k : ℕ) : (B ^ k).trace = (B.charpoly.roots.map (· ^ k)).sum := by
  simpa [← Matrix.toLin'_pow] using Zeros.LFun.trace_pow B.toLin' k

theorem det_aeval (p : ℂ[X]) : (aeval B p).det = (B.charpoly.roots.map p.eval).prod := by
  have card : B.charpoly.roots.card = Fintype.card ι := by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim]
  induction IsAlgClosed.splits p using Submonoid.closure_induction with
  | one => simp
  | mul _ _ _ _ a b => simp [a, b]
  | mem _ h =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h
    · simp [Algebra.algebraMap_eq_smul_one, card]
    rw [show aeval B (X + C a) = -(Matrix.scalar ι (-a) - B) by rw [map_neg, map_add, aeval_X, aeval_C, neg_sub, sub_neg_eq_add]; rfl,
      Matrix.det_neg, ← Matrix.eval_charpoly, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic B.charpoly_monic, ← card,
      ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    simp

theorem trace_mem : (fun k => (B ^ (k + 1)).trace) ∈ sums := by simpa only [trace_pow] using powerSum_mem _

theorem det_mem : (fun k => (1 - B ^ (k + 1)).det) ∈ sums := by
  have (k : ℕ) : (1 - B ^ k).det = (B.charpoly.roots.map (1 - · ^ k)).prod := by
    convert det_aeval B (1 - X ^ k) <;> simp
  simp only [this]
  induction B.charpoly.roots using Multiset.induction with
  | empty => exact sums.one_mem
  | cons z s h => simp only [Multiset.map_cons, Multiset.prod_cons]; exact sums.mul_mem (sub_mem sums.one_mem (geom_mem z)) h
end

theorem exists_mean {u} (h : u ∈ sums) : ∃ (m : ℤ) (p : ℂ[X]), p.eval 1 ≠ 0 ∧ ∀ k, p.sum (fun j c => c * (u (j + k) - m)) = 0 := by
  let T : Module.End ℂ (ℕ → ℂ) := .funLeft ℂ ℂ (· + 1)
  have t (u k) : T u k = u (k + 1) := rfl
  have pow (j u k) : (T ^ j) u k = u (j + k) := by
    induction j generalizing u with
    | zero => simp
    | succ j h => simp [pow_succ, h, t, add_right_comm]
  suffices ∃ (m : ℤ) (p : ℂ[X]), p.eval 1 ≠ 0 ∧ aeval T p (u - m) = 0 from
    have ⟨m, p, n, e⟩ := this
    ⟨m, p, n, fun k => by simpa [aeval_endomorphism, Polynomial.sum, pow] using congrFun e k⟩
  induction h using sums_induction with
  | gen z =>
    obtain rfl | n := eq_or_ne 1 z
    · exact ⟨1, 1, by simp⟩
    · exact ⟨0, X - C z, by simpa [sub_eq_zero], by ext; simp [t, pow_succ']⟩
  | sub u v _ _ a b =>
    obtain ⟨⟨m, p, a, e⟩, n, q, b, f⟩ := And.intro a b
    refine ⟨m - n, p * q, by simp [a, b], ?_⟩
    rw [Int.cast_sub, sub_sub_sub_comm, map_sub]
    nth_rw 1 [mul_comm]
    simp only [map_mul, Module.End.mul_apply, e, f, map_zero, sub_zero]

theorem exists_retract : ∃ (r : ℂ → ℚ) (R : (ℕ → ℂ) →+ ℂ), r 1 = 1 ∧ ∀ c, ∀ u ∈ sums, R (c • u) = r c * u 0 := by
  obtain ⟨r, one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℂ))
  have ind : LinearIndependent ℂ fun z : ℂˣ => geom z := by
    have := (((linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ ((powersHom ℂ).injective.comp Units.val_injective)).units_smul id).map'
      (LinearEquiv.funCongrLeft ℂ ℂ Multiplicative.ofAdd).toLinearMap (LinearEquiv.ker _)
    convert this
    ext; simp [pow_succ', Units.smul_def]
  obtain ⟨L, e⟩ := (Finsupp.linearCombination ℂ _).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ind)
  refine ⟨r, (Finsupp.lsum ℚ fun z : ℂˣ => r.smulRight (z : ℂ)).toAddMonoidHom.comp L.toAddMonoidHom, one, fun c u m => ?_⟩
  induction m using sums_induction with
  | sub u v _ _ a b => rw [smul_sub, map_sub, a, b, ← mul_sub]; rfl
  | gen z =>
    obtain rfl | n := eq_or_ne z 0
    · simp [show geom 0 = 0 by ext; simp]
    have := congr($e (.single (.mk0 z n) 1))
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, Units.val_mk0, one_smul] at this
    simp [this, Rat.smul_def]

variable {G : Type*} [Monoid G]

def Cyclic (φ : G → ℂ) : Prop := ∀ g, (fun k => φ (g ^ (k + 1))) ∈ sums

theorem Cyclic.mem_span {φ : G → ℂ} {s : Set (G → ℂ)} (c : Cyclic φ) (h : ∀ χ ∈ s, Cyclic χ) (m : φ ∈ Submodule.span ℂ s) :
    φ ∈ Submodule.span ℚ s := by
  obtain ⟨r, R, one, e⟩ := exists_retract
  obtain ⟨n, a, χ, f⟩ := Submodule.mem_span_set'.1 m
  refine Submodule.mem_span_set'.2 ⟨n, r ∘ a, χ, funext fun g => ?_⟩
  have : ∑ i, a i • (fun k => (χ i).1 (g ^ (k + 1))) = (1 : ℂ) • fun k => φ (g ^ (k + 1)) := by ext; simp [← f]
  have := congrArg R this
  rw [e _ _ (c g)] at this
  simpa [e _ _ (h _ (χ _).2 g), one, Rat.smul_def] using this

end GaussianFoundations.Motives.Induction
