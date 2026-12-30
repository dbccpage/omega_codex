import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.SixExponentials
import Gln.GaussianModel.Foundations.Hecke.CompactDual
import Gln.GaussianModel.Foundations.Hecke.Characters
import Gln.GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl

namespace GaussianFoundations.Motives.Classic
open MeasureTheory Set ComplexConjugate
variable {H A ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

def finiteAlong (g : H) : StarSubalgebra ℂ C(H, ℂ) where
  carrier := {f | ∃ M : Submodule ℚ C(H, ℂ), M.FG ∧ f ∈ M ∧ ∀ f ∈ M, f.comp (.mulRight g) ∈ M}
  mul_mem' := fun ⟨M, a, b, c⟩ ⟨N, a', b', c'⟩ => ⟨M * N, a.mul a', M.mul_mem_mul b b', fun f m =>
    Submodule.mul_induction_on m (fun x h y k => M.mul_mem_mul (c x h) (c' y k)) fun _ _ => add_mem⟩
  add_mem' := fun ⟨M, a, b, c⟩ ⟨N, a', b', c'⟩ => ⟨M ⊔ N, a.sup a', M.add_mem_sup b b', fun f m => by
    obtain ⟨x, h, y, k, rfl⟩ := Submodule.mem_sup.1 m
    exact M.add_mem_sup (c x h) (c' y k)⟩
  algebraMap_mem' z := ⟨_, Submodule.fg_span_singleton _, Submodule.mem_span_singleton_self _, fun f m => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
    exact m⟩
  star_mem' := fun ⟨M, a, b, c⟩ => ⟨M.map (starAddEquiv (R := C(H, ℂ))).toAddMonoidHom.toRatLinearMap, a.map _, ⟨_, b, rfl⟩, by
    rintro _ ⟨f, m, rfl⟩
    exact ⟨_, c f m, rfl⟩⟩

variable [CompactSpace H] [Ring A] [Algebra ℂ A] [Algebra ℚ A] [TopologicalSpace A] [IsTopologicalRing A] [SeparatingDual ℂ A]
  (ρ : ι → H →ₜ* A) (faithful : ∀ a b, (∀ i, ρ i a = ρ i b) → a = b)

theorem exists_char {K : Subgroup H} (closed : IsClosed (K : Set H)) (comm : ∀ a b, a * b * a⁻¹ * b⁻¹ ∈ K) {a : H} (out : a ∉ K) :
    ∃ χ : H →ₜ* Circle, χ a ≠ 1 ∧ ∀ k ∈ K, χ k = 1 := by
  have le : commutator H ≤ K := Subgroup.commutator_le.2 fun a _ b _ => comm a b
  have := Subgroup.Normal.of_commutator_le H le
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.2 le
  let _ : CommGroup (H ⧸ K) := { mul_comm := this.1.1 }
  obtain ⟨χ, n⟩ := HeckeCharacters₂.exists_char (a := (a : H ⧸ K)) (by simpa)
  exact ⟨χ.comp ⟨QuotientGroup.mk' K, continuous_quot_mk⟩, n, fun k m => (congrArg χ ((QuotientGroup.eq_one_iff k).2 m)).trans (map_one χ)⟩

include faithful

theorem isIntegral_char (χ : H →ₜ* Circle) {g : H} (alg : ∀ i, IsIntegral ℚ (ρ i g)) : IsIntegral ℚ (χ g : ℂ) := by
  have dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (finiteAlong g) fun a b ne => by
    obtain ⟨i, ne⟩ := not_forall.1 (mt (faithful a b) ne)
    obtain ⟨l, ne⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) ne
    let f : A →+ C(H, ℂ) := .mk' (fun x => ⟨fun h => l (ρ i h * x), by fun_prop⟩) fun _ _ => by ext; simp [mul_add]
    refine ⟨_, ⟨f 1, ⟨_, (alg i).fg_adjoin_singleton.map f.toRatLinearMap, ⟨1, Subalgebra.one_mem _, rfl⟩, ?_⟩, rfl⟩, by simpa [f]⟩
    rintro _ ⟨x, m, rfl⟩
    exact ⟨ρ i g * x, Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) m, by ext; simp [f, mul_assoc]⟩
  borelize H
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  have int (f : C(H, ℂ)) : Integrable (fun h => f h⁻¹ * χ h) μ := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  let l : C(H, ℂ) →+ ℂ := .mk' (fun f => ∫ h, f h⁻¹ * χ h ∂μ) fun a b => by simp [add_mul, integral_add (int a) (int b)]
  obtain ⟨f, ⟨M, fg, m, stable⟩, ne⟩ : ∃ f ∈ finiteAlong g, l f ≠ 0 := by
    by_contra! h
    have c : Continuous l := AddMonoidHomClass.continuous_of_bound l 1 fun f =>
      (norm_integral_le_of_norm_le_const (C := ‖f‖) (.of_forall fun h => by simpa using f.norm_coe_le_norm _)).trans (by simp)
    have : l ⟨fun h => χ h, by fun_prop⟩ = 0 := closure_minimal h (isClosed_eq c continuous_const) (dense.ge trivial)
    simp [l] at this
  refine isIntegral_of_smul_mem_submodule (M.map l.toRatLinearMap) ((Submodule.ne_bot_iff _).2 ⟨_, ⟨f, m, rfl⟩, ne⟩) (fg.map _) _ ?_
  rintro _ ⟨f, m, rfl⟩
  exact ⟨_, stable f m, (integral_mul_left_eq_self _ g).symm.trans (by simp [l, ← integral_const_mul, mul_left_comm])⟩

theorem mem_of_three_primes {Y K : Subgroup H} (closed : IsClosed (K : Set H)) (comm : ∀ a ∈ Y, ∀ b ∈ Y, a * b * a⁻¹ * b⁻¹ ∈ K)
    (u : AddChar ℝ H) (c : Continuous u) (mem : ∀ t, u t ∈ Y) {p : Fin 3 → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime)
    (alg : ∀ a, ∃ g ∈ Y, u (Real.log (p a)) / g ∈ K ∧ ∀ i, IsIntegral ℚ (ρ i g)) (t : ℝ) : u t ∈ K := by_contra fun out => by
  let X := Y.topologicalClosure
  have : CompactSpace X := isCompact_iff_compactSpace.1 Y.isClosed_topologicalClosure.isCompact
  let v : AddChar ℝ X := ⟨fun t => ⟨u t, subset_closure (mem t)⟩, by simp, fun a b => Subtype.ext (u.map_add_eq_mul a b)⟩
  obtain ⟨χ, ne, one⟩ := exists_char (K := K.comap X.subtype) (a := v t) (closed.preimage continuous_subtype_val)
    (fun a b => closed.closure_subset (map_mem_closure₂ (f := fun a b : H => a * b * a⁻¹ * b⁻¹) (by fun_prop) a.2 b.2 comm)) out
  obtain ⟨l, e⟩ := HeckeCharacters₂.exists_linear (χ.1.compAddChar v) (χ.continuous.comp (c.subtype_mk _))
  replace e (t) : χ (v t) = Circle.exp (l 1 * t) := (e t).trans (by rw [mul_comm, ← smul_eq_mul, ← l.map_smul]; simp)
  refine ne ?_
  rw [e, eq_zero_of_three_primes inj prime (τ := l 1) fun a => ?_, zero_mul, Circle.exp_zero]
  obtain ⟨g, m, k, alg⟩ := alg a
  rw [← e, div_eq_one.1 ((map_div χ _ _).symm.trans (one (v _ / ⟨g, subset_closure m⟩) k))]
  exact (isIntegral_char (fun i => (ρ i).comp ⟨X.subtype, continuous_subtype_val⟩) (fun a b h => Subtype.ext (faithful _ _ h)) χ alg).isAlgebraic

end GaussianFoundations.Motives.Classic
