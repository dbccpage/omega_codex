import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Pairing
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Height
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.ShimuraTaniyama

noncomputable section
namespace SteinbergForms.Abelian
open NumberField MvPowerSeries Formal QPlace
open scoped NNReal Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} [A.Algebraic] {α : A.Power κ M} {φ : Qbar →+* Qbar} {P : QPlace} {Λ : Submodule ℤ V} {X : Model A Λ P} {b : κ → V}
  {C : ℝ≥0} {Q : MvPowerSeries ι Qbar} {c θ : (M →+* Qbar) → ℕ → Qbar} {Ω : (M →+* Qbar) → Qbar}

theorem Germ.coeff_axis_pull (i : ι) (m) : PowerSeries.coeff m ((Germ.axis i).pull Q) = coeff (.single i m) Q := by
  have : coeff (.single i m) ((Germ.keep {i}).pull Q) = coeff (.single i m) Q := by
    rw [pull_eq, show ⇑(keep {i} : Germ ι ι Qbar) = (fun k => if k = i then (1 : Qbar) else 0) • MvPowerSeries.X by ext1; simp [keep_apply],
      ← rescale_eq_subst, coeff_rescale]; simp
  simpa [keep_single, comp_pull, coeff_axis] using this

theorem Model.ev_axis (i : ι) : X.ev ⟨.axis i⟩ Q = (Germ.axis i).pull Q := by simp [ev, Germ.axis]

namespace Torus.Power

theorem Normal.sum_keep (n : α.Normal φ X b c) : ∑ i, ⟨.keep {i}⟩ = (⟨.id⟩ : X.law.Pt ι) := Law.Pt.ext <| X.log_cancel <| Germ.ext fun i => by
  have a (c : ℕ → Qbar) (k : ι) : ∑ i, (Germ.keep {i}).pull (typical P.p c k) = typical P.p c k :=
    (Fintype.sum_eq_single k fun l z => Germ.pull_typical_zero (by simp [Germ.keep_apply, z.symm])).trans
      ((Germ.pull_typical (by simp [Germ.keep_apply])).trans (Germ.axis_typical k))
  rw [Germ.comp_apply, ← (X.isLog i).pt_apply, map_sum]
  simp only [Law.IsLog.pt_apply, Germ.map_keep, Germ.map_proj, Germ.comp_id, n i, map_sum, map_smul, series]
  rw [Finset.sum_comm]; congr! 1
  rw [← Finset.smul_sum, Finset.sum_comm]; simp only [a]

theorem Normal.coeff_le (n : α.Normal φ X b c) (q : X.IsQuasi C Q) {d} (z : ¬∃ i j, Finsupp.single i (P.p ^ j) = d) : P.v (coeff d Q) ≤ C := by
  suffices h : ∀ i, P.v (coeff d (X.ev ⟨.keep {i}⟩ Q)) ≤ C by
    simpa [n.sum_keep, Model.ev] using P.v.map_add_le (q.sum .univ (fun i => ⟨.keep {i}⟩) d) (P.v.map_sum_le (s := .univ) fun i _ => h i)
  intro i
  rw [Model.ev, Germ.map_keep, Germ.keep_single, Germ.comp_pull, Germ.coeff_axis, ← X.ev_axis]
  split_ifs with e; swap; · simp
  replace z : ¬∃ j, P.p ^ j = d i := fun ⟨j, h⟩ => z ⟨i, j, by rw [h, ← e]⟩
  generalize d i = m at z
  obtain ⟨l, o, u, w⟩ : ∃ l, l.Prime ∧ l ∣ m ∧ l ≠ P.p := by
    by_contra! h
    obtain ⟨l, g, o⟩ := Nat.exists_infinite_primes (P.p + 1)
    exact z ⟨_, (Nat.eq_prime_pow_of_unique_prime_dvd (fun z => by have := h l o (by simp [z]); omega) (h _)).symm⟩
  have := o.one_lt; have := NeZero.of_pos o.pos
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar l
  lift ζ to P.ring using P.mem_ring_of_pow ((Nat.coprime_primes o P.prime).2 w) r.pow_eq_one
  let x k := X.law.change (.scale (ζ ^ k)) ⟨.axis i⟩
  have a k (Q d) : PowerSeries.coeff d (X.ev (x k) Q) = (ζ.1 ^ d) ^ k * PowerSeries.coeff d (X.ev ⟨.axis i⟩ Q) := by
    simp [x, Model.ev, Germ.comp_pull, Germ.coeff_scale, pow_right_comm]
  have s : ∑ k ∈ .range l, x k = 0 := Model.coeffs_injective <| funext₂ fun k d => by
    simp only [map_sum, map_zero, Finset.sum_apply, show ∀ j, X.coeffs (x j) k d = _ * X.coeffs ⟨.axis i⟩ k d from (a · (X.log k) d), ← Finset.sum_mul, n.coeffs_axis]
    obtain ⟨j, rfl⟩ | z := em (∃ j, P.p ^ j = d)
    · rw [geom_sum_eq fun e => w (Nat.prime_eq_prime_of_dvd_pow o P.prime (r.dvd_of_pow_eq_one _ e)), pow_right_comm, r.pow_eq_one]; simp
    · simp [curve_eq_zero z]
  have : P.v (PowerSeries.coeff m _) ≤ C := q.sum (.range l) x (.single () m)
  simp only [map_sub, map_sum, a, s] at this
  obtain rfl | z := eq_or_ne m 0
  · simpa [PowerSeries.coeff] using q.add (σ := Unit) 0 0 0
  · simpa [(r.pow_eq_one_iff_dvd m).2 u, Model.ev, ← PowerSeries.C.eq_1, PowerSeries.coeff_C, z, P.v_natCast_eq.2 ((Nat.coprime_primes o P.prime).2 w)] using this

theorem coeff_quasi (i j τ k) : coeff (.single i (P.p ^ j)) (α.quasi φ P.p θ τ k) =
    if α.col i = k ∧ turn φ j (α.type i) = τ then θ (α.type i) j / P.p ^ α.steps φ (α.type i) j else 0 := coeff_series ..

theorem coeff_quasi_eq_zero {d} (h : ¬∃ i j, Finsupp.single i (P.p ^ j) = d) (τ k) : coeff d (α.quasi φ P.p θ τ k) = 0 := coeff_series_eq_zero h k

theorem quasi_eq_zero {τ} (h : ∀ i j, turn φ j (α.type i) ≠ τ) (k) : α.quasi φ P.p θ τ k = 0 := by simp [quasi, series, h]

variable (α φ P θ Ω) in
def twisted (σ : M →+* Qbar) (j : ℕ) : Qbar := Ω (turn φ j σ) * θ σ j / P.p ^ α.steps φ σ j

theorem series_twisted (τ k) : α.series φ P.p (α.twisted φ P θ Ω) τ k = Ω τ • α.quasi φ P.p θ τ k := by
  ext d
  obtain ⟨i, j, rfl⟩ | z := em (∃ i j, Finsupp.single i (P.p ^ j) = d)
  exacts [by simp +contextual [coeff_series, coeff_quasi, twisted, mul_div_assoc], by simp [coeff_series_eq_zero z, coeff_quasi_eq_zero z]]

variable (α φ P θ Ω) in
structure Twisted : Prop where
  unit (σ : M →+* Qbar) (j : ℕ) : P.v (θ σ j) = 1
  field : ∃ s : Finset Qbar, ∀ σ j, θ σ j ∈ Subfield.closure (s : Set Qbar)
  ne_zero (σ : M →+* Qbar) : Ω σ ≠ 0
  twist (i : ι) (j : ℕ) : turn φ (j + 1) (α.type i) ∉ Set.range α.type → θ (α.type i) (j + 1) = φ (θ (α.type i) j)
  top (i : ι) : α.Top φ P (α.type i) fun j => Ω (turn φ j (α.type i)) * θ (α.type i) j

namespace Twisted
variable (t : α.Twisted φ P θ Ω) (f : P.Frobenius 1 φ)
include t

theorem ne (σ j) : θ σ j ≠ 0 := fun z => by simpa [z] using t.unit σ j

theorem lacunary (τ k) : P.Lacunary (α.quasi φ P.p θ τ k) := fun d z => by
  obtain ⟨i, j, rfl⟩ := not_not.1 (mt (coeff_quasi_eq_zero · τ k) z)
  rw [coeff_quasi] at z ⊢
  refine ⟨i, j, rfl, ?_⟩
  rw [ite_eq_left (ite_ne_right_iff.1 z).1]
  simpa [t.unit] using inv_mul_le_one_of_le₀ (pow_le_pow_of_le_one zero_le P.v_lt.le (α.steps_le φ j)) zero_le

include f

@[elab_as_elim] theorem induction {R : (M →+* Qbar) → Prop} (zero : ∀ τ, (∀ k, α.quasi φ P.p θ τ k = 0) → R τ) (base : ∀ i, R (α.type i))
    (step : ∀ τ (x : Qbar), (∀ k, α.quasi φ P.p θ (φ.comp τ) k = x • P.twist φ (α.quasi φ P.p θ τ k)) → R τ → R (φ.comp τ)) (τ) : R τ := by
  by_cases! h : ∀ i j, turn φ j (α.type i) ≠ τ
  · exact zero τ (quasi_eq_zero h)
  obtain ⟨i, j, rfl⟩ := h
  induction j with
  | zero => exact base i
  | succ j h =>
    rw [turn_succ']; generalize turn φ j (α.type i) = τ at h
    obtain ⟨i, e⟩ | n := em (φ.comp τ ∈ Set.range α.type); · exact e ▸ base i
    refine step τ (P.p ^ α.steps φ τ 1)⁻¹ (fun k => MvPowerSeries.ext fun d => ?_) h
    obtain ⟨i, j, rfl⟩ | z := em (∃ i j, Finsupp.single i (P.p ^ (j + 1)) = d)
    · rw [coeff_smul, coeff_twist_single, coeff_quasi, coeff_quasi]
      simp only [turn_succ', RingHom.cancel_left φ.injective]
      split_ifs with e; swap; · simp
      rw [t.twist i j (by rwa [turn_succ', e.2]), add_comm j, steps_add, e.2]; simp; ring
    · rw [coeff_smul, show coeff d (P.twist φ _) = 0 from by_contra fun h => by
        obtain ⟨e, h, rfl⟩ := exists_of_twist h
        obtain ⟨i, j, rfl, -⟩ := t.lacunary τ k e ‹_›
        exact z ⟨i, j, by simp [pow_succ']⟩, mul_zero]
      obtain ⟨i, _ | j, rfl⟩ | w := em (∃ i j, Finsupp.single i (P.p ^ j) = d)
      exacts [(coeff_quasi ..).trans (ite_eq_right fun e => n ⟨i, e.2⟩), (z ⟨i, j, rfl⟩).elim, coeff_quasi_eq_zero w ..]

theorem mem (n : α.Normal φ X b (α.twisted φ P θ Ω)) (τ k) : α.quasi φ P.p θ τ k ∈ X.quasiLogarithms := by
  refine t.induction f (fun τ z => z k ▸ zero_mem _) (fun i => Model.mem_quasiLogarithms ?_ (t.lacunary _ k))
    (fun τ x e h => e k ▸ Submodule.smul_mem _ _ (Model.twist_mem_quasiLogarithms h (t.lacunary τ k) f)) τ
  have e := congr((Germ.ofMatrix (α.base b)⁻¹).comp $(α.normal_iff.1 n) (α.idx i k))
  rw [← Germ.comp_assoc, Germ.ofMatrix_comp, Matrix.nonsing_inv_mul _ (n.isUnit.1.map Matrix.detMonoidHom), Germ.ofMatrix_one, Germ.id_comp,
    normalLog_apply, series_twisted, type_idx, col_idx, ← inv_smul_eq_iff₀ (t.ne_zero _), Germ.ofMatrix_comp_apply] at e
  simp [← e, Model.cobound, X.log_add, Finset.sum_add_distrib]

theorem exists_ratio_le (s : P.Separates M) {H : α.Host P} (n : α.Normal φ H.X H.b (α.twisted φ P θ Ω)) (q : Q ∈ H.X.quasiLogarithms) :
    ∃ C, ∀ i k l j, α.col k = α.col i → turn φ l (α.type k) = α.type i → P.v (coeff (.single i (P.p ^ j)) Q -
      coeff (.single k (P.p ^ (j + l))) Q * P.p ^ α.steps φ (α.type k) (j + l) / θ (α.type k) (j + l) * (θ (α.type i) j / P.p ^ α.steps φ (α.type i) j)) ≤ C := by
  obtain ⟨C, q⟩ := q
  obtain ⟨D, r⟩ : ∑ τ, ∑ k, α.quasi φ P.p θ τ k ∈ H.X.quasiLogarithms := sum_mem fun τ _ => sum_mem fun k _ => t.mem f n τ k
  replace q := q.mono (le_max_left C D); replace r := r.mono (le_max_right C D)
  generalize max C D = C at q r
  have a Q i : H.Pairs φ (α.type i) _ (fun j => coeff (.single i (P.p ^ j)) Q * P.p ^ α.steps φ (α.type i) j) (α.col i) C Q :=
    ⟨_, n.coeffs_axis i, by simp [Model.ev_axis, Germ.coeff_axis_pull, P.prime.ne_zero]⟩
  refine ⟨C * C / P.v P.p, fun i k l j c e => ?_⟩
  have x := (a _ k).shift q l; have y := (a _ k).shift r l
  rw [c, e] at x y
  have := x.det q r y (a _ i) (a _ i) s f j
  rw [← div_le_iff₀ (pow_pos P.v_p_pos _), ← map_pow, ← map_div₀, ← div_one (P.v _), ← t.unit (α.type k) (j + l), ← map_div₀, ← P.v.map_neg] at this
  refine le_of_eq_of_le (congrArg P.v ?_) this
  simp [coeff_quasi, ite_and]; field_simp [P.p_ne_zero, t.ne]; ring

theorem exists_expansion (s : P.Separates M) {H : α.Host P} (n : α.Normal φ H.X H.b (α.twisted φ P θ Ω)) (q : Q ∈ H.X.quasiLogarithms) (o : (coeff · Q) ∈ numbers _)
    {e : Qbar →+* PadicAlgCl P.p} (h : ∀ C, ∃ K : ℝ, ∀ x, P.v x ≤ C → ‖e x‖ ≤ K) : ∃ (a : (M →+* Qbar) → κ → PadicAlgCl P.p) (K : ℝ), ∀ i j,
    ‖e (coeff (.single i (P.p ^ j)) Q) - a (turn φ j (α.type i)) (α.col i) * e (θ (α.type i) j / P.p ^ α.steps φ (α.type i) j)‖ ≤ K := by
  obtain ⟨C, r⟩ := t.exists_ratio_le f s n q
  obtain ⟨K, h⟩ := h C
  obtain ⟨S, m⟩ := numbers_div (numbers_mul (numbers_comp o fun x : ι × ℕ => .single x.1 (P.p ^ x.2)) (numbers_pow P.p fun x => α.steps φ (α.type x.1) x.2))
    (g := fun x => θ (α.type x.1) x.2) (t.field.imp fun _ h _ => h _ _)
  obtain ⟨L, _, l⟩ : ∃ L : Submodule ℚ_[P.p] (PadicAlgCl P.p), FiniteDimensional ℚ_[P.p] L ∧ ∀ x ∈ Subfield.closure (S : Set Qbar), e x ∈ L :=
    ⟨(IntermediateField.adjoin ℚ_[P.p] (e '' S)).toSubmodule, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
      fun _ m => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ_[P.p] (e '' S)).toSubfield.comap e)).2
        (fun x m => IntermediateField.subset_adjoin _ _ ⟨x, m, rfl⟩) m⟩
  have := FiniteDimensional.proper ℚ_[P.p] L
  let B (x : ι × ℕ) := {a : L | ‖e (coeff (.single x.1 (P.p ^ x.2)) Q) - a * e (θ (α.type x.1) x.2 / P.p ^ α.steps φ (α.type x.1) x.2)‖ ≤ K}
  have c x : IsCompact (B x) := Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) (by fun_prop)) <| isBounded_iff_forall_norm_le.2
    ⟨_, fun a m => (le_div_iff₀ (by simp [t.ne, P.prime.ne_zero, -norm_div])).2 ((norm_mul a.1 _).ge.trans ((norm_le_insert _ _).trans (add_le_add le_rfl m)))⟩
  suffices k : ∀ σ l, (⋂ x : {x : ι × ℕ // turn φ x.2 (α.type x.1) = σ ∧ α.col x.1 = l}, B x).Nonempty by
    choose a k using k
    exact ⟨(a · ·), K, fun i j => Set.mem_iInter.1 (k _ _) ⟨(i, j), rfl, rfl⟩⟩
  intro σ k
  obtain z | ⟨⟨x⟩⟩ := isEmpty_or_nonempty {x : ι × ℕ // turn φ x.2 (α.type x.1) = σ ∧ α.col x.1 = k}
  · rw [Set.iInter_of_empty]; simp
  refine ((c x).inter_iInter_nonempty _ (fun _ => (c _).isClosed) fun u => ?_).right
  obtain ⟨⟨⟨k, j'⟩, a, b⟩, -, g⟩ := (insert x u).exists_max_image (·.1.2) (by simp)
  refine ⟨⟨_, l _ (m (k, j'))⟩, ?_⟩
  rw [Set.mem_inter_iff, Set.mem_iInter₂, ← Finset.forall_mem_insert x u fun x => _ ∈ B x]
  rintro ⟨⟨i, j⟩, a', b'⟩ w
  obtain ⟨l, rfl : j' = j + l⟩ := Nat.exists_eq_add_of_le (g _ w)
  exact le_of_eq_of_le (by rw [map_sub, map_mul e (_ / _)]) (h _ (r i k l j (b.trans b'.symm) (turn_injective j (((turn_add ..).symm.trans a).trans a'.symm))))

end Twisted
end Torus.Power
end SteinbergForms.Abelian
