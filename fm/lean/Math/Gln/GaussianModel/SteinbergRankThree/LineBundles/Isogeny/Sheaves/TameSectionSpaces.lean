import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.LineSections
set_option linter.unusedSectionVars false
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter
open scoped UpperHalfPlane Topology
variable {K : Lin} [Ranked K] [Scalars K] {P Q ι α : Type} [Fintype ι] [Fintype α] [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {τ : ℍ} {d : ι → ℤ} {S : P → FunctionSpace K ℂ ι}

theorem exists_moving_basis (τ : ℍ) (d : ℤ) {c : P → ℂ} (h : Differentiable ℂ c) : ∃ (n : ℕ) (g : Fin n → P × ℂ → ℂ),
    (∀ j, Differentiable ℂ (g j)) ∧ ∀ᶠ p in generic P, .span ℂ (.range fun j y => g j (p, y)) = Sec τ d (c p) := by
  by_cases! l : 0 < d
  · lift d to ℕ using l.le
    exact ⟨d, fun j z => secBasis τ d (c z.1) j z.2, by simp only [secBasis, div_eq_mul_inv]; fun_prop,
      .of_forall fun p => span_secBasis τ (by omega) (c p)⟩
  by_cases! k : ∃ a, c = fun _ => a
  · obtain ⟨a, rfl⟩ := k
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 ((Sec τ d a).fg_iff_finiteDimensional.2 inferInstance)
    exact ⟨n, fun j z => g j z.2, fun j => (e.le (Submodule.subset_span ⟨j, rfl⟩)).1.comp differentiable_snd, .of_forall fun _ => e⟩
  refine ⟨0, 0, by simp, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun q => generic_ne_zero (h.sub_const (period τ q)) (sub_ne_zero.2 (k _))] with p n
  have : c p ∉ periods τ := fun ⟨q, e⟩ => n q (by simp [e])
  simp [eq_comm (a := (⊥ : Submodule ℂ _)), ← Submodule.finrank_eq_zero (S := Sec τ d (c p)), finrank_sec_eq, this, l, Set.range_eq_empty]

theorem tensor_span [DecidableEq ι] {n : ι → ℕ} (g : ∀ i, Fin (n i) → Q → ℂ) : (tensor K fun i => .span ℂ (.range (g i))) =
    spanned (fun y => .of fun i (k : Σ i, Fin (n i)) => if k.1 = i then g k.1 k.2 y else 0) ⊤ := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨u, v, h, rfl⟩
    choose a e using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h i)
    exact ⟨fun k => a k.1 k.2 • v, trivial, by ext; simp [← e, Fintype.sum_sigma, Finset.sum_smul, smul_smul, mul_comm]⟩
  · rintro _ ⟨v, -, rfl⟩
    convert sum_mem_tensor (fun i j => Submodule.subset_span (Set.mem_range_self (f := g i) j)) fun i j => v ⟨i, j⟩
    simp [Fintype.sum_sigma]

structure IsTameFunctionFamily (S : P → FunctionSpace K ℂ ι) : Prop where
  isSpace (p) : IsSpace (S p)
  tame {α : Type} [Fintype α] {y : α → P → ℂ} : (∀ a, Differentiable ℂ (y a)) → Tame K P fun p => values (S p) (y · p)

namespace IsTameFunctionFamily

theorem all {c : P → ι → ℂ} (h : ∀ i, Differentiable ℂ (c · i)) : IsTameFunctionFamily fun p => allSections K τ d (c p) := by
  classical
  choose n g a e using fun i => exists_moving_basis τ (d i) (h i)
  refine ⟨fun _ => isSpace_allSections, @fun α _ y hy => Tame.congr (Tame.mapC (Tame.const ⊤) (A := fun p =>
    stackRows (fun y => .of fun i (k : Σ i, Fin (n i)) => if k.1 = i then g k.1 k.2 (p, y) else 0) (y · p)) fun q k => ?_) ?_⟩
  · simp only [stackRows, Matrix.of_apply]; split_ifs <;> fun_prop
  · filter_upwards [eventually_all.2 e] with p e
    rw [← values_spanned, ← tensor_span fun i j y => g i j (p, y), funext e]; rfl

theorem inf_through (h : IsTameFunctionFamily S) {y : P → α → ℂ} {X : P → α → K.Sub ι} (hy : ∀ a, Differentiable ℂ (y · a)) (t : ∀ a, Tame K P (X · a)) :
    IsTameFunctionFamily fun p => S p ⊓ ⨅ a, through (y p a) (X p a) := by
  refine ⟨fun p => (h.isSpace p).inf_through .., @fun β _ z hz => ?_⟩
  simp only [(h.isSpace _).values_inf_through]
  have e (p) : Sum.elim (y p) (z · p) = (Sum.elim (fun a p => y p a) z · p) := by ext (_ | _) <;> rfl
  simp only [e]
  exact (Tame K P).map (Tame.inf (h.tame (y := Sum.elim (fun a p => y p a) z) (Sum.forall.2 ⟨hy, hz⟩)) ((Tame K P).comap (Tame.pi t)))

theorem exists_dim (h : IsTameFunctionFamily S) (l : ∀ p, ∃ c, S p ≤ allSections K τ d c) : ∃ r, ∀ᶠ p in generic P, dim (S p) = r := by
  obtain ⟨n, b⟩ := Finite.exists_le d
  obtain ⟨y, ap, -⟩ := exists_apart τ (Fin (n.toNat + 1)) Set.countable_empty
  have e (p) := (h.isSpace p).dim_eq_rk fun φ m => allSections.eq_zero ((l p).choose_spec m) ap fun i => by
    have := b i; rw [Fintype.card_fin]; omega
  simpa only [e] using Tame.exists_rk (h.tame fun a => differentiable_const (y a))

end IsTameFunctionFamily

theorem IsSpace.le_through_of_tendsto {L : FunctionSpace K Q ι} (h : IsSpace L) {r : ℕ → ℝ} {ρ q X} (t : Tendsto r atTop (𝓝 ρ))
    (k : ∀ m, ∃ B, IsSpace B ∧ L ≤ B ∧ dim B = r m ∧ dim (B ⊓ through q X) = r (m + 1)) : L ≤ through q X := by
  refine h.le_through_iff.2 (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ?_))
  refine sub_self ρ ▸ ge_of_tendsto' (t.sub ((tendsto_add_atTop_iff_nat 1).2 t)) fun m => ?_
  obtain ⟨B, b, l, e, e'⟩ := k m
  linarith [b.dim_through_one q X, excess_mono₃ (h.value_mono b l q) (le_refl X)]

theorem lineSections.tendsto_dim [Complete K] {c : ι → ℂ} {U : ℂ → K.Sub ι} {r : ℕ → ℝ}
    (h : ∀ m, ∀ᶠ y in generic (Fin m → ℂ), dim (allSections K τ d c ⊓ ⨅ j, through (y j) (U (y j))) = r m) :
    Tendsto r atTop (𝓝 (dim (lineSections τ d c U))) := by
  let G (m B) := IsSpace B ∧ lineSections τ d c U ≤ B ∧ ∀ k, ∀ᶠ y in generic (Fin k → ℂ), dim (B ⊓ ⨅ j, through (y j) (U (y j))) = r (m + k)
  have e {m B} (g : G m B) : dim B = r m := by simpa using g.2.2 0
  have step {m B} (g : G m B) : ∀ᶠ t in generic ℂ, G (m + 1) (B ⊓ through t (U t)) := by
    have a (k) := generic_curry <| (tendsto_generic (φ := fun p : ℂ × (Fin k → ℂ) => Matrix.vecCons p.1 p.2)
      (.finCons (by fun_prop) (by fun_prop)) fun p => ⟨(Matrix.vecHead p, Matrix.vecTail p), by simp⟩).eventually (g.2.2 _)
    filter_upwards [eventually_countable_forall.2 a, le_through τ d c U] with t a l
    refine ⟨g.1.inf_through_one .., le_inf g.2.1 l, fun k => (a k).mono fun y e => ?_⟩
    convert e using 2
    · ext; simp [Fin.forall_fin_succ, and_assoc]
    · omega
  choose! t k using fun m B g => (@step m B g).exists
  let B : ℕ → FunctionSpace K ℂ ι := Nat.rec (allSections K τ d c) fun m B => B ⊓ through (t m B) (U (t m B))
  have g : ∀ m, G m (B m) := Nat.rec ⟨isSpace_allSections, le_all, by simpa [B] using h⟩ fun m => k m _
  obtain ⟨L, s, l, u, t⟩ := IsSpace.exists_inf (g · |>.1) (antitone_nat_of_succ_le fun _ => inf_le_left)
  simp only [e (g _)] at t
  rwa [(u _ isSpace_lineSections (g · |>.2.1)).antisymm ((le_iff s).2 ⟨l 0, ?_⟩)]
  exact (eventually_countable_forall.2 fun m => step (g m)).mono fun y k => s.le_through_of_tendsto t fun m => ⟨_, (g m).1, l m, e (g m), e (k m)⟩
