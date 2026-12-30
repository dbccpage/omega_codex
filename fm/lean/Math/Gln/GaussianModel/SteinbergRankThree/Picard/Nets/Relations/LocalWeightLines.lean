import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.SemiampleCutoff
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.SectionRing
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Graphs

noncomputable section

namespace SteinbergRankThree.Picard.Relations

open Half Lam Set Filter MeasureTheory
open Bundles (IsUnitFn Alone fine)
open scoped NNReal

theorem iSup_eq_sup {α : Type*} {f : α → ℝ≥0} (s : Finset α) (h : ∀ a ∉ s, f a = 0) : ⨆ a, f a = s.sup f :=
  have l (a) : f a ≤ s.sup f := (em (a ∈ s)).elim Finset.le_sup fun m => by simp [h a m]
  (ciSup_le' l).antisymm (Finset.sup_le fun a _ => le_ciSup ⟨_, forall_mem_range.2 l⟩ a)

theorem eventually_le_ell_pow [Datum] (C : ℝ≥0) : ∀ᶠ m : ℕ in atTop, C ≤ ℓ ^ m :=
  let ⟨n, l⟩ := pow_unbounded_of_one_lt C one_lt_ell
  (eventually_ge_atTop n).mono fun _ h => l.le.trans (pow_le_pow_right₀ one_lt_ell.le h)

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {ν μ μ' : Line P Γ H} {Z : Set H} {R R' m : ℕ} {ρ ρ' : P → ℝ≥0} {C : ℝ≥0}

variable (P Γ) in
structure Small (R : ℕ) (Z : Set H) : Prop where
  measurable : MeasurableSet Z
  bounded : IsCompact (closure Z)
  alone : Alone P Γ R Z

theorem Small.mono (h : Small P Γ R' Z) (l : R ≤ R') : Small P Γ R Z :=
  { h with alone γ g a b z x y := h.alone γ g a b z (region_mono l x) (region_mono l y) }

structure IsPatch (ν : Line P Γ H) (Z : Set H) (R : ℕ) (ρ : P → ℝ≥0) (μ : Line P Γ H) : Prop where
  factor : μ.factor = ν.factor
  near : ∀ g ∈ Z, ∀ z ∈ region P R, μ.ω g z = ν.ω g z ⊔ ρ z
  far {g z} : (∀ γ : Γ, γ • g ∈ Z → γ • z ∉ region P R) → μ.ω g z = ν.ω g z

theorem le_of_smul (e : μ.factor = ν.factor) {γ : Γ} {a b g z} (h : a * μ.ω (γ • g) (γ • z) ≤ b * ν.ω (γ • g) (γ • z)) : a * μ.ω g z ≤ b * ν.ω g z := by
  grw [← μ.keeps γ⁻¹, ← ν.keeps γ⁻¹, inv_inv, mul_left_comm, h, e, mul_left_comm]

namespace IsPatch

theorem zero : IsPatch ν Z R 0 ν := ⟨rfl, by simp, fun _ => rfl⟩

theorem le (h : IsPatch ν Z R ρ μ) (k : IsPatch ν Z R ρ' μ') (c : 1 ≤ C) (l : ∀ g ∈ Z, ∀ z ∈ region P R, ρ z ≤ C * (ν.ω g z ⊔ ρ' z)) (g z) :
    μ.ω g z ≤ C * μ'.ω g z := by
  by_cases! f : ∀ γ : Γ, γ • g ∈ Z → γ • z ∉ region P R
  · grw [h.far f, k.far f, ← c, one_mul]
  obtain ⟨γ, a, b⟩ := f
  refine one_mul (μ.ω g z) ▸ le_of_smul (γ := γ) (h.factor.trans k.factor.symm) ?_
  rw [one_mul, h.near _ a _ b, k.near _ a _ b]; exact sup_le (by grw [← c]; simp) (l _ a _ b)

theorem below (h : IsPatch ν Z R ρ μ) : ν.Below μ := ⟨h.factor.symm, 1, zero.le h le_rfl (by simp)⟩

end IsPatch

theorem eventually_le_mul {ρ τ : P → ℝ≥0} (a : IsSemiample ρ) (b : IsSemiample τ) (p : ∀ z, 0 < τ z) (R) : ∀ᶠ C in atTop, ∀ z ∈ region P R, ρ z ≤ C * τ z := by
  obtain ⟨⟨C, up⟩, c, c0, lo⟩ := And.intro (a.exists_le R) (b.exists_pos p R)
  filter_upwards [eventually_ge_atTop (C / c)] with _ l z m
  grw [up z m, ← lo z m, ← l, div_mul_cancel₀ _ c0.ne']

structure Steps (ρ : H → P → ℝ≥0) : Prop where
  step (R : ℕ) : IsStep fun g (z : region P R) => ρ g z
  nef (g) : IsSemiample (ρ g)

theorem steps (μ : Line P Γ H) : Steps μ.ω := ⟨μ.step, μ.nef⟩

theorem steps_fn {f : P → Cl} (h : IsFn ⊥ f) : Steps fun (_ : H) z => ‖f z‖₊ := ⟨fun _ => .const _, fun _ => h.nef.semiample⟩

theorem Steps.le {ρ τ : H → P → ℝ≥0} (a : Steps ρ) (b : Steps τ) (p : ∀ g z, 0 < τ g z) (c : IsCompact (closure Z)) (R) :
    ∀ᶠ C in atTop, ∀ g ∈ Z, ∀ z ∈ region P R, ρ g z ≤ C * τ g z := by
  refine ((a.step R).prodMk (b.step R)).uniform c subset_closure (fun C g g' e h z m => ?_) fun g _ => eventually_le_mul (a.nef g) (b.nef g) (p g) R
  simp only [Prod.ext_iff, funext_iff, Subtype.forall] at e
  exact e.1 z m ▸ e.2 z m ▸ h z m

variable [IsLamination P Γ H]

theorem below_of_pos (e : μ.factor = ν.factor) (p : ∀ g z, 0 < ν.ω g z) : μ.Below ν := by
  lamination_instances P Γ H
  obtain ⟨Z, R, c, h⟩ := Bundles.exists_bounded P Γ H
  refine ⟨e, ((steps μ).le (steps ν) p c.closure R).exists.imp fun C l g z => ?_⟩
  obtain ⟨γ, a, b⟩ := h g z
  exact one_mul (μ.ω g z) ▸ le_of_smul e ((one_mul _).trans_le (l _ a _ b))

theorem exists_isPatch (s : Small P Γ R Z) (n : ∀ g ∈ Z, IsSemiample (ν.ω g ⊔ (region P R).indicator ρ)) : ∃ μ, IsPatch ν Z R ρ μ := by
  classical
  lamination_instances P Γ H
  let T g z (γ : Γ) := if γ • g ∈ Z then ‖ν.factor γ⁻¹ z‖₊ * (region P R).indicator ρ (γ • z) else 0
  have off {g z γ} (h : γ • g ∈ Z → γ • z ∉ region P R) : T g z γ = 0 := by simp +contextual [T, h]
  have fin {C} (c : IsCompact C) (S) : ∃ F : Finset Γ, ∀ g ∈ C, ∀ z ∈ region P S, ⨆ γ, T g z γ = F.sup (T g z) :=
    ⟨(Bundles.finite_moves c s.bounded S R).toFinset, fun g a z b => iSup_eq_sup _ fun γ h => off fun x y =>
      h ((Finite.mem_toFinset _).2 ⟨⟨g, a, subset_closure x⟩, z, b, y⟩)⟩
  refine ⟨{ ν with ω g z := ν.ω g z ⊔ ⨆ γ, T g z γ, keeps δ g z := ?_, step S := ?_, nef g S := ?_ }, rfl, fun g a z b => ?_, fun h => ?_⟩
  · rw [mul_max, ν.keeps, NNReal.mul_iSup]
    refine congrArg _ ((Equiv.mulRight δ⁻¹).iSup_congr fun γ => ?_)
    simp [T, mul_smul, ν.factor_mul, mul_assoc]
  · refine (ν.step S).map₂ (f' := fun g (z : region P S) => ⨆ γ, T g z γ) (fun C c => ?_) (· ⊔ ·)
    obtain ⟨F, h⟩ := fin c S
    refine (IsStep.pi (fun γ : F => isStep_mem (measurable_const_smul γ.1 s.measurable)) C c).imp fun _ ⟨m, k⟩ => ⟨m, fun g a g' b e => funext fun z => ?_⟩
    refine (h g a z z.2).trans <| .trans (Finset.sup_congr rfl fun γ i => ?_) (h g' b z z.2).symm
    simp only [T, show (γ • g ∈ Z) = (γ • g' ∈ Z) from congrFun (k g a g' b e) ⟨γ, i⟩]
  · have k (F : Finset Γ) : IsSemiample fun z => ν.ω g z ⊔ F.sup (T g z) := by
      induction F using Finset.cons_induction with
      | empty => simpa using ν.nef g
      | cons γ F _ ih =>
        by_cases m : γ • g ∈ Z; swap; · simpa only [Finset.sup_cons, off (absurd · m), zero_max] using ih
        convert (((ν.unit γ⁻¹).1.nef.semiample.mul ((n _ m).comp (LeafAction.isFn γ)))).sup ih using 2 with z
        have := ν.keeps γ⁻¹ g z; rw [inv_inv] at this
        simp only [Finset.sup_cons, Pi.sup_apply, Pi.mul_apply, mul_max, this, show T g z γ = _ from ite_eq_left m]; order
    obtain ⟨F, h⟩ := fin (isCompact_singleton (x := g)) S
    exact (k F S).imp fun _ k => ⟨k.1, k.2.congr fun z m => by simp only [Pi.pow_apply, h g rfl z m]⟩
  · dsimp only; rw [iSup_eq_sup {1} fun γ h => off fun x y => h (by simp [s.alone γ g a x z b y])]; simp [T, a, b]
  · simp [off (h _)]

variable {p : Polarisation P Γ}

namespace SemiampleCutoffUnit

variable [LeafAction P Γ] (S : SemiampleCutoffUnit p R)

@[irreducible] def far : ℕ := (S.semiample.and (eventually_ge_atTop S.near)).exists.choose

theorem near_le : S.near ≤ S.far := by unfold far; exact (Exists.choose_spec (p := fun _ => _ ∧ _) _).2

theorem exists_isPatch (s : Small P Γ S.near Z) (n : SemiOn S.far ρ) (l : ∀ g ∈ Z, ∀ z ∈ region P S.far, ρ z ≤ C * ν.ω g z) : ∀ᶠ m in atTop,
    ∃ μ, IsPatch (ν + (2 * m) • .polar H p) Z S.near (fun z => ρ z * ‖S.θ z‖₊ ^ m) μ ∧ Line.Like μ (ν + (2 * m) • .polar H p) := by
  filter_upwards [eventually_gt_atTop 0, eventually_le_ell_pow C] with m m0 c
  obtain ⟨B, b⟩ := (domain_region ⊥ S.near).exists_le S.unit.1.nefOn
  refine (Relations.exists_isPatch s fun g a => ?_).imp fun μ h => ⟨h, ⟨h.factor, ?_⟩, h.below⟩
  · unfold far at n l
    convert (S.semiample.and (eventually_ge_atTop S.near)).exists.choose_spec.1 m0 (ν.nef g) n (fun z b => by grw [l g a z b, c]) using 2
    exact funext (by simp)
  obtain ⟨d, d0, lo⟩ := (domain_region ⊥ S.near).exists_pos (p.ample.nef ⊥ _) fun z _ => p.pos z
  refine ⟨1 ⊔ C * B ^ m / d ^ (2 * m), h.le .zero le_sup_left fun g x z y => ?_⟩
  grw [l g x z (region_mono S.near_le y), b z y, ← le_sup_right (a := (1 : ℝ≥0)), ← le_sup_left]
  simp only [Line.add_ω, Line.nsmul_ω, Line.polar_ω]; grw [← lo z y]; field_simp; rfl

theorem le_pow {z} (h : z ∈ region P R) (c : C ≤ ℓ ^ m) : C * p.ω z ^ (2 * m) ≤ ‖S.θ z‖₊ ^ m := by grw [← S.large z h, c, mul_pow, pow_mul]

theorem eq_of_le (h : IsPatch (ν + (2 * m) • .polar H p) Z S.near (fun z => ρ z * ‖S.θ z‖₊ ^ m) μ) {g z} (a : g ∈ Z) (b : z ∈ region P R)
    (c : C ≤ ℓ ^ m) (l : ν.ω g z ≤ C * ρ z) : μ.ω g z = ρ z * ‖S.θ z‖₊ ^ m := by
  simp only [h.near g a z (region_mono S.le b), sup_eq_right, Line.add_ω, Line.nsmul_ω, Line.polar_ω]
  grw [l, ← S.le_pow b c, mul_comm C, mul_assoc]

end SemiampleCutoffUnit

variable (p) in
theorem exists_like [LeafAction P Γ] (R) : ∃ θ, IsUnitFn θ ∧ ∀ᶠ R' in atTop, ∀ {Z : Set H} {ν : Line P Γ H} {ρ C}, Small P Γ R' Z → SemiOn R' ρ →
    (∀ g ∈ Z, ∀ z ∈ region P R', ρ z ≤ C * ν.ω g z ∧ ν.ω g z ≤ C * ρ z) →
      ∀ᶠ m in atTop, ∃ μ, Line.Like μ (ν + (2 * m) • .polar H p) ∧ ∀ g ∈ Z, ∀ z ∈ region P R, μ.ω g z = ρ z * ‖θ z‖₊ ^ m := by
  obtain ⟨S⟩ : Nonempty (SemiampleCutoffUnit p R) := inferInstance
  refine ⟨S.θ, S.unit, (eventually_ge_atTop S.far).mono fun R' f Z ν ρ C s n l => ?_⟩
  have near := S.near_le.trans f
  filter_upwards [S.exists_isPatch (s.mono near) (n.imp fun _ h => ⟨h.1, h.2.subset (region_mono f)⟩) fun g a z b => (l g a z (region_mono f b)).1,
    eventually_le_ell_pow C] with m ⟨μ, h, k⟩ c
  exact ⟨μ, k, fun g a z b => S.eq_of_le h a b c (l g a z (region_mono (S.le.trans near) b)).2⟩

end SteinbergRankThree.Picard.Relations
