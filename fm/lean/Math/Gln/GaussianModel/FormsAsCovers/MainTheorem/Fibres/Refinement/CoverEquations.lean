import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxAxioms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.EquationRelations

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Filter Topology Ideal
open Grand.Limit (Divisors)
open FormsAsCovers.Tests (Cox)
open FormsAsCovers.Tests.Cox (IsomorphismClass)
open FormsAsCovers.Language (Rich)
open FormsAsCovers.Period (Boxes IsDenseProfileMonoid)
open GaussianFoundations.Ideles (Place)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {P : Type} {K : Cox 𝔸 P}

section
variable {x y t ρ : Form 𝒜} {I : Ideal B} {n k : ℕ} {N : IsomorphismClass 𝔸 R}

theorem pair_le (a : x.x ∈ I) (b : y.x ∈ I) : span {x.x, y.x} ≤ I := span_le.2 (Set.pair_subset a b)

theorem pair_pow (m : x.x ∈ span {y.x, ρ.x}) (n : ℕ) : (x ^ n).x ∈ span {(y ^ n).x, ρ.x} := by
  induction n with
  | zero => exact subset_span (by simp)
  | succ n ih =>
    obtain ⟨⟨a, b, e⟩, c, d, k⟩ := And.intro (mem_span_pair.1 m) (mem_span_pair.1 ih)
    refine mem_span_pair.2 ⟨c * a, c * (y ^ n).x * b + d * x.x, ?_⟩
    rw [pow_succ x, mul_x, ← k, add_mul _ _ x.x, (ρ.central x.x).right_comm, ← e, pow_succ, mul_x]
    simp only [mul_add, add_mul, mul_assoc, add_assoc, ((y ^ n).central a).left_comm]

theorem swap_mem (m : x.x ∈ span {y.x, ρ.x}) (a : ((t * y) ^ n).x ∈ I) (b : (ρ ^ k).x ∈ I) : ((t * x) ^ (n * k)).x ∈ I := by
  obtain ⟨u, v, e⟩ := mem_span_pair.1 m
  have : (t * x).x ∈ span {(t * y).x, ρ.x} := mem_span_pair.2 ⟨u, t.x * v, by simp only [mul_x, ← e, mul_add, mul_assoc, (t.central u).left_comm]⟩
  exact pow_mul (t * x) n k ▸ pair_le b a (pair_pow (Set.pair_comm _ ρ.x ▸ pair_pow this n) k)

variable [NeZero r] [Algebra ℚ R]

theorem nilpotentlyAnnihilates_pair (A : Rich 𝔸) (m : x.x ∈ span {y.x, ρ.x}) : NilpotentlyAnnihilates y N → NilpotentlyAnnihilates ρ N → NilpotentlyAnnihilates x N := fun ⟨n, a⟩ ⟨_, b⟩ =>
  .of_pow (nil_iff.1 (nil_of_mem_nullForms A (one_mul x ▸ swap_mem (n := n) m ((one_mul y).symm ▸ mem_annihilated a) (mem_annihilated b))))

theorem cancel {g h} (f : NilpotentlyAnnihilates (K.form g) N) (e : K.ord h ⊓ K.ord g = 0) (m : ((t * K.form h) ^ n).x ∈ dead N.out) : (t ^ n).x ∈ dead N.out := mem_nullForms_of_rk_nonpos fun _ => by
  grw [rk_le_loss (K.form h ^ n), ← mul_pow, rk_eq_zero_of_mem_nullForms m, lossAt_eq, IsomorphismClass.cone, rowOf_twist, rowOf_obj, add_zero,
    Tests.Mods.row_zero (FinPart.isZero_iff.2 (Tests.Mods.avoids_iff.1 ((Tests.Mods.avoids_of_nil (K.noZero e) (nil_iff.2 f)).pow n)))]

end

variable [NeZero r] [Algebra ℚ R] {P' A' : Type} [Divisors P'] [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {w w' : P' → ℝ} {O : Over 𝒜} {z z' : G}
  (α : Acts F w w' O K z z') (A : Rich (O.axes 𝔸)) (𝓡 : Set (Form O.deg)) {k ι : Type} [Field k] [NumberField k] {Y : GaussianFoundations.Flow} (𝓑 : Boxes k Y ι) (𝒯 : AddSubmonoid (Y → ℝ))

def IsMultiple (y x : Form O.deg) : Prop := ∃ ρ ∈ 𝓡, ∃ u c : Form O.deg, IsUnit u.x ∧ u.g + y.g = x.g ∧ c.g + ρ.g = x.g ∧ u.x * y.x + c.x * ρ.x = x.x

variable {𝓡} in
omit [Module ℝ G] in
theorem IsMultiple.tied {y x} : IsMultiple 𝓡 y x → ∃ ρ ∈ 𝓡, x.x ∈ span {y.x, ρ.x} ∧ y.x ∈ span {x.x, ρ.x} := fun ⟨ρ, m, u, c, unit, _, _, e⟩ =>
  ⟨ρ, m, mem_span_pair.2 ⟨_, _, e⟩, mem_span_pair.2 ⟨↑unit.unit⁻¹, -↑unit.unit⁻¹ * c.x, by simp [← e, mul_add, ← mul_assoc]⟩⟩

def Tied (E : eqns F w w') (g : G) : Prop := 0 ≤ K.ord g ∧ ∃ ρ ∈ 𝓡,
  ((O.cox K).form g).x ∈ span {(α.form E).x, ρ.x} ∧ (α.form E).x ∈ span {((O.cox K).form g).x, ρ.x}

def milds (Ω : eqns F w w') : AddSubmonoid (eqns F w w') where
  carrier := {E | ∃ n : ℕ, ∀ p, w p = 0 → zeros E p ≤ n * zeros Ω p}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, a⟩ ⟨m, b⟩ => ⟨n + m, fun p z => by simpa [add_mul] using add_le_add (a p z) (b p z)⟩

variable (R) in
structure Cover where
  nef : A.nef = K.nef
  supply : IsDenseProfileMonoid 𝒯
  order : P' → (Y → ℝ) →ₗ[ℝ] ℝ
  fibre : ι → eqns F w w'
  deg (J : ι) : degrees (fibre J) = (1, 0)
  sharp (J : ι) (p : P') : w p ≠ 0 → zeros (fibre J) p = 0
  Ω : eqns F w w'
  pos : 0 < (degrees Ω).1 ∧ 0 < (degrees Ω).2
  pad {b : ℝ} : 0 ≤ b → ∃ e ∈ milds Ω, (degrees e).2 = b
  near {ψ : Y → ℝ} : ψ ∈ 𝒯 → ∀ ε > 0, ∃ E ∈ milds Ω, ∃ e ∈ milds Ω, |(degrees E).2 - ∫ σ, ψ σ| ≤ ε ∧ (degrees e).2 ≤ ε ∧
    ∀ p, w p = 0 → order p ψ ≤ zeros E p ∧ zeros E p ≤ order p ψ + zeros e p
  divides {J : ι} {φ ψ : Y → ℝ} : φ ∈ 𝒯 → ψ ∈ 𝒯 → 𝓑.Divides J φ ψ → ∫ σ, φ σ ≤ ∫ σ, ψ σ ∧ ∃ c > 0, ∀ p, min (c * zeros (fibre J) p) (order p φ) ≤ order p ψ
  spot : Place k → Spot z z' (O.cox K)
  apart (𝔭 : Place k) : (∃ g, K.ord g = (spot 𝔭).wide) ∧ ∀ a ≥ 0, K.ord (plane z z' a) ⊓ (spot 𝔭).wide = 0
  leg (J : ι) : ∃ E, Tied α 𝓡 E (spot (𝓑.prime J)).leg ∧ ∃ n : ℕ, zeros (fibre J) ≤ zeros (n • E) ∧ degrees (fibre J) ≤ degrees (n • E)
  wide : ∃ g, Tied α 𝓡 Ω g ∧ ∀ 𝔭, K.ord (spot 𝔭).leg ⊓ K.ord g ≤ (spot 𝔭).wide ∧ ∃ h, K.ord h = K.ord (spot 𝔭).leg ⊓ K.ord g
  band : (Y → ℝ) → G
  holds {ψ : Y → ℝ} (𝔭 : Place k) {V : IsomorphismClass (O.axes 𝔸) R} (f : Fibre V z z' (O.cox K) A) : ψ ∈ 𝒯 → f.toSpot = spot 𝔭 → f.Holds (band ψ)
  tail {ψ : Y → ℝ} : ψ ∈ 𝒯 → ∃ U, 0 ≤ K.ord U ∧ band ψ = (64 * (d + 1) : ℕ) • U ∧ ∀ ε > 0, ∃ E e g g' x, Tied α 𝓡 E g ∧ Tied α 𝓡 e g' ∧ e ∈ milds Ω ∧ (degrees e).2 ≤ ε ∧
    (∀ p, w p = 0 → order p ψ ≤ zeros E p) ∧ 0 ≤ K.ord x ∧ K.ord g ≤ K.ord (U + g' + x) ∧ ∀ 𝔭, K.ord x ⊓ (spot 𝔭).wide = 0

namespace Cover
variable {α A 𝓡 𝓑 𝒯} (X : Cover R α A 𝓡 𝓑 𝒯) {V : IsomorphismClass (O.axes 𝔸) R} (tied : ∀ ρ ∈ 𝓡, Annihilates₂ ρ V) {E e : ℕ → eqns F w w'} {b c : ℝ}

def toFibre (J : ι) : Fibre V z z' (O.cox K) A where
  toSpot := X.spot (𝓑.prime J)
  j := α.form (X.fibre J)
  deg := by simp [α.form_g, X.deg]
  𝓡 := {(X.leg J).choose_spec.1.2.choose, X.wide.choose_spec.1.2.choose}
  finite := Set.toFinite _
  dies := by rintro _ (rfl | rfl); exacts [tied _ (X.leg J).choose_spec.1.2.choose_spec.1, tied _ X.wide.choose_spec.1.2.choose_spec.1]
  lies a b := (liesOn_iff (X.spot _).nonneg.1).2 <| let ⟨n, l, k⟩ := (X.leg J).choose_spec.2
    nilpotentlyAnnihilates_pair A (X.leg J).choose_spec.1.2.choose_spec.2.1
      (.of_pow (α.form.map_nsmul_eq_pow n _ ▸ (nilpotentlyAnnihilates_pair A (α.mem_span k k (inf_le_left.trans l)) b b).of_pow)) (a _ (.inl rfl))

theorem relations_le (J) : (X.toFibre tied J).𝓡 ⊆ 𝓡 := Set.pair_subset (X.leg J).choose_spec.1.2.choose_spec.1 X.wide.choose_spec.1.2.choose_spec.1

theorem inf_le {J} {Φ W : eqns F w w'} (n : ℕ) (l : ∀ p, w p = 0 → zeros Φ p ≤ zeros W p) : zeros Φ ⊓ zeros (n • X.fibre J) ≤ zeros W := fun p =>
  (eq_or_ne (w p) 0).elim (inf_le_left.trans <| l p ·) fun z => inf_le_right.trans (by simpa [X.sharp J p z] using zeros_nonneg W p)

theorem meets (J) {E} : E ∈ milds X.Ω → (X.toFibre tied J).Meets (α.form E) := by
  rintro ⟨m, le⟩ N a j y
  have big (g : ℝ × ℝ) : ∀ᶠ n : ℕ in atTop, g ≤ degrees (n • X.Ω) :=
    ((tendsto_id.atTop_nsmul_const X.pos.1).eventually_ge_atTop g.1).and ((tendsto_id.atTop_nsmul_const X.pos.2).eventually_ge_atTop g.2)
  obtain ⟨n, l, p, q⟩ := ((eventually_ge_atTop m).and ((big (degrees E)).and (big (degrees (1 • X.fibre J))))).exists
  have := nilpotentlyAnnihilates_pair A (α.mem_span p q (X.inf_le 1 fun p z => (le p z).trans (by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zeros_nonneg X.Ω p)))) y (by rwa [one_smul])
  obtain ⟨tie, k⟩ := X.wide.choose_spec
  exact (((X.toFibre tied J).lies a j).inf ((liesOn_iff (K := O.cox K) tie.1).2 (nilpotentlyAnnihilates_pair A tie.2.choose_spec.2.1 (.of_pow (α.form.map_nsmul_eq_pow n _ ▸ this.of_pow)) (a _ (.inr rfl))))
    ⟨(Cox.mem_div _).2 ⟨_, rfl⟩, (X.spot _).nonneg.1⟩ ⟨(Cox.mem_div _).2 ⟨_, rfl⟩, tie.1⟩ ((Cox.mem_div _).2 (k _).2)).mono fun p _ => (k _).1 p

def Seq (E : ℕ → eqns F w w') (b : ℝ) : Prop := (∀ k, E k ∈ milds X.Ω) ∧ Tendsto (fun k => (degrees (E k)).2) atTop (𝓝 b)

def nears (ψ : Y → ℝ) : Set (ℕ → Form O.deg) := {y | ∃ E e, X.Seq E (∫ σ, ψ σ) ∧ X.Seq e 0 ∧ y = α.form ∘ E ∧ MeasureTheory.Integrable ψ ∧
  ∀ k p, w p = 0 → X.order p ψ ≤ zeros (E k) p ∧ zeros (E k) p ≤ X.order p ψ + zeros (e k) p}

variable {X}

theorem Seq.add (x : X.Seq E b) (y : X.Seq e c) : X.Seq (E + e) (b + c) := ⟨fun k => add_mem (x.1 k) (y.1 k), x.2.add y.2⟩

theorem Seq.seq (x : X.Seq E b) (J) : (X.toFibre tied J).Seq (α.form ∘ E) b := ⟨(X.meets tied J <| x.1 ·), _, (α.slow <| E ·), x.2⟩

theorem seq_of (m : ∀ k, E k ∈ milds X.Ω) (l : ∀ k : ℕ, |(degrees (E k)).2 - b| ≤ 1 / (k + 1)) : X.Seq E b :=
  ⟨m, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm l tendsto_one_div_add_atTop_nhds_zero_nat)⟩

theorem seq_zero (m : ∀ k, E k ∈ milds X.Ω) (l : ∀ k : ℕ, (degrees (E k)).2 ≤ 1 / (k + 1)) : X.Seq E 0 :=
  seq_of m fun k => by rw [sub_zero, abs_of_nonneg (degrees_nonneg _).2]; exact l k

theorem exists_divides {ψ E e} {ε : ℝ} (m : ψ ∈ 𝒯) (x : E ∈ milds X.Ω) (y : e ∈ milds X.Ω) (le : ∀ p, w p = 0 → zeros E p ≤ X.order p ψ + zeros e p) (small : 0 < ε) :
    ∃ e' ∈ milds X.Ω, (degrees e').2 ≤ 64 * (d + 1) * ((degrees e).2 + ε) ∧
      ∀ {V : IsomorphismClass (O.axes 𝔸) R} (tied : ∀ ρ ∈ 𝓡, Annihilates₂ ρ V) J, (X.toFibre tied J).Divides (α.form E) ((O.cox K).form (X.band ψ) * α.form e') := by
  obtain ⟨U, pos, eq, h⟩ := X.tail m
  have meets := fun {V} tied J => X.meets (V := V) tied J x
  obtain ⟨Θ, e', g, g', x, tie, obj599, mild, small, above, nonneg, under, apart⟩ := h ε small
  refine ⟨(64 * (d + 1)) • (e + e'), nsmul_mem (add_mem y mild) _, by grw [map_nsmul, Prod.smul_snd, ← small]; simp [-smul_add], fun tied J m N dies rel j => ?_⟩
  obtain rfl | m0 := eq_or_ne m 0
  · exact mem_annihilated (by simpa using! dies)
  obtain ⟨⟨S, wide⟩, poles⟩ := X.apart (𝓑.prime J)
  have on := (liesOn_iff (K := O.cox K) (g := S) ((le_inf_iff.1 (apart _).ge).2.trans wide.ge)).1 <| (congrArg (Tests.Objects.LiesOn _ · N) wide).mpr <|
    meets tied J (fun ρ x => .of_pow ⟨2, rel ρ ((X.toFibre tied J).dies ρ x)⟩) j (.of_pow (.of_pow ⟨2, dies⟩))
  obtain ⟨p, j⟩ := j
  obtain ⟨Z, deg, -, form⟩ := α.exists_pole (degrees_nonneg (E + p • X.fibre J))
  have big : degrees E + degrees (p • X.fibre J) ≤ degrees (e + Θ + Z) := le_add_of_nonneg_of_le (degrees_nonneg (e + Θ)) deg.ge
  have mem := α.mem_span (W := (m * 4) • (e + Θ + Z)) (Φ := (m * 4) • E) (nsmul_le_nsmul_right (le_of_add_le_of_nonneg_left big (degrees_nonneg _)) _)
    ((le_of_add_le_of_nonneg_right big (degrees_nonneg _)).trans (le_self_nsmul (degrees_nonneg _) (by omega))) (X.inf_le p fun p z => by
      refine nsmul_le_nsmul_right (?_ : _ ≤ zeros e p + zeros Θ p + zeros Z p) (m * 4)
      exact (le p z).trans (by linarith [above p z, show 0 ≤ zeros Z p from zeros_nonneg Z p]))
  simp only [AddChar.map_nsmul_eq_pow, AddChar.map_add_eq_mul, ← pow_mul, form, mul_assoc m 2] at mem dies rel
  obtain ⟨⟨p₁, ρ, a, forth, -⟩, p₂, ρ', a', -, back⟩ := And.intro tie obj599
  have p₃ : 0 ≤ K.ord (U + g') := (add_nonneg pos p₂).trans (map_add ..).ge
  have := (O.cox K).form_sub p₁ under
  rw [(O.cox K).form_add p₃ nonneg, (O.cox K).form_add pos p₂] at this
  replace mem := swap_mem forth (cancel on (wide ▸ poles _ (degrees_nonneg (E + p • X.fibre J)) :) (pair_le (mem_annihilated dies) (mem_annihilated j) mem)) (mem_annihilated (rel ρ (tied ρ a)))
  replace mem := mul_mem_left _ ((O.cox K).form (U + g' + x - g) ^ (m * 4 * (d + 1) * (2 * 2))).x mem
  rw [← mul_x, ← mul_pow, mul_rotate' ((O.cox K).form _), this, ← mul_assoc (α.form _), ← mul_assoc (α.form _)] at mem
  convert swap_mem back (cancel on (wide ▸ apart _ :) mem) (mem_annihilated (rel ρ' (tied ρ' a'))) using 2
  rw [eq, ← Nat.cast_smul_eq_nsmul ℝ _ U, (O.cox K).form_smul pos]
  simp only [AddChar.map_nsmul_eq_pow, AddChar.map_add_eq_mul, ← mul_pow, ← pow_mul]
  exact congrArg₂ _ (by rw [mul_left_comm, mul_assoc]) (by ring)

theorem exists_tail {ψ y} (m : ψ ∈ 𝒯) (J) : y ∈ X.nears ψ → (X.toFibre tied J).Tail y (X.band ψ) := by
  rintro ⟨E, e, seq, zero, rfl, -, le⟩
  choose e' mild small div using fun k : ℕ => exists_divides m (seq.1 k) (zero.1 k) (le k · · |>.2) (Nat.one_div_pos_of_nat (n := k))
  exact ⟨_, Seq.seq tied ⟨mild, squeeze_zero (fun _ => (degrees_nonneg _).2) small (by
    simpa only [add_zero, mul_zero] using (zero.2.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (64 * (d + 1 : ℝ)))⟩ J, (div · tied J)⟩

theorem exists_leads {J φ y E'} (x' : X.Seq E' b) (int : ∫ σ, φ σ ≤ b) (pos : 0 < c)
    (div : ∀ k p, w p = 0 → min (c * zeros (X.fibre J) p) (X.order p φ) ≤ zeros (E' k) p) : y ∈ X.nears φ →
    ∃ e ∈ X.nears 0, (X.toFibre tied J).Leads (y * y) (y * (α.form ∘ E' * e)) (b - ∫ σ, φ σ) := by
  rintro ⟨E, e, x, zero, rfl, -, le⟩
  choose u mild deg using fun k => X.pad (le_max_right ((degrees (E k)).2 - (degrees (E' k)).2) 0)
  choose Z top poles _ using fun k => α.exists_pole (g := ((degrees (E k)).1 + c, 0)) ⟨add_nonneg (degrees_nonneg _).1 pos.le, le_rfl⟩
  have small : X.Seq (e + u + Z) 0 := by
    simpa using (zero.add (c := 0) ⟨mild, by simpa [deg, int] using (x.2.sub x'.2).max (tendsto_const_nhds (x := 0))⟩).add (e := Z) (c := 0)
      ⟨fun k => ⟨0, by simp +contextual [poles]⟩, by simp [top]⟩
  refine ⟨_, ⟨_, _, by simpa using small, small, rfl, MeasureTheory.integrable_zero .., fun k p _ => by simpa only [map_zero, zero_add] using ⟨zeros_nonneg _ p, le_rfl⟩⟩,
    _, add_zero b ▸ (x'.add small).2.sub x.2, fun k => ?_⟩
  have p (E : eqns F w w') : 0 ≤ (degrees E).1 ∧ 0 ≤ (degrees E).2 := degrees_nonneg E
  have l : degrees (E k) ≤ degrees (E' k + (e k + u k) + Z k) := by
    simp only [map_add, top, Prod.le_def, Prod.fst_add, Prod.snd_add, deg]; have := p (E' k); have := p (e k); have := p (u k); grind only [max_def]
  choose n h using fun j => α.exists_lead (J := X.fibre J) j pos l (by simp [top, X.deg, p]) fun p => by
    by_cases z : w p = 0; swap
    · exact inf_le_left.trans (le_trans (by simp [X.sharp J p z]) (zeros_nonneg _ p))
    have : 0 ≤ zeros (e k) p ∧ 0 ≤ zeros (u k) p := ⟨zeros_nonneg _ p, zeros_nonneg _ p⟩
    have := div k p z; have := le k p z
    simp only [map_add]; dsimp; grind only [min_def]
  rw [add_assoc] at l h
  rw [AddChar.map_add_eq_mul] at h
  have m := X.meets tied J ((x.add (x'.add small)).1 k); have s := α.slow (E k + (E' k + (e + u + Z) k))
  rw [Pi.add_apply, Pi.add_apply] at m
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at m s
  exact ⟨⟨sub_nonneg.2 l.2, (degrees (E' k + (e + u + Z) k) - degrees (E k)).1, by simp [α.form_g]; module⟩, fun j => ⟨_, _, m.pow (n j), s.pow _, h j⟩⟩

variable (X) in
def system : System K z z' A V 𝓑 𝒯 where
  nef := X.nef
  supply := X.supply
  spot := X.spot
  fibre := X.toFibre tied
  eq _ := rfl
  near := X.nears
  mul := by
    rintro φ ψ _ _ ⟨E, e, x, z, rfl, i, l⟩ ⟨E', e', x', z', rfl, i', l'⟩
    refine ⟨_, _, MeasureTheory.integral_add' i i' ▸ x.add x', add_zero (0 : ℝ) ▸ z.add z', funext fun _ => (α.form.map_add_eq_mul ..).symm, i.add i', fun k p z => ?_⟩
    simp only [Pi.add_apply, map_add]; constructor <;> linarith [l k p z, l' k p z]
  seq J := by rintro _ _ ⟨_, _, x, -, rfl, -⟩; exact x.seq tied J
  band := X.band
  tail {ψ} m := by
    choose E a e b x y l using fun k : ℕ => X.near m _ (Nat.one_div_pos_of_nat (n := k))
    have k : _ ∈ X.nears ψ := ⟨E, e, seq_of a x, seq_zero b y, rfl, (X.supply.profile m).integrable, l⟩
    exact ⟨_, k, fun J => ⟨X.holds _ _ m rfl, exists_tail tied m J k⟩⟩
  leads a b div m := by
    rintro ⟨E, _, x, -, rfl, -, le⟩
    obtain ⟨int, c, pos, div⟩ := X.divides a b div
    exact exists_leads tied x int pos (fun k p z => (div p).trans (le k p z).1) m

end Cover
end FormsAsCovers.Summit.Fibres.Finer
