import Gln.GaussianModel.SteinbergForms.Minors.Norms.DeterminantOneNorms

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergForms.Lam Finset
open SteinbergForms.Hs (normStabiliser)
open scoped NNReal MatrixGroups Matrix

variable [SteinbergRankThree.Datum] {m R : ℕ} {y z y' z' : Hs m} {a : Row m} {σ τ : Bool → SL(m + 1, ℚ_[ℓ])}

def lastRow : Row m := Pi.single (.last m) 1

theorem lastRow_ne_zero : lastRow (m := m) ≠ 0 := by simp [lastRow]

@[simp] theorem form_lastRow (z : Hs m) : z.form lastRow = 1 := by simp [lastRow, z.vec_last]

theorem vecMul_ne_zero (n : a ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) : a ᵥ* γ.1 ≠ 0 := fun e => n (by simpa [e] using (vecMul_sl a γ γ⁻¹).symm)

theorem root_last (N : Row m → ℝ≥0) : root N (.last m) = N lastRow := by
  have : Nonempty (pivots (.last m)) := ⟨_, single_mem_pivots _⟩
  refine (iInf_congr fun a => congrArg N (funext (Fin.lastCases ?_ fun i => ?_))).trans ciInf_const
  exacts [by simp [lastRow, a.2.1], by simp [lastRow, a.2.2 _ i.castSucc_lt_last]]

theorem exists_lastRow (n : a ≠ 0) : ∃ (γ : SL(m + 1, ℚ_[ℓ])) (c : ℚ_[ℓ]), lastRow ᵥ* γ.1 = c • a := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  let A := (Matrix.updateRow 1 i a).submatrix (Equiv.swap i (.last m)) id
  have d : A.det ≠ 0 := by rw [Matrix.det_permute, det_updateRow_one]; exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) n
  refine ⟨⟨A.updateRow (.last m) (A.det⁻¹ • A (.last m)), by simp [Matrix.det_updateRow_smul, d]⟩, A.det⁻¹, ?_⟩
  ext; simp [lastRow, A]

variable (m) in
theorem exists_region {S : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact S) (R) : ∃ T, ∀ γ ∈ S, ∀ z ∈ region (Hs m) R, γ • z ∈ region (Hs m) T := by
  obtain ⟨K, l⟩ := exists_spread_le (c.image Matrix.SpecialLinearGroup.continuous_toGL) R
  exact (pow_unbounded_of_one_lt (K * ℓ ^ R) one_lt_ell).imp fun T k γ s z r => mem_region_iff_height.2 <| by
    grw [height_le_spread z, z.sl_smul, l _ ⟨γ, s, rfl⟩ z r, mem_region_iff_height.1 r, k]

variable (m) in
theorem exists_ratio_le (K : ℝ≥0) : ∃ S : Set SL(m + 1, ℚ_[ℓ]), IsCompact S ∧
    ∀ γ, ∀ y ∈ region (Hs m) 1, ∀ z ∈ region (Hs m) 1, ratio (γ • y) z ≤ K → γ ∈ S := by
  refine ⟨_, Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : Row m) ((ℓ ^ 1) ^ 4 * (K * (ℓ ^ 1) ^ 4) : ℝ≥0)), fun γ y p z q l i _ => mem_closedBall_zero_iff.2 (NNReal.coe_le_coe (r₁ := ‖γ i‖₊).2 ?_)⟩
  have := ratio_le_iff.1 l (Pi.single i 1)
  grw [size_smul, (isNorm_size (mem_region_iff_height.1 q)).le, Pi.nnnorm_single] at this
  grw [(isNorm_size (mem_region_iff_height.1 p)).ge]; gcongr; simpa using! this

structure Good (R : ℕ) (y z : Hs m) (σ : Bool → SL(m + 1, ℚ_[ℓ])) : Prop where
  mem (s) : σ s • y ∈ region _ R ∧ σ s • z ∈ region _ R
  low : size (σ false • y) lastRow ≤ size (σ false • z) lastRow
  high : ratio y z * size (σ true • z) lastRow ≤ size (σ true • y) lastRow

theorem ratio_congr (p : spread y y' = 1) (q : spread z z' = 1) : ratio y z = ratio y' z' := by rw [ratio, size_congr p, size_congr q, ratio]

theorem good_congr (p : ∀ s, spread (σ s • y) (τ s • y') = 1) (q : ∀ s, spread (σ s • z) (τ s • z') = 1) : Good R y z σ ↔ Good R y' z' τ := by
  have e := ratio_congr (p true) (q true)
  rw [ratio_smul, ratio_smul] at e
  constructor <;> rintro ⟨a, b, c⟩ <;> constructor <;>
    simp only [fun s => mem_region_congr (R := R) (p s), fun s => mem_region_congr (R := R) (q s), size_congr (p _), size_congr (q _), e] at a b c ⊢ <;> assumption

variable (m) in
theorem exists_good : ∃ R, ∀ y z : Hs m, ratio y z ≤ ℓ ^ 16 → ∃ σ, Good R y z σ := by
  obtain ⟨K, c, k⟩ := exists_ratio_le m (ℓ ^ 16)
  obtain ⟨R, r⟩ := exists_region m (c.insert 1) 1
  obtain ⟨S, n, max⟩ := exists_ratio_eq m R
  choose σ t e using fun a : S => exists_lastRow (ne_of_mem_of_not_mem a.2 n)
  refine (exists_region m (Set.finite_range σ).isCompact R).imp fun T mem y z l => ?_
  obtain ⟨⟨γ, p⟩, δ, q⟩ := And.intro (exists_smul_mem_chamber y) (exists_smul_mem_chamber z)
  replace p : δ • y ∈ region _ R := by
    simpa [mul_smul] using r (δ * γ⁻¹) (.inr (k _ _ (chamber_subset p) _ (chamber_subset q) (by simpa [mul_smul]))) _ (chamber_subset p)
  replace q : δ • z ∈ region _ R := by simpa using r 1 (.inl rfl) _ (chamber_subset q)
  obtain ⟨⟨a, i, u⟩, b, j, v⟩ := And.intro (max _ p _ q) (max _ q _ p)
  have f (a) (z : Hs m) : size (σ a • z) lastRow = ‖t a‖₊ * size z a := by rw [size_smul, e, (isNorm_size le_rfl).smul]
  refine ⟨fun s => σ (bif s then ⟨a, i⟩ else ⟨b, j⟩) * δ, fun s => ?_, ?_, ?_⟩ <;> simp only [mul_smul, f, cond, mul_left_comm (ratio y z)]
  · exact ⟨mem _ ⟨_, rfl⟩ _ p, mem _ ⟨_, rfl⟩ _ q⟩
  · gcongr; exact (one_le_div₀ (size_pos _ (ne_of_mem_of_not_mem j n))).1 ((one_le_ratio ..).trans v)
  · gcongr; exact mul_le_of_le_div₀ zero_le zero_le (by simpa using u)

variable (m) in
def reach : ℕ := (exists_good m).choose

variable (m) in
abbrev Flags := Bool → SL(m + 1, ℚ_[ℓ]) ⧸ normStabiliser (region (Hs m) (reach m + 1))

def Flags.rep (q : Flags m) (s : Bool) : SL(m + 1, ℚ_[ℓ]) := (q s).out⁻¹

theorem Flags.spread_rep (q : Flags m) (γ : SL(m + 1, ℚ_[ℓ])) {s} (h : q.rep s • z ∈ region _ (reach m + 1)) :
    spread ((γ • q).rep s • γ • z) (q.rep s • z) = 1 := by
  simpa [mul_smul, rep] using QuotientGroup.eq.1 ((γ • q s).out_eq'.trans (MulAction.Quotient.mk_smul_out _ γ (q s)).symm) _ h

theorem finite_cosets {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {L : Subgroup G} (o : IsOpen (L : Set G)) {S : Set G}
    (c : IsCompact S) : (QuotientGroup.mk (s := L) '' S).Finite :=
  have := QuotientGroup.discreteTopology o; (c.image QuotientGroup.continuous_mk).finite_of_discrete

theorem finite_good (y z : Hs m) : {q : Flags m | Good (reach m) y z q.rep}.Finite := by
  obtain ⟨R, l⟩ := pow_unbounded_of_one_lt (height z) one_lt_ell
  obtain ⟨S, c, h⟩ := exists_isCompact (m := m) (R ⊔ reach m)
  exact (Set.Finite.pi' fun _ => finite_cosets (SteinbergForms.Hs.isOpen_fixer le_rfl) c).subset fun q g s => ⟨_, h _ _ (region_mono le_sup_right (g.mem s).2)
    (region_mono le_sup_left (by simpa [Flags.rep] using mem_region_iff_height.2 l.le)), (q s).out_eq'⟩

def flags (y z : Hs m) : Finset (Flags m) := (finite_good y z).toFinset

theorem mem_flags {q} : q ∈ flags y z ↔ Good (reach m) y z q.rep := Set.Finite.mem_toFinset _

theorem flags_congr (p : spread y y' = 1) (q : spread z z' = 1) : flags y z = flags y' z' := by
  ext; rw [mem_flags, mem_flags]; exact good_congr (by simp [p]) (by simp [q])

theorem smul_mem_flags (γ : SL(m + 1, ℚ_[ℓ])) (q) : γ • q ∈ flags (γ • y) (γ • z) ↔ q ∈ flags y z := by
  have k (γ : SL(m + 1, ℚ_[ℓ])) {q} {y z : Hs m} (h : q ∈ flags y z) : γ • q ∈ flags (γ • y) (γ • z) := have h := mem_flags.1 h
    mem_flags.2 ((good_congr (fun s => q.spread_rep γ (region_mono (Nat.le_succ _) (h.mem s).1)) fun s =>
      q.spread_rep γ (region_mono (Nat.le_succ _) (h.mem s).2)).2 h)
  exact ⟨fun h => by simpa using k γ⁻¹ h, k γ⟩

theorem flags_nonempty (h : ratio y z ≤ ℓ ^ 16) : (flags y z).Nonempty := by
  obtain ⟨σ, g⟩ := (exists_good m).choose_spec y z h
  have k {s} {z : Hs m} (h : σ s • z ∈ region _ (reach m)) : spread (Flags.rep (m := m) (fun s => ↑(σ s)⁻¹) s • z) (σ s • z) = 1 := by
    simpa [mul_smul, Flags.rep] using QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := normStabiliser (region (Hs m) (reach m + 1))) ↑(σ s)⁻¹) _
      (region_mono (Nat.le_succ _) h)
  exact ⟨_, mem_flags.2 ((good_congr (fun s => k (g.mem s).1) fun s => k (g.mem s).2).2 g)⟩

variable (p : spread y y' ≤ ℓ) (q : spread z z' ≤ ℓ)
include p

theorem size_near (γ : SL(m + 1, ℚ_[ℓ])) (a) : size (γ • y) a ≤ ℓ ^ 2 * size (γ • y') a ∧ size (γ • y') a ≤ ℓ ^ 2 * size (γ • y) a :=
  ⟨by grw [size_le_spread _ (γ • y'), spread_sl_smul, p], by grw [size_le_spread _ (γ • y), spread_sl_smul, spread_comm, p]⟩

theorem region_near {γ : SL(m + 1, ℚ_[ℓ])} (h : γ • y ∈ region _ R) : γ • y' ∈ region _ (R + 1) :=
  mem_region_iff_height.2 (by grw [height_le_spread (γ • y), spread_sl_smul, p, mem_region_iff_height.1 h, pow_succ'])

include q

theorem ratio_near : ratio y z ≤ ℓ ^ 4 * ratio y' z' := ratio_le_iff.2 fun a => by
  grw [size_le_spread y y', size_le_ratio y' z', size_le_spread z' z, spread_comm z', p, q]; exact le_of_eq (by ring)

theorem Good.joint_false (h : Good R y z σ) : joint (σ false • y') (σ false • z') lastRow = size (σ false • z') lastRow := by
  refine max_eq_right (NNReal.div_le_of_le_mul' ?_)
  rw [capped, min_mul]; refine le_min (size_le_ratio ..) ?_
  grw [(size_near p _ _).2, h.low, (size_near q _ _).1]; exact le_of_eq (by simp only [side, cond]; ring)

theorem Good.joint_eq (h : Good R y z σ) (far : ℓ ^ 8 ≤ ratio y z) (s) : joint (σ s • y') (σ s • z') lastRow = side (σ s • y') (σ s • z') s lastRow := by
  cases s
  · exact h.joint_false p q
  refine max_eq_left ((le_div_iff₀ (capped_pos ..)).2 (le_of_mul_le_mul_left ?_ (pow_pos ell_pos 4)))
  calc _ ≤ ℓ ^ 2 * (ℓ ^ 8 * size (σ true • z) lastRow) := by
        simp only [side, cond, capped]; grw [inf_le_right (b := (ℓ : ℝ≥0) ^ 4), (size_near q _ _).2]; exact le_of_eq (by ring)
    _ ≤ _ := by grw [far, h.high, (size_near p _ _).1]; exact le_of_eq (by ring)

end SteinbergForms.Minors
