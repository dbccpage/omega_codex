import Gln.Reciprocity.FontaineMazur.Heights.DigitPointsBoxes

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily

def slice (s : ℝ≥0) (i : ℕ) (α : DigitProfile) : DigitProfile := α.excessOver ((i * s) • 1) ⊓ s • 1

private theorem excess_le (α : DigitProfile) (γ) : α.excessOver γ ≤ α :=
  DigitProfile.le_def.2 fun _ _ => tsub_le_self

private theorem min_le (α β : DigitProfile) : α ⊓ β ≤ α := DigitProfile.le_def.2 fun _ _ => min_le_left ..

theorem cost_profile_cut_le {Λ : ℝ} (h : 0 ≤ Λ) {α : κ → DigitProfile} {φ : Δ → κ → ℤ} (full : Full X α φ) (s : ℝ≥0) :
    cost Λ ((zeta X (fun k => (α k).excessOver (s • 1)) φ).prod (zeta X (fun k => α k ⊓ s • 1) φ)) ≤
      cost Λ (zeta X α fun p : Δ × Δ => φ p.1 + φ p.2) := by
  classical
  obtain ⟨c, le⟩ := exists_le_smul_one α
  set a := fun k => (α k).excessOver (s • 1)
  set b := fun k => α k ⊓ s • 1
  have sum : b + a = α := funext fun k => DigitProfile.ext fun j => ModP.Profile.ext fun μ =>
    (add_comm _ _).trans (tsub_add_min (a := α k j μ) (b := s * 1))
  refine (cost_penalisedHeight_prod_le_add_one h _ _ s c).trans (le_trans (le_of_eq ?_)
    ((cost_penalisedHeight_coneAdd_le_of_heightLE_zero h (heightLE_smul_comap_one isBalanced_snd c)).trans
      (cost_penalisedHeight_coneAdd_le_of_heightLE_zero h (heightLE_smul_comap_one isBalanced_fst s))))
  obtain ⟨D, E, hP⟩ := exists_uniform_pair Δ Δ
  refine congrArg _ (eq_of_apply_eq (pair D E) ?_)
  have both := (full.of_le sum.le D hP.fst).add_of_independent
    (hP.independent.comp (fun d k => (φ d k : 𝓞 F)) fun d k => (φ d k : 𝓞 F))
  have key := ((full.of_le (β := a) (fun _ => excess_le _ _) D hP.fst).lifts_and_coneAdd_info_eq
    (full.of_le (β := b) (fun _ => min_le _ _) E hP.snd) both (s := s)
    (fun k => congrArg (· ⊓ s • 1) (congrFun sum k).symm) (sum.trans_le le) hP.fst hP.swap.independent
    (fun o o' e => by simp only [e]) (fun o o' e => by simp only [e]) both.reduce_digitPoint).2
  simp only [prod_pair hP, CenteredFamily.add_apply, nnreal_smul_apply, zeta_apply _ _ hP.fst,
    zeta_apply _ _ hP.snd, zeta_apply _ _ hP, comap_apply _ _ _ hP, CenteredFamily.one_apply hP.fst,
    CenteredFamily.one_apply hP.snd, CenteredFamily.one_apply (hP.comp isBalanced_fst),
    CenteredFamily.one_apply (hP.comp isBalanced_snd)]
  rw [← key, sum]
  congr 3
  funext o k
  simp

private def piece (s : ℝ≥0) (B i : ℕ) (α : DigitProfile) : DigitProfile :=
  if i < B then slice s i α else α.excessOver ((i * s) • 1)

private theorem piece_le (s B i α) : piece s B i α ≤ α := by
  unfold piece
  split_ifs
  exacts [(min_le _ _).trans (excess_le _ _), excess_le _ _]

variable (X) in
private theorem cost_penalisedHeight_pieces_le (B : ℕ) (s ϱ : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (α : κ → DigitProfile) (n : κ → ℕ),
    (∀ k, Fits (n k) (α k)) → α ≤ ϱ • 1 → ∀ Λ ≥ 0,
    cost Λ (boxPoint X (fun p : κ × Fin (B + 1) => piece s B p.2 (α p.1)) (n ·.1)) ≤
      cost ((1 + t) ^ B * Λ) (boxPoint X α n) + c * Λ * Fintype.card κ := by
  induction B with
  | zero =>
    refine ⟨0, fun κ _ α n fits _ Λ h => ?_⟩
    simp only [pow_zero, one_mul, zero_mul, add_zero]
    exact cost_penalisedHeight_box_le_of_injective h fits Prod.fst (fun p q e => Prod.ext e (by omega))
      (fun p => DigitProfile.ext fun j => ModP.Profile.ext fun μ => by simp [piece]) fun _ => rfl
  | succ B ih =>
    obtain ⟨c, ih⟩ := ih
    refine ⟨c * (1 + t) + (1 + t⁻¹) * (64 * ϱ ^ 2 * (B + 1)), fun κ _ α n fits le Λ h => ?_⟩
    specialize ih κ α n fits le ((1 + t) * Λ) (by positivity)
    let β (p : κ × Fin (B + 1)) := piece s B p.2 (α p.1)
    let m (p : κ × Fin (B + 1)) := n p.1
    have fits₁ (p) : Fits (m p) (β p) := (fits _).of_le (piece_le _ _ _ _)
    have fits₂ : ∀ p, Fits (Sum.elim m m p)
        (Sum.elim (fun k => (β k).excessOver (s • 1)) (fun k => β k ⊓ s • 1) p) := by
      rintro (p | p)
      exacts [(fits₁ p).of_le (excess_le _ _), (fits₁ p).of_le (min_le _ _)]
    have full := full_box (X := X) fits₁
    have cut := (cost_penalisedHeight_box_sum h fits₂).trans_le ((cost_profile_cut_le h full s).trans
      ((full.add_fresh Box.val).cost_penalisedHeight_le_box (n := m) (b := 2) h (c := ϱ) (fun p => (piece_le _ _ _ _).trans (le p.1))
        (fun d k => (abs_add_le _ _).trans ((add_le_add (d.1.abs_val_le k) (d.2.abs_val_le k)).trans (two_mul _).ge)) ht))
    refine (cost_penalisedHeight_box_le_of_injective h fits₂ (fun p : κ × Fin (B + 1 + 1) =>
      if lt : p.2 < B + 1 then .inr (p.1, ⟨_, lt⟩) else .inl (p.1, .last B)) ?_ ?_ ?_).trans (cut.trans ?_)
    · rintro ⟨k, i⟩ ⟨k', i'⟩
      dsimp only
      split_ifs <;> simp +contextual [Fin.ext_iff]
      omega
    · rintro ⟨k, i⟩
      refine DigitProfile.ext fun j => ModP.Profile.ext fun μ => ?_
      dsimp only
      split_ifs with lt
      · simp only [Sum.elim_inr, β, piece, if_pos lt]
        split_ifs <;> simp [slice]
      · simp [β, piece, show i.1 = B + 1 by omega, add_mul, tsub_tsub]
    · intro p
      split_ifs <;> rfl
    · rw [pow_succ (1 + t), mul_assoc _ (1 + t) Λ]
      refine (add_le_add ih le_rfl).trans (le_of_eq ?_)
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring

variable (X) in
theorem cost_penalisedHeight_slices_le (B : ℕ) (s : ℝ≥0) : ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (α : κ → DigitProfile) (n : κ → ℕ),
    (∀ k, Fits (n k) (α k)) → α ≤ (B * s) • 1 → ∀ Λ ≥ 0,
    cost Λ (boxPoint X (fun p : κ × Fin B => slice s p.2 (α p.1)) (n ·.1)) ≤
      cost (2 * Λ) (boxPoint X α n) + c * Λ * Fintype.card κ := by
  obtain ⟨t, ht, small⟩ := (((by fun_prop : Continuous fun t : ℝ => (1 + t) ^ B).tendsto 0).eventually_le_const
    (u := 2) (by simp)).exists_gt
  obtain ⟨c, H⟩ := cost_penalisedHeight_pieces_le X B s (B * s) ht
  refine ⟨c, fun κ _ α n fits le Λ h => le_trans ?_ ((H κ α n fits le Λ h).trans
    (add_le_add (cost_penalisedHeight_mono (by positivity) (by gcongr)) le_rfl))⟩
  exact cost_penalisedHeight_box_le_of_injective h (fun _ => (fits _).of_le (piece_le _ _ _ _)) (Prod.map id Fin.castSucc)
    (Function.injective_id.prodMap (Fin.castSucc_injective B)) (fun p => (if_pos p.2.2).symm) fun _ => rfl

end FontaineMazurTheory.Heights
