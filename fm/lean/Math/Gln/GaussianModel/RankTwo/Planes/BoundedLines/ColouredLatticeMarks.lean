import Gln.GaussianModel.RankTwo.Planes.BoundedLines.Solutions

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Lin.Sub Lattices Pascal Codes Letters Matrix Finset
open scoped MatrixGroups
variable {L : Lin} [World L] {n : Ideal FldInt} {R R' D : ℕ} {S : Set Site} {Y E E' : Place n → L.Sub Unit} {Z Z' : Matrix (Fin 2) (Fin 2) Arch} {k k' : Level n}
  {p p' ε η δ : ℝ}

variable (S Y E E' Z k R p p' ε η δ) in
structure Suits : Prop where
  y (u) : Neutral (Y u) ∧ On S (Y u)
  cont (u u') : u.2 = u'.2 → dist u.1 u'.1 ≤ η → dist (Y u) (Y u') ≤ δ
  e (u) : Neutral (E u) ∧ On S (E u) ∧ rk (E u) = p ∧ exc (E u) (Y u) ≤ ε * p
  e' (u) : Neutral (E' u) ∧ On S (E' u) ∧ rk (E' u) = p'
  steady : Steady E Z k R η δ
  steady' : Steady E' Z k R η δ
  thin : Thin (Y ⊔ E') Z k R (p' + ε * p) δ

theorem norm_arch_mulVec (g : G) (u) : ‖arch g *ᵥ u‖ ≤ size g * ‖u‖ := by
  grw [Codes.norm_mulVec_le, size, nrm]; gcongr; exact norm_fst_le _

theorem place_mul (γ : SL(2, FldInt)) (a) : place (Z * arch (ofSL γ)) (k * reduce γ) a = place Z k (γ.1 *ᵥ a) := by
  simp only [place, Units.val_mul, ← mulVec_mulVec]
  congr 2 <;> ext1 <;> simp [mulVec, dotProduct]

theorem Suits.turn (h : Suits R' S Y E E' Z k p p' ε η δ) (γ : SL(2, FldInt)) (l : size (ofSL γ) * R ≤ R') :
    Suits R S Y E E' (Z * arch (ofSL γ)) (k * reduce γ) p p' ε η δ := by
  classical
  have b {a : Pt} (m : ∀ i, ‖toArch (a i)‖ ≤ R) i : ‖toArch ((γ.1 *ᵥ a) i)‖ ≤ R' := by
    have := size_pos (ofSL γ)
    grw [← l, ← (pi_norm_le_iff_of_nonempty _).2 m, ← norm_arch_mulVec, ← norm_le_pi_norm (_ *ᵥ _) i]; simp [mulVec, dotProduct]
  have st {E : Place n → L.Sub Unit} (s : Steady E Z k R' η δ) : Steady E (Z * arch (ofSL γ)) (k * reduce γ) R η δ := fun u u' a m => by
    rw [place_mul]; exact s u u' _ (b m)
  refine ⟨h.y, h.cont, h.e, h.e', st h.steady, st h.steady', fun u X ι _ F o m ν H => ?_⟩
  have inv (γ : SL(2, FldInt)) (a : Pt) : γ⁻¹.1 *ᵥ γ.1 *ᵥ a = a := by
    rw [mulVec_mulVec, show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), one_mulVec]
  have := h.thin u (X.image (γ.1 *ᵥ ·)) ι (fun a => F (γ⁻¹.1 *ᵥ a)) (fun _ => o _) (image_subset_iff.2 fun a i => mem_square.2 (b (mem_square.1 (m i)))) ν fun z X' l => ?_
  · simpa only [inf_image, Function.comp_def, inv, ← place_mul] using this
  have := H (γ⁻¹.1 *ᵥ z) (X'.image (γ⁻¹.1 *ᵥ ·)) fun t i => mem_image.2 ⟨_, l (γ.1 *ᵥ t) (mem_image.2 ⟨_, i, ?_⟩), by rw [mulVec_add, mulVec_smul, inv]⟩
  · rwa [inf_image] at this
  · simpa only [mulVec_add, mulVec_smul, inv_inv, add_left_inj] using inv γ⁻¹ z

theorem foreign_smul (h : Foreign D η Z Z' k k') (q : (Residue n)ˣ) {x : Leg} {c : ℝ} (p : 0 < c) (l : ‖x.val.1‖ ≤ c) :
    Foreign D (η / c) (x⁻¹.val.1 • Z) (x⁻¹.val.1 • Z') (q • k) (q • k') := h.imp fun _ => .imp fun j h m i a e => by
  simp only [place, Units.val_smul, smul_mulVec, smul_left_cancel_iff] at e h ⊢
  grw [div_le_iff₀' p, ← l, ← dist_smul_le, h m i a e]
  simp only [smul_smul, ← Prod.fst_mul, x.val_mul_inv, Prod.fst_one, one_smul, le_rfl]

abbrev shrink (x : Leg) (B : G) := x⁻¹.val.1 • arch B

theorem fine_shrink {x B} (l : ‖x⁻¹.val.1‖ * (size B * Adele.cellSize) ≤ 2⁻¹) : Fine (shrink x B) := fun y => by
  choose a h using fun j => exists_round ((shrink x⁻¹ B⁻¹ *ᵥ y) j)
  refine ⟨-a, ?_⟩
  have := size_pos B
  grw [← l, ← (pi_norm_le_iff_of_nonempty _).2 h, ← norm_arch_mulVec, ← norm_smul_le, ← smul_mulVec, ← Pi.sub_def, mulVec_sub, mulVec_mulVec, smul_mul_smul_comm, ← map_mul,
    ← Prod.fst_mul, map_neg, lat_apply, ← sub_eq_add_neg]
  simp

theorem exists_compact {𝒞 : Set Leg} (c : IsCompact 𝒞) (R ρ : ℝ) : ∃ (K : Set (Matrix (Fin 2) (Fin 2) Arch)) (N : ℕ), IsCompact K ∧ (∀ Z ∈ K, IsUnit Z.det) ∧
    ∀ B, size B ≤ R → ∀ x ∈ 𝒞, shrink x B ∈ K ∧ ∀ a, ‖lat (shrink x B) a‖ ≤ ρ → a ∈ square N := by
  obtain ⟨t, le⟩ := c.exists_bound_of_continuousOn (f := (·.val.1)) (by fun_prop)
  refine ⟨(fun z : Leg × G => shrink z.1 z.2) '' 𝒞 ×ˢ {g | size g ≤ R}, ⌈t * (R * ρ)⌉₊,
    (c.prod (isCompact_size_le R)).image (by fun_prop), ?_, fun B b x m => ⟨⟨(x, B), ⟨m, b⟩, rfl⟩, fun a l => mem_square.2 fun j => ?_⟩⟩
  · rintro _ ⟨z, m, rfl⟩; simpa using z.1⁻¹.isUnit_val.map (RingHom.fst ..)
  have := (norm_nonneg _).trans (le x m); have := (size_pos B).trans_le b
  grw [← Nat.le_ceil, ← l, ← b, ← size_inv, ← norm_arch_mulVec, ← le x m, ← norm_smul_le, ← smul_mulVec, ← lat_mul, smul_mul_smul_comm, ← map_mul, ← Prod.fst_mul,
    ← norm_le_pi_norm (lat _ a) j]
  simp [lat_one]

end RankTwoForms.Planes.Bounded
