import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Main

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Growth Filter Topology Set FormsAsCovers.Rate
open Powers (IsEven HasGrowth BaseChange exists_ray_image)
open UltraPower (diag)
open Grand.Toric (seg)

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {δ : ℝ}

variable (X) in
def Seeds.Always (p : ∀ {K' : Type} [OpField K'], Variety K' E d → Prop) : Prop :=
  ∀ {K' : Type} [OpField K'] {j : K →ₒ K'} (Y : Variety K' E d), BaseChange j X.toPads Y.toPads → p Y

open Seeds

def HasRays (r m : ℕ) (X : Variety K E d) (e : ℕ) : Prop := Always X fun Y => ∀ δ ≥ (1 / (m + 1) : ℝ), ∀ D z φ Q, Edges r D → Ring.Absorbs Y D → Ring.Absorbs Y (D - Q) →
  ∀ k : ℕ, ∀ᶠ N in Y.sections Q, ∀ g : Fin k → 𝔖, (Rate.sections Y D z φ).HasRay δ e (⋃ i, (g i • ·) '' (diag late '' N))

variable (u : IsUniform X)
include u

theorem Seeds.always_growth (n : ℕ) (p : 0 < δ) : ∃ e C, Always X fun Y => IsEven Y.toPads ∧ ∀ a : ℚ, 0 < a → HasGrowth Y.toPads ((a : ℝ) • Y.H) n δ e C := by
  obtain ⟨e, C, h⟩ := u.growth n δ p
  refine ⟨e, max C 1, fun {K'} _ j Y b => ?_⟩
  have vol := b.vol_eq X.axioms Y.axioms
  refine ⟨fun D p Λ z => ?_, fun a z => Eventually.mono (h a z) fun i ⟨μ, one, R, narrow, few⟩ => ?_⟩
  · rw [vol]
    refine (u.even D p Λ z).congr fun i => ?_
    rw [b.pad, b.κ, b.excess _ (X.finite_pad ..) _ (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) z)]
  obtain ⟨W, eq⟩ := exists_ray_image (K' := K') R b.hom (by positivity) b.excess
  refine ⟨μ, one, W, Eventually.mono narrow fun i h => ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((excess_image_le j.toRingHom b.hom.toRingHom b.const ..).trans h)
    rw [eq, b.pad, b.pad, b.κ, b.H, vol, ← image_tens, ← image_comm (map_oddEmbedding b.hom)]; rfl
  · rw [eq, b.pad, b.H, ← image_tens, b.excess _ (finite_tens (X.finite_pad ..) (Sheaf.Growth.finite_prod R)) _ (by positivity)]
    exact (excess_mono (by gcongr; simp) le_rfl le_rfl).trans few

theorem Seeds.always_small : ∃ e, Always X fun Y => ∀ n : ℕ, 0 < n → Grows Y.toPads ((n : ℝ)⁻¹ • Y.H) e := by
  classical
  obtain ⟨s, ne, eq⟩ := X.polytope
  have this δ (pos : 0 < δ) : ∃ e : ℕ, Always X fun {K} _ Y => ∀ n : ℕ, 0 < n → ∀ᶠ i in late, ∃ μ ≥ 1, ∃ R : Ray K Y.F e μ δ,
      Narrow Y.toPads (δ • (n : ℝ)⁻¹ • Y.H) δ R.prod ∧ excess K (2 ^ e * μ) (tens (Y.pad (s.card • (n : ℝ)⁻¹ • Y.H) i) R.prod) ∅ ≤ δ := by
    obtain ⟨θ, θ0, le, narrow⟩ := exists_narrow' (E := E) (d := d) pos
    obtain ⟨m, big⟩ := exists_nat_gt (2 / δ)
    have m0 : 0 < m := mod_cast (div_pos two_pos pos).trans big
    obtain ⟨e, C, h⟩ := always_growth u (s.card * m) θ0
    obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt C one_lt_two
    refine ⟨e + k, fun Y c n n0 => Eventually.mono ((h Y c).2 (n * m)⁻¹ (by positivity)) fun i ⟨μ, one, R, a, b⟩ =>
      ⟨μ, one, Pigeon.raise (R.weaken le) (by positivity) (Nat.le_add_right ..), ?_, le_trans (excess_mono ?_ (le_of_eq ?_) le_rfl) (b.trans le)⟩⟩
    · refine (narrow (h Y c).1 _ _ (by simpa using Y.isPolytope_narrow (n * m)) ⟨_, by positivity, le_rfl⟩ (finite_prod R) a).mono ?_ le_rfl
      rw [← add_smul, smul_smul]
      refine smul_le_smul_of_nonneg_right ?_ Y.H_nonneg
      push_cast; field_simp at big ⊢; linarith
    · grw [lt]; gcongr <;> simp
    · refine congrArg (fun D => tens (Y.pad D i) R.prod) ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]; congr 1; push_cast; field_simp
  choose! e h using this
  refine (exists_bounds s.card e).imp fun _ k _ _ _ Y b n n0 => k (t := (n : ℝ)⁻¹) (ne.image ((n : ℚ)⁻¹ • ·)) Y.axioms Finset.card_image_le ?_ (by positivity) le_rfl
    fun δ p => h δ p Y b n n0
  ext G
  simp [b.H, eq, Function.comp_def, map_rat_smul, Rat.smul_def, Finset.mul₀_sup' (inv_nonneg.2 (n.cast_nonneg (α := ℝ)))]

theorem Seeds.always_grows (r : ℕ) : ∃ e, Always X fun Y => ∀ h, Edges r h → Ring.Absorbs Y h → Grows Y.toPads h e := by
  obtain ⟨e, grows⟩ : ∃ e, Always X fun Y => ∀ n : ℕ, 0 < n → ∀ φ : Fin r → E, Grows Y.toPads ((n : ℝ)⁻¹ • Y.H + ∑ j, seg (φ j)) e := by
    induction r with
    | zero => simpa using always_small u
    | succ r ih =>
      obtain ⟨e, ih⟩ := ih
      refine (exists_step d e).imp fun _ step _ _ _ Y b n p φ => ?_
      rw [Fin.sum_univ_castSucc, ← add_assoc]
      exact step _ ((Y.isPolytope_narrow n).add (by fun_prop)) ⟨(n : ℝ)⁻¹, by positivity, by simpa using Finset.sum_nonneg fun _ _ => Toric.seg_nonneg _⟩ (ih Y b n p _)
  obtain ⟨e', compare⟩ : ∃ e', ∀ {K : Type} [OpField K] (Y : Variety K E d) {a b}, Grows Y.toPads a e → b ≤ (r + 1) • a →
      (∀ δ > (0 : ℝ), ∃ s ∈ Y.𝒜 (δ • b - (δ / (r + 1 : ℕ)) • a), IsUnit s) → Grows Y.toPads b e' := ⟨_, fun Y _ _ h => h.compare Y.axioms r.succ_pos⟩
  refine ⟨e', fun Y c h ⟨φ, a, z, b⟩ ⟨t, pos, low⟩ => (exists_nat_one_div_lt pos).elim fun n small => compare Y (grows Y c (n + 1) n.succ_pos φ) ?_
    fun δ p => ⟨1, Y.𝒜_mono (a := 0) ?_ (by simpa using Y.const_mem 1), isUnit_one⟩⟩
  · have : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • Y.H := smul_nonneg (by positivity) Y.H_nonneg
    exact (le_add_of_nonneg_of_le this b).trans (le_self_nsmul (add_nonneg this (z.trans b)) r.succ_ne_zero)
  · have : ((n + 1 : ℕ) : ℝ)⁻¹ • Y.H + ∑ j, seg (φ j) ≤ ((r + 1 : ℕ) : ℝ) • h := by
      rw [Nat.cast_smul_eq_nsmul, succ_nsmul']
      exact add_le_add ((smul_le_smul_of_nonneg_right (by simpa using small.le) Y.H_nonneg).trans low) (by simpa using Finset.sum_le_card_nsmul .univ _ _ fun j _ => a j)
    grw [this, smul_smul, div_mul_cancel₀ _ (by positivity), sub_self]

theorem exists_hasRays (r m : ℕ) : ∃ e, HasRays r m X e := by
  obtain ⟨e, h⟩ := always_grows u r
  have pos : (0 : ℝ) < 1 / (m + 1) := by positivity
  refine ⟨3 ^ e (1 / (m + 1)), fun {K} _ _ Y b δ le D z φ Q edges ab room k => ?_⟩
  refine (eventually_copies k (((one_smul ℕ D ▸ h Y b D edges ab _ pos 1).filter_mono (Y.sections_mono (sub_nonneg.1 room.nonneg))).and
    ((eventually_isMove z φ room (pos.trans_le le)).and (Y.eventually_finite Q)))).mono fun N h g => ?_
  obtain ⟨⟨μ, one, R, narrow, few⟩, move, f⟩ := h g
  obtain ⟨W, eq⟩ := exists_ray_image (K' := UltraPower K late) (Pigeon.raise (R.weaken le) (by positivity) (Nat.lt_pow_self (a := 3) (by simp)).le) (diag late)
    (by positivity) fun _ f _ => excess_diag_eq f
  rw [show ⋃ i, (g i • ·) '' (diag late '' N) = diag late '' ⋃ i, (g i • ·) '' N by simp only [image_iUnion, image_image, map_smul]]
  refine ⟨move, μ, one, W, ?_, eq ▸ isMove_of_narrow (narrow.mono (smul_le_of_le_one_left ab.nonneg (div_le_one_of_le₀ (by simp) (by positivity))) le)⟩
  rw [eq, ← image_tens, ← image_empty (diag late)]
  exact (excess_image_le (diag late).toRingHom (diag late).toRingHom (fun a => (emb_mk fun _ => a).symm) ..).trans
    ((excess_mono (by norm_num) le_rfl le_rfl).trans (few.trans le))

end FormsAsCovers.Summit.Transport
