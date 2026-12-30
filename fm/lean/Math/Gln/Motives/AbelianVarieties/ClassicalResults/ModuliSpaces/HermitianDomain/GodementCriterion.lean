import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.MahlerComplexStructuresProper

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Filter Topology SymplecticGroup
open SiegelFamily (sym siegel)
open SiegelFamily.MahlerCompactnessTori (form_mul form_ext intMat_mul)
open GodementCompactness

namespace GodementCompactness
variable {g : ℕ}

theorem exists_gens (A : Submodule ℚ (Mx g ℚ)) : ∃ (n : ℕ) (F : Fin n → Mx g ℤ),
    Submodule.span ℚ (Set.range fun i => intMat ℚ (F i)) = A := by
  obtain ⟨n, f, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian A)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : Fin n × HomologyBasisIndex g × HomologyBasisIndex g => f p.1 p.2.1 p.2.2
  choose F hF using hb
  have b0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have e (i) : intMat ℚ (Matrix.of fun k l => F (i, k, l)) = ((b : ℤ) : ℚ) • f i := by
    ext k l
    simpa using hF (i, k, l)
  refine ⟨n, fun i => .of fun k l => F (i, k, l), le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨i, rfl⟩
    simp only [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact (Submodule.smul_mem_iff _ b0).1 (Submodule.subset_span ⟨i, e i⟩)

theorem rat_int (F : Mx g ℤ) : rat ℝ (intMat ℚ F) = intMat ℝ F := by
  ext i k
  simp

theorem rat_mul (a b : Mx g ℚ) : rat ℝ (a * b) = rat ℝ a * rat ℝ b := Matrix.map_mul (f := Rat.castHom ℝ)

theorem cast_form (R : Type) [CommRing R] (F : Mx g ℤ) (a b : HomologyBasisIndex g → ℤ) :
    ((fun i => (a i : R)) ⬝ᵥ J (Fin g) R *ᵥ intMat R F *ᵥ fun i => (b i : R)) = ((a ⬝ᵥ J (Fin g) ℤ *ᵥ F *ᵥ b : ℤ) : R) := by
  rw [← map_J _ (Int.castRingHom R)]
  simp only [dotProduct, mulVec, map_apply, eq_intCast, Int.cast_sum, Int.cast_mul]

theorem comm_real {D : Datum g} {γ : Sp g ℤ} (h : γ ∈ D.Γ) : ∀ f ∈ D.𝒜, Commute (toReal γ).1 (rat ℝ f) := fun f hf => by
  have := congrArg (rat ℝ) (h.2 f hf).eq
  rwa [rat_mul, rat_mul, rat_int] at this

theorem hs_const (hS : StStable) {D : Datum g} {τ : sym g} (h : τ ∈ D.X) {f} (hf : f ∈ D.𝒜) :
    hs (cx τ) (rat ℝ f) = hs (cx D.τ₀) (rat ℝ f) := by
  have := ((hS g D).2.2 τ h).2 _ (D.star f hf)
  rw [rat_mul, rat_mul, show rat ℝ (J (Fin g) ℚ) = J (Fin g) ℝ from map_J _ (Rat.castHom ℝ)] at this
  exact congrArg (fun x => (x * rat ℝ f).trace) this

theorem finite_sq (R : ℝ) : {z : ℤ | (z : ℝ) ^ 2 ≤ R}.Finite := by
  refine (Set.finite_Icc (-⌈R⌉) ⌈R⌉).subset fun z hz => ?_
  have h : z ^ 2 ≤ ⌈R⌉ := by exact_mod_cast le_trans hz (Int.le_ceil R)
  exact ⟨by nlinarith [Int.le_self_sq (-z)], (Int.le_self_sq z).trans h⟩

end GodementCompactness

theorem stCocompact (hC : SiegelSpaceComplexStructures) (hS : StStable) (hM : StMahlerS) : StCocompact := by
  intro g D
  obtain ⟨n, F, hF⟩ := exists_gens D.𝒜
  have mem (i) : intMat ℚ (F i) ∈ D.𝒜 := hF ▸ Submodule.subset_span ⟨i, rfl⟩
  have pol {τ} (h : τ ∈ siegel g) := ((hC g).1 τ h).2
  obtain ⟨c, c1, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ ∀ τ ∈ D.X, ∀ i a b,
      B (intMat ℝ (F i)) a b ^ 2 ≤ c * (B (cx τ) a a * B (cx τ) b b) := by
    obtain ⟨c, hc⟩ := (Set.finite_range fun i => hs (cx D.τ₀) (intMat ℝ (F i))).bddAbove
    refine ⟨max 1 c, le_max_left _ _, fun τ h i a b => (B_sq_le (pol h.1) _ a b).trans
      (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (B_nonneg (pol h.1) _) (B_nonneg (pol h.1) _)))⟩
    rw [← rat_int, hs_const hS h (mem i), rat_int]
    exact le_max_of_le_right (hc ⟨i, rfl⟩)
  have c0 : 0 < c := one_pos.trans_le c1
  obtain ⟨K, hK, KS, H⟩ := hM g c⁻¹ (inv_pos.2 c0)
  have H' : ∀ τ ∈ D.X, ∃ s : Sp g ℤ, ∃ τ' ∈ K, Rel (toReal s).1 τ' τ := fun τ h => by
    obtain ⟨s, hs, r⟩ := H τ h.1 fun a a0 => by
      obtain ⟨i, hi⟩ : ∃ i, a ⬝ᵥ J (Fin g) ℤ *ᵥ F i *ᵥ a ≠ 0 := by
        by_contra! z
        obtain ⟨f, hf, h0⟩ := D.aniso (fun i => a i) fun e => a0 (funext fun i => Int.cast_eq_zero.1 (congrFun e i))
        refine h0 ?_
        clear h0
        rw [← hF] at hf
        induction hf using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          rw [cast_form, z, Int.cast_zero]
        | zero => simp
        | add x y _ _ hx hy => rw [add_mulVec, mulVec_add, dotProduct_add, hx, hy, add_zero]
        | smul t x _ hx => rw [smul_mulVec, mulVec_smul, dotProduct_smul, hx, smul_zero]
      have h1 := hc τ h i (fun i => a i) fun i => a i
      have h2 := B_nonneg (pol h.1) fun i => a i
      rw [B, cast_form] at h1
      have h3 : (1 : ℝ) ≤ _ := le_trans (by exact_mod_cast sq_pos_of_ne_zero hi) h1
      change _ ≤ B (cx τ) _ _
      generalize B (cx τ) _ _ = q at h2 h3
      rw [inv_le_iff_one_le_mul₀' c0]
      by_contra! h4
      nlinarith [mul_nonneg h2 (sub_pos.2 h4).le, mul_nonneg h2 (sub_nonneg.2 c1)]
    exact ⟨⟨s, hs⟩, r⟩
  have hK' : IsCompact (cx '' K) := hK.image_of_continuousOn ((hC g).2.2.1.mono KS)
  let ty (s : Sp g ℤ) : Mx g (ZMod 8) × (Fin n → Mx g ℤ) := (intMat _ s.1, fun i => J (Fin g) ℤ * ((s⁻¹).1 * F i * s.1))
  let T : Set (Sp g ℤ) := {s | ∃ τ ∈ D.X, ∃ τ' ∈ K, Rel (toReal s).1 τ' τ}
  have fin : (ty '' T).Finite := by
    let e (k : HomologyBasisIndex g) : HomologyBasisIndex g → ℝ := fun i => (Pi.single k 1 : HomologyBasisIndex g → ℤ) i
    have (k : HomologyBasisIndex g) : ∃ R, ∀ τ ∈ K, B (cx τ) (e k) (e k) ≤ R := by
      have : Continuous fun j : Mx g ℝ => B j (e k) (e k) :=
        continuous_const.dotProduct (continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))
      obtain ⟨R, hR⟩ := hK'.bddAbove_image this.continuousOn
      exact ⟨R, fun τ h => hR ⟨_, ⟨τ, h, rfl⟩, rfl⟩⟩
    choose R hR using this
    refine (Set.finite_univ.prod (Set.Finite.pi' fun _ => Set.Finite.pi' fun k => Set.Finite.pi' fun l =>
      finite_sq (c * (R k * R l)))).subset ?_
    rintro _ ⟨s, ⟨τ, h, τ', h', r⟩, rfl⟩
    refine ⟨trivial, fun i k l => ?_⟩
    have h1 := hc τ h i ((toReal s).1 *ᵥ e k) ((toReal s).1 *ᵥ e l)
    have h2 : intMat ℝ (F i) * (toReal s).1 = (toReal s).1 * intMat ℝ ((s⁻¹).1 * F i * s.1) := by
      change _ * intMat ℝ s.1 = intMat ℝ s.1 * _
      rw [← intMat_mul, ← intMat_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, GodementCompactness.mul_inv, one_mul]
    rw [B_move (toReal s).2 h2, B_move (toReal s).2 r, B_move (toReal s).2 r, B, cast_form, mulVec_mulVec,
      mulVec_single_one, single_one_dotProduct] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul (hR k τ' h') (hR l τ' h') (B_nonneg (pol (KS h')) _)
      ((B_nonneg (pol (KS h')) _).trans (hR k τ' h'))) c0.le)
  obtain ⟨T₀, -, fin₀, hT⟩ := fin.exists_subset_finite_image_eq subset_rfl
  have cl : IsClosed {j : Mx g ℝ | ∀ f ∈ D.𝒜, Commute (j * cx D.τ₀) (rat ℝ f)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const)
      (continuous_const.matrix_mul (continuous_id.matrix_mul continuous_const))
  have cp : IsCompact (⋃ s ∈ T₀, (fun j => (toReal s).1 * j * ((toReal s)⁻¹).1) '' (cx '' K)) :=
    fin₀.isCompact_biUnion fun s _ => hK'.image ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  refine ⟨_, isCompact_pre hC (cp.inter_right cl), fun τ h => ⟨h.1, h.2.2⟩, fun τ h => ?_⟩
  obtain ⟨s, τ', h', r⟩ := H' τ h
  obtain ⟨s₀, h₀, e⟩ : ty s ∈ ty '' T₀ := hT ▸ ⟨s, ⟨τ, h, τ', h', r⟩, rfl⟩
  obtain ⟨τ'', h'', r'⟩ := exists_rel hC (toReal s₀) (KS h')
  have hγ : s * s₀⁻¹ ∈ D.Γ := by
    constructor
    · have (i k : HomologyBasisIndex g) : ∃ w, s.1 i k - s₀.1 i k = (8 : ℕ) * w :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).1 (congrFun (congrFun (congrArg Prod.fst e) i) k)
      choose w hw using this
      have e1 : s.1 = s₀.1 + 8 • Matrix.of w := by
        ext i k
        rw [Matrix.add_apply, Matrix.smul_apply, of_apply, nsmul_eq_mul, ← hw, add_sub_cancel]
      refine ⟨Matrix.of w * (s₀⁻¹).1, ?_⟩
      rw [Submonoid.coe_mul, e1, add_mul, GodementCompactness.mul_inv, smul_mul_assoc]
    · intro f hf
      rw [← hF] at hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        have e1 : (s₀⁻¹).1 * F i * s₀.1 = (s⁻¹).1 * F i * s.1 :=
          ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).mul_left_cancel (congrFun (congrArg Prod.snd e) i)
        have e2 : Commute (s * s₀⁻¹).1 (F i) := by
          have := congrArg (fun x => s.1 * x * (s₀⁻¹).1) e1
          simp only [← Matrix.mul_assoc, GodementCompactness.mul_inv, one_mul] at this
          rwa [Matrix.mul_assoc _ s₀.1, GodementCompactness.mul_inv, mul_one, Matrix.mul_assoc (F i)] at this
        exact e2.map (Int.castRingHom ℚ).mapMatrix
      | zero => exact .zero_right _
      | add x y _ _ hx hy => exact hx.add_right hy
      | smul t x _ hx => exact hx.smul_right t
  have r'' : Rel (toReal (s * s₀⁻¹)).1 τ'' τ := by
    rw [map_mul, map_inv]
    exact (SemiconjBy.mul_left r.symm (rel_inv _ r').symm).symm
  have hX : τ'' ∈ D.X := (hS g D).2.1 _ (toReal (s * s₀⁻¹)⁻¹).2 (comm_real (inv_mem hγ)) τ h τ'' h''
    (by rw [map_inv]; exact rel_inv _ r'')
  refine ⟨_, hγ, τ'', ⟨h'', Set.mem_biUnion h₀ ⟨_, ⟨τ', h', rfl⟩, ?_⟩, hX.2⟩, r''⟩
  change _ * _ * _ = _
  rw [← r', Matrix.mul_assoc, GodementCompactness.mul_inv, mul_one]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
