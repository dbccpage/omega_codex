import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Generic

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter NumberField
open Matrix hiding vec
variable {n : ℕ} [HasField n] {c : Chain n} {K : Type} [Field K] (ι : Fld n →+* K) (f : 𝔸 →+* K)

def proj : Matrix (Fin (frank n)) (Fin n) K := of fun i j => ι (restrictionBasis n j i)

def coord : (Fin n → 𝔸) →+ Fin (frank n) → K := .mk' (fun x => proj ι *ᵥ fun j => f (x j)) fun x y => by
  rw [← mulVec_add]; congr 1; ext j; exact map_add ..

theorem coord_apply (x) : coord ι f x = proj ι *ᵥ fun j => f (x j) := rfl

theorem proj_restrictionIndexEquiv (i p) : proj ι i (restrictionIndexEquiv n p) = if i = p.1 then ι (fieldBasis n p.2) else 0 := by simp [proj, Pi.single_apply, apply_ite ι]

variable [CharZero K]

theorem proj_multIn (a) : proj ι * multIn n K a = ι a • proj ι := by
  ext i j
  have e (l) : mult n a l j = (restrictionBasis n).repr (a • restrictionBasis n j) l := by rw [restrictionBasis_repr, ← mult_restrictionCoordinates]; simp
  have := congrArg (fun x => ι (x i)) ((restrictionBasis n).sum_repr (a • restrictionBasis n j))
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, Rat.smul_def, map_mul, map_ratCast, smul_eq_mul] at this
  simp only [mul_apply, proj, of_apply, multIn_apply, e, Matrix.smul_apply, smul_eq_mul, ← this, eq_ratCast]
  simp only [mul_comm]

theorem coord_multIn (a x) : coord ι f (multIn n 𝔸 a *ᵥ x) = ι a • coord ι f x := by
  rw [coord_apply, coord_apply, ← smul_mulVec, ← proj_multIn, ← mulVec_mulVec, ← map_multIn n f]; congr 1; ext j; exact f.map_mulVec ..

theorem IsProper.exists_hyperplane (h : IsProper c) (fixed : c.IsFixed) (z : ∀ s, c.Atomic s → ∀ x ∈ c.fwd.stab s, real x = 0 → coord ι f x = 0) :
    ∃ η ≠ 0, ∀ s, c.Atomic s → ∀ x ∈ c.fwd.stab s, η ⬝ᵥ coord ι f x = 0 := by
  let v (x : {p : ℝ × (Fin n → 𝔸) // c.Atomic p.1 ∧ p.2 ∈ c.fwd.stab p.1}) := coord ι f x.1.2
  suffices Submodule.span K (range v) ≠ ⊤ by
    obtain ⟨η, o, l⟩ := Submodule.exists_le_ker_of_lt_top _ this.lt_top
    obtain ⟨η, rfl⟩ := (dotProductEquiv K _).surjective η
    exact ⟨η, by simpa using o, fun s A x m => l (Submodule.subset_span ⟨⟨(s, x), A, m⟩, rfl⟩)⟩
  intro top
  obtain ⟨κ, x, -, e, l⟩ := exists_linearIndependent' K v
  have := l.finite; have := Fintype.ofFinite κ
  have card : Fintype.card κ = frank n := by rw [← finrank_span_eq_card l, e, top]; simp
  obtain ⟨s, b, A⟩ := ((eventually_all.2 fun i => lt_mem_nhds (h.atomic_iff.1 (x i).2.1)).and_frequently (frequently_lt_nhds _)).exists
  rw [← h.atomic_iff] at A
  let y (p : _ × κ) := multIn n 𝔸 (integralBasis (Fld n) p.1) *ᵥ (x p.2).1.2
  have m (p) : y p ∈ c.fwd.stab s := by
    simp only [y, integralBasis_apply]
    exact A.group_time 1 ▸ fixed.int_mem_group 1 h.sharp _ (A.group_time 1 ▸ c.stab_mono (b p.2).le (x p.2).2.2)
  have i : LinearIndependent ℚ fun p => coord ι f (y p) := by
    simp only [y, coord_multIn]
    have k : LinearIndependent ℚ fun a => ι (integralBasis (Fld n) a) :=
      (integralBasis (Fld n)).linearIndependent.map' ι.toRatAlgHom.toLinearMap (LinearMap.ker_eq_bot.2 ι.injective)
    have := linearIndependent_smul k l
    exact this
  clear_value y
  have i : LinearIndependent ℤ fun p => coord ι f (y p) := i.restrict_scalars' ℤ
  have i : LinearIndependent ℝ fun p => real (y p) := by
    refine independent_real A.lineless m ?_
    rw [Fintype.linearIndependent_iff] at i ⊢
    refine fun g e => i g ?_
    have := z s A (∑ p, g p • y p) (sum_mem fun p _ => zsmul_mem (m p) _) (by rw [map_sum]; simpa only [map_zsmul] using e)
    rw [map_sum] at this; simpa only [map_zsmul] using this
  refine h.realSpan_ne A (top_unique ((i.span_eq_top_of_card_eq_finrank' ?_).ge.trans (Submodule.span_mono (range_subset_iff.2 fun p => ⟨_, m p, rfl⟩))))
  rw [Fintype.card_prod, ← Module.finrank_eq_card_basis (integralBasis (Fld n)), Module.finrank_eq_card_basis (fieldBasis n), card, mul_comm]; simpa using fieldRank_mul_finrank n

variable (n) in
def vertex (i : Fin (frank n)) : Euc (Fin n) := EuclideanSpace.single (restrictionIndexEquiv n (i, 0)) 1

variable (n) in
theorem exists_gap : ∃ δ > 0, ∀ c : Chain n, IsProper c → c.IsFixed → ∃ i, ∀ s, c.Atomic s → ∀ x ∈ c.fwd.stab s, ∀ t : ℝ, δ ≤ ‖t • real x - vertex n i‖ := by
  obtain ⟨ι⟩ : Nonempty (Fld n →+* ℂ) := inferInstance
  set C := ∑ i, ∑ j, ‖proj ι i j‖
  refine ⟨(C + 1)⁻¹, by positivity, fun c h fixed => ?_⟩
  obtain ⟨η, z, e⟩ := h.exists_hyperplane ι (Complex.ofRealHom.comp (.fst ℝ 𝔸f)) fixed fun s _ x _ r => by
    have u (j) : (x j).1 = 0 := congrArg (· j) r
    ext i; simp [coord_apply, u, mulVec, dotProduct]
  obtain ⟨j, z⟩ := Function.ne_iff.1 z
  have : Nonempty (Fin (frank n)) := ⟨j⟩
  obtain ⟨i, max⟩ := Finite.exists_max (‖η ·‖)
  refine ⟨i, fun s A x m t => ?_⟩
  set w := t • real x - vertex n i
  have k : η ⬝ᵥ proj ι *ᵥ (fun j => w j) = -η i := by
    have : (fun j => (w j : ℂ)) = (t : ℂ) • (fun j => ((x j).1 : ℂ)) - Pi.single (restrictionIndexEquiv n (i, 0)) 1 := by
      ext j; by_cases e : j = restrictionIndexEquiv n (i, 0) <;> simp [w, vertex, e]
    rw [this, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, show η ⬝ᵥ proj ι *ᵥ (fun j => ((x j).1 : ℂ)) = 0 from e s A x m]
    simp [dotProduct, proj_restrictionIndexEquiv]
  have b : ‖η i‖ ≤ ‖η i‖ * (C * ‖w‖) := by
    conv_lhs => rw [← norm_neg, ← k]
    simp only [C, Finset.sum_mul, Finset.mul_sum, dotProduct, mulVec]
    refine norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_real]; gcongr
    exacts [max a, PiLp.norm_apply_le w b]
  rw [le_mul_iff_one_le_right ((norm_pos_iff.2 z).trans_le (max j))] at b
  rw [inv_le_iff_one_le_mul₀' (by positivity)]; linarith [norm_nonneg w]

end FormsAsCovers.Blur.Hodge
