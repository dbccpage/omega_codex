import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Block

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Exists

variable {n m ι : Type} [Fintype n] [DecidableEq n]

theorem fixesRows_act {ρ : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)} {g h : GalK ℚ_[ℓ]} {C : Matrix m n (PeriodRing ℓ)}
    (k : FixesRows ρ (g⁻¹ * h * g) C) : FixesRows ρ h (C.map (act g) * up (ρ g⁻¹)) := by
  have swap : (C.map (act g)).map (act h) = (C.map (act (g⁻¹ * h * g))).map (act g) := Matrix.ext fun a b => by
    simpa only [weil_zero, map_apply] using act_weil h g 0 (C a b)
  rw [FixesRows] at k ⊢
  rw [map_mul_alg, map_up, swap, k, map_mul_alg, map_up, Matrix.mul_assoc, Matrix.mul_assoc, ← up_mul, ← up_mul, ← map_mul ρ, ← map_mul ρ,
    mul_inv_cancel_right]

theorem nonempty_frame_of_blocks [Fintype m] [Fintype ι] {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} (A : ι → Matrix n m (PeriodRing ℓ))
    (C : ι → Matrix m n (PeriodRing ℓ)) (one : ∑ y, A y * C y = 1) (left : ∀ y, ∀ᶠ g in 𝓝 1, Fixes ρ g (A y))
    (right : ∀ y, ∀ᶠ g in 𝓝 1, FixesRows ρ g (C y)) : Nonempty (Frame ρ) :=
  ⟨⟨ι × m, .of fun a z => A z.1 a z.2, .of fun z b => C z.1 z.2 b,
    one ▸ Matrix.ext fun a b => by simp only [mul_apply, Matrix.sum_apply, of_apply, Fintype.sum_prod_type],
    (eventually_all.2 left).mono fun _ k => Matrix.ext fun a z => congrFun₂ (k z.1) a z.2,
    (eventually_all.2 right).mono fun _ k => Matrix.ext fun z b => congrFun₂ (k z.1) z.2 b⟩⟩

section

variable {G k : Type} [Group G] [Field k] {H : Subgroup G} {M : G → Matrix n n k} [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (h : IsExtended H M)

theorem induced_mul_into_one (x : G) : h.induced x * into H M 1 = into H M x :=
  Matrix.ext fun y j => (h.sum_mul (y.1.out⁻¹ * x) 1 y.2 j).trans (by rw [mul_one]; rfl)

theorem onto_one_mul_induced (x : G) : onto H M 1 * h.induced x⁻¹ = onto H M x := Matrix.ext fun i z => by
  simpa only [mul_apply, onto, IsExtended.induced_apply, of_apply, mul_assoc, inv_one, one_mul] using h.sum_mul 1 (x⁻¹ * z.1.out) i z.2

include h in
theorem sum_into_mul_onto : ∑ y : G ⧸ H, into H M y.out * onto H M y.out = 1 := by
  rw [← map_one h.induced]
  ext a b
  rw [IsExtended.induced_apply, mul_one, ← h.sum_mul, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

theorem into_one_mul {g : G} (mem : g ∈ H) : into H M 1 * M g = h.induced g * into H M 1 := by
  simpa only [inv_one, one_mul, mul_one] using (h.induced_mul_into (g := g) (x := 1) (by simpa using mem)).symm

end

end Exists

theorem nonempty_frame_induced {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup (GalK ℚ_[ℓ])} [Fintype (GalK ℚ_[ℓ] ⧸ H)]
    [DecidableEq (GalK ℚ_[ℓ] ⧸ H)] (isOpen : IsOpen (H : Set (GalK ℚ_[ℓ]))) {M : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)}
    (h : IsExtended H M) (F : Frame M) : Nonempty (Frame h.induced) := by
  have near : ∀ᶠ g in 𝓝 (1 : GalK ℚ_[ℓ]), g ∈ H := isOpen.mem_nhds H.one_mem
  have left : ∀ᶠ g in 𝓝 1, Fixes h.induced g (up (into H M 1) * F.U) :=
    (F.left.and near).mono fun g k => k.1.mul_left (Exists.into_one_mul h k.2)
  have right : ∀ᶠ g in 𝓝 1, FixesRows h.induced g (F.V * up (onto H M 1)) := (F.right.and near).mono fun g k => by
    rw [FixesRows, map_mul_alg, map_up, k.1, Matrix.mul_assoc, Matrix.mul_assoc, ← up_mul, ← up_mul, h.onto_mul_induced k.2]
  refine Exists.nonempty_frame_of_blocks (ι := GalK ℚ_[ℓ] ⧸ H) (fun y => up (h.induced y.out) * (up (into H M 1) * F.U).map (act y.out))
    (fun y => (F.V * up (onto H M 1)).map (act y.out) * up (h.induced y.out⁻¹)) ?_
    (fun y => ((tendsto_conj y.out).eventually left).mono fun g k => by simpa only [weil_zero] using k.weil 0)
    fun y => ((tendsto_conj y.out).eventually right).mono fun g k => Exists.fixesRows_act k
  rw [← up_one (ℓ := ℓ), ← Exists.sum_into_mul_onto h, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have middle : (up (into H M 1) * F.U).map (act y.out) * (F.V * up (onto H M 1)).map (act y.out) = up (into H M 1) * up (onto H M 1) := by
    rw [← map_mul_alg, Matrix.mul_assoc, ← Matrix.mul_assoc F.U, F.mul_eq, Matrix.one_mul, map_mul_alg, map_up, map_up]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), middle, Matrix.mul_assoc, ← Matrix.mul_assoc, ← up_mul, ← up_mul, ← up_mul,
    Exists.induced_mul_into_one, Exists.onto_one_mul_induced]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
