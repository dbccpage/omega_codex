import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Induced
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Coordinates
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Main

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Character FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace FontaineMazurTheory.Automorphy.CMFields.Above

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup Gal(Ω/ℚ)} {χ f : Gal(Ω/ℚ) → PadicAlgCl ℓ}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

theorem mem_functions_of_finite (E : Submodule ℚ_[ℓ] 𝕜) (fin : FiniteDimensional ℚ_[ℓ] E) (mem : ∀ g, f g ∈ E) (cont : Continuous f)
    (h : f ∈ Periods.deRhamAlgClosure ℓ Ω) : f ∈ functions ℓ Ω := by
  let b := Module.finBasis ℚ_[ℓ] E
  refine mem_functions_iff.2 ⟨_, fun x => b x, fun x g => b.coord x ⟨_, mem g⟩, fun x =>
    ⟨(b.coord x).continuous_of_finiteDimensional.comp (cont.subtype_mk _), ?_⟩,
    fun g => (congrArg E.subtype (b.sum_repr ⟨_, mem g⟩)).symm.trans (map_sum ..)⟩
  obtain ⟨l, hl⟩ := (b.coord x).exists_extend
  dsimp only
  rw [← hl]
  exact h l

theorem character_mem (hχ : IsFiniteCharacter H χ) (a b : Gal(Ω/ℚ)) : (fun g => χ (a * g * b)) ∈ functions ℓ Ω := by
  have smooth := Independence.isLocallyConstant hχ
  obtain ⟨N, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (smooth.isOpen_fiber 1) hχ.one.self_of_nhds
  refine mem_functions_of_finite _ (.span_of_finite _ smooth.range_finite) (fun _ => Submodule.subset_span ⟨_, rfl⟩)
    (smooth.continuous.comp (by fun_prop)) fun l => Periods.mem_deRham_of_level N fun u m g => congrArg l ?_
  have one : χ ((g * b)⁻¹ * u * (g * b)) = 1 := sub (N.isNormal'.conj_mem' u m _)
  have := Independence.mul_right hχ (a * g * b) ((Independence.ne_zero_iff hχ).1 (ne_zero_of_eq_one one))
  rw [one, mul_one] at this
  exact (congrArg χ (by group)).trans this

theorem entry_mem {F : Type} [Field F] [NumberField F] [Algebra F Ω] {r : ℕ} {ρ : Gal(Ω/F) →* GL (Fin r) 𝕜} (cont : Continuous ρ)
    (h : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ) {i j : Fin r} (inside : ∀ g, f (inclusion Ω F g) = (ρ g).val i j)
    (outside : ∀ g ∉ (inclusion Ω F).range, f g = 0) (a b : Gal(Ω/ℚ)) : (fun g => f (a * g * b)) ∈ functions ℓ Ω := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  replace cont : Continuous fun g => (ρ g).val := Units.continuous_val.comp cont
  obtain ⟨E, fin, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ cont
  have emb := isOpenEmbedding_inclusion Ω F
  have both (g) : f g ∈ E ∧ ContinuousAt f g := by
    rcases em (g ∈ (inclusion Ω F).range) with ⟨g, rfl⟩ | no
    · exact ⟨inside g ▸ mem g i j, emb.continuousAt_iff.1 ((cont.matrix_elem i j).congr fun g => (inside g).symm).continuousAt⟩
    · exact ⟨outside g no ▸ E.zero_mem, EventuallyEq.continuousAt (y := 0) (eventually_of_mem
        (((inclusion Ω F).range.isClosed_of_isOpen emb.isOpen_range).compl_mem_nhds no) outside)⟩
  refine mem_functions_of_finite E.toSubalgebra.toSubmodule fin (fun _ => (both _).1)
    ((continuous_iff_continuousAt.2 fun g => (both g).2).comp (by fun_prop)) fun l => ?_
  simpa only [mul_assoc, inv_inv, inv_mul_cancel_left] using DeRham.Kummer.conj_mem_deRham
    (h.extend_mem le_top (l ∘ₗ .proj i) (Pi.single j 1) (f := fun g => l (f g)) (fun g => by rw [inside]; simp)
      (fun g no => by rw [outside g no, map_zero]) (a * b)) a⁻¹

end

variable {n : Type} [Fintype n] [DecidableEq n] {𝔔 : ∀ p, PrimeAbove Ω p} {σ : PadicAlgCl ℓ →+* ℂ} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔}
  {p : Nat.Primes} {bad : Finset ℕ} {w j : ℕ} {φ : (𝔔 p).group}

theorem trace_eq_value [IsAlgClosed Ω] [Inputs.EllipticCurves] (h : IsComplete σ 𝒮) (E : AtEll.Embedding ℓ (𝔔 p)) {R : Gal(Ω/ℚ) →* Matrix n n 𝕜}
    (a : AtEll.IsAdmissible R) (F : Frame (R.comp (Periods.restrict E.e))) (ar : IsArithmetic bad ⊤ w fun g => (R g).trace)
    (belongs : Belongs σ 𝒮 w (fun g => (R g).trace) P) (pos : 0 < j) (deg : HasDegree j φ) :
    P.trace p j φ = σ (value ℓ (F.trace j (E.lift φ))) / (√(p : ℕ) : ℝ) ^ (j * w) := by
  obtain ⟨B⟩ := F.nonempty_basis
  obtain ⟨-, traces⟩ := (E.functor σ).traceOn_eq h ar a.mem belongs (B.weilDeligne E) (by simp)
    (fun _ _ _ deg => (a.localTrace_eq F (E.isWeil deg)).trans (B.trace_mat F (E.isWeil deg)).symm)
    fun j φ pos deg => by rw [E.eq]; exact B.exists_hasBounds a ar pos (E.isWeil deg)
  obtain ⟨k, zero, large⟩ := ((eventually_pow_eq_zero B).and
    ((P.finite p).finite_toSet.eventually_all.2 fun b _ => eventually_ge_atTop (b.power + 1))).exists
  obtain ⟨keeps, eq⟩ := traces k j φ pos deg
  rw [LinearMap.trace_restrict_eq_of_forall_mem _ _ (by simp [zero])] at eq
  rw [← B.trace_mat F (E.isWeil deg), ← trace_toLin'_eq]
  exact (congrArg Multiset.sum (Multiset.map_congr rfl fun b mem => by simp only [Block.traceOn, min_self, min_eq_right (large b mem)])).trans eq

theorem tendsto_restrict (e : Ω →+* 𝕜) : Tendsto (Periods.restrict e) (𝓝 1) (𝓝 1) := (AtEll.continuous_restrict e).tendsto' 1 1 (map_one _)

variable [Fintype (Gal(Ω/ℚ) ⧸ H)] [DecidableEq (Gal(Ω/ℚ) ⧸ H)] {M : Gal(Ω/ℚ) → Matrix n n (PadicAlgCl ℓ)} (isOpen : IsOpen (H : Set Gal(Ω/ℚ)))
include isOpen

theorem eventually_smul_eq : ∀ᶠ g : Gal(Ω/ℚ) in 𝓝 1, ∀ y : Gal(Ω/ℚ) ⧸ H, g • y = y :=
  let ⟨N, fixes⟩ := exists_level isOpen
  eventually_of_mem N.mem_nhds_one fixes

theorem IsExtended.eventually_comm (h : IsExtended H M) (e : Ω →+* 𝕜) (y : Gal(Ω/ℚ) ⧸ H) :
    ∀ᶠ g in 𝓝 1, projector 𝕜 n y * h.induced.comp (Periods.restrict e) g = h.induced.comp (Periods.restrict e) g * projector 𝕜 n y :=
  ((tendsto_restrict e).eventually (eventually_smul_eq isOpen)).mono fun _ k => h.projector_comm k y

theorem IsExtended.exists_frame (h : IsExtended H M) (hχ : IsFiniteCharacter H χ) {e : Ω →+* 𝕜} (F : Frame (h.induced.comp (Periods.restrict e)))
    {g : GalK ℚ_[ℓ]} (hg : IsWeil j g) : ∃ F' : Frame ((h.twist hχ).induced.comp (Periods.restrict e)),
      value ℓ (F'.trace j g) = ∑ y : Gal(Ω/ℚ) ⧸ H, χ (y.out⁻¹ * Periods.restrict e g * y.out) * partialTrace F (projector 𝕜 n y) j g := by
  have near : ∀ᶠ g in 𝓝 1, (h.twist hχ).induced.comp (Periods.restrict e) g = h.induced.comp (Periods.restrict e) g :=
    ((tendsto_restrict e).eventually ((eventually_smul_eq isOpen).and (eventually_all.2 fun z : Gal(Ω/ℚ) ⧸ H =>
      (Continuous.tendsto' (f := (z.out⁻¹ * · * z.out)) (by fun_prop) 1 1 (by simp)).eventually hχ.one))).mono fun _ k => h.induced_twist hχ k.1 k.2
  refine ⟨⟨F.ι, F.U, F.V, F.mul_eq, (F.left.and near).mono fun _ k => by rw [Fixes, k.2]; exact k.1,
    (F.right.and near).mono fun _ k => by rw [FixesRows, k.2]; exact k.1⟩, ?_⟩
  have diag (y : Gal(Ω/ℚ) ⧸ H) : up (projector 𝕜 n y) = diagonal fun z => if z.1 = y then 1 else 0 :=
    (diagonal_map (map_zero (algebraMap 𝕜 𝔹))).trans (by simp)
  change value ℓ (∑ a, (up ((h.twist hχ).induced (Periods.restrict e g)) * F.theta j g) a a) = _
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun y _ => .trans (congrArg _ ?_) (map_smul (value ℓ) _ _)
  rw [Matrix.trace, Fintype.sum_prod_type_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag, diag_apply, diagonal_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_apply, mul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases eq_or_ne z.1 y with rfl | ne
  · rw [up_apply, up_apply, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul]; rfl
  · have : F.theta j g z (y, i) = 0 := by simpa [diag, ne] using congrFun₂ (theta_comm F (h.eventually_comm isOpen e y) hg) z (y, i)
    simp [this]

theorem IsExtended.trace_twist [IsAlgClosed Ω] [Inputs.EllipticCurves] (h : IsExtended H M) (complete : IsComplete σ 𝒮) (E : AtEll.Embedding ℓ (𝔔 p))
    (a : AtEll.IsAdmissible h.induced) (F : Frame (h.induced.comp (Periods.restrict E.e))) (hχ : IsFiniteCharacter H χ)
    (ar : IsArithmetic bad H w (χ * fun g => (M g).trace)) (belongs : Belongs σ 𝒮 w (ind H (χ * fun g => (M g).trace)) P) (pos : 0 < j)
    (deg : HasDegree j φ) : P.trace p j φ =
      σ (∑ᶠ y : Gal(Ω/ℚ) ⧸ H, χ (y.out⁻¹ * φ * y.out) * partialTrace F (projector 𝕜 n y) j (E.lift φ)) / (√(p : ℕ) : ℝ) ^ (j * w) := by
  obtain ⟨F', eq⟩ := h.exists_frame isOpen hχ F (E.isWeil deg)
  have traces : (fun g => ((h.twist hχ).induced g).trace) = ind H (χ * fun g => (M g).trace) :=
    (h.twist hχ).trace_induced.trans (congrArg _ (funext fun _ => trace_smul ..))
  rw [trace_eq_value complete E (fun y z => mul_mem (character_mem hχ y.1.out⁻¹ z.1.out) (a y z)) F' (traces ▸ ar.induce) (traces ▸ belongs) pos deg,
    eq, E.restrict_lift, finsum_eq_sum_of_fintype]

end FontaineMazurTheory.Automorphy.CMFields.Above
