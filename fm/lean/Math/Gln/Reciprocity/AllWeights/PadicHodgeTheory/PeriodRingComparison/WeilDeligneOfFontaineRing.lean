import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.MonodromyScaling
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Existence

open PeriodRingTheory NumberField IsDedekindDomain Matrix Filter Topology FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.LocalGlobalCompatibility

variable {ℓ r : ℕ} [Fact ℓ.Prime] {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

theorem isFontaine_of_basis {x : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) 𝕜} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P 𝕜 r} (along : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1)
    (H : OpenSubgroup (GalK ℚ_[ℓ])) (le : ∀ g ∈ H, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k) {A A' : Matrix (Fin r) (Fin r) 𝔹} (inv : A' * A = 1)
    (fixes : ∀ g ∈ H, Fixes (fun g => M (Periods.restrict e g)) g A) (der_eq : A.map (der ℓ) = A * up V.N)
    (weil_eq : ∀ (φ : x.W) (g : GalK ℚ_[ℓ]) (j : ℕ), Periods.restrict e g = φ → (∀ z : CharactersWithLocalConditions.Zb, φ.val⁻¹ • z - z ^ ℓ ^ j ∈ x.P) →
      up (M (Periods.restrict e g)) * A.map (weil j g) = A * up (V.ρ φ)) : IsFontaine x M V := by
  have := x.max
  obtain ⟨ε, mem, val, scalar⟩ := exists_idempotent (ℓ := ℓ) (s := (H : Set (GalK ℚ_[ℓ]))) H.mem_nhds_one
  have const := fixed_le H.mem_nhds_one mem
  have rows (g) (m : g ∈ H) : FixesRows (fun g => M (Periods.restrict e g)) g A' := left_inv_eq_right_inv (a := A.map (act g))
    (by rw [← map_mul_alg, inv]; simp) (mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, fixes g m, inv]))
  obtain ⟨b, hb⟩ : ∃ b : (Fin r → 𝕜) →ₗ[𝕜] Fin r → 𝔹, ∀ y, replicateCol Unit (b y) = (ε • A) * up (replicateCol Unit y) :=
    ⟨(ε • A).mulVecLin.restrictScalars 𝕜 ∘ₗ (Algebra.linearMap 𝕜 𝔹).compLeft (Fin r), fun _ => rfl⟩
  refine ⟨e, H, value ℓ, b, along, le, fun y y' eq => funext fun a => ?_, le_antisymm ?_ (Submodule.span_le.2 fun d ⟨fixed, point⟩ => ?_),
    fun y => replicateCol_injective (ι := Unit) ?_, fun φ g j eq deg y => replicateCol_injective (ι := Unit) ?_⟩
  · have back (y) : value ℓ ((A' * replicateCol Unit (b y)) a ()) = y a := by
      rw [hb, ← Matrix.mul_assoc, Matrix.mul_smul, inv, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, up_apply, mul_comm,
        ← Algebra.smul_def, map_smul, val, smul_eq_mul, mul_one]; rfl
    rw [← back y, eq, back]
  · rintro _ ⟨y, rfl⟩
    refine Submodule.subset_span ⟨fun g m => replicateCol_injective (ι := Unit) ?_, fun c m => replicateCol_injective (ι := Unit) ?_⟩
    · rw [Summand.col_action, hb, weil_zero, map_mul_alg, map_up, map_smul_alg, mem g m, ← Matrix.mul_assoc, Matrix.mul_smul, fixes g m]
    · change c • replicateCol Unit (b y) = value ℓ c • replicateCol Unit (b y)
      rw [hb, Matrix.smul_mul, smul_smul, scalar c m, smul_assoc]
  · have one := point ε mem
    rw [val, one_smul] at one
    have col (g) (m : g ∈ H) : Fixes (fun g => M (Periods.restrict e g)) g (replicateCol Unit d) := by
      rw [Fixes, ← weil_zero, ← Summand.col_action (ρ := fun g => M (Periods.restrict e g)), fixed g m]
    refine ⟨fun a => value ℓ ((A' * replicateCol Unit d) a ()), replicateCol_injective (ι := Unit) ?_⟩
    have key : ε • up (replicateCol Unit fun a => value ℓ ((A' * replicateCol Unit d) a ())) = ε • (A' * replicateCol Unit d) := Matrix.ext fun a u => by
      rw [Matrix.smul_apply _ (A' * _), smul_eq_mul, mul_comm, scalar _ fun g m => (rows g m).act_mul (col g m) a u, Algebra.smul_def, mul_comm]; rfl
    rw [hb, Matrix.smul_mul, ← Matrix.mul_smul, key, Matrix.mul_smul, ← Matrix.mul_assoc, mul_eq_one_comm.1 inv, Matrix.one_mul]
    exact congrArg (replicateCol Unit) one
  · have flat : (ε • A).map (der ℓ) = ε • A.map (der ℓ) := by ext; simp [der_mul, der_constant const]
    change (replicateCol Unit (b y)).map (der ℓ) = _
    rw [hb, hb, map_mul_up, flat, der_eq, replicateCol_mulVec, up_mul, ← Matrix.smul_mul, Matrix.mul_assoc]
  · let E : Embedding ℓ (⟨x.P, x.max, (along _).2 (by simpa using FontaineMazurTheory.Character.Adic.norm_prime_lt ℓ)⟩ : Parameters.PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩) :=
      ⟨e, rfl, along⟩
    have w := E.isWeil (φ := ⟨φ, (WeilDeligneTheory.weilGroup_le_loc φ.2).1⟩) deg
    rw [restrict_injective e ((E.restrict_lift _).trans eq.symm)] at w
    rw [Summand.col_action, hb, hb, map_mul_alg, map_up, map_smul_alg, w.constant const, ← Matrix.mul_assoc, Matrix.mul_smul, weil_eq φ g j eq deg,
      replicateCol_mulVec, up_mul, ← Matrix.smul_mul, Matrix.mul_assoc]

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {v : HeightOneSpectrum (𝓞 F)}

theorem IsFontaineWeilDeligneAt.isFontaine {β : FontaineRing ℓ →ₐ[𝕜] 𝔹} (hβ : IsFromFontaine β) (along : PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P)
    {V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P 𝕜 r} (h : IsFontaineWeilDeligneAt R e V) : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V := by
  have := (WeilDeligneTheory.ptV F v).max
  obtain ⟨-, H, W, isOpen, le, fixes, mono, action⟩ := h
  obtain ⟨Y, scale, comm⟩ := exists_scale V (neg_ne_zero.2 (NeZero.ne (ℓ : 𝕜)))
  have mul (A B : Matrix (Fin r) (Fin r) (FontaineRing ℓ)) : (A * B).map β = A.map β * B.map β := Matrix.map_mul (f := β.toRingHom)
  have num (X : Matrix (Fin r) (Fin r) 𝕜) : (X.map (algebraMap 𝕜 (FontaineRing ℓ))).map β = up X := Matrix.ext fun a b => β.commutes _
  have moves {g} (m : PadicHodge.res e g ∈ CharactersWithLocalConditions.Gal F) :
      (PadicHodge.act PadicHodge.σS (localRep R e) g W.val).map β = up (matrixOf R (Periods.restrict e g)) * (W.val.map β).map (act g) := by
    rw [PadicHodge.act, mul, num, localRep_val m, res_eq]
    exact congrArg _ (Matrix.ext fun a b => hβ.act g _)
  refine isFontaine_of_basis (A := W.val.map β * up Y.val) (A' := up Y⁻¹.val * W⁻¹.val.map β) along ⟨H, isOpen⟩ (fun g m => res_eq e g ▸ le m) ?_
    (fun g m => ?_) ?_ fun φ g j eq deg => ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W⁻¹.val.map β), ← mul, Units.inv_mul, Matrix.map_one β (map_zero _) (map_one _), Matrix.one_mul,
      ← up_mul, Units.inv_mul, up_one]
  · rw [Fixes, map_mul_alg, map_up, ← Matrix.mul_assoc, ← moves (le m), fixes g m]
  · have : (W.val.map β).map (der ℓ) = -(ℓ : 𝕜) • (W.val.map (PadicHodge.BstMonodromy.baseChange 𝕜)).map β := Matrix.ext fun a b => hβ.der _
    rw [map_mul_up, this, mono, mul, num, Matrix.mul_assoc, ← up_mul, scale, map_smul, up_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · have same : PadicHodge.res e g = φ := (res_eq e g).trans eq
    have m : PadicHodge.res e g ∈ CharactersWithLocalConditions.Gal F := same ▸ (WeilDeligneTheory.weilGroup_le_loc φ.2).2
    have key := congrArg (·.map β) (action g m 0 j (deg_of_frobenius this along (same ▸ deg)))
    have iter (Z : Matrix (Fin r) (Fin r) (FontaineRing ℓ)) : (Z.map (PadicHodge.algClosureTensorMap PadicHodge.φS)^[j]).map β = (Z.map β).map (frob ℓ ^ j) := Matrix.ext fun a b => by
      rw [AlgHom.coe_pow]; exact Function.Semiconj.iterate_right hβ.frob j _
    have swap : ((W.val.map β).map (act g)).map (frob ℓ ^ j) = (W.val.map β).map (weil j g) :=
      Matrix.ext fun a b => (AlgHom.congr_fun ((commute_frob g).pow_right j).eq _).symm
    dsimp only at key
    rw [iter, moves m, map_mul_alg, map_up, swap, Function.iterate_zero, Matrix.map_id, mul, num, same,
      show WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) φ.val = V.ρ φ from dif_pos φ.2] at key
    rw [map_mul_alg, map_up, ← Matrix.mul_assoc, key, Matrix.mul_assoc, Matrix.mul_assoc, ← up_mul, ← up_mul]
    exact congrArg (fun X => W.val.map β * up X) (comm φ).symm

end ReciprocityAllWeights.LocalGlobalCompatibility
