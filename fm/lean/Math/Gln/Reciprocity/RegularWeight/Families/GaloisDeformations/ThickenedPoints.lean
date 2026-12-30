import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.UltralimitOfQuotients

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.UltralimitQuotients

namespace ChangeOfWeight.KrullIntersectionThickenedPoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem kills (h1 : T.SmoothPointLift) (hS : SerEx) (hA : TanAdd) (hR : RelTan) {ϖ : OE E} {b N d G : ℕ}
    {R₀ R A : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {Q : Pres f} {xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R}
    (K : Cht ϖ b N G Q A xb) (J : Ideal R₀.R) (𝔮 : Ideal R.R) (ξ : OPt R) (a : OPt A)
    (fd : FiniteDimensional ℚ_[l] E) (hϖ : Unif ϖ) (near : Near ϖ (2 * b + 1) N (xb.comp Q.g) (ξ.comp Q.g) a)
    (ht : TanLe J d (ξ.comp f)) (hq : 𝔮.IsPrime) (hJ : J.map f ≤ 𝔮) (h0 : 𝔮 ≤ RingHom.ker ξ)
    (hd : (d + G + 1 : ℕ) ≤ quotientKrullDim R 𝔮) (C : Type) [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l)
    (hl : IsUnit (l : C)) (nil : IsNilpotent (RingHom.ker π)) (ψ : R.R →ₐ[OE E] C) (hψ : π.comp ψ = ξ.pt)
    (hJψ : J.map f ≤ RingHom.ker ψ) : 𝔮 ≤ RingHom.ker ψ := by
  obtain ⟨r, hr, V, L, hVL⟩ := K.rank a
  obtain ⟨T⟩ := (hS l E fd).1 R₀ r
  let κ : Fin r → Q.S.P.R := fun i => ∑ j, L i j • (Q.S.Y j - algebraMap _ _ (ξ (Q.g (Q.S.Y j))))
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := T.cop.up Q.S.P (fun _ => Q.S.ι) κ fun i =>
    FamilyVanishing.ker_max (ξ.comp Q.g) (by simp [κ])
  have t1' : ∀ s, t (T.ι s) = Q.S.ι s := AlgHom.congr_fun (t1 ())
  have hf : ∀ s, Q.g (Q.S.ι s) = f s := AlgHom.congr_fun Q.comp
  have c1 : (Q.g.comp t).comp T.ι = f := AlgHom.ext fun s => by simp [t1', hf]
  have hI : (J.map T.ι).map (Q.g.comp t) ≤ J.map f := Ideal.map_le_iff_le_comap.2
    (Ideal.map_le_iff_le_comap.2 fun s hs => by
      simpa [t1', hf] using Ideal.mem_map_of_mem f hs)
  have tan : TanLe (J.map T.ι) (d + r) (ξ.comp (Q.g.comp t)) := hA l E R₀ r d T J _ fd
    (fun s hs => h0 (hJ (hI (Ideal.mem_map_of_mem _ hs)))) (by rw [AlgHom.comp_assoc, c1]; exact ht)
  have rel : ∀ δ ∈ Tan R (J.map f) ξ.pt, (∀ s, δ ((Q.g.comp t) s) = 0) → δ = 0 := fun δ hδ hz => by
    refine hR l E ϖ b N G R₀ R A f Q xb K _ ξ _ fd hϖ near δ hδ
      (fun s => by simpa [t1', hf] using hz (T.ι s)) ?_
    rw [hVL]
    refine FamilyVanishing.vanish V L _ fun i => ?_
    have one : δ 1 = 0 := by simpa [t1', hf] using hz 1
    have := hz (T.Y i)
    rw [AlgHom.comp_apply, t2] at this
    simpa [κ, Algebra.algebraMap_eq_smul_one, one] using this
  exact (h1 l E T.P R (J.map T.ι) (Q.g.comp t) ξ 𝔮 (J.map f) (d + r) fd hq hJ hI h0
    (le_trans (by exact_mod_cast (by omega : d + r + 1 ≤ d + G + 1)) hd) tan rel C π hl nil).1 ψ hψ hJψ

end ChangeOfWeight.KrullIntersectionThickenedPoints
