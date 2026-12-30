import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main

set_option autoImplicit false

open Matrix Module.End

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open ReciprocityAllWeights.WeightMonodromy₂

section
variable {k k' n : Type} [Field k] [Field k'] [Fintype n] [DecidableEq n] {Q : ℕ} {w : ℤ}

def mapVec (σ : k →+* k') : (n → k) →ₛₗ[σ] n → k' := ⟨⟨(σ ∘ ·), fun _ _ => funext fun _ => σ.map_add _ _⟩, fun _ _ => funext fun _ => σ.map_mul _ _⟩

theorem mapVec_pow (σ : k →+* k') (A : Matrix n n k) (i : ℕ) (v : n → k) : A.map σ ^ i *ᵥ mapVec σ v = mapVec σ (A ^ i *ᵥ v) :=
  funext fun j => ((σ.map_mulVec _ v j).trans (congrArg (fun B => (B *ᵥ mapVec σ v) j) (map_pow σ.mapMatrix A i))).symm

theorem mapVec_mem (σ : k →+* k') {A : Matrix n n k} {v : n → k} (hv : v ∈ weightPart A Q w) : mapVec σ v ∈ weightPart (A.map σ) Q w := by
  refine (show weightPart A Q w ≤ (weightPart (A.map σ) Q w).comap (mapVec σ) from iSup₂_le fun α hα v hv => ?_) hv
  refine Submodule.mem_iSup_of_mem (σ α) (Submodule.mem_iSup_of_mem (fun e => hα (e.comp σ)) (mem_iff.2 ((mem_iff.1 hv).imp fun j hj => ?_)))
  have : A.map σ - σ α • 1 = (A - α • 1).map σ := by
    ext a b
    simp [Matrix.one_apply, apply_ite σ]
  rw [this, mapVec_pow, hj, map_zero]

theorem isPure_map (σ : k ≃+* k') {Φ N : Matrix n n k} (h : IsPure Φ N Q w) : IsPure (Φ.map σ.toRingHom) (N.map σ.toRingHom) Q w := by
  have back (v : n → k) : mapVec σ.symm.toRingHom (mapVec σ.toRingHom v) = v := funext fun _ => σ.symm_apply_apply _
  have onto : Function.Surjective (mapVec (n := n) σ.toRingHom) := fun v => ⟨mapVec σ.symm.toRingHom v, funext fun _ => σ.apply_symm_apply _⟩
  have down {m v} (hv : mapVec σ.toRingHom v ∈ weightPart (Φ.map σ.toRingHom) Q m) : v ∈ weightPart Φ Q m := by
    have := mapVec_mem σ.symm.toRingHom hv
    rwa [back, show (Φ.map σ.toRingHom).map σ.symm.toRingHom = Φ from Matrix.ext fun _ _ => σ.symm_apply_apply _] at this
  refine ⟨top_unique fun v _ => ?_, fun i => ⟨fun v hv => ?_, fun u hu v hv e => ?_, fun v hv => ?_⟩⟩ <;> obtain ⟨v, rfl⟩ := onto v
  · have le : ⨆ i : ℤ, weightPart Φ Q (w + i) ≤ (⨆ i : ℤ, weightPart (Φ.map σ.toRingHom) Q (w + i)).comap (mapVec σ.toRingHom) :=
      iSup_le fun i u hu => Submodule.mem_iSup_of_mem i (mapVec_mem _ hu)
    exact le (x := v) (h.1 ▸ trivial)
  · rw [mapVec_pow]
    exact mapVec_mem _ ((h.2 i).mapsTo (down hv))
  · obtain ⟨u, rfl⟩ := onto u
    rw [mapVec_pow, mapVec_pow] at e
    exact congrArg _ ((h.2 i).injOn (down hu) (down hv) (Function.LeftInverse.injective back e))
  · obtain ⟨u, hu, rfl⟩ := (h.2 i).surjOn (down hv)
    exact ⟨_, mapVec_mem _ hu, mapVec_pow ..⟩

theorem weightPart_le {A B : Matrix n n k} (comm : Commute A B) (nil : IsNilpotent (A - B)) : weightPart B Q w ≤ weightPart A Q w := by
  refine iSup₂_mono fun α _ v hv => ?_
  obtain ⟨a, ha⟩ := nil
  obtain ⟨b, hb⟩ := mem_iff.1 hv
  have c : Commute (A - B) (B - α • 1) := (comm.sub_left (.refl B)).sub_right ((Commute.one_right _).smul_right α)
  refine mem_iff.2 ⟨a + b, ?_⟩
  rw [← sub_add_sub_cancel A B, c.add_pow', sum_mulVec]
  refine Finset.sum_eq_zero fun m hm => ?_
  have : m.1 + m.2 = a + b := by simpa using hm
  rw [smul_mulVec, ← mulVec_mulVec]
  rcases le_total a m.1 with le | le
  · rw [pow_eq_zero_of_le le ha, zero_mulVec, smul_zero]
  · rw [show m.2 = m.2 - b + b by omega, pow_add, ← mulVec_mulVec, hb, mulVec_zero, mulVec_zero, smul_zero]
end

variable {x : WeilDeligneTheory.Pt} {n Q : ℕ} {w : ℤ} {V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n} {Φ : x.W}

theorem isPure_iff_frobeniusSemisimplification (h : V.IsFrobeniusSemisimplification V') (deg : WeilDeligneTheory.deg x.k x.P Φ = -1) : IsPure (V.ρ Φ) V.N Q w ↔ IsPure (V'.ρ Φ) V'.N Q w := by
  obtain ⟨N, F, u, frob, nil, comm, -, eq⟩ := h
  have one := (WeilDeligneTheory.weil.ker x _ (inv_mem F.2)).2.2 frob
  have zero : WeilDeligneTheory.deg x.k x.P (F⁻¹ * Φ : x.W) = 0 := (WeilDeligneTheory.weil.mul x _ (inv_mem F.2) _ Φ.2).trans (by rw [one, deg, add_neg_cancel])
  have neg : WeilDeligneTheory.deg x.k x.P F = -1 := by
    have := WeilDeligneTheory.weil.mul x _ F.2 _ (F⁻¹ * Φ).2
    rw [← Subgroup.coe_mul, mul_inv_cancel_left, deg, zero, add_zero] at this
    exact this.symm
  have right : V'.ρ Φ * u.val = V.ρ Φ := by rw [eq, deg, _root_.zpow_neg_one, Units.inv_mul_cancel_right]
  have left : u.val * V'.ρ Φ = V.ρ Φ := by
    rw [← mul_inv_cancel_left F Φ, map_mul, map_mul V.ρ, eq F, eq (F⁻¹ * Φ), zero, neg, zpow_zero, Units.val_one, mul_one, _root_.zpow_neg_one,
      ← mul_assoc, ← mul_assoc, comm.eq, Units.mul_inv_cancel_right]
  have c : Commute (V'.ρ Φ) u.val := right.trans left.symm
  have d : Commute (V'.ρ Φ) (V.ρ Φ) := right ▸ (Commute.refl _).mul_right c
  have e : IsNilpotent (V.ρ Φ - V'.ρ Φ) := by
    rw [← right, ← mul_sub_one]
    exact (c.sub_right (.one_right _)).isNilpotent_mul_left nil
  have same (m : ℤ) : weightPart (V.ρ Φ) Q m = weightPart (V'.ρ Φ) Q m :=
    (weightPart_le d (neg_sub (V.ρ Φ) _ ▸ e.neg)).antisymm (weightPart_le d.symm e)
  simp only [IsPure, same, N]

theorem isPure_of_par (h : V.par = V'.par) (deg : WeilDeligneTheory.deg x.k x.P Φ = -1) (pure : IsPure (V'.ρ Φ) V'.N Q w) : IsPure (V.ρ Φ) V.N Q w := by
  have facts := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  obtain ⟨⟨U, a⟩, b⟩ := facts.fss x n V
  obtain ⟨⟨U', a'⟩, b'⟩ := facts.fss x n V'
  obtain ⟨X, N, ρ⟩ := (facts.inj x n U U').2 (b U a).1 (b' U' a').1 ((b U a).2.trans (h.trans (b' U' a').2.symm))
  have inv {A B : WeilDeligneTheory.Mat n ℂ} (e : X.val * A = B * X.val) : A * X⁻¹.val = X⁻¹.val * B := (SemiconjBy.units_inv_symm_left e).symm
  exact (isPure_iff_frobeniusSemisimplification a deg).2 (((isPure_iff_frobeniusSemisimplification a' deg).1 pure).of_retract X.inv_mul (ρ Φ).symm (inv (ρ Φ)) N.symm (inv N))

end LocalLanglandsTheory.ConjugatesUnderAutComplex
