import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Order

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Galois
open Filter Topology Module
open Weights.Statement (NumberFieldGaloisGroup Place ResidueFieldSize IsFrobeniusAt IsInertiaAt IsNumberFieldGaloisRepresentation SmallTrace)
open Weights.Field (toQ below)

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Ring
variable {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]

theorem exists_isFrame (V : GalRep ℤ_[ℓ] O) {e : ℕ} (h : mults ℤ_[ℓ] O e ≤ .span ℤ_[ℓ] (V.ρ '' V.G)) :
    ∃ g, V.IsFrame e g := by
  let P := Submodule.span ℤ_[ℓ] (V.ρ '' V.G)
  let f (g : V.G) : P := ⟨V.ρ g, Submodule.subset_span ⟨g, g.2, rfl⟩⟩
  have := Module.finitePresentation_of_finite ℤ_[ℓ] P
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat (R := ℤ_[ℓ]) f <| eq_top_iff.2 fun x _ => by
    rw [← Submodule.apply_mem_span_image_iff_mem_span P.subtype_injective, ← Set.range_comp]
    exact Submodule.span_mono (by rintro _ ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩) x.2
  have rank : finrank ℤ_[ℓ] P = finrank ℤ_[ℓ] O := P.finrank_le.antisymm <|
    (LinearMap.finrank_range_of_inj (smul_right_injective O
      (pow_ne_zero e (NeZero.ne (ℓ : ℤ_[ℓ]))))).ge.trans (Submodule.finrank_mono h)
  let k := b.indexEquiv (finBasisOfFinrankEq _ _ rank)
  refine ⟨fun j => a (k.symm j), fun j => (a _).2, fun x hx => ?_⟩
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span P.subtype (b.mem_span ⟨x, h hx⟩))
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨k i, by simp [hb, f]⟩

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem exists_galRep {j : Γ →* GalQ} (emb : IsOpenEmbedding j) (r : Γ →* O)
    (cont : ∀ l : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ], Continuous fun g => l (r g)) {S : Finset ℕ} (two : 2 ∈ S) (three : 3 ∈ S)
    (unr : Unram S (r.ker.map j)) : ∃ V : GalRep ℤ_[ℓ] O, V.G = j.range ∧ V.S = S ∧ ∀ g, V.ρ (j g) = r g := by
  obtain ⟨ρ, e⟩ : ∃ ρ : GalQ → O, ∀ g, ρ (j g) = r g := ⟨_, emb.injective.extend_apply r 0⟩
  refine ⟨⟨j.range, ρ, by simpa using e 1, ?_, fun n => ?_, S, fun v σ hv hσ => ?_, two, three⟩, rfl, rfl, e⟩
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    rw [← map_mul, e, e, e, map_mul]
  · filter_upwards [(emb.isOpenMap _ (isOpen_level r n cont)).mem_nhds ⟨1, one_mem _, map_one j⟩]
    rintro _ ⟨g, ⟨y, hy⟩, rfl⟩
    refine ⟨⟨g, rfl⟩, y, ?_⟩
    rw [e, hy, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]
    rfl
  · obtain ⟨g, hg, rfl⟩ := unr v hv σ hσ
    exact ⟨⟨g, rfl⟩, (e g).trans hg⟩

end Ring

variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V}

def bad (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) : Set ℕ :=
  {p | p.Prime ∧ (p ≤ 3 ∨ (p : ℤ) ∣ NumberField.discr K ∨ ∃ (u : Place K) (σ : _), ↑p ∈ u.asIdeal ∧ IsInertiaAt u σ ∧ ρ σ ≠ 1)}

theorem finite_bad (h : IsNumberFieldGaloisRepresentation ρ) : (bad ρ).Finite := by
  obtain ⟨S, hS⟩ := exists_finset_of_cofinite h.unramified
  refine ((Set.finite_Iic 3).union ((NumberField.discr K).natAbs.primeFactors.finite_toSet.union S.finite_toSet)).subset ?_
  rintro p ⟨hp, h⟩
  refine h.imp id (.imp (fun d => ?_) fun ⟨u, σ, mem, hσ, ne⟩ => not_not.1 fun n => ne (hS u ?_ σ hσ))
  · exact Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 d, Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero K)⟩
  · rwa [(Weights.Field.natCast_mem_iff hp u).1 mem]

theorem nonempty_order [FiniteDimensional ℚ_[ℓ] V] (h : IsNumberFieldGaloisRepresentation ρ) : Nonempty (Order ℓ ρ) :=
  exists_order ρ (continuous_form h.continuous)

namespace Order
variable (D : Order ℓ ρ) {S : Finset ℕ} (hS : bad ρ ⊆ S)

include hS in
theorem exists_galRep : ∃ V : GalRep ℤ_[ℓ] D.O, V.G = (toQ K).range ∧ V.S = S ∧ ∀ g, V.ρ (toQ K g) = D.rep g := by
  refine Galois.exists_galRep (Weights.Field.isOpenEmbedding_toQ K) D.rep D.continuous
    (hS ⟨Nat.prime_two, .inl (by norm_num)⟩) (hS ⟨Nat.prime_three, .inl le_rfl⟩) fun v hv σ hσ => ?_
  obtain ⟨g, rfl⟩ := Weights.Field.inertia_mem_range (K := K) hσ.1 (fun d => hv (hS ⟨hσ.1, .inr (.inl d)⟩)) hσ.isInertia
  obtain ⟨u, e, hu⟩ := place_of_isInertia hσ
  refine ⟨g, D.injective ?_, rfl⟩
  rw [D.ι_rep, map_one]
  exact not_not.1 fun ne => hv (hS ⟨hσ.1, .inr (.inr ⟨u, g, (Weights.Field.natCast_mem_iff hσ.1 u).2 e, hu, ne⟩)⟩)

def galRep : GalRep ℤ_[ℓ] D.O := (D.exists_galRep hS).choose

@[simp] theorem galRep_G : (D.galRep hS).G = (toQ K).range := (D.exists_galRep hS).choose_spec.1
@[simp] theorem galRep_S : (D.galRep hS).S = S := (D.exists_galRep hS).choose_spec.2.1
@[simp] theorem galRep_toQ (g) : (D.galRep hS).ρ (toQ K g) = D.rep g := (D.exists_galRep hS).choose_spec.2.2 g

theorem galRep_span : Submodule.span ℤ_[ℓ] ((D.galRep hS).ρ '' (D.galRep hS).G) = ⊤ := by
  rw [← D.span]
  congr 1
  ext x
  simp

theorem exists_isFrame : ∃ g, (D.galRep hS).IsFrame 0 g := Galois.exists_isFrame _ (le_top.trans (D.galRep_span hS).ge)

theorem small [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V] (I : Index) (ss : ρ.IsSemisimpleRepresentation) {C θ : ℝ}
    (h : ∀ᶠ u : Place K in cofinite, (ResidueFieldSize u).Prime → ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)) :
    Shtuka.Small (fun _ : I => D.galRep hS) D.tr where
  comm := D.tr_comm
  nondeg _ := D.tr_nondeg ss
  free := inferInstance
  finite := inferInstance
  nontrivial := D.ι.domain_nontrivial
  degree := ⟨_, .of_forall fun _ => le_rfl⟩
  frame := ⟨0, .of_forall fun _ => D.exists_isFrame hS⟩
  ramified := ⟨1, by simpa using I.tendsto.eventually_ge_atTop _⟩
  traces := by
    obtain ⟨T, hT⟩ := exists_finset_of_cofinite h
    obtain ⟨n, a, b, c⟩ : ∃ n : ℕ, T.sup id < n ∧ C ≤ n ∧ 1 + θ ≤ n := ((eventually_gt_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _))).exists
    refine ⟨n, .of_forall fun _ v hp le _ mem => ?_⟩
    obtain ⟨g, e⟩ := (D.galRep_G hS).le mem
    obtain ⟨u, hu, F⟩ := place_of_isFrob (e ▸ AlgebraicPrime.isFrob_frob hp)
    obtain ⟨t, ht, bound⟩ := hT u (fun m => by
      rw [Weights.Field.below_eq_of_placeNorm_eq hp hu] at m
      exact (a.trans_le le).not_ge (Finset.le_sup (f := id) m)) (hu ▸ hp) g F
    have p1 : (1 : ℝ) ≤ v.p := mod_cast hp.one_le
    refine ⟨1, t, one_ne_zero, by simpa using one_le_pow₀ (a := (v.p : ℤ)) (mod_cast hp.one_le), ?_,
      PadicInt.ext (by simp [← e, D.coe_tr, D.ι_rep, ht])⟩
    have : |(t : ℝ)| ≤ v.p ^ n :=
      calc _ ≤ v.p * (v.p : ℝ) ^ θ := (hu ▸ bound).trans (by gcongr; exact b.trans (mod_cast le))
        _ = (v.p : ℝ) ^ (1 + θ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
        _ ≤ _ := by rw [← Real.rpow_natCast]; gcongr
    exact mod_cast this

end Order
end ShtukaTheory.Galois
