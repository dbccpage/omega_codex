import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing TrivSqZeroExt

noncomputable section
namespace FramedDeformation.CompleteLocalDualNumbers
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

abbrev CompleteLocalDualNumbers₂ (P : CompleteNoetherianLocalAlgebra E) : Type := TrivSqZeroExt P.R P.R

variable (P : CompleteNoetherianLocalAlgebra E)

instance dnFin : Module.Finite P.R (CompleteLocalDualNumbers₂ P) :=
  inferInstanceAs (Module.Finite P.R (P.R × P.R))
instance dnNoeth : IsNoetherianRing (CompleteLocalDualNumbers₂ P) :=
  have : IsScalarTower P.R (CompleteLocalDualNumbers₂ P) (CompleteLocalDualNumbers₂ P) := IsScalarTower.right (R := P.R) (A := CompleteLocalDualNumbers₂ P)
  IsNoetherianRing.of_finite P.R (CompleteLocalDualNumbers₂ P)
instance dnNontriv : Nontrivial (CompleteLocalDualNumbers₂ P) :=
  (inl_injective (R := P.R) (M := P.R)).nontrivial
instance dnLocal : IsLocalRing (CompleteLocalDualNumbers₂ P) := .of_nonunits_add fun a b ha hb => by
  simp only [mem_nonunits_iff, isUnit_iff_isUnit_fst, fst_add] at *
  exact nonunits_add ha hb

theorem dn_mem (x : CompleteLocalDualNumbers₂ P) : x ∈ maximalIdeal (CompleteLocalDualNumbers₂ P) ↔ x.fst ∈ maximalIdeal P.R := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]

theorem dn_sq : maximalIdeal (CompleteLocalDualNumbers₂ P) ^ (1 + 1) ≤
    (maximalIdeal P.R).map (algebraMap P.R (CompleteLocalDualNumbers₂ P)) := by
  have key : ∀ x : CompleteLocalDualNumbers₂ P, x.fst ∈ maximalIdeal P.R → x.snd ∈ maximalIdeal P.R →
      x ∈ (maximalIdeal P.R).map (algebraMap P.R (CompleteLocalDualNumbers₂ P)) := fun x h1 h2 => by
    have e : x = algebraMap P.R (CompleteLocalDualNumbers₂ P) x.fst + algebraMap P.R (CompleteLocalDualNumbers₂ P) x.snd * inr 1 := by
      ext <;> simp [algebraMap_eq_inl']
    rw [e]
    exact add_mem (Ideal.mem_map_of_mem _ h1) (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h2))
  rw [one_add_one_eq_two, pow_two]
  refine Ideal.mul_le.2 fun a ha b hb => key _ ?_ ?_
  · rw [fst_mul]
    exact Ideal.mul_mem_left _ _ ((dn_mem P b).1 hb)
  · have ha' := (dn_mem P a).1 ha
    have hb' := (dn_mem P b).1 hb
    simp only [snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact add_mem (Ideal.mul_mem_right _ _ ha') (Ideal.mul_mem_left _ _ hb')

theorem dn_le : (maximalIdeal P.R).map (algebraMap P.R (CompleteLocalDualNumbers₂ P)) ≤ maximalIdeal (CompleteLocalDualNumbers₂ P) :=
  Ideal.map_le_iff_le_comap.2 fun a ha => (dn_mem P _).2 (by simpa [algebraMap_eq_inl'] using ha)

theorem dn_compl : IsAdicComplete (maximalIdeal (CompleteLocalDualNumbers₂ P)) (CompleteLocalDualNumbers₂ P) := by
  have := P.complete
  have h0 : IsPrecomplete (maximalIdeal P.R) (CompleteLocalDualNumbers₂ P) := LocalLiftingRing.A.prec_fin _
  have h1 : IsPrecomplete ((maximalIdeal P.R).map (algebraMap P.R (CompleteLocalDualNumbers₂ P))) (CompleteLocalDualNumbers₂ P) :=
    IsPrecomplete.map_algebraMap_iff.2 h0
  have h2 : IsPrecomplete (maximalIdeal (CompleteLocalDualNumbers₂ P)) (CompleteLocalDualNumbers₂ P) := LocalLiftingRing.prec_cof 1 (dn_sq P) (dn_le P)
  have h3 : IsHausdorff (maximalIdeal (CompleteLocalDualNumbers₂ P)) (CompleteLocalDualNumbers₂ P) :=
    .of_isLocalRing _ _ (maximalIdeal.isMaximal _).ne_top
  exact ⟨⟩

def dualNumbersCompleteLocal : CompleteNoetherianLocalAlgebra E where
  R := CompleteLocalDualNumbers₂ P
  complete := dn_compl P
  lam := fun o ho => (dn_mem P _).2 (by simpa [algebraMap_eq_inl'] using P.lam o ho)
  res := fun r => by
    obtain ⟨o, ho⟩ := P.res r.fst
    exact ⟨o, (dn_mem P _).2 (by simpa [algebraMap_eq_inl'] using ho)⟩

end FramedDeformation.CompleteLocalDualNumbers
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing TrivSqZeroExt

noncomputable section
namespace FramedDeformation.PowerSeriesPresentation
open FramedDeformation.UltralimitQuotients FramedDeformation.CompleteLocalDualNumbers
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem der_ex {R₀ P : CompleteNoetherianLocalAlgebra E} {n : ℕ} {f : R₀.R →ₐ[OE E] P.R} {x : Fin n → P.R}
    (h : IsCop (ι := Unit) (fun _ => R₀) n P (fun _ => f) x) (j : Fin n) :
    ∃ D : P.R →ₗ[OE E] P.R, (∀ a b, D (a * b) = a * D b + b * D a) ∧ (∀ a, D (f a) = 0) ∧
      ∀ i, D (x i) = if i = j then 1 else 0 := by
  let T := dualNumbersCompleteLocal P
  let u : Fin n → T.R := fun i => (inl (x i) + if i = j then inr 1 else 0 : CompleteLocalDualNumbers₂ P)
  have hu : ∀ i, u i ∈ maximalIdeal T.R := fun i => (dn_mem P _).2 (by
    have : (u i : CompleteLocalDualNumbers₂ P).fst = x i := by
      simp only [u]
      split_ifs <;> simp
    rw [this]
    exact h.mem i)
  let i₀ : R₀.R →ₐ[OE E] T.R := (inlAlgHom (OE E) P.R P.R).comp f
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := h.up T (fun _ => i₀) u hu
  have h1' : ∀ a, (φ (f a) : CompleteLocalDualNumbers₂ P) = inl (f a) := fun a => AlgHom.congr_fun (h1 ()) a
  let pr : T.R →ₐ[OE E] P.R := fstHom (OE E) P.R P.R
  have hf : pr.comp φ = AlgHom.id _ _ :=
    (h.up P (fun _ => f) x h.mem).unique
      ⟨fun _ => AlgHom.ext fun a => by
        show (φ (f a) : CompleteLocalDualNumbers₂ P).fst = f a
        rw [h1', fst_inl],
       fun i => by
        show (φ (x i) : CompleteLocalDualNumbers₂ P).fst = x i
        rw [h2]
        simp only [u]
        split_ifs <;> simp⟩
      ⟨fun _ => rfl, fun _ => rfl⟩
  have hf' : ∀ a, (φ a : CompleteLocalDualNumbers₂ P).fst = a := fun a => AlgHom.congr_fun hf a
  refine ⟨{ toFun := fun a => (φ a : CompleteLocalDualNumbers₂ P).snd
            map_add' := fun a b => by rw [map_add]; exact snd_add _ _
            map_smul' := fun c a => by rw [map_smul]; exact snd_smul _ _ }, fun a b => ?_,
    fun a => ?_, fun i => ?_⟩
  · show (φ (a * b) : CompleteLocalDualNumbers₂ P).snd = a * (φ b : CompleteLocalDualNumbers₂ P).snd + b * (φ a : CompleteLocalDualNumbers₂ P).snd
    rw [map_mul]
    have := snd_mul (φ a : CompleteLocalDualNumbers₂ P) (φ b : CompleteLocalDualNumbers₂ P)
    rw [hf', hf'] at this
    exact this.trans (by simp [MulOpposite.smul_eq_mul_unop, mul_comm])
  · show (φ (f a) : CompleteLocalDualNumbers₂ P).snd = 0
    rw [h1', snd_inl]
  · show (φ (x i) : CompleteLocalDualNumbers₂ P).snd = _
    rw [h2]
    simp only [u]
    split_ifs <;> simp

theorem ser_ex (fd : FiniteDimensional ℚ_[l] E) (R₀ : CompleteNoetherianLocalAlgebra E) (n : ℕ) : Nonempty (Ser R₀ n) := by
  obtain ⟨⟨P, f, x, h⟩, -⟩ := PolarisedDeformation.C.cop l E Unit (fun _ => R₀) n fd
  have h' : IsCop (ι := Unit) (fun _ => R₀) n P (fun _ => f ()) x := h
  choose D h1 h2 h3 using der_ex h'
  exact ⟨{ P := P, ι := f (), Y := x, D := D, cop := h', mul := h1, base := h2, var := h3 }⟩

theorem pres_ex (fd : FiniteDimensional ℚ_[l] E) (R₀ R : CompleteNoetherianLocalAlgebra E) (f : R₀.R →ₐ[OE E] R.R) :
    Nonempty (Pres f) := by
  obtain ⟨n, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (maximalIdeal R.R))
  have hm : ∀ i, t i ∈ maximalIdeal R.R := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨S⟩ := ser_ex fd R₀ n
  obtain ⟨g, ⟨g1, g2⟩, -⟩ := S.cop.up R (fun _ => f) t hm
  have hs : Function.Surjective g := PolarisedDeformation.ca1.surj_hom g (by
    rw [← ht]
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    rw [← g2]
    exact Ideal.mem_map_of_mem _ (S.cop.mem i))
  obtain ⟨r, F, hF⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (RingHom.ker g))
  exact ⟨{ n := n, r := r, S := S, g := g, F := F, surj := hs, comp := g1 (), ker := hF.symm }⟩

end FramedDeformation.PowerSeriesPresentation

theorem FramedDeformation.UltralimitQuotients.serEx_holds : FramedDeformation.UltralimitQuotients.SerEx := fun _ _ _ fd =>
  ⟨FramedDeformation.PowerSeriesPresentation.ser_ex fd, FramedDeformation.PowerSeriesPresentation.pres_ex fd⟩

end
end
