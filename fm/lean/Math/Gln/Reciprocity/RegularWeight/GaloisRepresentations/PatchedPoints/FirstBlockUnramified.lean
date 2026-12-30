import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchedPoints.FirstBlock
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnramifiedPlaces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open scoped Classical Pointwise

noncomputable section
namespace IntegralDuality.FirstBlockUnramified
variable {m : ℕ} {R : Type} [CommRing R]

theorem blk_mul {A B : BlockMatrix₃ m R} (hA : A.toBlocks₁₂ = 0) (hB : B.toBlocks₁₁ = 1) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₁, hA, hB]
  simp

theorem blk_conj {c X : BlockMatrix₃ m R} (h1 : c.toBlocks₁₁ = 0) (hc : c * c = 1)
    (hX : X.toBlocks₂₂ = 1) : (c * X * c).toBlocks₁₁ = 1 := by
  have e : c.toBlocks₁₂ * c.toBlocks₂₁ = 1 := by
    have := congrArg Matrix.toBlocks₁₁ hc
    have t : (1 : BlockMatrix₃ m R).toBlocks₁₁ = 1 := by
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    rw [← Matrix.fromBlocks_toBlocks c, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, h1, t] at this
    simpa using this
  rw [← Matrix.fromBlocks_toBlocks c, ← Matrix.fromBlocks_toBlocks X, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, h1]
  simpa [hX] using e

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q k : ℕ} {D : GlobalLiftingData l E m}

theorem blk_gh {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} {Q : ℕ → TaylorWilesPrimes q} {cx : G} (hD : D.Ok) (hA : Z.A U)
    (hQ : ChangeOfWeight.SecondBlockUnramified Z Q) (hc : AutomorphicRepresentationsGL.IsCx cx) (i : Fin q) (g h : ℕ → G) (hg : ∀ n, g n ∈ Gal D.L)
    (hh : ∀ n, h n ∈ Ine (cx • (Q n).P i) ⊓ Gal D.L) : (Z.r (g * h)).toBlocks₁₁ = (Z.r g).toBlocks₁₁ := by
  have hLF : Gal D.L ≤ Gal D.F := Gal_anti hD.cm.le
  obtain ⟨hcF, hcc⟩ := DeRhamReciprocity.F.AlgebraicCharacterPurity.TwistedCharacterConjugation.complexConj_mem_gal_of_totallyReal₂ hD.cm.tr hc
  have hcL : cx ∉ Gal D.L := hD.cm.cx cx hc
  have hcS : IsSequenceInSubgroup (Gal D.F) fun _ => cx := fun _ => hcF
  have hhS : IsSequenceInSubgroup (Gal D.F) fun n => cx⁻¹ * h n * cx := fun n =>
    (Gal D.F).mul_mem ((Gal D.F).mul_mem ((Gal D.F).inv_mem hcF) (hLF (hh n).2)) hcF
  have hq : (Z.r fun n => cx⁻¹ * h n * cx).toBlocks₂₂ = 1 :=
    hQ i _ fun n => ⟨mem_Ine_smul.1 (hh n).1, hhS n⟩
  have hhc : h = ((fun _ => cx) * (fun n => cx⁻¹ * h n * cx)) * fun _ => cx := by
    funext n
    show h n = cx * (cx⁻¹ * h n * cx) * cx
    rw [show cx * (cx⁻¹ * h n * cx) * cx = h n * (cx * cx) by group, hcc, mul_one]
  have hZh : Z.r h = Z.r (fun _ => cx) * Z.r (fun n => cx⁻¹ * h n * cx) * Z.r (fun _ => cx) := by
    conv_lhs => rw [hhc]
    have hS : IsSequenceInSubgroup (Gal D.F) ((fun _ => cx) * fun n => cx⁻¹ * h n * cx) := fun n => (Gal D.F).mul_mem hcF (hhS n)
    rw [hA.mul _ (fun _ => cx) hS hcS, hA.mul (fun _ => cx) _ hcS hhS]
  have hcc' : Z.r (fun _ => cx) * Z.r (fun _ => cx) = 1 := by
    rw [← hA.mul _ _ hcS hcS, ← hA.one]
    congr 1
    funext n
    exact hcc
  have h11 : (Z.r h).toBlocks₁₁ = 1 := hZh ▸ blk_conj (hA.od _ hcS fun _ => hcL).1 hcc' hq
  rw [hA.mul g h (fun n => hLF (hg n)) (fun n => hLF (hh n).2)]
  exact blk_mul (hA.ev g hg).1 h11

end IntegralDuality.FirstBlockUnramified

namespace IntegralDuality
theorem intCl2_of : IntegralDuality.IntCl2 := by
  intro _ l _ E m q k D Z U Q L _ _ ψ hr cx hD hA hP hQc hL hc
  subst hL
  have hLF : Gal D.L ≤ Gal D.F := Gal_anti hD.cm.le
  obtain ⟨⟨E', hE', hψ⟩, hK⟩ := hP ψ
  refine ⟨⟨E', hE', fun a _ i j => hψ _⟩, fun K => ?_⟩
  obtain ⟨ρ, hρ, hlim⟩ := hK K
  have key : ∀ i : Fin q, ∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal D.L, ∀ h ∈ Ine (cx • (Q n).P i) ⊓ Gal D.L,
      ∀ a b : Fin m, ‖((ρ n (g * h) (Sum.inl a) (Sum.inl b) : Ol l) : Ql l) - (ρ n g (Sum.inl a) (Sum.inl b) : Ol l)‖ ≤
        ‖(l : Ql l)‖ ^ K := by
    intro i
    by_contra hne
    have hne' := Ultrafilter.eventually_not.2 hne
    have hex : ∀ n, ∃ g h : G, g ∈ Gal D.L ∧ h ∈ Ine (cx • (Q n).P i) ⊓ Gal D.L ∧
        ((∃ g ∈ Gal D.L, ∃ h ∈ Ine (cx • (Q n).P i) ⊓ Gal D.L, ∃ a b : Fin m,
          ¬ ‖((ρ n (g * h) (Sum.inl a) (Sum.inl b) : Ol l) : Ql l) - (ρ n g (Sum.inl a) (Sum.inl b) : Ol l)‖ ≤
            ‖(l : Ql l)‖ ^ K) → ∃ a b : Fin m,
          ¬ ‖((ρ n (g * h) (Sum.inl a) (Sum.inl b) : Ol l) : Ql l) - (ρ n g (Sum.inl a) (Sum.inl b) : Ol l)‖ ≤
            ‖(l : Ql l)‖ ^ K) := by
      intro n
      by_cases H : ∃ g ∈ Gal D.L, ∃ h ∈ Ine (cx • (Q n).P i) ⊓ Gal D.L, ∃ a b : Fin m,
          ¬ ‖((ρ n (g * h) (Sum.inl a) (Sum.inl b) : Ol l) : Ql l) - (ρ n g (Sum.inl a) (Sum.inl b) : Ol l)‖ ≤
            ‖(l : Ql l)‖ ^ K
      · obtain ⟨g, hg, h, hh, hb⟩ := H
        exact ⟨g, h, hg, hh, fun _ => hb⟩
      · exact ⟨1, 1, one_mem _, one_mem _, fun H' => absurd H' H⟩
    choose g h hg hh hb using hex
    have hbk := FirstBlockUnramified.blk_gh hD hA hQc hc i g h hg hh
    have e1 := hlim (g * h) fun n => hLF ((Gal D.L).mul_mem (hg n) (hh n).2)
    have e2 := hlim g fun n => hLF (hg n)
    obtain ⟨n, hn, h1, h2⟩ := (hne'.and (e1.and e2)).exists
    obtain ⟨a, b, hx⟩ := hb n (by
      by_contra H'
      apply hn
      intro g' hg' h' hh' a b
      by_contra hx
      exact H' ⟨g', hg', h', hh', a, b, hx⟩)
    apply hx
    have x1 := h1 (Sum.inl a) (Sum.inl b)
    have x2 := h2 (Sum.inl a) (Sum.inl b)
    have eq : Z.r (g * h) (Sum.inl a) (Sum.inl b) = Z.r g (Sum.inl a) (Sum.inl b) :=
      congrFun (congrFun hbk a) b
    rw [eq, Pi.mul_apply] at x1
    calc _ = ‖(((ρ n (g n * h n) (Sum.inl a) (Sum.inl b) : Ol l) : Ql l) - ψ (Z.r g (Sum.inl a) (Sum.inl b))) +
          -(((ρ n (g n) (Sum.inl a) (Sum.inl b) : Ol l) : Ql l) - ψ (Z.r g (Sum.inl a) (Sum.inl b)))‖ := by
            congr 1; ring
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le x1 (by rw [norm_neg]; exact x2)
  refine ⟨fun n g => Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) ((ρ n g).toBlocks₁₁), ?_, ?_⟩
  · filter_upwards [hρ, Filter.eventually_all.2 key] with n hn hk
    obtain ⟨⟨M, hM, h1⟩, h2⟩ := hn
    refine ⟨⟨M, hM, fun g hg h hh i j => ?_⟩, fun P hPm hO hQ g hg h hh i j => ?_, fun i' g hg h hh i j => ?_⟩
    · have := h1 g (hLF hg) h ⟨hLF hh.1, hh.2⟩ (Sum.inl (Fin.cast hr i)) (Sum.inl (Fin.cast hr j))
      simpa [Matrix.toBlocks₁₁] using this
    · have := h2 P hPm hO hQ g (hLF hg) h ⟨hh.1, hLF hh.2⟩ (Sum.inl (Fin.cast hr i)) (Sum.inl (Fin.cast hr j))
      simpa [Matrix.toBlocks₁₁] using this
    · have := hk i' g hg h hh (Fin.cast hr i) (Fin.cast hr j)
      simpa [Matrix.toBlocks₁₁] using this
  · intro a ha
    filter_upwards [hlim a (fun n => hLF (ha n))] with n hn i j
    have := hn (Sum.inl (Fin.cast hr i)) (Sum.inl (Fin.cast hr j))
    simpa [Matrix.toBlocks₁₁] using this
end IntegralDuality

end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open AdelicSymplecticBasics (Fv)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace RestrictionMemGaloisGroup

theorem res_mem_gal {l : ℕ} [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (cx : G) (hc : AutomorphicRepresentationsGL.IsCx cx)
    (j jj : Qb →+* Ql l) (b : Bool) (hj : ∀ x, jj x = if b then j x else j (cx x)) (k : Fld) (hk : k = L)
    (P : Ideal Zb) (γ : PadicHodge.Γ l) (hγ : γ ∈ PadicHodge.localGaloisComap j k P) : PadicHodge.res jj γ ∈ Gal L := by
  subst hk
  have h0 : PadicHodge.res j γ ∈ Gal k := hγ.2
  cases b
  · have e : jj = j.comp (cx : Qb →+* Qb) := RingHom.ext fun x => by simpa using hj x
    subst e
    rw [show PadicHodge.res (j.comp (cx : Qb →+* Qb)) γ = cx⁻¹ * PadicHodge.res j γ * cx from PadicHodge.res_comp j cx γ]
    exact (WeightedShifting.CyclotomicUnramifiedStatement.complexConj_conj_mem_galoisGroup k cx hc _ h0).2
  · have e : jj = j := RingHom.ext fun x => by simpa using hj x
    subst e
    exact h0

end RestrictionMemGaloisGroup

theorem locCl_of : LocCl := by
  intro _ l _ E L _ _ O' LB LA pa κa Dc D cx Pd C Gl q k U Z ψ hr hD hZ hc h v
  obtain ⟨β, hβ⟩ := h v
  refine ⟨β, fun γ hγ => ?_⟩
  have hmem : IsSequenceInSubgroup (Gal D.L) (fun _ : ℕ => PadicHodge.res (Gl.jj v) γ) := fun _ => by
    rw [Gl.hL]
    exact RestrictionMemGaloisGroup.res_mem_gal L cx hc (Pd.j v) (Gl.jj v) (Gl.b v) (Gl.hj v) Pd.k Gl.hk (Pd.P v) γ hγ
  rw [PatchedPointFirstBlock.rhoP_val_eq_reindex_toBlocks Z hZ (fun _ hg => IntermediateField.fixingSubgroup_le hD.cm.le hg) ψ hr _ hmem]
  convert hβ γ hγ using 2
  all_goals rfl

end IntegralDuality

end
end
section

namespace IntegralDuality
theorem galInOf (hG : ReciprocityAssembly.A.PatchedGaloisPointExistence) (hL : ChangeOfWeight.T.GalLoc) : ChangeOfWeight.T.GalInOf :=
  IntegralDuality.PatchedGaloisInputAssembly.galInOf_aux hG hL IntegralDuality.locCl_of IntegralDuality.hkCl_holds IntegralDuality.detCl_of IntegralDuality.intCl2_of
end IntegralDuality

end
