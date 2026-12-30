import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.PrincipalElements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.ResiduesSeparateBlocks
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.EigenvalueMultisets
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace Classicality.KummerFinitenessCyclicSolvable
def CycFin : Prop := ∀ (k : Fld) (P : Ideal Zb) (l : ℕ), FiniteDimensional ℚ k → P.IsMaximal → l.Prime →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ U : Subgroup G, U ≤ loc k P →
    (∃ N' : Fld, FiniteDimensional ℚ N' ∧ loc k P ⊓ Gal N' ≤ U) → (∀ g ∈ loc k P, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    (∃ s ∈ loc k P, s ^ l ∈ U ∧ ∀ g ∈ loc k P, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) → loc k P ⊓ Gal N ≤ U
def Solv : Prop := ∀ (k : Fld) (P : Ideal Zb) (Δ : Type) [Group Δ] [Finite Δ] (f : G → Δ), FiniteDimensional ℚ k →
  P.IsMaximal → IsHom (loc k P) f → LocalLiftingRing.Sm (loc k P) f → (∀ x : Δ, ∃ g ∈ loc k P, f g = x) → Nontrivial Δ →
  ∃ M : Subgroup Δ, M.Normal ∧ M.index.Prime
end Classicality.KummerFinitenessCyclicSolvable
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

namespace Classicality.KummerFinitenessHom

theorem hom_one {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) : f 1 = 1 := by
  have := hf 1 (one_mem _) 1 (one_mem _)
  simpa using this.symm

theorem hom_inv {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) {g : G} (hg : g ∈ H) :
    f g⁻¹ = (f g)⁻¹ := by
  have := hf g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, hom_one hf] at this
  exact (eq_inv_of_mul_eq_one_left this.symm)

theorem hom_pow {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) {g : G} (hg : g ∈ H) (i : ℕ) :
    f (g ^ i) = f g ^ i := by
  induction i with
  | zero => simpa using hom_one hf
  | succ i ih => rw [pow_succ, hf _ (pow_mem hg i) _ hg, ih, pow_succ]

def pre {Δ : Type} [Group Δ] (H : Subgroup G) (f : G → Δ) (hf : IsHom H f) (M : Subgroup Δ) : Subgroup G where
  carrier := {g | g ∈ H ∧ f g ∈ M}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hf a ha.1 b hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [hom_one hf]; exact one_mem _⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [hom_inv hf ha.1]; exact inv_mem ha.2⟩

theorem mem_pre {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} {hf : IsHom H f} {M : Subgroup Δ} {g : G} :
    g ∈ pre H f hf M ↔ g ∈ H ∧ f g ∈ M := Iff.rfl

noncomputable def codRestrictOrOne₂ {Δ : Type} [Group Δ] (f : G → Δ) (M : Subgroup Δ) (g : G) : M :=
  if h : f g ∈ M then ⟨f g, h⟩ else 1

theorem cut_hom {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) (M : Subgroup Δ) :
    IsHom (pre H f hf M) (codRestrictOrOne₂ f M) := by
  intro a ha b hb
  have hab := mul_mem ha hb
  apply Subtype.ext
  simp only [codRestrictOrOne₂, dif_pos ha.2, dif_pos hb.2, dif_pos hab.2, Subgroup.coe_mul]
  exact hf a ha.1 b hb.1

theorem cut_eq {Δ : Type} [Group Δ] {f : G → Δ} {M : Subgroup Δ} {g : G} (hg : f g ∈ M) :
    ((codRestrictOrOne₂ f M g : M) : Δ) = f g := by simp [codRestrictOrOne₂, dif_pos hg]

theorem smooth_codRestrictOrOne₂ {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) (M : Subgroup Δ)
    (hs : LocalLiftingRing.Sm H f) : LocalLiftingRing.Sm (pre H f hf M) (codRestrictOrOne₂ f M) := by
  obtain ⟨N, hN, h⟩ := hs
  refine ⟨N, hN, fun g hg hN' => Subtype.ext ?_⟩
  rw [cut_eq hg.2, h g hg.1 hN']; rfl

end Classicality.KummerFinitenessHom
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace Classicality.KummerFinitenessOpenSubgroups

theorem open_loc (k N : Fld) (P : Ideal Zb) [FiniteDimensional ℚ N] (hkN : k ≤ N)
    (hn : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) (U : Subgroup G) (h1 : loc k P ⊓ Gal N ≤ U)
    (h2 : U ≤ loc k P) : ∃ k' : Fld, FiniteDimensional ℚ k' ∧ loc k' P = U := by
  have hN : (Gal N).Normal := ⟨fun n hn' g => hn g n hn'⟩
  set V : Subgroup G := U ⊔ Gal N with hV
  have hVo : IsOpen (V : Set G) := Subgroup.isOpen_mono le_sup_right (isOpen_Gal N)
  have hVc : IsClosed (V : Set G) := Subgroup.isClosed_of_isOpen V hVo
  refine ⟨IntermediateField.fixedField V, ?_, ?_⟩
  · have hle : IntermediateField.fixedField V ≤ N := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup N]
      exact IntermediateField.fixedField_antitone le_sup_right
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  · have hG : Gal (IntermediateField.fixedField V) = V :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨V, hVc⟩
    apply le_antisymm
    · intro x hx
      have hxV : x ∈ V := by rw [← hG]; exact (Subgroup.mem_inf.1 hx).2
      rw [← SetLike.mem_coe, hV, Subgroup.mul_normal] at hxV
      obtain ⟨u, hu, h, hh, rfl⟩ := hxV
      have hu' := Subgroup.mem_inf.1 (h2 hu)
      have hhD : h ∈ Dec P := by
        have := mul_mem (inv_mem hu'.1) (Subgroup.mem_inf.1 hx).1
        simpa using this
      have hhl : h ∈ loc k P ⊓ Gal N := ⟨⟨hhD, Gal_anti hkN hh⟩, hh⟩
      exact mul_mem hu (h1 hhl)
    · intro x hx
      exact ⟨(Subgroup.mem_inf.1 (h2 hx)).1, by rw [hG]; exact Subgroup.mem_sup_left hx⟩

theorem finite_intermediate_subgroups (k N : Fld) (P : Ideal Zb) [FiniteDimensional ℚ N]
    (hn : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) :
    Finite {U : Subgroup G // loc k P ⊓ Gal N ≤ U ∧ U ≤ loc k P} := by
  have hN : (Gal N).Normal := ⟨fun n hn' g => hn g n hn'⟩
  have hfi : (Gal N).FiniteIndex := ⟨by
    rw [Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  haveI : Finite (G ⧸ Gal N) := Subgroup.finite_quotient_of_finiteIndex
  have key : ∀ U U' : {U : Subgroup G // loc k P ⊓ Gal N ≤ U ∧ U ≤ loc k P},
      (QuotientGroup.mk : G → G ⧸ Gal N) '' (U.1 : Set G) = (QuotientGroup.mk : G → G ⧸ Gal N) '' (U'.1 : Set G) →
      U.1 ≤ U'.1 := by
    intro U U' he x hx
    have hm : (QuotientGroup.mk x : G ⧸ Gal N) ∈ (QuotientGroup.mk : G → G ⧸ Gal N) '' (U'.1 : Set G) :=
      he ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hm
    have h1 : y⁻¹ * x ∈ Gal N := QuotientGroup.eq.1 hxy
    have h2 : y⁻¹ * x ∈ loc k P := mul_mem (inv_mem (U'.2.2 hy)) (U.2.2 hx)
    have := mul_mem hy (U'.2.1 (Subgroup.mem_inf.2 ⟨h2, h1⟩))
    simpa using this
  refine Finite.of_injective (fun U : {U : Subgroup G // loc k P ⊓ Gal N ≤ U ∧ U ≤ loc k P} =>
    (QuotientGroup.mk : G → G ⧸ Gal N) '' (U.1 : Set G)) ?_
  intro U U' he
  exact Subtype.ext (le_antisymm (key U U' he) (key U' U he.symm))

end Classicality.KummerFinitenessOpenSubgroups
end
section

namespace Classicality.KummerFinitenessPrimeIndex

theorem prime_index {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) [M.Normal] (hp : M.index.Prime) :
    ∃ t : Δ, t ^ M.index ∈ M ∧ ∀ x, ∃ i : ℕ, ∃ m ∈ M, x = t ^ i * m := by
  have hc : Nat.card (Δ ⧸ M) = M.index := rfl
  haveI : Fact (Nat.card (Δ ⧸ M)).Prime := ⟨hc ▸ hp⟩
  haveI : IsCyclic (Δ ⧸ M) := isCyclic_of_prime_card rfl
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Δ ⧸ M)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨t, ?_, fun x => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hc, pow_card_eq_one']
  · have h := hq (x : Δ ⧸ M)
    rw [← mem_powers_iff_mem_zpowers] at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, (t ^ i)⁻¹ * x, ?_, by group⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow]
    simp only at hi
    rw [hi, inv_mul_cancel]

theorem index_le {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) : M.index ≤ Nat.card Δ :=
  Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card M)

theorem card_lt {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) (hp : M.index.Prime) :
    Nat.card M < Nat.card Δ := by
  have h := Subgroup.card_mul_index M
  have h1 : 0 < Nat.card M := Nat.card_pos
  have h2 := hp.two_le
  nlinarith

theorem card_lt_ne {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) (h : M ≠ ⊤) :
    Nat.card M < Nat.card Δ := by
  have e := Subgroup.card_mul_index M
  have h1 : 0 < Nat.card M := Nat.card_pos
  have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h2 : M.index ≠ 1 := fun h' => h (Subgroup.index_eq_one.1 h')
  have h3 : 2 ≤ M.index := by omega
  nlinarith

end Classicality.KummerFinitenessPrimeIndex
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Classicality.KummerFinitenessHom Classicality.KummerFinitenessOpenSubgroups Classicality.KummerFinitenessPrimeIndex Classicality.KummerFinitenessCyclicSolvable

namespace Classicality.KummerFinitenessInductionBase

def Claim (n : ℕ) : Prop := ∀ (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k → P.IsMaximal →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (Δ : Type) [Group Δ] [Finite Δ] (f : G → Δ), Nat.card Δ ≤ n →
    IsHom (loc k P) f → LocalLiftingRing.Sm (loc k P) f → ∀ g ∈ loc k P ⊓ Gal N, f g = 1

theorem claim_zero : Claim 0 := by
  intro k P hk hP
  refine ⟨k, hk, fun Δ _ _ f hc _ _ g _ => ?_⟩
  have := (Nat.card_pos (α := Δ)).ne'
  omega

def img {Δ : Type} [Group Δ] (H : Subgroup G) (f : G → Δ) (hf : IsHom H f) : Subgroup Δ where
  carrier := f '' (H : Set G)
  mul_mem' := fun {a b} ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩ => ⟨x * y, mul_mem hx hy, by rw [hf x hx y hy, hxa, hyb]⟩
  one_mem' := ⟨1, one_mem _, hom_one hf⟩
  inv_mem' := fun {a} ⟨x, hx, hxa⟩ => ⟨x⁻¹, inv_mem hx, by rw [hom_inv hf hx, hxa]⟩

theorem pre_img {Δ : Type} [Group Δ] (H : Subgroup G) (f : G → Δ) (hf : IsHom H f) :
    pre H f hf (img H f hf) = H := by
  ext g; exact ⟨fun h => h.1, fun h => ⟨h, g, h, rfl⟩⟩

end Classicality.KummerFinitenessInductionBase
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Classicality.KummerFinitenessHom Classicality.KummerFinitenessOpenSubgroups Classicality.KummerFinitenessPrimeIndex Classicality.KummerFinitenessCyclicSolvable Classicality.KummerFinitenessInductionBase

namespace Classicality.KummerFinitenessInductionStep

def KummerCondition₂ (k : Fld) (P : Ideal Zb) (l : ℕ) (N : Fld) : Prop := ∀ U : Subgroup G, U ≤ loc k P →
    (∃ N' : Fld, FiniteDimensional ℚ N' ∧ loc k P ⊓ Gal N' ≤ U) → (∀ g ∈ loc k P, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    (∃ s ∈ loc k P, s ^ l ∈ U ∧ ∀ g ∈ loc k P, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) → loc k P ⊓ Gal N ≤ U

theorem step_sub {Δ : Type} [Group Δ] [Finite Δ] {k N : Fld} {P : Ideal Zb} {f : G → Δ}
    (hf : IsHom (loc k P) f) (hsm : LocalLiftingRing.Sm (loc k P) f) (hsu : ∀ x : Δ, ∃ g ∈ loc k P, f g = x)
    (M : Subgroup Δ) [M.Normal] (hp : M.index.Prime) (hN : KummerCondition₂ k P M.index N) :
    loc k P ⊓ Gal N ≤ pre (loc k P) f hf M := by
  obtain ⟨t, ht, htx⟩ := prime_index M hp
  obtain ⟨s, hs, rfl⟩ := hsu t
  apply hN
  · exact fun g hg => hg.1
  · obtain ⟨N', hN', h'⟩ := hsm
    refine ⟨N', hN', fun g hg => ⟨(Subgroup.mem_inf.1 hg).1, ?_⟩⟩
    rw [h' g (Subgroup.mem_inf.1 hg).1 (Subgroup.mem_inf.1 hg).2]; exact one_mem M
  · intro g hg u hu
    refine ⟨mul_mem (mul_mem hg hu.1) (inv_mem hg), ?_⟩
    rw [hf _ (mul_mem hg hu.1) _ (inv_mem hg), hf _ hg _ hu.1, hom_inv hf hg]
    exact Subgroup.Normal.conj_mem inferInstance _ hu.2 _
  · refine ⟨s, hs, ⟨pow_mem hs _, by rw [hom_pow hf hs]; exact ht⟩, fun g hg => ?_⟩
    obtain ⟨i, m, hm, he⟩ := htx (f g)
    have hsi : (s ^ i)⁻¹ ∈ loc k P := inv_mem (pow_mem hs i)
    refine ⟨i, (s ^ i)⁻¹ * g, ⟨mul_mem hsi hg, ?_⟩, by group⟩
    rw [hf _ hsi _ hg, hom_inv hf (pow_mem hs i), hom_pow hf hs, he, inv_mul_cancel_left]
    exact hm

theorem claim_succ (hc : CycFin) (hs : Solv) (n : ℕ) (ih : Claim n) : Claim (n + 1) := by
  intro k P hk hP
  have hcf : ∀ l : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ (l.Prime → KummerCondition₂ k P l N) := by
    intro l
    by_cases hl : l.Prime
    · obtain ⟨N, h1, h2⟩ := hc k P l hk hP hl
      exact ⟨N, h1, fun _ => h2⟩
    · exact ⟨⊥, inferInstance, fun h => absurd h hl⟩
  choose Nl hNl hPl using hcf
  haveI : ∀ l, FiniteDimensional ℚ (Nl l) := hNl
  set N₁ : Fld := ⨆ l ∈ Finset.range (n + 2), Nl l with hN₁
  haveI : FiniteDimensional ℚ N₁ := IntermediateField.finiteDimensional_iSup_of_finset
  obtain ⟨N₂, hN₂, hle, hn⟩ := exists_normal (k ⊔ N₁)
  haveI := hN₂
  haveI hfin := finite_intermediate_subgroups k N₂ P hn
  have hS : ∀ U : {U : Subgroup G // loc k P ⊓ Gal N₂ ≤ U ∧ U ≤ loc k P}, ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ (Δ : Type) [Group Δ] [Finite Δ] (f : G → Δ), Nat.card Δ ≤ n →
        IsHom U.1 f → LocalLiftingRing.Sm U.1 f → ∀ g ∈ U.1 ⊓ Gal N, f g = 1 := by
    intro U
    obtain ⟨k', hk', he⟩ := open_loc k N₂ P (le_sup_left.trans hle) hn U.1 U.2.1 U.2.2
    obtain ⟨N, h1, h2⟩ := ih k' P hk' hP
    rw [he] at h2
    exact ⟨N, h1, h2⟩
  choose NU hNU hPU using hS
  haveI : ∀ U, FiniteDimensional ℚ (NU U) := hNU
  refine ⟨N₂ ⊔ ⨆ U, NU U, inferInstance, fun Δ _ _ f hcard hf hsm g hg => ?_⟩
  have hg1 := Subgroup.mem_inf.1 hg
  have hg2 : g ∈ Gal N₂ := Gal_anti le_sup_left hg1.2
  have hgU : ∀ U, g ∈ Gal (NU U) := fun U => Gal_anti ((le_iSup NU U).trans le_sup_right) hg1.2
  by_cases hsur : img (loc k P) f hf = ⊤
  · have hsu : ∀ x : Δ, ∃ g ∈ loc k P, f g = x := fun x => by
      have : x ∈ img (loc k P) f hf := hsur ▸ Subgroup.mem_top x
      exact this
    by_cases hnt : Nontrivial Δ
    · obtain ⟨M, hMn, hMp⟩ := hs k P Δ f hk hP hf hsm hsu hnt
      have hl : M.index ∈ Finset.range (n + 2) := Finset.mem_range.2 (by have := index_le M; omega)
      have hNM : loc k P ⊓ Gal N₂ ≤ pre (loc k P) f hf M := fun x hx =>
        step_sub hf hsm hsu M hMp (hPl _ hMp) (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1,
          Gal_anti ((le_iSup₂ (f := fun l (_ : l ∈ Finset.range (n + 2)) => Nl l) _ hl).trans
            (le_sup_right.trans hle)) (Subgroup.mem_inf.1 hx).2⟩)
      let U1 : {U : Subgroup G // loc k P ⊓ Gal N₂ ≤ U ∧ U ≤ loc k P} := ⟨_, hNM, fun x hx => hx.1⟩
      have hgM : g ∈ pre (loc k P) f hf M := hNM (Subgroup.mem_inf.2 ⟨hg1.1, hg2⟩)
      have := hPU U1 M (codRestrictOrOne₂ f M) (by have := card_lt M hMp; omega) (cut_hom hf M) (smooth_codRestrictOrOne₂ hf M hsm) g
        (Subgroup.mem_inf.2 ⟨hgM, hgU U1⟩)
      rw [← cut_eq hgM.2, this]; rfl
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  · let U0 : {U : Subgroup G // loc k P ⊓ Gal N₂ ≤ U ∧ U ≤ loc k P} := ⟨loc k P, inf_le_left, le_rfl⟩
    have hR := pre_img (loc k P) f hf
    have hh := cut_hom hf (img (loc k P) f hf)
    have hm := smooth_codRestrictOrOne₂ hf (img (loc k P) f hf) hsm
    rw [hR] at hh hm
    have hgR : f g ∈ img (loc k P) f hf := ⟨g, hg1.1, rfl⟩
    have := hPU U0 _ (codRestrictOrOne₂ f (img (loc k P) f hf)) (by have := card_lt_ne _ hsur; omega) hh hm g
      (Subgroup.mem_inf.2 ⟨hg1.1, hgU U0⟩)
    rw [← cut_eq hgR, this]; rfl

end Classicality.KummerFinitenessInductionStep
end
section

namespace Classicality.KummerFinitenessCyclicGenerator

theorem cyc_gen {Γ : Type} [Group Γ] {H U : Subgroup Γ} (hn : ∀ g ∈ H, ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    {l : ℕ} (hl : l.Prime) {s s' : Γ} (hs : s ∈ H) (hsl : s ^ l ∈ U)
    (hgen : ∀ g ∈ H, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) (hs' : s' ∈ H) (hs'U : s' ∉ U) :
    s' ^ l ∈ U ∧ ∀ g ∈ H, ∃ i : ℕ, ∃ u ∈ U, g = s' ^ i * u := by
  haveI hV : (U.subgroupOf H).Normal := ⟨fun n hn' g => by
    rw [Subgroup.mem_subgroupOf] at hn' ⊢; simpa using hn g g.2 n hn'⟩
  have hπ : ∀ x : H, (QuotientGroup.mk x : H ⧸ U.subgroupOf H) = 1 ↔ (x : Γ) ∈ U := fun x => by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  set q : H ⧸ U.subgroupOf H := QuotientGroup.mk (⟨s, hs⟩ : H) with hqd
  set q' : H ⧸ U.subgroupOf H := QuotientGroup.mk (⟨s', hs'⟩ : H) with hq'd
  have hall : ∀ g (hg : g ∈ H), ∃ i : ℕ, (QuotientGroup.mk (⟨g, hg⟩ : H) : H ⧸ U.subgroupOf H) = q ^ i := by
    intro g hg
    obtain ⟨i, u, hu, rfl⟩ := hgen g hg
    refine ⟨i, ?_⟩
    have hu' : u ∈ H := by
      have := mul_mem (inv_mem (pow_mem hs i)) hg
      simpa using this
    have e : (⟨s ^ i * u, hg⟩ : H) = ⟨s, hs⟩ ^ i * ⟨u, hu'⟩ := Subtype.ext (by simp)
    rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_pow, (hπ ⟨u, hu'⟩).2 hu, mul_one]
  have hql : q ^ l = 1 := by
    rw [hqd, ← QuotientGroup.mk_pow]; exact (hπ _).2 (by simpa using hsl)
  have hq'1 : q' ≠ 1 := fun h => hs'U ((hπ _).1 h)
  obtain ⟨j, hj⟩ := hall s' hs'
  rw [← hq'd] at hj
  have hoq : orderOf q = l := by
    rcases hl.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hql) with h | h
    · exact absurd (by rw [hj, orderOf_eq_one_iff.1 h, one_pow]) hq'1
    · exact h
  have hcop : Nat.Coprime j l := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
    rintro ⟨c, hc⟩
    apply hq'1
    rw [hj, hc, pow_mul, hql, one_pow]
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hl.one_lt
  have hqq : q' ^ m = q := by rw [hj, ← pow_mul, ← pow_mod_orderOf, hoq, hm, pow_one]
  refine ⟨?_, fun g hg => ?_⟩
  · have h1 : q' ^ l = 1 := by rw [hj, ← pow_mul, mul_comm, pow_mul, hql, one_pow]
    rw [hq'd, ← QuotientGroup.mk_pow] at h1
    simpa using (hπ _).1 h1
  · obtain ⟨i, hi⟩ := hall g hg
    have hm' : (s' ^ (m * i))⁻¹ * g ∈ H := mul_mem (inv_mem (pow_mem hs' _)) hg
    refine ⟨m * i, (s' ^ (m * i))⁻¹ * g, ?_, (mul_inv_cancel_left _ _).symm⟩
    have hx : (⟨(s' ^ (m * i))⁻¹ * g, hm'⟩ : H) = (⟨s', hs'⟩ ^ (m * i))⁻¹ * ⟨g, hg⟩ := Subtype.ext (by simp)
    refine (hπ ⟨_, hm'⟩).1 ?_
    rw [hx, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hi, ← hq'd, pow_mul, hqq,
      inv_mul_cancel]

end Classicality.KummerFinitenessCyclicGenerator
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Classicality.KummerFinitenessCyclicSolvable Classicality.KummerFinitenessOpenSubgroups Classicality.KummerFinitenessCyclicGenerator

namespace Classicality.KummerFinitenessCyclicQuotients

theorem cycFin : CycFin := by
  intro k P l hk hP hl
  haveI := hk
  haveI : FiniteDimensional ℚ (cyc l) := fd_cyc hl.pos
  obtain ⟨N₀, hN₀, hI⟩ := LocalLiftingRing.B.index_fin (k := k ⊔ cyc l) (P := P) inferInstance hP hl
  haveI := hN₀
  refine ⟨N₀ ⊔ (k ⊔ cyc l), inferInstance, fun U hU ⟨N', hN', hU'⟩ hnorm ⟨s, hs, hsl, hgen⟩ g hg => ?_⟩
  haveI := hN'
  have hg1 := Subgroup.mem_inf.1 hg
  have hgk' : g ∈ loc (k ⊔ cyc l) P :=
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg1.1).1, Gal_anti le_sup_right hg1.2⟩
  by_cases hsub : loc (k ⊔ cyc l) P ≤ U
  · exact hsub hgk'
  obtain ⟨s', hs'1, hs'2⟩ := SetLike.not_le_iff_exists.1 hsub
  have hs'k : s' ∈ loc k P := loc_mono le_sup_left hs'1
  obtain ⟨N'', hN'', hle, hn⟩ := exists_normal (k ⊔ N')
  haveI := hN''
  obtain ⟨k'', -, he⟩ := open_loc k N'' P (le_sup_left.trans hle) hn U
    (fun x hx => hU' (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1,
      Gal_anti (le_sup_right.trans hle) (Subgroup.mem_inf.1 hx).2⟩)) hU
  have hUc : IsClosed (U : Set G) := he ▸ LocalLiftingRing.B.closed_loc k'' P
  obtain ⟨hpow, hgen'⟩ := cyc_gen hnorm hl hs hsl hgen hs'k hs'2
  have key := hI (U ⊓ loc (k ⊔ cyc l) P) s' (hUc.inter (LocalLiftingRing.B.closed_loc _ P)) inf_le_right hs'1
    (Subgroup.mem_inf.2 ⟨hpow, pow_mem hs'1 l⟩)
    (fun u hu => Subgroup.mem_inf.2 ⟨by
        have := hnorm s'⁻¹ (inv_mem hs'k) u (Subgroup.mem_inf.1 hu).1
        simpa using this,
      mul_mem (mul_mem (inv_mem hs'1) (Subgroup.mem_inf.1 hu).2) hs'1⟩)
    (fun x hx => by
      obtain ⟨i, u, hu, rfl⟩ := hgen' x (loc_mono le_sup_left hx)
      refine ⟨i, u, Subgroup.mem_inf.2 ⟨hu, ?_⟩, rfl⟩
      have := mul_mem (inv_mem (pow_mem hs'1 i)) hx
      simpa using this)
    (loc_le.trans (Gal_anti le_sup_right)) g hgk' (Gal_anti le_sup_left hg1.2)
  exact (Subgroup.mem_inf.1 key).1

end Classicality.KummerFinitenessCyclicQuotients
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace Classicality
namespace FrobeniusTraceIdentity

theorem trFr : GaloisRepresentationStatements.TrFr := by
  intro L _ _ p _ ι N w P r s φ hN hF hφ
  have hc := hF.2 φ hφ
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdeg : (UnitaryTraceFormula.NormalizedHeckePolynomial N w s).natDegree = N := by
    rw [← hc, Polynomial.natDegree_map_eq_of_injective ι.toRingHom.injective, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have htr := Matrix.trace_eq_neg_charpoly_coeff (gen r φ⁻¹).val
  rw [Fintype.card_fin] at htr
  have h1 : ι ((gen r φ⁻¹).val.trace) = -(UnitaryTraceFormula.NormalizedHeckePolynomial N w s).coeff (N - 1) := by
    rw [htr, map_neg, ← hc, Polynomial.coeff_map]
    rfl
  have h2 : (UnitaryTraceFormula.NormalizedHeckePolynomial N w s).coeff (N - 1) = (UnitaryTraceFormula.NormalizedHeckePolynomial N w s).nextCoeff := by
    rw [Polynomial.nextCoeff, hdeg, if_neg (Nat.pos_iff_ne_zero.mp hN)]
  have h3 : UnitaryTraceFormula.NormalizedHeckePolynomial N w s = ((s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α).map fun x => X - C x).prod := by
    simp [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]
  rw [h2, h3, Polynomial.multiset_prod_X_sub_C_nextCoeff, neg_neg, Multiset.sum_map_mul_left] at h1
  have he : s.esymm 1 = s.sum := by simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]
  rw [← ι.symm_apply_apply ((gen r φ⁻¹).val.trace), h1, UnitaryTraceFormula.ev, he, Multiset.map_id', one_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)), Nat.cast_one]
end FrobeniusTraceIdentity
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Classicality.KummerFinitenessCyclicSolvable Classicality.KummerFinitenessHom Classicality.PrimeQuotient

namespace Classicality.LocalGaloisSolvable

theorem solv : Solv := by
  intro k P Δ _ _ f hk hP hf hsm hsu hnt
  obtain ⟨N, hN, hsmN⟩ := hsm
  haveI := hN
  haveI := hP
  obtain ⟨n, hn⟩ := WeilDeligneTheory.B.dec_solv N P
  let φ : loc k P →* Δ :=
    { toFun := fun x => f x, map_one' := hom_one hf, map_mul' := fun x y => hf x x.2 y y.2 }
  have hφs : Function.Surjective φ := fun x => by
    obtain ⟨g, hg, e⟩ := hsu x
    exact ⟨⟨g, hg⟩, e⟩
  let ι : loc k P →* Dec P := Subgroup.inclusion (inf_le_left : loc k P ≤ Dec P)
  have hds : derivedSeries Δ n = ⊥ := by
    rw [← map_derivedSeries_eq hφs n]
    refine eq_bot_iff.2 ?_
    rw [Subgroup.map_le_iff_le_comap]
    intro x hx
    have h1 := map_derivedSeries_le_derivedSeries ι n (Subgroup.mem_map_of_mem ι hx)
    have h2 := hn _ h1
    rw [Subgroup.mem_comap, Subgroup.mem_bot]
    exact hsmN x x.2 h2
  exact prime_quot n hds

end Classicality.LocalGaloisSolvable
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Classicality.KummerFinitenessCyclicSolvable Classicality.KummerFinitenessInductionBase Classicality.KummerFinitenessInductionStep

namespace Classicality

theorem locFin_holds : Classicality.T.LocFin := by
  have hcl : ∀ n, Claim n := fun n => by
    induction n with
    | zero => exact claim_zero
    | succ n ih => exact claim_succ Classicality.KummerFinitenessCyclicQuotients.cycFin Classicality.LocalGaloisSolvable.solv n ih
  intro k _ P n hP
  obtain ⟨N, h1, h2⟩ := hcl n k P inferInstance hP
  exact ⟨N, h1, fun Δ _ _ f hcard hf hsm => h2 Δ f hcard hf hsm⟩

end Classicality

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PadicIntegerLattice
open UltralimitBoundDefs

variable {l N : ℕ} [Fact l.Prime] {L : Fld}

theorem algebraMap_padicInt_mem_integers (a : ℤ_[l]) : algebraMap ℤ_[l] (Ql l) a ∈ Ol l := by
  refine AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 ?_
  rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l)]
  exact (PadicAlgCl.norm_extends l _).le.trans (PadicInt.norm_le_one a)

theorem padicInt_smul_eq_integer_smul (a : ℤ_[l]) (v : Fin N → Ql l) :
    a • v = (⟨algebraMap ℤ_[l] (Ql l) a, algebraMap_padicInt_mem_integers a⟩ : Ol l) • v := by
  ext i
  simp only [Pi.smul_apply]
  rw [Algebra.smul_def]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem lat (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l)) (S : Finset (Matrix (Fin N) (Fin N) (Ql l)))
    (hS : (S : Set _) ⊆ Set.range ρ) (hsp : ∀ γ, ρ γ ∈ Submodule.span ℤ_[l] (S : Set (Matrix (Fin N) (Fin N) (Ql l)))) :
    ∃ X : GL (Fin N) (Ql l), ∀ γ a c, ‖(X.val * ρ γ * X⁻¹.val) a c‖ ≤ 1 := by
  let Lt : Submodule (Ol l) (Fin N → Ql l) :=
    Submodule.span _ (Set.range fun c : S × Fin N => (c.1.1).col c.2)
  have hL : ∀ γ b, (ρ γ).col b ∈ Lt := fun γ b => by
    obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).1 (hsp γ)
    rw [← hf.2]
    have : (∑ m ∈ S, f m • m).col b = ∑ m ∈ S, f m • m.col b := by
      ext a; simp only [Matrix.col_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply]
    rw [this]
    refine sum_mem fun m hm => ?_
    rw [padicInt_smul_eq_integer_smul]
    exact Lt.smul_mem _ (Submodule.subset_span ⟨(⟨m, hm⟩, b), rfl⟩)
  have st : ∀ γ, ∀ v ∈ Lt, ρ γ *ᵥ v ∈ Lt := fun γ v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c, rfl⟩ := hv
      obtain ⟨δ, hδ⟩ := hS c.1.2
      have := hL (γ * δ) c.2
      rw [map_mul, hδ] at this
      exact this
    | zero => simp
    | add x y _ _ a b => rw [Matrix.mulVec_add]; exact add_mem a b
    | smul c x _ a => rw [Matrix.mulVec_smul]; exact Lt.smul_mem _ a
  have : Module.IsTorsionFree (Ol l) (Ql l) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Subtype.val_injective
  have : Module.IsTorsionFree (Ol l) (Fin N → Ql l) := inferInstance
  have : Module.IsTorsionFree (Ol l) Lt := inferInstance
  have : Module.Finite (Ol l) Lt := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Flat (Ol l) Lt := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Free (Ol l) Lt := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis (Ol l) Lt
  have li : LinearIndependent (Ql l) fun i => (b i : Fin N → Ql l) :=
    (LinearIndependent.iff_fractionRing (Ol l) (Ql l)).1 (b.linearIndependent.map' Lt.subtype Lt.ker_subtype)
  have sp : ∀ v (hv : v ∈ Lt), v = ∑ i, (b.repr ⟨v, hv⟩ i : Ql l) • (b i : Fin N → Ql l) := fun v hv => by
    have := congrArg Lt.subtype (b.sum_repr ⟨v, hv⟩)
    rw [map_sum] at this
    exact this.symm
  let B₀ := Module.Basis.mk li (by
    rw [← (Pi.basisFun (Ql l) (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    have := hL 1 c
    rw [map_one] at this
    have e : Pi.basisFun (Ql l) (Fin N) c = (1 : Matrix (Fin N) (Fin N) (Ql l)).col c := by
      ext a; simp [Matrix.one_apply, Pi.single_apply]
    rw [e, sp _ this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let e := B₀.indexEquiv (Pi.basisFun (Ql l) (Fin N))
  let B := B₀.reindex e
  have hB : ∀ i, B i = b (e.symm i) := fun i => by simp [B, B₀]
  refine ⟨⟨B.toMatrix (Pi.basisFun _ _), (Pi.basisFun _ _).toMatrix B, by simp, by simp⟩,
    fun g a c => ?_⟩
  have h2 : ρ g * (Pi.basisFun _ _).toMatrix B = (Pi.basisFun _ _).toMatrix B *
      Matrix.of fun a c => (b.repr ⟨_, st g _ (b (e.symm c)).2⟩ (e.symm a) : Ql l) := by
    ext a c
    have h1 := congrFun (sp _ (st g _ (b (e.symm c)).2)) a
    rw [Finset.sum_apply, ← e.symm.sum_comp] at h1
    simp only [Matrix.mul_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr, hB, Matrix.of_apply]
    exact h1.trans (Finset.sum_congr rfl fun c _ => mul_comm _ _)
  simp only [Units.inv_mk, mul_assoc, h2]
  rw [← mul_assoc, Module.Basis.toMatrix_mul_toMatrix_flip, one_mul]
  exact AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)

end PadicIntegerLattice
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UltralimitFiniteExtension
open UltralimitBoundDefs

variable {l N : ℕ} [Fact l.Prime] {L : Fld}

def cU (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l)) (X : GL (Fin N) (Ql l)) : GaloisSequenceSubgroup L →* GL (Fin N) (Ql l) :=
  (MulAut.conj X).toMonoidHom.comp ρ.toHomUnits

theorem val_cU_eq_conj (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l)) (X : GL (Fin N) (Ql l)) (γ : GaloisSequenceSubgroup L) :
    (cU ρ X γ).val = X.val * ρ γ * X⁻¹.val := by
  simp [cU, MulAut.conj_apply]

def rr (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l)) (X : GL (Fin N) (Ql l)) (a : ℕ → G) : GL (Fin N) (Ql l) :=
  if h : ∀ n, a n ∈ Gal L then cU ρ X ⟨a, h⟩ else 1

theorem rr_eq_cU_of_mem (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l)) (X : GL (Fin N) (Ql l)) {a : ℕ → G} (h : ∀ n, a n ∈ Gal L) :
    rr ρ X a = cU ρ X ⟨a, h⟩ := dif_pos h

end UltralimitFiniteExtension
end Classicality

namespace Classicality
namespace UltralimitFiniteExtension
open UltralimitBoundDefs
variable {l N : ℕ} [Fact l.Prime] {L : Fld}

theorem mem_E {E : LocalLiftingRing.Cf l} {x : Ql l} (h : x ∈ LocalLiftingRing.OE E) : x ∈ E := (Subring.mem_inf.1 h).1

theorem fin_field (E : LocalLiftingRing.Cf l) [FiniteDimensional ℚ_[l] E] (F : Finset (Ql l)) :
    ∃ E' : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E' ∧ E ≤ E' ∧ ∀ x ∈ F, x ∈ E' := by
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (F : Set (Ql l))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact ⟨E ⊔ IntermediateField.adjoin ℚ_[l] (F : Set (Ql l)), IntermediateField.finiteDimensional_sup _ _,
    le_sup_left, fun x hx => (le_sup_right : IntermediateField.adjoin ℚ_[l] (F : Set (Ql l)) ≤ _)
      (IntermediateField.subset_adjoin _ _ hx)⟩

end UltralimitFiniteExtension
end Classicality

namespace Classicality
open UltralimitBoundDefs UltralimitFiniteExtension
theorem uLimFin_holds : T.ULimFin := by
  intro l _ L N t E ρ hE ht htr hss
  have := hE
  obtain ⟨s, g, C, hG⟩ := StableSubspaceGramExpansion.gram t ρ htr hss
  obtain ⟨S, hS, hsp⟩ := IntegerRingSpanFinite.fg_span E t ht ρ g C hG
  obtain ⟨X, hX⟩ := PadicIntegerLattice.lat ρ S hS hsp
  set C' : Fin s → Matrix (Fin N) (Fin N) (Ql l) := fun i => X.val * C i * X⁻¹.val with hC'
  have hG' : ∀ γ : GaloisSequenceSubgroup L, (cU ρ X γ).val = ∑ i, t (γ.1 * (g i).1) • C' i := fun γ => by
    rw [val_cU_eq_conj, hG γ, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hC', Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨E', hE', hEE, hF⟩ :=
    fin_field E (Finset.univ.image fun p : Fin s × Fin N × Fin N => C' p.1 p.2.1 p.2.2)
  refine ⟨rr ρ X, fun a b ha hb => ?_, ⟨E', hE', fun a ha i j => ?_⟩, ?_, fun γ hγ => ?_,
    ⟨s, fun i => (g i).1, C', fun i n => (g i).2 n, fun γ hγ => ?_⟩⟩
  · rw [rr_eq_cU_of_mem ρ X ha, rr_eq_cU_of_mem ρ X hb, rr_eq_cU_of_mem ρ X (a := a * b) (fun n => (Gal L).mul_mem (ha n) (hb n)), ← map_mul]; rfl
  · rw [rr_eq_cU_of_mem ρ X ha]
    refine Subring.mem_inf.2 ⟨?_, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [val_cU_eq_conj]; exact hX _ i j)⟩
    show _ ∈ E'
    rw [hG' ⟨a, ha⟩, Matrix.sum_apply]
    refine sum_mem fun k _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    have hk : C' k i j ∈ E' := hF _ (Finset.mem_image.2 ⟨(k, i, j), Finset.mem_univ _, rfl⟩)
    exact E'.mul_mem (hEE (mem_E (ht _))) hk
  · have hss' : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ((Units.coeHom (Matrix (Fin N) (Fin N) (Ql l))).comp (cU ρ X)) :=
      AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep.sub hss (R := X.val) (I := X⁻¹.val) (by simp) (fun γ => by
        rw [MonoidHom.comp_apply, Units.coeHom_apply, val_cU_eq_conj, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul])
    intro V hV
    obtain ⟨W, hW, hc⟩ := hss' V (fun γ v hv => by
      have := hV γ.1 γ.2 v hv
      rwa [rr_eq_cU_of_mem ρ X γ.2] at this)
    exact ⟨W, fun a ha v hv => by rw [rr_eq_cU_of_mem ρ X ha]; exact hW ⟨a, ha⟩ v hv, hc⟩
  · rw [rr_eq_cU_of_mem ρ X hγ, val_cU_eq_conj, Matrix.trace_mul_cycle, Units.inv_mul, one_mul, htr]
  · rw [rr_eq_cU_of_mem ρ X hγ]; exact hG' ⟨γ, hγ⟩
end Classicality
end
end
section

namespace Classicality
theorem uLim_holds (hT : WeightedShifting.TaylorZ) (hL : T.LocFin) (h3 : T.ULimInt) (h4 : T.ULimLoc) : T.GaloisUltralimitExists := by
  have h1 := uLimTr_holds
  have h2 := uLimFin_holds
  intro l _ L _ U S N t a P j Φ hP hj hE hX
  obtain ⟨E, hEf, ht, ha⟩ := hE
  obtain ⟨ρ, hρt, hρs⟩ := hT (AutomorphyLiftingStatement.Ql l) (UltralimitBoundDefs.GaloisSequenceSubgroup L) N (fun γ => t γ) (h1 l L U S N t a j Φ ⟨E, hEf, ht, ha⟩ hX)
  obtain ⟨r, hm, hf, hss, htr, hg⟩ := h2 l L N t E ρ hEf ht hρt hρs
  have hS := h3 l L U S N t a j Φ r ⟨E, hEf, ht, ha⟩ hX hm hf htr hg
  obtain ⟨hR, hRl⟩ := h4 hL l L U S N t a P j Φ r hP hj ⟨E, hEf, ht, ha⟩ hX hS htr hg
  exact ⟨r, hS, hss, htr, hR, hRl⟩
end Classicality

end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace IntegralProjectionEntryBounds
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def prj (z : Ql l) : Ol l := if h : ‖z‖ ≤ 1 then ⟨z, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 h⟩ else 0

theorem prj_eq {z : Ql l} (h : ‖z‖ ≤ 1) : (prj z : Ql l) = z := by simp [prj, h]

theorem prj_close {z z' : Ql l} {ε : ℝ} (hε : ε ≤ 1) (h : ‖z - z'‖ ≤ ε) : ‖(prj z : Ql l) - prj z'‖ ≤ ε := by
  by_cases hz : ‖z‖ ≤ 1
  · by_cases hz' : ‖z'‖ ≤ 1
    · rw [prj_eq hz, prj_eq hz']; exact h
    · exfalso; apply hz'
      have : z' = z + -(z - z') := by ring
      rw [this]; exact UltrametricLinearApproximation.norm_add_le_of_le₂ hz (by rw [norm_neg]; exact h.trans hε)
  · by_cases hz' : ‖z'‖ ≤ 1
    · exfalso; apply hz
      have : z = z' + (z - z') := by ring
      rw [this]; exact UltrametricLinearApproximation.norm_add_le_of_le₂ hz' (h.trans hε)
    · simp only [prj, hz, hz', dite_false, ZeroMemClass.coe_zero, sub_zero, norm_zero]
      exact (norm_nonneg _).trans h

theorem ent_bd {s : ℕ} (C : Fin s → Matrix (Fin N) (Fin N) (Ql l)) : ∃ B > 0, ∀ i p q, ‖C i p q‖ ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun z : Fin s × Fin N × Fin N => ‖C z.1 z.2.1 z.2.2‖).bddAbove
  exact ⟨max B 1, by positivity, fun i p q => (hB ⟨(i, p, q), rfl⟩).trans (le_max_left _ _)⟩

theorem comb_le {s : ℕ} (C : Fin s → Matrix (Fin N) (Fin N) (Ql l)) {B : ℝ} (hC : ∀ i p q, ‖C i p q‖ ≤ B)
    {e K : ℕ} (hB : ‖(l : Ql l)‖ ^ e * B ≤ 1) (d : Fin s → Ql l) (hd : ∀ i, ‖d i‖ ≤ ‖(l : Ql l)‖ ^ (K + e)) (p q : Fin N) :
    ‖(∑ i, d i • C i) p q‖ ≤ ‖(l : Ql l)‖ ^ K := by
  rw [Matrix.sum_apply]
  refine UltrametricLinearApproximation.norm_sum_le_of_forall_le₂ _ (by positivity) fun i => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  calc ‖d i‖ * ‖C i p q‖ ≤ ‖(l : Ql l)‖ ^ (K + e) * B :=
        mul_le_mul (hd i) (hC i p q) (norm_nonneg _) (by positivity)
    _ = ‖(l : Ql l)‖ ^ K * (‖(l : Ql l)‖ ^ e * B) := by ring
    _ ≤ ‖(l : Ql l)‖ ^ K * 1 := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := mul_one _

theorem e_exists {B : ℝ} (hB : 0 < B) : ∃ e : ℕ, ‖(l : Ql l)‖ ^ e * B ≤ 1 := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 hB) (LocalLiftingRing.norm_l (l := l))
  exact ⟨e, le_of_lt ((lt_div_iff₀ hB).1 he)⟩

theorem gen_eq_one {σ : Rep N (Ol l)} {h : G} (hh : σ h = 1) : (gen σ h).val = 1 := by
  simp [gen, hh] <;> exact Matrix.map_one _ (map_zero _) (map_one _)
end IntegralProjectionEntryBounds
end Classicality
end
end
section

open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace Classicality
namespace UltralimitApproximation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem near {L : Fld} {J : Type} [Fintype J] (σ : J → Rep N (Ol l)) (hσ : ∀ i, IsRep (Gal L) (σ i))
    (bb : J → ℕ → Ql l) (x0 : G → Ql l) (a : ℕ → Ql l) {ε : ℝ} (hε : 0 < ε)
    (hQ : ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l),
      (∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (bb i)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x0 g) a) Q‖ ≤ ε) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ y ∈ Gal L, ∀ g' ∈ Gal L, ∀ h ∈ Gal L, (h ∈ Gal M ∨ ∀ i, σ i h = 1) →
      ‖x0 (y * h * g') - x0 (y * g')‖ ≤ ε := by
  obtain ⟨δ, hδ, hδx⟩ := UltrametricLinearApproximation.lin_approx (Y := Gal L) (J := J) (fun y i => (gen (σ i) y).val.trace)
    (fun y => x0 y) hε (TraceDifferenceLinearRelation.rel_lin (fun i (g : Gal L) => (gen (σ i) g).val.trace) bb x0 a hQ)
  have hM := fun i => TraceDifferenceLinearRelation.cont_small (hσ i) hδ
  choose M hMf hM using hM
  haveI : ∀ i, FiniteDimensional ℚ (M i) := hMf
  refine ⟨⨆ i, M i, inferInstance, fun y hy g' hg' h hh hor => ?_⟩
  refine hδx ⟨y * h * g', (Gal L).mul_mem ((Gal L).mul_mem hy hh) hg'⟩ ⟨y * g', (Gal L).mul_mem hy hg'⟩ fun i => ?_
  rcases hor with hM' | h1
  · exact TraceDifferenceLinearRelation.tr_diff (hσ i).1 hy hh hg' hδ.le
      (hM i h hh (IntermediateField.fixingSubgroup_le (le_iSup M i) hM'))
  · exact TraceDifferenceLinearRelation.tr_diff (hσ i).1 hy hh hg' hδ.le (fun s t => by
      rw [IntegralProjectionEntryBounds.gen_eq_one (h1 i), sub_self, norm_zero]; exact hδ.le)
end UltralimitApproximation
end Classicality
end
end
