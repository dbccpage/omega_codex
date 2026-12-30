import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.Archimedean.Vandermonde

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.Inf
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI cf)
variable {k : Fld} [NumberField k]

theorem inf_eq {n} (π : Cusp k (Fin n)) (τ) : π.inf τ = pz (π.parameterAtEmbedding τ) := by
  unfold Cusp.inf Cusp.parameterAtEmbedding
  split_ifs
  · rfl
  · rfl
  · simp [pz, antiholomorphicExponents, sub_eq_add_neg, neg_div]
theorem isobaricInfinityType_eq (A : Isob k) (τ) : isobaricInfinityType₂ A τ = pz (pE A τ) := by
  simp only [isobaricInfinityType₂, pE, inf_eq, pz, Multiset.map_bind]
theorem mk_w (w : RP k) : ∃ h, (⟨InfinitePlace.mk w.1.embedding, h⟩ : RP k) = w :=
  ⟨by rw [InfinitePlace.mk_embedding]; exact w.2, Subtype.ext (InfinitePlace.mk_embedding _)⟩
theorem pE_real_eq_resRC_recR₂ (A : Isob k) (w : RP k) : pE A w.1.embedding = restrictRealParameterToComplex (realParameter A w) := by
  obtain ⟨h, e⟩ := mk_w w
  have : restrictRealParameterToComplex (realParameter A w) = A.bind fun π => restrictRealParameterToComplex (π.f.parR w) := Multiset.bind_assoc
  rw [this]
  refine Multiset.bind_congr fun π _ => ?_
  rw [Cusp.parameterAtEmbedding, dif_pos h, e]
theorem pE_complex_eq_recC₂ (A : Isob k) (w : CP k) : pE A w.1.embedding = complexParameter A w := by
  have e : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding _
  refine Multiset.bind_congr fun π _ => ?_
  rw [Cusp.parameterAtEmbedding, dif_neg (by rw [e]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2), if_pos (by rw [e])]
  exact congrArg _ (Subtype.ext e)
theorem res_mem {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {b} (h : b ∈ restrictRealParameterToComplex φ) : ∃ a ∈ φ, b.2.re = a.2 := by
  obtain ⟨⟨c | c, x⟩, ha, hb⟩ := Multiset.mem_bind.1 h
  · refine ⟨_, ha, ?_⟩
    rw [Multiset.mem_singleton.1 hb]; simp
  · refine ⟨_, ha, ?_⟩
    rcases Multiset.mem_cons.1 hb with e | e
    · rw [e]; simp
    · rw [Multiset.mem_singleton.1 e]; simp
theorem mem_res {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {a} (h : a ∈ φ) : ∃ b ∈ restrictRealParameterToComplex φ, b.2.re = a.2 := by
  rcases a with ⟨c | c, x⟩
  · exact ⟨(0, x + c.2 * I), Multiset.mem_bind.2 ⟨_, h, Multiset.mem_singleton_self _⟩, by simp⟩
  · exact ⟨(((c.1 : ℕ) : ℤ), x + c.2 * I), Multiset.mem_bind.2 ⟨_, h, Multiset.mem_cons_self _ _⟩, by simp⟩
theorem re_eq_zero_of_mem_pE_of_tempered {A : Isob k} (T : TemperedInf A) (τ) : ∀ a ∈ pE A τ, a.2.re = 0 := by
  intro a ha
  obtain ⟨π, hπ, h⟩ := Multiset.mem_bind.1 ha
  unfold Cusp.parameterAtEmbedding at h
  split_ifs at h
  · obtain ⟨b, hb, e⟩ := res_mem h
    exact e.trans (T.1 _ b (Multiset.mem_bind.2 ⟨π, hπ, hb⟩))
  · exact T.2 _ a (Multiset.mem_bind.2 ⟨π, hπ, h⟩)
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 h
    exact T.2 _ b (Multiset.mem_bind.2 ⟨π, hπ, hb⟩)

theorem tempered {D} (B : Base D) (A : Isob k) (U : AutomorphicTensorProduct.Unit A) : TemperedInf A := by
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A U
  have key : ∀ τ, ∀ a ∈ pE A τ, |a.2.re| < 1 / 2 → a.2.re = 0 := by
    intro τ a ha hs
    obtain ⟨x, rfl⟩ := B.weil.embAll k (inc k) τ
    have := half _ (((B.lawsA k).inf _ ρ A h x 1 (2 * Real.pi * I) (by simp)).symm.trans ((B.lawsA k).inf _ ρ A h x 1 0 (by simp)))
      (a.2 + (a.1 : ℂ) / 2) (by rw [isobaricInfinityType_eq]; exact Multiset.mem_map_of_mem _ ha)
    obtain ⟨m, hm⟩ := this
    refine small (h := a.1) (m := m) hs ?_
    rw [← hm]; simp; ring
  refine ⟨fun w a ha => ?_, fun w a ha => key w.1.embedding a (by rwa [pE_complex_eq_recC₂]) ?_⟩
  · obtain ⟨b, hb, e⟩ := mem_res ha
    obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 ha
    rw [← e]
    refine key w.1.embedding b (by rwa [pE_real_eq_resRC_recR₂]) ?_
    rw [e]
    exact (B.prerequisites₃.ms k _ π.f π.2 (U π hπ)).1 w _ ((((LocalCoefficients.locInf k _ π.f).1 w).1 _).2 rfl) a m
  · obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 ha
    exact (B.prerequisites₃.ms k _ π.f π.2 (U π hπ)).2 w _ ((((LocalCoefficients.locInf k _ π.f).2 w).1 _).2 rfl) a m

end LocalLanglandsTheory.Inf

theorem LocalLanglandsTheory.s_inner : LocalLanglandsTheory.St_inner := by
  refine fun D B k _ A => ⟨LocalLanglandsTheory.Inf.tempered B A, fun n ρ h x u => ?_⟩
  have e : (u : ℂ) = exp (log u) := (exp_log u.ne_zero).symm
  rw [(B.lawsA k).inf _ ρ A h x u _ e, LocalLanglandsTheory.Inf.isobaricInfinityType_eq, LocalLanglandsTheory.characterOnComplexUnits, AutomorphicRepresentationsGL.pz, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  have := LocalLanglandsTheory.Inf.bounded_character_exp a.1 a.2 (log u) (LocalLanglandsTheory.Inf.re_eq_zero_of_mem_pE_of_tempered (LocalLanglandsTheory.Inf.tempered B A h.1) _ a ha)
  rw [← e] at this
  exact this.symm
