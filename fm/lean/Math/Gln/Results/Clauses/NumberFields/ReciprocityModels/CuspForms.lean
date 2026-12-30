import Gln.Results.Clauses.NumberFields.ReciprocityModels.Steps
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.CuspForms
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSums
import Gln.Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists

set_option autoImplicit false

open NumberField Filter Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf)
open AutomorphicRepresentation (Rep Fam)
open AutomorphicRepComparison (famC sumParameterFamily IsRepresentationOfModelCuspForm)

theorem conj_trans {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M] {n : ℕ} {a : K ≃+* L} {b : L ≃+* M}
    {x : Cusp K (Fin n)} {y : Cusp L (Fin n)} {z : Cusp M (Fin n)} : IsConj a x y → IsConj b y z → IsConj (a.trans b) x z := by
  rintro ⟨e, ⟨r, c, cc, ca, ch⟩, h⟩ ⟨e', ⟨r', c', cc', ca', ch'⟩, h'⟩
  refine ⟨e.trans e', ⟨fun γ => (congrArg e' (r γ)).trans (r' _), c.trans c', cc'.comp cc, fun t => (congrArg c' (ca t)).trans (ca' _),
    fun g => (congrArg e' (ch g)).trans (ch' _)⟩, ?_⟩
  rw [h, h', ← Submodule.map_comp]
  rfl

theorem bind_sum {α β : Type} {r : ℕ} (a : Fin r → α) (f : α → Multiset β) : (∑ i, ({a i} : Multiset α)).bind f = ∑ i, f (a i) :=
  (map_sum (⟨⟨fun A => A.bind f, Multiset.zero_bind f⟩, fun _ _ => Multiset.add_bind _ _ _⟩ : Multiset α →+ Multiset β) _ _).trans
    (Finset.sum_congr rfl fun _ _ => Multiset.singleton_bind _ _)

theorem exists_sum {α : Type} (A : Multiset α) : ∃ (r : ℕ) (a : Fin r → α), A = ∑ i, {a i} := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, Fin.elim0, rfl⟩
  | cons x s h =>
    obtain ⟨r, a, rfl⟩ := h
    exact ⟨r + 1, Fin.cons x a, by simp [Fin.sum_univ_succ]⟩

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ}

theorem family_sum {r : ℕ} (a : Fin r → CF k) : family (∑ i, {a i}) = sumParameterFamily fun i => famC (a i).f :=
  congr (congr (congrArg TotallyRealAndCMFunctoriality.Fam.mk (funext fun _ => bind_sum a _)) (funext fun _ => bind_sum a _)) (funext fun _ => bind_sum a _)

theorem family_one (a : CF k) : family {a} = famC a.f :=
  congr (congr (congrArg TotallyRealAndCMFunctoriality.Fam.mk (funext fun _ => Multiset.singleton_bind a _)) (funext fun _ => Multiset.singleton_bind a _)) (funext fun _ => Multiset.singleton_bind a _)

theorem rank_sum {r : ℕ} (a : Fin r → CF k) : AutomorphicTensorProduct.rank (∑ i, {a i}) = ∑ i, (a i).rk := by
  rw [AutomorphicTensorProduct.rank, ← Multiset.bind_singleton, bind_sum]
  exact (map_sum Multiset.sumAddMonoidHom _ _).trans (Finset.sum_congr rfl fun _ _ => Multiset.sum_singleton _)

theorem eq_of_rec {A B : Isob k} (h : ∀ᶠ v in cofinite, finiteParameter (ptV k v) A = finiteParameter (ptV k v) B) : A = B := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A B ?_
  filter_upwards [Transfer.Finite.unr_ae A, Transfer.Finite.unr_ae B, h] with v a b e
  exact a.2.symm.trans ((congrArg SymmetricPowerDeduction.Loc.sat e).trans b.2)

variable (H : ReciprocityModelsHypotheses) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include H

theorem Has.unique {ψ : Fam F n} {A B : Isob k} (h : Has σ ψ A) (h' : Has σ ψ B) : A = B :=
  eq_of_rec (.of_forall fun v => congrFun (congrArg TotallyRealAndCMFunctoriality.Fam.fin ((CompletedLFunctionTheory.finiteFactors_statement_holds H.auxiliaryHypotheses₂ k F σ n ψ _ h).2.2.1 _ h')) v)

include L

theorem Carries.link {π : Cusp k (Fin n)} {ρ : Rep F n} (h : Carries σ π ρ) (hn : 0 < n) : IsRepresentationOfModelCuspForm rec σ ρ π :=
  let ⟨_, _, e, o, c⟩ := h
  AutomorphicRepComparison.CuspFormModelComparison.link H.auxiliaryHypotheses₂ L σ hn e o c

theorem Carries.left {π π' : Cusp k (Fin n)} {ρ : Rep F n} (h : Carries σ π ρ) (h' : Carries σ π' ρ) (hn : 0 < n) : π = π' := by
  obtain ⟨φ, p⟩ := (h.link H L hn).ex
  have q := ((h'.link H L hn).rc φ).1 (((h.link H L hn).rc φ).2 p)
  have e : ({cf π hn} : Isob k) = {cf π' hn} := Has.unique H (σ := σ) (ψ := φ) (by rw [Has, family_one]; exact p) (by rw [Has, family_one]; exact q)
  exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 e))).2

theorem Carries.right {π : Cusp k (Fin n)} {ρ ρ' : Rep F n} (h : Carries σ π ρ) (h' : Carries σ π ρ') (hn : 0 < n) : ρ = ρ' := by
  have l := h.link H L hn
  have l' := h'.link H L hn
  have V := H.checks.2.2.1 F n ρ ρ' l.cusp l'.cusp (((plE σ).injective.tendsto_cofinite.eventually (H.words.2.2.2.2.1.unramified k (cf π hn))).mono
    fun v s => ⟨_, (l.sat v _).2 ⟨s, rfl⟩, (l'.sat v _).2 ⟨s, rfl⟩⟩)
  have W := l.cusp.2.1.trans l'.cusp.2.1.symm
  cases ρ
  cases ρ'
  cases V
  cases W
  rfl

theorem Carries.component {π : Cusp k (Fin n)} {ρ : Rep F n} (h : Carries σ π ρ) (hn : 0 < n) (v c) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (x : AutomorphicRepComparison.ExtendsToCompletion σ v c) :
    ρ.Loc v τ.π ↔ IsIsomorphicRep (Ld.pull c τ.rp) (π.loc (plE σ v)) := by
  obtain ⟨e, π₀, he, o, j⟩ := h
  have g₀ := (LocalCoefficients.locF_holds _ _ π₀ v).1.1
  obtain ⟨τ₀, t⟩ := (H.auxiliaryHypotheses₂.gm.2.2 (LocalCorrespondence.lf v) n).1 _ g₀
  have p := H.auxiliaryHypotheses₂.df.rc a ε rec L k F σ n π π₀ v τ₀ j (t ▸ ⟨.refl _ _, fun _ _ => rfl⟩)
  have q := (H.auxiliaryHypotheses₂.gm.1 a ε rec L k F σ v).2 c n τ₀ x
  have u := (((H.auxiliaryHypotheses₂.df.ex k F σ v n).2 _).2 _ q).2.1 _ p
  rw [t] at u
  obtain ⟨f, hf⟩ := (H.words.1.1 (WeilDeligneDictionary.ptOf σ v)).inj _ _ _ (x.1.good g₀) (LocalCoefficients.locF_holds _ _ π (plE σ v)).1.1 u
  refine ((H.auxiliaryHypotheses₂.of F n e he hn ρ π₀ o).2.2.2.2.1 v τ.rp ((H.auxiliaryHypotheses₂.gm.2.2 (LocalCorrespondence.lf v) n).2 τ)).trans ⟨fun ⟨b, hb⟩ => ⟨b.trans f, fun g y => ?_⟩, fun ⟨b, hb⟩ => ⟨b.trans f.symm, fun g y => f.injective ?_⟩⟩
  · exact (congrArg f (hb _ y)).trans (hf g _)
  · obtain ⟨g, rfl⟩ : ∃ g', g = GeneralLinearGroup.map c.toRingHom g' := ⟨GeneralLinearGroup.map c.symm.toRingHom g, by ext; simp⟩
    exact (f.apply_symm_apply _).trans ((hb g y).trans ((hf g _).trans (congrArg _ (f.apply_symm_apply _))).symm)

theorem sum_iff {r : ℕ} {b : Fin r → CF k} {ρ : ∀ i, Rep F (b i).rk} (ψ : Fam F n) (h : ∀ i, Carries σ (b i).f (ρ i)) : ψ.Sum rec ρ ↔ Has σ ψ (∑ i, {b i}) := by
  have l i := (h i).link H L (b i).2
  rw [Has, family_sum]
  refine ⟨fun s => (AutomorphicRepComparison.FormalSumTransport.sum_back H.auxiliaryHypotheses₂.sch H.auxiliaryHypotheses₂.df H.auxiliaryHypotheses₂.di σ ψ ρ _ l s).2, fun p => ?_⟩
  choose φ hφ using fun i => (l i).ex
  exact ⟨φ, fun i => ⟨(l i).cusp, ((l i).rc _).2 (hφ i)⟩, fun v => (AutomorphicRepComparison.FormalSumTransport.fin_iff H.auxiliaryHypotheses₂.df σ φ _ v _ fun i => (hφ i).1 v).1 (p.1 v),
    fun τ => (AutomorphicRepComparison.FormalSumTransport.inf_iff H.auxiliaryHypotheses₂.di σ φ _ τ _ fun i => (hφ i).2 τ).1 (p.2 τ)⟩

variable (σ) in
theorem exists_rep (π : CF k) : ∃ ρ, Carries σ π.f ρ := ((AutomorphicRepComparison.tLc H.auxiliaryHypotheses₂ a ε rec L k F σ _).2 π.2 π.f).imp fun _ l => l.of

variable (σ) in
theorem exists_form (ρ : Rep F n) (h : ρ.Cuspidal) : ∃ π, Carries σ π ρ := ((AutomorphicRepComparison.tLc H.auxiliaryHypotheses₂ a ε rec L k F σ _).1 ρ h).imp fun _ l => l.of

variable (σ) in
theorem exists_family (A : Isob k) : ∃ ψ : Fam F (AutomorphicTensorProduct.rank A), Has σ ψ A := by
  obtain ⟨r, b, rfl⟩ := exists_sum A
  rw [rank_sum]
  simp only [Has, family_sum]
  exact AutomorphicRepComparison.FormalSumTransport.ex_fam H.auxiliaryHypotheses₂.sch H.auxiliaryHypotheses₂.df H.auxiliaryHypotheses₂.di σ _ fun i t => (exists_rep σ H L (b i)).elim fun _ h => AutomorphicRepComparison.FormalSumTransport.card_atEmbedding_cuspParameterFamily H.auxiliaryHypotheses₂.di σ (h.link H L (b i).2) t

theorem Has.rank {ψ : Fam F n} {A : Isob k} (h : Has σ ψ A) : AutomorphicTensorProduct.rank A = n :=
  (exists_family σ H L A).elim fun _ p => (CompletedLFunctionTheory.Cv.card_of σ p (Classical.arbitrary _)).symm.trans (CompletedLFunctionTheory.Cv.card_of σ h _)

theorem of_formal {ψ : Fam F n} {u : Set ℝ} : AutomorphicRepresentation.Formal rec ψ u → ∃ A, Has σ ψ A ∧ ∀ π ∈ A, ∃ x ∈ u, (π.f.twAbs (-x : ℝ)).Unitary := by
  rintro ⟨r, m, ρ, x, ⟨s, e⟩, hu⟩
  have c i : (ρ i).Cuspidal := s.elim fun _ h => (h.1 i).1
  choose π hπ using fun i => exists_form σ H L (ρ i) (c i)
  refine ⟨_, (sum_iff H L (b := fun i => cf (π i) (c i).1) ψ hπ).1 s, fun p hp => ?_⟩
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hp
  obtain rfl := Multiset.mem_singleton.1 hi
  exact ⟨x i, hu i, (((hπ i).link H L (c i).1).expo _).1 (e i)⟩

theorem isobaric_of {ψ : Fam F n} {u : Set ℝ} {A : Isob k} (h : Has σ ψ A) (hu : ∀ π ∈ A, ∃ x ∈ u, (π.f.twAbs (-x : ℝ)).Unitary) : Isobaric rec ψ u := by
  obtain ⟨r, b, rfl⟩ := exists_sum A
  choose x xu hx using fun i => hu (b i) (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩)
  let p := Tuple.sort fun i => -x i
  have anti : Antitone fun i => x (p i) := fun i j ij => neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -x i) ij)
  rw [← Equiv.sum_comp p] at h
  obtain rfl := (rank_sum fun i => b (p i)).symm.trans (h.rank H L)
  choose ρ hρ using fun i => exists_rep σ H L (b (p i))
  have I : ψ.IsIsobaricSum rec ρ fun i => x (p i) := ⟨(sum_iff H L ψ hρ).2 h, fun i => (((hρ i).link H L (b (p i)).2).expo _).2 (hx _)⟩
  obtain ⟨P, q, m⟩ := (H.xt.2.2 a ε rec L).2.1 F r _ ρ _ ψ I anti
  exact ⟨r, _, ρ, _, rfl, P, I, fun i => xu _, anti, q, m⟩

omit H L in
theorem s_forms : St_forms := fun H a ε rec L k _ F _ _ σ => by
  have back {n} {ψ : Fam F n} {u} : Isobaric rec ψ u → AutomorphicRepresentation.Formal rec ψ u := fun ⟨r, m, ρ, x, _, _, i, hu, _⟩ => ⟨r, m, ρ, x, i, hu⟩
  have iff {n} (ψ : Fam F n) (u) : Isobaric rec ψ u ↔ ∃ A, Has σ ψ A ∧ ∀ π ∈ A, ∃ x ∈ u, (π.f.twAbs (-x : ℝ)).Unitary :=
    ⟨fun h => of_formal H L (back h), fun ⟨_, h, hu⟩ => isobaric_of H L h hu⟩
  have par {n} (h) {π : Cusp k (Fin n)} {ρ} (c : Carries σ π ρ) (φ) : ρ.Rec rec φ ↔ Has σ φ {cf π h} := by
    rw [Has, family_one]
    exact (c.link H L h).rc φ
  refine ⟨fun v => ⟨rfl, (H.auxiliaryHypotheses₂.gm.1 a ε rec L k F σ v).1, WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v⟩,
    fun n => ⟨fun h π => (exists_rep σ H L (cf π h)).imp fun _ c => ⟨c, fun _ c' => c'.right H L c h⟩, fun ρ h => (exists_form σ H L ρ h).imp fun _ c => ⟨c, fun _ c' => c'.left H L c h.1⟩⟩,
    fun n h π ρ c => ⟨(c.link H L h).cusp, (c.link H L h).uni, (c.link H L h).expo, c.component H L h, (c.link H L h).sat, par h c⟩,
    fun k' _ σ' n π π' ρ h c => ?_, fun r m h π ρ n ψ c => sum_iff H L (b := fun i => cf (π i) (h i)) ψ c, exists_family σ H L,
    fun n ψ A h => ⟨h.rank H L, fun ψ' => ((CompletedLFunctionTheory.finiteFactors_statement_holds H.auxiliaryHypotheses₂ k F σ n ψ _ h).2.1 ψ').symm, fun _ h' => h'.unique H h, fun one => ?_, fun ⟨ρ, c, p⟩ => ?_⟩,
    fun n ψ => ⟨fun u => ⟨⟨back, fun f => (iff ψ u).2 (of_formal H L f)⟩, iff ψ u⟩, (iff ψ _).trans (exists_congr fun A => and_iff_left fun π _ => ?_),
      (iff ψ _).trans (exists_congr fun A => and_congr_right fun _ => forall₂_congr fun π _ => ?_)⟩⟩
  · have go {p} (j : IsConj (σ.trans σ'.symm) π p) : Carries σ' p ρ := by
      obtain ⟨e, π₀, he, o, i⟩ := c
      refine ⟨e, π₀, he, o, ?_⟩
      convert conj_trans (AutomorphicRepComparison.CuspFormModelComparison.conj_back j) i
      ext
      simp
    refine ⟨fun c' => ?_, go⟩
    have j := AutomorphicRepComparison.CuspFormModelComparison.conj_back ((isConj_iff (σ.trans σ'.symm).symm (π' := ⟨_, isCusp_map_adelicTransport _ π.2⟩) (π := π)).2 rfl)
    exact (go j).left H L c' h ▸ j
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 one
    obtain rfl : π.rk = n := by simpa [AutomorphicTensorProduct.rank] using h.rank H L
    obtain ⟨ρ, c⟩ := exists_rep σ H L π
    exact ⟨ρ, (c.link H L π.2).cusp, (par π.2 c ψ).2 h⟩
  · obtain ⟨π, d⟩ := exists_form σ H L ρ c
    rw [h.unique H ((par c.1 d ψ).1 p), Multiset.card_singleton]
  · obtain ⟨ρ, c⟩ := exists_rep σ H L π
    have l := c.link H L π.2
    obtain ⟨x, hx⟩ := ((H.xt.2.2 a ε rec L).1 F _ ρ l.cusp).1
    exact ⟨x, trivial, (l.expo x).1 hx⟩
  · simp only [Set.mem_singleton_iff, exists_eq_left, neg_zero, Complex.ofReal_zero, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]

end MainClauses.ArithmeticGeometry.Model
