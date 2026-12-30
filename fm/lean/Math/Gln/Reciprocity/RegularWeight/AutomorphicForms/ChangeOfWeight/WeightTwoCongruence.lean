import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.W.AdmissibleFamilyExistence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def One (w : TameTaylorWilesSystems.Pl K) (J : Subgroup (Gv w n)) (η : Gv w n → Ql l) : Prop :=
  J ≤ Kx w n ∧ η 1 = 1 ∧ (∀ x ∈ J, ∀ y ∈ J, η (x * y) = η x * η y) ∧ ∃ m, PrincipalCongruenceSubgroup₅ w n m ≤ J ∧ ∀ x ∈ PrincipalCongruenceSubgroup₅ w n m, η x = 1

theorem admJ_of_pairwise_apart {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w n)} {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w n → Ql l}
    (h : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w ∧ One w (J w) (η w)) (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η := by
  refine ⟨fun w hw => ?_, hap⟩
  obtain ⟨g, a, b, c, d⟩ := h w hw
  exact ⟨g, a, b, c, d⟩

theorem one_iwahori_of_isTameChar (w : TameTaylorWilesSystems.Pl K) (χ : Fin n → Fv w → Ql l) (hχ : ∀ j, IsTameChar w (χ j)) :
    One w (IwahoriSubgroup₃ w n) (chB w (fun i : Fin n => i.val) χ) := by
  have h := (ParahoricHeckeTheory.finIdx _ w n (fun i => i.val) (fun i => i.val) 1).2.2 (Ql l) n χ hχ
  have h2 := S1.principalCongruence_le_parahoric_and_char_eq_one ParahoricHeckeTheory.finIdx (fun i : Fin n => i.val) χ hχ
  exact ⟨UnitaryFormTowers.parahoric_le_integral _, h.1, h.2.1, 1, h2.1, h2.2⟩

theorem one_triv (w : TameTaylorWilesSystems.Pl K) : One w (IwahoriSubgroup₃ w n) (fun _ => (1 : Ql l)) :=
  ⟨UnitaryFormTowers.parahoric_le_integral _, rfl, fun _ _ _ _ => by simp, 1, UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _, fun _ _ => rfl⟩

theorem one_congruenceSubgroup (w : TameTaylorWilesSystems.Pl K) (m : ℕ) : One w (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m) (fun _ => (1 : Ql l)) :=
  ⟨UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx m, rfl, fun _ _ _ _ => by simp, m, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL m, fun _ _ => rfl⟩

theorem one_w1 (ι : Ql l ≃+* ℂ) (w : TameTaylorWilesSystems.Pl K) {m : ℕ} (hm : 0 < m) (ψ : AddChar (Fv w) ℂ) (β : Fin n → Fv w)
    (hS : TensorProductLifting.W.Setup (pw w m) ψ β) :
    One w (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m) (fun g => ι.symm (TensorProductLifting.W.chi ψ β g)) := by
  refine ⟨UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx m, by simp [TensorProductLifting.W.chi_one], fun x hx y hy => ?_, 2 * m, ?_, fun x hx => ?_⟩
  · show ι.symm (TensorProductLifting.W.chi ψ β (x * y)) = ι.symm (TensorProductLifting.W.chi ψ β x) * ι.symm (TensorProductLifting.W.chi ψ β y)
    rw [hS.chi_mul ((near_iff w hm x).2 hx) ((near_iff w hm y).2 hy), map_mul]
  · exact (UnitaryFormTowers.principalCongruence_le_principalCongruenceGL (2 * m)).trans (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega))
  · have hx' := (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 (UnitaryFormTowers.principalCongruence_le_principalCongruenceGL (2 * m) hx)).2
    show ι.symm (TensorProductLifting.W.chi ψ β x) = 1
    rw [TensorProductLifting.W.chi, hS.small _ fun i => ?_, map_one]
    have := hx' i i
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    rw [norm_uniformiserPow, ← pow_add, ← two_mul]
    exact this

structure PlaceCharactersWithWeights (l n : ℕ) [Fact l.Prime] {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K) where
  N : ℕ
  pos : 0 < N
  η : Fin N → Gv w n → Ql l
  c : Fin N → Ql l
end DeRhamReciprocity.W.AdmissibleFamilyExistence

namespace DeRhamReciprocity.W.AdmissibleFamilyExistence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

omit [Fact l.Prime] [NumberField K] in
theorem placeSetCondition_union {U U₀ : Set (Ideal Zb)} (h : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K U) (h₀ : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K U₀) : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K (U ∪ U₀) := by
  obtain ⟨B, hB⟩ := h.fin
  obtain ⟨B₀, hB₀⟩ := h₀.fin
  refine ⟨fun P hP => hP.elim (h.max P) (h₀.max P), fun P hP => hP.elim (h.spl P) (h₀.spl P),
    fun P hP => hP.elim (h.ne P) (h₀.ne P), ⟨B ∪ B₀, fun P hP o => ?_⟩, fun P hP g hg => ?_⟩
  · rcases hP with hP | hP
    · exact hB P hP fun p hp => o p (Finset.mem_union_left _ hp)
    · exact hB₀ P hP fun p hp => o p (Finset.mem_union_right _ hp)
  · rcases hP with hP | hP
    · exact .inl (h.inv P hP g hg)
    · exact .inr (h₀.inv P hP g hg)

theorem exists_psu_on_smaller_stable_set (hLo : PolarisedDeformation.K.Lo) (hfd : PolarisedDeformation.Fd K) (hn : 0 < n) {π₁ : AutomorphicRepresentationsGL.Cusp K (Fin n)} (hc : PolarisedDeformation.IsUnitaryConjSelfDual π₁)
    {D W W' : Set (Ideal Zb)} {Q : Finset (TameTaylorWilesSystems.Pl K)} (hq : PlaceRepresentativeProperties K D W ∅ Q) (hW' : IsStableSplitPrimeSet K W')
    (h : ∀ w ∈ Q, ∀ P, Ov w P → P ∈ W' → ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries π₁ P X) : ∀ P ∈ W', P ∈ W → ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries π₁ P X := by
  intro P hP' hP
  obtain ⟨w, hw, P', o, g, hg, rfl⟩ := hq.cov P hP
  have hP'' : P' ∈ W' := hW'.mem_of_same hP' (UnitaryFormTowers.same_symm ⟨g, hg, rfl⟩)
  obtain ⟨X, hX⟩ := h w hw P' o hP''
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hLo n K π₁ P' hn hfd hc.1
  obtain ⟨-, -, -, -, -, h6, -⟩ := h11 g hg hc
  exact h6 X hX

theorem trace_and_red_charpoly_eq_of_charpoly_eq {R R' : Rep n (Ol l)} {g : G} (h : (gen R g).val.charpoly = (gen R' g).val.charpoly) :
    (R g).val.trace = (R' g).val.trace ∧ (red R g).val.charpoly = (red R' g).val.charpoly := by
  have inj : Function.Injective (Polynomial.map (algebraMap (Ol l) (Ql l))) :=
    Polynomial.map_injective _ Subtype.val_injective
  have e : (R g).val.charpoly = (R' g).val.charpoly := inj (by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]; exact h)
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [Matrix.trace]
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, e]
  · show ((R g).val.map (IsLocalRing.residue (Ol l))).charpoly = ((R' g).val.map (IsLocalRing.residue (Ol l))).charpoly
    rw [Matrix.charpoly_map, Matrix.charpoly_map, e]
end DeRhamReciprocity.W.AdmissibleFamilyExistence

namespace DeRhamReciprocity.W.AdmissibleFamilyExistence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem norm_lt : ‖(l : Ql l)‖ < 1 := by
  have : (l : Ql l) = ((l : ℚ_[l]) : Ql l) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem pow_lt {k : ℕ} (hk : 0 < k) : ‖(l : Ql l)‖ ^ k < 1 :=
  pow_lt_one₀ (norm_nonneg _) norm_lt hk.ne'

def IsLocalCharacterFamilyAt (ι : Ql l ≃+* ℂ) (k m : ℕ) (isU : TameTaylorWilesSystems.Pl K → Prop) (w : TameTaylorWilesSystems.Pl K) (d : PlaceCharactersWithWeights l n w) : Prop :=
  ((l : 𝓞 K) ∈ w.asIdeal → ∃ (ψ : AddChar (Fv w) ℂ) (β : Fin d.N → Fin n → Fv w),
      (∀ i, TensorProductLifting.W.Setup (pw w m) ψ (β i)) ∧ (∀ y, ∃ N : ℕ, ψ y ^ l ^ N = 1) ∧
      ∀ i, d.η i = fun g => ι.symm (TensorProductLifting.W.chi ψ (β i) g)) ∧
  ((l : 𝓞 K) ∉ w.asIdeal → isU w → ∃ χ : Fin d.N → Fin n → Fv w → Ql l, (∀ i, (∀ j, IsTameChar w (χ i j)) ∧
      (∀ j y, Valued.v y = 1 → ‖χ i j y - 1‖ < 1) ∧ ∀ a b, a ≠ b → ∃ y, Valued.v y = 1 ∧ χ i a y ≠ χ i b y) ∧
      ∀ i, d.η i = chB w (fun j : Fin n => j.val) (χ i)) ∧
  ((l : 𝓞 K) ∉ w.asIdeal → ¬ isU w → ∀ i, d.η i = fun _ => 1) ∧
  ∀ g ∈ IwahoriOrPrincipalCongruence l n m w, ‖∑ i, d.c i * d.η i g - 1‖ ≤ ‖(l : Ql l)‖ ^ k

def triv (w : TameTaylorWilesSystems.Pl K) : PlaceCharactersWithWeights l n w := ⟨1, one_pos, fun _ _ => 1, fun _ => 1⟩

theorem triv_sum (w : TameTaylorWilesSystems.Pl K) (k : ℕ) (g : Gv w n) :
    ‖∑ i, (triv (l := l) w).c i * (triv w).η i g - 1‖ ≤ ‖(l : Ql l)‖ ^ k := by
  have e : ∑ _i : Fin 1, (1 : Ql l) * 1 = 1 := by simp
  show ‖∑ _i : Fin 1, (1 : Ql l) * 1 - 1‖ ≤ _
  rw [e, sub_self, norm_zero]
  exact pow_nonneg (norm_nonneg _) _

theorem card_pos {S : Type} [Fintype S] {k : ℕ} (hk : 0 < k) (f : S → Ql l)
    (h : ‖∑ s, f s - 1‖ ≤ ‖(l : Ql l)‖ ^ k) : 0 < Fintype.card S := by
  rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | h0
  · have : IsEmpty S := Fintype.card_eq_zero_iff.1 h0
    simp at h
    exact absurd h (not_le.2 (pow_lt hk))
  · exact h0

theorem fam_ex (hLT : RegularTameCharacterCombination) (hLP : LocalCharacterCombination) (ι : Ql l ≃+* ℂ) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (Q : Finset (TameTaylorWilesSystems.Pl K)) (isU : TameTaylorWilesSystems.Pl K → Prop)
    (hq : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → n ≤ Ideal.absNorm w.asIdeal ∧ l ^ k ≤ Ideal.absNorm w.asIdeal)
    (ht : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → isU w → l ^ (k + n) ∣ Ideal.absNorm w.asIdeal - 1) :
    ∃ d : ∀ w : TameTaylorWilesSystems.Pl K, PlaceCharactersWithWeights l n w, ∀ w ∈ Q, IsLocalCharacterFamilyAt ι k m isU w (d w) := by
  have key : ∀ w : TameTaylorWilesSystems.Pl K, ∃ d : PlaceCharactersWithWeights l n w, w ∈ Q → IsLocalCharacterFamilyAt ι k m isU w d := fun w => by
    by_cases hw : w ∈ Q
    swap
    · exact ⟨triv w, fun h => absurd h hw⟩
    by_cases hl : (l : 𝓞 K) ∈ w.asIdeal
    · obtain ⟨S, _, ψ, β, c, hS, hψ, hsum⟩ := hLP l n k m K ι w hm hl (hq w hw hl).1 (hq w hw hl).2
      have hpos := card_pos hk (fun s => c s * ι.symm (TensorProductLifting.W.chi ψ (β s) 1)) (hsum 1 (one_mem _))
      let e := Fintype.equivFin S
      refine ⟨⟨Fintype.card S, hpos, fun i g => ι.symm (TensorProductLifting.W.chi ψ (β (e.symm i)) g), fun i => c (e.symm i)⟩,
        fun _ => ⟨fun _ => ⟨ψ, fun i => β (e.symm i), fun i => hS _, hψ, fun i => rfl⟩, fun h => absurd hl h,
          fun h => absurd hl h, fun g hg => ?_⟩⟩
      rw [JJ_eq_principalCongruenceSubgroup_of_mem hl] at hg
      have := hsum g hg
      rwa [← Equiv.sum_comp e.symm] at this
    · by_cases hu : isU w
      · obtain ⟨S, _, χ, c, hχ, hsum⟩ := hLT l n k K w (ht w hw hl hu)
        have hpos := card_pos hk (fun s => c s * chB w (fun i : Fin n => i.val) (χ s) 1)
          (hsum 1 (one_mem _))
        let e := Fintype.equivFin S
        refine ⟨⟨Fintype.card S, hpos, fun i => chB w (fun j : Fin n => j.val) (χ (e.symm i)), fun i => c (e.symm i)⟩,
          fun _ => ⟨fun h => absurd h hl, fun _ _ => ⟨fun i => χ (e.symm i), fun i => hχ _, fun i => rfl⟩,
            fun _ h => absurd hu h, fun g hg => ?_⟩⟩
        rw [JJ_eq_iwahori_of_not_mem hl] at hg
        have := hsum g hg
        rwa [← Equiv.sum_comp e.symm] at this
      · exact ⟨triv w, fun _ => ⟨fun h => absurd h hl, fun _ h => absurd h hu, fun _ _ _ => rfl,
          fun g _ => triv_sum w k g⟩⟩
  choose d hd using key
  exact ⟨d, fun w hw => hd w hw⟩
end DeRhamReciprocity.W.AdmissibleFamilyExistence
end
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.W.AdmissibleCharacterFamily
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep DeRhamReciprocity.W.AdmissibleFamilyExistence
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem adm_fam (ι : Ql l ≃+* ℂ) {k m : ℕ} (hm : 0 < m) {Q : Finset (TameTaylorWilesSystems.Pl K)} {isU : TameTaylorWilesSystems.Pl K → Prop}
    (d : ∀ w : TameTaylorWilesSystems.Pl K, PlaceCharactersWithWeights l n w) (hd : ∀ w ∈ Q, IsLocalCharacterFamilyAt ι k m isU w (d w)) (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') (s : ∀ w, Fin (d w).N) :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (fun w => (d w).η (s w)) := by
  refine admJ_of_pairwise_apart (fun w hw => ⟨hgd w hw, ?_⟩) hap
  obtain ⟨h1, h2, h3, -⟩ := hd w hw
  by_cases hl : (l : 𝓞 K) ∈ w.asIdeal
  · obtain ⟨ψ, β, hS, -, he⟩ := h1 hl
    rw [JJ_eq_principalCongruenceSubgroup_of_mem hl, he (s w)]; exact one_w1 ι w hm ψ (β (s w)) (hS _)
  · by_cases hu : isU w
    · obtain ⟨χ, hχ, he⟩ := h2 hl hu
      rw [JJ_eq_iwahori_of_not_mem hl, he (s w)]; exact one_iwahori_of_isTameChar w (χ (s w)) (hχ _).1
    · rw [JJ_eq_iwahori_of_not_mem hl, h3 hl hu (s w)]; exact one_triv w

end DeRhamReciprocity.W.AdmissibleCharacterFamily

namespace DeRhamReciprocity.W
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep DeRhamReciprocity.W.AdmissibleFamilyExistence DeRhamReciprocity.W.AdmissibleCharacterFamily

theorem weightChangeAssembly_holds : WeightChangeAssembly := by
  intro hU1 hC hE hLT hLP hO hFl hLo hAt hP hP' hT hG
  intro l n k _ K _ ι π r U U₀ wt hk hr hBf hw hatt hUd hU0d hdisj hUi hU0i hl hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨𝒢, h1, hρ, hE1⟩ := hU1 l n K ι hr.one hBf
  obtain ⟨a, ha⟩ := hr.ra
  obtain ⟨𝒟⟩ := hE1 a (wtOk_of_conjSelfDual hr.conjSelfDual₂ ha)
  obtain ⟨𝒟'⟩ := hE1 wt hw
  obtain ⟨x₀, hg₀, hx₀⟩ := 𝒟.desc π ⟨hr.conjSelfDual₂, ha, fun P hP hs => (hr.gd P hP).resolve_left hs⟩
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P := fun P hP h => (hBf.ell P hP h).1
  have hW := Ws_Wl_of_split (placeSetCondition_union hUd hU0d) hspl
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives (T := ∅) hfd hFl splitPlaces_empty hW (by simp) (by simp) (by simp)
  have hov : ∀ {w : TameTaylorWilesSystems.Pl K} {P}, Ov w P → ((l : 𝓞 K) ∈ w.asIdeal ↔ (l : Zb) ∈ P) := fun {w P} o => by
    rw [← o.2]
    exact nat_mem_under K P l
  obtain ⟨P₀, hP₀, hl₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨w₀, hw₀, P₁, o₁, hs₁⟩ := hq.cov P₀ (.inr ⟨hP₀, hl₀⟩)
  have hl₁ : (l : 𝓞 K) ∈ w₀.asIdeal := (hov o₁).2 ((UnitaryFormTowers.same_nat hs₁ l).2 hl₀)
  have hε : (0 : ℝ) < ‖(l : Ql l)‖ ^ k :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) k
  obtain ⟨m₁, h₁⟩ := 𝒟.deepK _ hε
  obtain ⟨m₂, h₂⟩ := 𝒟'.deepK _ hε
  obtain ⟨m₃, h₃⟩ := hT K w₀ n
  choose m₄ y₄ hy₀ hy₄ using fun w : TameTaylorWilesSystems.Pl K => fix_vec hG π w hn0
  obtain ⟨m, hmdef⟩ : ∃ m, m = m₁ + m₂ + m₃ + Q.sup m₄ + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  let isU : TameTaylorWilesSystems.Pl K → Prop := fun w => ∃ P, Ov w P ∧ P ∈ U
  have hQU : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → ∀ P, Ov w P → P ∈ U ∪ U₀ := fun w hw h P o =>
    (hq.mem w hw P o).resolve_right fun h' => h ((hov o).2 h'.2)
  have hqP : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → n ≤ Ideal.absNorm w.asIdeal ∧ l ^ k ≤ Ideal.absNorm w.asIdeal :=
    fun w hw h => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      rw [← S1.residueCard_eq_absNorm₁₀ o]
      exact hl P o.1 ((hov o).1 h)
  have hqT : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → isU w → l ^ (k + n) ∣ Ideal.absNorm w.asIdeal - 1 :=
    fun w hw h hu => by
      obtain ⟨P, o, hPU⟩ := hu
      have h2 := (pow_dvd_residueCard_sub_one (N := k + n) (by omega) inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2).1
      have h3 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
      rwa [h3] at h2
  obtain ⟨d, hd⟩ := fam_ex hLT hLP ι hk hm Q isU hqP hqT
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (fun _ _ => (1 : Ql l)) := admissible_iwahoriOrPrincipalCongruence_one hq.gd hq.apart
  have hAs := fun s => adm_fam ι hm d hd hq.gd hq.apart s
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q (IwahoriOrPrincipalCongruence l n m)) := small_level_of_torsionFree 𝒢 Q _ hq.gd (fun w _ => isOpen_iwahoriOrPrincipalCongruence w) hw₀
    fun g hg k hk e => h₃ g (principalCongruenceSubgroupGL_le m₃ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) (JJ_eq_principalCongruenceSubgroup_of_mem hl₁ ▸ hg))) k hk e
  have hv0 := inf_levelForms_ne_bot_of_fixed_of_spherical 𝒢 𝒟.toUD0 hg₀ hx₀ hq (IwahoriOrPrincipalCongruence l n m) hA1 (fun w hw => by
    by_cases h : (l : 𝓞 K) ∈ w.asIdeal
    · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]
      have hle : m₄ w ≤ m := by
        have : m₄ w ≤ Q.sup m₄ := Finset.le_sup hw
        omega
      exact ⟨y₄ w, hy₀ w, fun g hg => hy₄ w g (SymplecticTransfer.principalCongruenceSubgroupGL_anti hle hg)⟩
    · rw [JJ_eq_iwahori_of_not_mem h]
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hPW := hQU w hw h P o
      have hI : PolarisedDeformation.HasIwahoriFixedVector π P := hPW.elim (fun h' => (hUi P h').1) (hU0i P)
      obtain ⟨hP, y, h0, hy⟩ := hI
      have e := S1.place_eq_of_over o hP
      subst e
      exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩)
    (fun P hP h => hout P hP (fun h' => h (.inl (.inl h'))) (fun h' => h (.inl (.inr h'))) fun h' => h (.inr ⟨hP, h'⟩))
  have hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q (IwahoriOrPrincipalCongruence l n m), (∀ i j, ‖(𝒟.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) ∧
      ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k := by
    intro u hu''
    obtain ⟨huU, hQu⟩ := (UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).1 hu''
    have key : ∀ m', m' ≤ m → ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
        ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' n m' := fun m' hm' w hw => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hlP := (hov o).1 hw
      obtain ⟨w', hw', P', o', hs⟩ := hq.cov P (.inr ⟨o.1, hlP⟩)
      have hl' : (l : 𝓞 K) ∈ w'.asIdeal := (hov o').2 ((UnitaryFormTowers.same_nat hs l).2 hlP)
      exact ⟨w', fun ha => ha P P' o o' (UnitaryFormTowers.same_symm hs),
        principalCongruenceSubgroupGL_le m' (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm' (JJ_eq_principalCongruenceSubgroup_of_mem hl' ▸ hQu w' hw'))⟩
    exact ⟨h₁ u huU (key m₁ (by omega)), h₂ u huU (key m₂ (by omega))⟩
  have hsum : ∀ w ∈ Q, ∀ g ∈ IwahoriOrPrincipalCongruence l n m w, ‖∑ s, (d w).c s * (d w).η s g - 1‖ ≤ ‖(l : Ql l)‖ ^ k :=
    fun w hw g hg => (hd w hw).2.2.2 g hg
  have : ∀ w, Nonempty (Fin (d w).N) := fun w => ⟨⟨0, (d w).pos⟩⟩
  obtain ⟨X₀, D, hD, hDc, hmem, hnear⟩ := hC l n k K ι 𝒢 a wt 𝒟 𝒟' Q (IwahoriOrPrincipalCongruence l n m) (fun w => Fin (d w).N)
    (fun w => (d w).η) (fun w => (d w).c) hn0 hfd h1 hρ hA1 hAs hsm hsum hdeep x₀ hv0
  have hN := hE l n k K X₀ D (𝒟.r x₀) (fun x' => 𝒟'.r x'.1) hn0 hD hDc (𝒟.cont x₀) (fun j => 𝒟'.cont _) hnear
  have hatt0 : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) (𝒟.r x₀) := hx₀ ▸ 𝒟.att x₀ hg₀
  have hcp := (((hAt l n K ι π (AutomorphyLifting.E.hf n) r).2 hn0 hr.conjSelfDual₂.1 hatt).2.2.2.1 _ hatt0).1
  refine ⟨{j : X₀ // DeRhamReciprocity.Cong K (𝒟'.r j.1) (𝒟.r x₀)}, inferInstance, fun j => 𝒟'.r j.1.1, ?_, fun j => ⟨𝒟'.cont _,
    fun g hg => (j.2 g hg).trans (trace_and_red_charpoly_eq_of_charpoly_eq (hcp g hg)).2.symm, fun hi => ?_⟩⟩
  · intro Qp hQp
    have e : (fun g : Gal K => (r g).val.trace) = fun g : Gal K => (𝒟.r x₀ g).val.trace :=
      funext fun g => (trace_and_red_charpoly_eq_of_charpoly_eq (hcp g g.2)).1
    rw [e]
    exact hN Qp hQp
  · have hg' := 𝒟'.up _ hi
    obtain ⟨s, hs⟩ := hmem j.1.1 j.1.2
    have hm' := 𝒟'.mem _ hg'
    refine ⟨𝒟'.π j.1.1, hm'.conjSelfDual₂, hm'.wt, 𝒟'.att _ hg', fun P hPm => ⟨fun h => ?_, fun hU hU0 hlP =>
      spherical_of_inf_levelForms_ne_bot hO 𝒢 𝒟'.toUD0 hg' hq (hAs s) hs hPm fun h' =>
        h'.elim (fun h'' => h''.elim hU hU0) fun h'' => hlP h''.2⟩⟩
    refine exists_psu_on_smaller_stable_set hLo hfd hn0 hm'.conjSelfDual₂ hq (Ws_Wl_of_split hUd hspl) (fun w hw P o hPW => ?_) P
      (h.elim .inl fun h' => .inr ⟨hPm, h'⟩) (h.elim (fun h' => .inl (.inl h')) fun h' => .inr ⟨hPm, h'⟩)
    obtain ⟨z, h0, hz⟩ := (hO l n K ι 𝒢 _ 𝒟'.toUD0 Q (IwahoriOrPrincipalCongruence l n m) _ j.1.1 w hg' (hAs s) hs).2 hw (isCompact_JJ w)
    by_cases hlw : (l : 𝓞 K) ∈ w.asIdeal
    · obtain ⟨ψ, β, hS, -, he⟩ := (hd w hw).1 hlw
      refine hP' n K (𝒟'.π j.1.1) w P (pw w m) ψ (β (s w)) hn0 hm'.conjSelfDual₂.1 o (hS _) ⟨z, h0, fun g hg => ?_⟩
      rw [hz g (JJ_eq_principalCongruenceSubgroup_of_mem hlw ▸ (near_iff w hm g).1 hg), he (s w)]
      simp
    · have hPU : P ∈ U := hPW.elim id fun h' => absurd ((hov o).2 h'.2) hlw
      obtain ⟨χ, hχ, he⟩ := (hd w hw).2.1 hlw ⟨P, o, hPU⟩
      refine hP n K (𝒟'.π j.1.1) w P (fun i y => ι (χ (s w) i y)) hn0 hm'.conjSelfDual₂.1 o
        (fun i => S1.tame_map ι ((hχ (s w)).1 i)) (fun i i' hii => ?_) (iso_ne h0 fun g hg => ?_)
      · obtain ⟨y, hy1, hy2⟩ := (hχ (s w)).2.2 i i' hii
        exact ⟨y, hy1, fun e => hy2 (ι.injective e)⟩
      · rw [hz g (JJ_eq_iwahori_of_not_mem hlw ▸ hg), he (s w), S1.map_blockCharacter₂]
end DeRhamReciprocity.W
end
end
