import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.GradedRanks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.PolarisedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.InertialBlockPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.FrobeniusInertiaField
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N
namespace EigenspaceDimensionCount
open GradingEigenspace
variable {F : Type} [Field F] [CharZero F] {m : ℕ}

theorem col_eig {H P : Matrix (Fin m) (Fin m) F} {h : Fin m → ℤ}
    (hP : H * P = P * Matrix.diagonal (fun i => (h i : F))) (a : Fin m) : P.col a ∈ eig H (h a) := by
  rw [mem_eig]
  funext i
  have := congrFun (congrFun hP i) a
  rw [Matrix.mul_diagonal] at this
  simp only [Matrix.mul_apply] at this
  simp [Matrix.mulVec, dotProduct, Matrix.col, this, mul_comm]

theorem sup_top {H : Matrix (Fin m) (Fin m) F} {x : Multiset ℤ} (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x) (T : Finset ℤ)
    (hT : x.toFinset ⊆ T) : (⨆ k ∈ T, eig H k : Submodule F (Fin m → F)) = ⊤ := by
  obtain ⟨P, h, hu, hP, hx⟩ := hD
  have hs := (Matrix.linearIndependent_cols_of_isUnit hu).span_eq_top_of_card_eq_finrank' (by simp)
  rw [eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have ha : h a ∈ T := hT (by rw [← hx]; simp)
  exact (le_biSup (fun k => eig H k) ha) (col_eig hP a)

theorem card_eq {H : Matrix (Fin m) (Fin m) F} {x : Multiset ℤ} (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x) : x.card = m := by
  obtain ⟨P, h, hu, hP, hx⟩ := hD
  rw [← hx]; simp

theorem count_le {H : Matrix (Fin m) (Fin m) F} {x : Multiset ℤ} (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x) (k : ℤ) :
    x.count k ≤ Module.finrank F (eig H k) := by
  obtain ⟨P, h, hu, hP, hx⟩ := hD
  have hli : LinearIndependent F (fun a : {a : Fin m // h a = k} => P.col a.1) :=
    (Matrix.linearIndependent_cols_of_isUnit hu).comp _ Subtype.val_injective
  have hle : Submodule.span F (Set.range (fun a : {a : Fin m // h a = k} => P.col a.1)) ≤ eig H k := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have := col_eig hP a.1
    rwa [a.2] at this
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← hx, Multiset.count_map, Fintype.card_subtype]
  simp only [eq_comm]
  rfl

end EigenspaceDimensionCount
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N
namespace RankSumEigenspaces
open GradingEigenspace EigenspaceDimensionCount
variable {F : Type} [Field F] [CharZero F] {m : ℕ}

theorem sum_count_eq_card_of_subset (x : Multiset ℤ) (T : Finset ℤ) (hT : x.toFinset ⊆ T) : ∑ k ∈ T, x.count k = x.card := by
  rw [← Multiset.toFinset_sum_count_eq]
  refine (Finset.sum_subset hT ?_).symm
  intro k _ hk
  exact Multiset.count_eq_zero.mpr (by simpa using hk)

theorem sum_ite_count_eq_card_filter (x : Multiset ℤ) (p : ℤ → Prop) (T : Finset ℤ) (hT : x.toFinset ⊆ T) :
    ∑ k ∈ T, (if p k then x.count k else 0) = (x.filter p).card := by
  rw [← sum_count_eq_card_of_subset (x.filter p) T (fun a ha => hT (by simp at ha ⊢; exact ha.1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Multiset.count_filter]

theorem finrank_eig {H : Matrix (Fin m) (Fin m) F} {x : Multiset ℤ} (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x) (k : ℤ) :
    Module.finrank F (eig H k) = x.count k := by
  set T := insert k x.toFinset
  have hT : x.toFinset ⊆ T := Finset.subset_insert _ _
  have h1 := finrank_biSup H (eig H) id Function.injective_id (fun _ => le_rfl) T
  rw [sup_top hD T hT, finrank_top, Module.finrank_fin_fun] at h1
  have h2 := sum_count_eq_card_of_subset x T hT
  rw [card_eq hD, h1] at h2
  have h3 := (Finset.sum_eq_sum_iff_of_le (fun i _ => count_le hD i)).mp h2
  exact (h3 k (Finset.mem_insert_self _ _)).symm

theorem toLin_eq (A : Matrix (Fin m) (Fin m) F) : Matrix.toLin' A = A.mulVecLin := rfl

theorem rank_sum (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ) (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x)
    (hc : H * N - N * H = (2 : F) • N) (j : ℕ) (T : Finset ℤ) (hT : x.toFinset ⊆ T) :
    (N ^ j).rank = ∑ k ∈ T, Module.finrank F ((eig H k).map (Matrix.toLin' (N ^ j))) := by
  have hr : LinearMap.range (N ^ j).mulVecLin = ⨆ k ∈ T, (eig H k).map (Matrix.toLin' (N ^ j)) := by
    rw [LinearMap.range_eq_map, ← sup_top hD T hT, toLin_eq]
    simp only [Submodule.map_iSup]
  rw [Matrix.rank, hr]
  exact finrank_biSup H _ (fun k => k + 2 * j) (add_left_injective _) (fun k => map_eig N H hc j k) T

end RankSumEigenspaces
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N
namespace RankInjectivity
open GradingEigenspace EigenspaceDimensionCount RankSumEigenspaces LefschetzRanks
variable {F : Type} [Field F] [CharZero F] {m : ℕ}

def bd (x : Multiset ℤ) (j : ℕ) (k : ℤ) : ℕ := if k ≤ -(j : ℤ) then x.count k else x.count (k + 2 * j)

theorem weightRank_eq_sum (x : Multiset ℤ) (j : ℕ) (T : Finset ℤ) (hT1 : x.toFinset ⊆ T)
    (hT2 : ∀ a ∈ x, a - 2 * (j : ℤ) ∈ T) : rkW x j = ∑ k ∈ T, bd x j k := by
  have e : ∀ k, bd x j k = (if k ≤ -(j : ℤ) then x.count k else 0) +
      (if (j : ℤ) < k + 2 * j then x.count (k + 2 * j) else 0) := by
    intro k; unfold bd; split_ifs <;> omega
  have h1 := sum_ite_count_eq_card_filter x (fun t => t ≤ -(j : ℤ)) T hT1
  have h2 : ∑ k ∈ T, (if (j : ℤ) < k + 2 * j then x.count (k + 2 * j) else 0) =
      (x.filter fun t => (j : ℤ) < t).card := by
    have h3 := sum_ite_count_eq_card_filter x (fun t => (j : ℤ) < t) (T.image (· + 2 * (j : ℤ))) (by
      intro a ha
      rw [Finset.mem_image]
      exact ⟨a - 2 * j, hT2 a (by simpa using ha), by ring⟩)
    rw [Finset.sum_image (by intro a _ b _ hab; simpa using hab)] at h3
    convert h3
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib, rkW]
  convert (congrArg₂ (· + ·) h1 h2).symm

theorem le_bd (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ) (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x)
    (hc : H * N - N * H = (2 : F) • N) (j : ℕ) (k : ℤ) :
    Module.finrank F ((eig H k).map (Matrix.toLin' (N ^ j))) ≤ bd x j k := by
  unfold bd
  split_ifs
  · rw [← finrank_eig hD k]; exact Submodule.finrank_map_le _ _
  · rw [← finrank_eig hD]; exact Submodule.finrank_mono (map_eig N H hc j k)

theorem fr_inj (f : (Fin m → F) →ₗ[F] (Fin m → F)) (p : Submodule F (Fin m → F))
    (h : ∀ v ∈ p, ∀ w ∈ p, f v = f w → v = w) : Module.finrank F (p.map f) = Module.finrank F p := by
  have e : p.map f = LinearMap.range (f ∘ₗ p.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [e, LinearMap.finrank_range_of_inj]
  intro a b hab
  exact Subtype.ext (h _ a.2 _ b.2 hab)

theorem inj_fr (f : (Fin m → F) →ₗ[F] (Fin m → F)) (p : Submodule F (Fin m → F))
    (h : Module.finrank F (p.map f) = Module.finrank F p) : ∀ v ∈ p, ∀ w ∈ p, f v = f w → v = w := by
  have e : p.map f = LinearMap.range (f ∘ₗ p.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h1 := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ p.subtype)
  rw [← e, h] at h1
  have h2 : Module.finrank F (LinearMap.ker (f ∘ₗ p.subtype)) = 0 := by omega
  rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at h2
  intro v hv w hw hvw
  have := @h2 ⟨v, hv⟩ ⟨w, hw⟩ (by simpa using hvw)
  simpa using this

end RankInjectivity
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N
namespace LefschetzSymmetricCharacter
open GradingEigenspace EigenspaceDimensionCount RankSumEigenspaces RankInjectivity LefschetzRanks
variable {F : Type} [Field F] [CharZero F] {m : ℕ}

theorem set_neg (H : Matrix (Fin m) (Fin m) F) (n : ℕ) :
    {v | H *ᵥ v = (-(n : F)) • v} = (eig H (-(n : ℤ)) : Set (Fin m → F)) := by
  ext v; simp [mem_eig]

theorem set_pos (H : Matrix (Fin m) (Fin m) F) (n : ℕ) :
    {v | H *ᵥ v = (n : F) • v} = (eig H (n : ℤ) : Set (Fin m → F)) := by
  ext v; simp [mem_eig]

theorem map_eq (N H : Matrix (Fin m) (Fin m) F) (hc : H * N - N * H = (2 : F) • N) (n : ℕ)
    (hb : Set.BijOn (fun v => N ^ n *ᵥ v) (eig H (-(n : ℤ))) (eig H n)) :
    (eig H (-(n : ℤ))).map (Matrix.toLin' (N ^ n)) = eig H n := by
  apply le_antisymm
  · have := map_eig N H hc n (-(n : ℤ))
    rwa [show -(n : ℤ) + 2 * n = n by ring] at this
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := hb.surjOn hw
    exact ⟨v, hv, Matrix.toLin'_apply _ _⟩

theorem count_sym (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ) (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x)
    (hc : H * N - N * H = (2 : F) • N) (n : ℕ)
    (hb : Set.BijOn (fun v => N ^ n *ᵥ v) (eig H (-(n : ℤ))) (eig H n)) :
    x.count (-(n : ℤ)) = x.count (n : ℤ) := by
  rw [← finrank_eig hD, ← finrank_eig hD, ← map_eq N H hc n hb, fr_inj]
  intro v hv w hw h
  exact hb.injOn hv hw (by rwa [Matrix.toLin'_apply, Matrix.toLin'_apply] at h)

theorem sym_of (x : Multiset ℤ) (h : ∀ n : ℕ, x.count (-(n : ℤ)) = x.count (n : ℤ)) :
    x.map (fun y => -y) = x := by
  ext a
  have e := Multiset.count_map_eq_count' (fun y : ℤ => -y) x neg_injective (-a)
  simp only [neg_neg] at e
  rw [e]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact h n
  · rw [neg_neg]; exact (h n).symm

theorem t_ge (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ) (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x)
    (hc : H * N - N * H = (2 : F) • N)
    (hb : ∀ n : ℕ, Set.BijOn (fun v => N ^ n *ᵥ v) (eig H (-(n : ℤ))) (eig H n)) (j : ℕ) (k : ℤ) :
    bd x j k ≤ Module.finrank F ((eig H k).map (Matrix.toLin' (N ^ j))) := by
  unfold bd
  split_ifs with hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    have hjn : j ≤ n := by omega
    rw [← finrank_eig hD, fr_inj]
    intro v hv w hw h
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
    refine (hb n).injOn hv hw ?_
    show N ^ n *ᵥ v = N ^ n *ᵥ w
    rw [← pow_sub_mul_pow N hjn, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k + 2 * j = (n : ℤ) := ⟨(k + 2 * j).toNat, by omega⟩
    have hjn : j ≤ n := by omega
    rw [hn, ← finrank_eig hD]
    refine Submodule.finrank_mono ?_
    intro w hw
    obtain ⟨v, hv, rfl⟩ := (hb n).surjOn hw
    have hu := map_eig N H hc (n - j) (-(n : ℤ)) ⟨v, hv, rfl⟩
    have hk2 : -(n : ℤ) + 2 * ((n - j : ℕ) : ℤ) = k := by rw [Nat.cast_sub hjn]; omega
    rw [hk2] at hu
    refine ⟨_, hu, ?_⟩
    simp only [Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, pow_mul_pow_sub N hjn]

end LefschetzSymmetricCharacter
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N
namespace LefschetzBijectivity
open GradingEigenspace EigenspaceDimensionCount RankSumEigenspaces RankInjectivity LefschetzSymmetricCharacter LefschetzRanks
variable {F : Type} [Field F] [CharZero F] {m : ℕ}

theorem bijOn_pow_mulVec_eigenspace {N H : Matrix (Fin m) (Fin m) F} {x : Multiset ℤ} (hL : PureGradingSl2Type.GrL N H x) (n : ℕ) :
    Set.BijOn (fun v => N ^ n *ᵥ v) (eig H (-(n : ℤ))) (eig H n) := by
  have := hL.2.2 n
  rwa [set_neg, set_pos] at this

theorem sub_T (x : Multiset ℤ) (j : ℕ) (T : Finset ℤ)
    (h : x.toFinset ∪ x.toFinset.image (· - 2 * (j : ℤ)) ⊆ T) :
    x.toFinset ⊆ T ∧ ∀ a ∈ x, a - 2 * (j : ℤ) ∈ T :=
  ⟨fun a ha => h (Finset.mem_union_left _ ha), fun a ha =>
    h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr ha)))⟩

theorem rank_eq (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ) (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x)
    (hc : H * N - N * H = (2 : F) • N)
    (hb : ∀ n : ℕ, Set.BijOn (fun v => N ^ n *ᵥ v) (eig H (-(n : ℤ))) (eig H n)) (j : ℕ) :
    (N ^ j).rank = rkW x j := by
  obtain ⟨h1, h2⟩ := sub_T x j _ le_rfl
  rw [rank_sum N H x hD hc j _ h1, weightRank_eq_sum x j _ h1 h2]
  exact Finset.sum_congr rfl fun k _ => le_antisymm (le_bd N H x hD hc j k) (t_ge N H x hD hc hb j k)

theorem count_neg (x : Multiset ℤ) (hs : x.map (fun y => -y) = x) (a : ℤ) : x.count (-a) = x.count a := by
  have e := Multiset.count_map_eq_count' (fun y : ℤ => -y) x neg_injective (-a)
  simp only [neg_neg] at e
  rw [hs] at e
  exact e.symm

theorem bij_of (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ) (hD : PureGradingSl2Type.IsDiagonalizableWithIntEigenvalues H x)
    (hc : H * N - N * H = (2 : F) • N) (hs : x.map (fun y => -y) = x) (j : ℕ)
    (hr : rkW x j ≤ (N ^ j).rank) :
    Set.BijOn (fun v => N ^ j *ᵥ v) (eig H (-(j : ℤ))) (eig H j) := by
  set T := insert (-(j : ℤ)) (x.toFinset ∪ x.toFinset.image (· - 2 * (j : ℤ)))
  obtain ⟨h1, h2⟩ := sub_T x j T (Finset.subset_insert _ _)
  rw [rank_sum N H x hD hc j _ h1, weightRank_eq_sum x j _ h1 h2] at hr
  have hle : ∀ k ∈ T, Module.finrank F ((eig H k).map (Matrix.toLin' (N ^ j))) ≤ bd x j k :=
    fun k _ => le_bd N H x hD hc j k
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) hr)
    (-(j : ℤ)) (Finset.mem_insert_self _ _)
  rw [bd, if_pos le_rfl, ← finrank_eig hD] at heq
  have hinj := inj_fr _ _ heq
  have hmap : (eig H (-(j : ℤ))).map (Matrix.toLin' (N ^ j)) ≤ eig H j := by
    have := map_eig N H hc j (-(j : ℤ))
    rwa [show -(j : ℤ) + 2 * j = j by ring] at this
  have hfe : (eig H (-(j : ℤ))).map (Matrix.toLin' (N ^ j)) = eig H j := by
    refine Submodule.eq_of_le_of_finrank_eq hmap ?_
    rw [heq, finrank_eig hD, finrank_eig hD, count_neg x hs]
  refine ⟨fun v hv => ?_, fun v hv w hw h => hinj v hv w hw ?_, fun w hw => ?_⟩
  · have := hmap ⟨v, hv, rfl⟩
    rwa [Matrix.toLin'_apply] at this
  · rwa [Matrix.toLin'_apply, Matrix.toLin'_apply]
  · rw [SetLike.mem_coe, ← hfe] at hw
    obtain ⟨v, hv, hvw⟩ := hw
    exact ⟨v, hv, by rw [← hvw, Matrix.toLin'_apply]⟩

end LefschetzBijectivity
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.N

theorem LefschetzRanks.lefschetzRankFormula_holds : LefschetzRanks.LefschetzRankFormula := by
  intro F _ _ m N H x hD hc hL
  have hb := LefschetzBijectivity.bijOn_pow_mulVec_eigenspace hL
  exact ⟨LefschetzSymmetricCharacter.sym_of x (fun n => LefschetzSymmetricCharacter.count_sym N H x hD hc n (hb n)),
    fun j => LefschetzBijectivity.rank_eq N H x hD hc hb j⟩

theorem LefschetzRanks.lefschetzOfRankBound_holds : LefschetzRanks.LefschetzOfRankBound := by
  intro F _ _ m N H x hD hc hs hr
  refine ⟨hD, hc, fun j => ?_⟩
  rw [LefschetzSymmetricCharacter.set_neg, LefschetzSymmetricCharacter.set_pos]
  exact LefschetzBijectivity.bij_of N H x hD hc hs j (hr j)

end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.GenericOfPureProof
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open TwistedSeedStatements DeRhamReciprocity.F.PureMonodromyGeneric
variable {p d : ℕ} [Fact p.Prime]

theorem la (ι : Ql p ≃+* ℂ) (q : ℕ) (hq : 1 < q) (Φ T : Matrix (Fin d) (Fin d) (Ql p)) (hΦ : IsUnit Φ)
    (hpure : ∀ α β, Φ.charpoly.IsRoot α → Φ.charpoly.IsRoot β → ‖ι α‖ = ‖ι β‖)
    (hT : T * Φ = (q : Ql p) • (Φ * T)) : T = 0 := by
  have key : ∀ r s, grS ι q Φ r ≠ ⊥ → grS ι q Φ s ≠ ⊥ → r = s := by
    intro r s hr hs
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 (DeRhamReciprocity.F.GradeCommutingOperators.grade_mem ι q hq Φ r hr)
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 (DeRhamReciprocity.F.GradeCommutingOperators.grade_mem ι q hq Φ s hs)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic Φ).ne_zero] at hα hβ
    rw [hpure α β hα hβ]
  refine DeRhamReciprocity.F.GradeCommutingOperators.zero_of ι q Φ T (fun r v hv => ?_) (DeRhamReciprocity.F.GradeCommutingOperators.span_all ι q hq Φ hΦ)
  have hTv := DeRhamReciprocity.F.GradeCommutingOperators.t_shift ι q hq Φ T hT r v hv
  by_cases hr : grS ι q Φ r = ⊥
  · rw [hr, Submodule.mem_bot] at hv
    rw [hv, Matrix.mulVec_zero]
  · by_cases hs : grS ι q Φ (r + -2) = ⊥
    · rw [hs, Submodule.mem_bot] at hTv
      exact hTv
    · have := key r (r + -2) hr hs
      linarith

theorem gnrPure : GenericOfPure := by
  intro p _ ι m K P R hK hP hp hR hU N T hN hT
  obtain ⟨N0, hKN0, hN0, hUn, hpure⟩ := hU
  have := hN0
  have := hN
  obtain ⟨K1, hK01, hK1, -, hq1, φ, hφ, hφD, heps, -⟩ :=
    DeRhamReciprocity.F.LocalFrobeniusWeights.exists_frobenius_inertia_field p (N0 ⊔ N) P inferInstance hP hp
  have g1 : Gal K1 ≤ Gal (N0 ⊔ N) := WeightFamilyOverP.gal_anti hK01
  have hφ0 : φ ∈ Gal (N0 ⊔ N) := g1 hφ.1
  have hφK : φ ∈ loc K P ⊓ Gal N :=
    ⟨⟨hφD, WeightFamilyOverP.gal_anti (hKN0.trans le_sup_left) hφ0⟩, WeightFamilyOverP.gal_anti le_sup_right hφ0⟩
  have hpu := PurityBaseChange.upure_up p m ι K N0 K1 P R hR hKN0 (le_sup_left.trans hK01) hN0 hK1 hP hp hUn hpure φ hφ
  have e := hT φ hφK
  rw [heps] at e
  exact la ι _ hq1 _ T ⟨gen R φ, rfl⟩ hpu e

end DeRhamReciprocity.N.GenericOfPureProof
end
end
