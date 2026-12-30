import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.OperatorRestriction
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.NarrowBranches

noncomputable section

namespace SteinbergForms.Twigs

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Finset Function SteinbergForms.Frame Scalar

theorem quotRank_inf_sup_le_add {α : Type} [Lattice α] [OrderBot α] [IsModularLattice α] [RankLattice α] {Y J : α} (l : Y ≤ J) (Z Z' B C : α) :
    exc (J ⊓ (Z ⊔ B)) (J ⊓ (Z' ⊔ B) ⊔ Y ⊓ C) ≤ exc J (B ⊔ Y) + exc (Y ⊓ (Z ⊔ B)) C := by
  have e : J ⊓ (Z ⊔ B) ⊓ (B ⊔ Y) = J ⊓ B ⊔ Y ⊓ (Z ⊔ B) := by rw [inf_right_comm, ← inf_sup_assoc_of_le _ l, sup_inf_assoc_of_le _ (by order)]
  have k := quotRank_inf_triangle (J ⊓ (Z ⊔ B)) J (B ⊔ Y) (J ⊓ (Z' ⊔ B) ⊔ Y ⊓ C)
  rw [inf_of_le_left inf_le_left, e] at k
  refine k.trans (add_le_add (excess_mono₃ inf_le_left le_rfl) ?_)
  grw [excess_sup_le₂, excess_eq_zero₂.2 (by order : J ⊓ B ≤ J ⊓ (Z' ⊔ B) ⊔ Y ⊓ C), zero_add, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  exact sub_le_sub_left (rk_mono (by order)) _

variable {K : Lin} [Tensor K] [ValuedField K] {G : DimGroup} {P V E I : Type} [MulAction G P] [Fintype V] [Fintype E] [DecidableEq E] [Fintype I]
  [LinearOrder I] {S : Variety K G P} {F : Twigs G V E I} {T T₀ : V → Frame K G P}

theorem exists_choice {U : V → Set Site} (cU : ∀ v, (U v).Countable) (d : Pairwise fun u v => Disjoint (U u) (U v))
    (sub : ∀ v, (T v).sites ⊆ U v ∧ (T₀ v).sites ⊆ U v) (fits : ∀ i, ∀ e ∈ F.edges i, S.Fits (T₀ (F.tip e)) (F.cell e)) {ρ : I → ℕ} (pos : 1 ≤ ρ)
    (hi : ∀ i, ρ i * F.jets T₀ i ≤ rk (F.space T₀ i)) (one : ∀ i, ρ i = 1 ∨ #(F.edges i) = 1) {X : I → ℕ → K.Map Unit Unit} {N : I → K.Sub Unit}
    (o : ∀ i c, (On (⋃ e ∈ F.edges i, U (F.tip e))).HasMap (X i c)) (inj : ∀ i c, ∀ v ∈ F.space T₀ i, X i c v ∈ N i ∧ (X i c v = 0 → v = 0))
    (le : N ≤ F.space T) {Z Z' : Finset I → K.Sub Unit} (l : Z' ≤ Z) (pure : ∀ s, ∀ B ∈ ({⊥, Z s, Z' s} : Set _), On (sitesOf F.colour T none) B ∧
      ∀ e a, Scalar.Pure (T (F.src e)) (joint (F.mix T T₀ s)) (B ⊔ F.forestDiagonalSum (F.mix T T₀ s) a))
    (cube : ∀ B ∈ ({Z, Z'} : Set _), (∀ x ≤ N, Monotone fun s => joint T ⊓ sᶜ.inf x ⊓ (B s ⊔ F.rel T s)) ∧
      Stable (fun i c => after (X i c)) fun s => into (joint (F.mix T T₀ s) ⊓ (B s ⊔ F.forestDiagonalSum (F.mix T T₀ s) univ))) {c ε : ℝ} (c₀ : 0 ≤ c) (ε₀ : 0 < ε)
    (rank : ∀ s, letI T := F.mix T T₀ s; exc (joint T) (F.forestDiagonalSum T F.thin) ≤
      exc (joint T) (F.forestDiagonalSum T (F.thin \ (F.present s)ᶜ)) * ∏ e ∈ (F.present s)ᶜ, (F.cell e).area / G.vol (T (F.tip e)).width + c) :
    ∃ x : Choice (F.sites T) N fun i => ρ i * F.jets T₀ i, (∀ v i, Disjoint (T v).sites (x.spare i)) ∧ ∀ k : ℕ,
      letI A (B : Finset I → _) s := into (joint (F.mix T T₀ s) ⊓ (B s ⊔ F.forestDiagonalSum (F.mix T T₀ s) univ))
      .ofReal (Cube.coh (fun s => joint T ⊓ sᶜ.inf x.sub ⊓ (Z s ⊔ F.rel T s)) (fun s => Z' s ⊔ F.rel T s) k) ≤
        multiCubeCohomologyDim ρ (fun i c => after (X i c)) (A Z) (A Z') k + .ofReal (2 * 2 ^ Fintype.card I * (∏ i, ρ i : ℕ) * c + ε) := by
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt ε₀ (2 * 2 ^ Fintype.card I * (∏ i, ρ i : ℕ) * (2 * Fintype.card E))
  let H (i) := ⋃ e ∈ F.edges i, U (F.tip e)
  have subs (s v) : (F.mix T T₀ s v).sites ⊆ U v := by unfold mix; split; exacts [(sub v).1, (sub v).2]
  have away {v i} (n : F.colour v ≠ some i) : Disjoint (U v) (H i) := Set.disjoint_iUnion₂_right.2 fun e m => d fun k => n (k ▸ F.colour_target_eq_some_iff.2 m)
  have oB {s B R a} (m : B ∈ ({⊥, Z s, Z' s} : Set _)) (p : ∀ v, F.colour v = none → U v ⊆ R) (q : ∀ e ∈ a, (F.mix T T₀ s (F.tip e)).sites ⊆ R) :
      On R (B ⊔ F.forestDiagonalSum (F.mix T T₀ s) a) := Class.sup _ (On.mono (pure s B m).1 (Set.iUnion₂_subset fun v e => (sub v).1.trans (p v e)))
    (Class.finsetSup _ fun e m => On.mono (on_D ..) (Set.union_subset ((subs ..).trans (p _ (F.colour_src e))) (q e m)))
  obtain ⟨Q, σ, apart, q⟩ := exists_splittings (F := F) (T := T) (K := fun i => Σ s : {s : Finset I // i ∉ s}, ({⊥, Z s, Z' s} : Set _) × Finset E)
    (W := fun _ k => joint (F.mix T T₀ k.1)) (B := fun _ k => k.2.1.1 ⊔ F.forestDiagonalSum (F.mix T T₀ k.1) k.2.2) cU d (sub · |>.2)
    (fun i e m => ⟨fits i e m, (sub _).1⟩) hi one o (fun i c v m => (inj i c v m).2) (fun i k => by
      have p {v} (n) : U v ⊆ (⋃ v, U v) \ H i ∪ F.sites T₀ i := (Set.subset_sdiff.2 ⟨Set.subset_iUnion U v, away n⟩).trans Set.subset_union_left
      refine oB k.2.1.2 (fun v e => p (by simp [e])) fun e _ => ?_
      by_cases m : e ∈ F.edges i
      · rw [mix_target_eq_ite, ite_eq_right fun h => k.1.2 (F.mem_present.1 h i m)]; exact fun _ h => .inr ((F.mem_sites _).2 ⟨e, m, h⟩)
      · exact (subs ..).trans (p (F.colour_target_eq_some_iff.not.2 m))) (fun _ e k => (pure _ _ k.2.1.2).2 e _) δ₀
  choose cQ fresh rG lΓ good using q
  have inside (i) : F.sites T i ⊆ H i := Set.iUnion₂_mono fun _ _ => (sub _).1
  have room : Pairwise fun i j => Disjoint (H i ∪ Q i) (H j ∪ Q j) := fun i j n =>
    (Set.disjoint_iUnion₂_left.2 fun e m => (away (by simpa [F.colour_target_eq_some_iff.2 m])).union_right (fresh j _)).union_left
      ((Set.disjoint_iUnion₂_right.2 fun _ _ => (fresh i _).symm).union_right (apart n))
  have cH (i) : (H i ∪ Q i).Countable := ((F.edges i).countable_toSet.biUnion fun _ _ => cU _).union (cQ i)
  have new (v i) : Disjoint (T v).sites ((H i ∪ Q i) \ F.sites T i) := by
    by_cases e : F.colour v = some i
    · exact Set.disjoint_sdiff_right.mono_left fun _ m => F.sitesOf_some T i ▸ mem_sitesOf.2 ⟨v, e, m⟩
    · exact ((away e).union_right (fresh i v)).mono (sub v).1 Set.sdiff_subset
  have lG (i) : (σ i).sum ≤ N i := Finset.sup_le fun c _ => Lin.Map.image_le_iff.2 fun v m => by simpa using (inj i c v (lΓ i c m)).1
  refine ⟨⟨fun i => (σ i).sum, fun i => (H i ∪ Q i) \ F.sites T i, fun i => (cH i).mono Set.sdiff_subset, fun _ _ => Set.disjoint_iUnion₂_left.2 fun _ _ => new ..,
    fun _ _ n => (room n).mono Set.sdiff_subset Set.sdiff_subset, fun i => On.mono (S := H i ∪ Q i)
      (Class.finsetSup _ fun c _ => Class.relImage _ (On.inl (o i c)) ((σ i).on_Γ c)) (by simp), lG, rG⟩, new, fun k => ?_⟩
  have out {v i} (n : F.colour v ≠ some i) : U v ⊆ (H i ∪ Q i)ᶜ := ((away n).union_right (fresh i v)).subset_compl_right
  have oC {s i} (m : i ∈ sᶜ) : On (H i ∪ Q i)ᶜ (F.corner T s) :=
    Class.finsetInf _ fun v k => On.mono (on_space _) ((sub v).1.trans (out fun e => mem_compl.1 m ((mem_filter.1 k).2 i e)))
  have oR {s i B a} (m : i ∈ sᶜ) (b) (l : a ⊆ F.present s) : On (H i ∪ Q i)ᶜ (B ⊔ F.forestDiagonalSum (F.mix T T₀ s) a) := oB b (fun v e => out (by simp [e]))
    fun e k => (subs ..).trans (out fun h => mem_compl.1 m (F.mem_present.1 (l k) i (F.colour_target_eq_some_iff.1 h)))
  have mono (B m) := (cube B m).1 _ lG
  simp only [F.joint_inf (le_trans lG le), inf_right_comm (F.corner T _) (Finset.inf ..)] at mono ⊢
  refine (coh_le_multiCubeCohomologyDim room pos (fun i c => On.inl (o i c)) σ (e := c + Fintype.card E * δ + Fintype.card E * δ) (B := fun s => Z' s ⊔ F.rel T s)
    (W := fun s => F.corner T s ⊓ (Z s ⊔ F.rel T s)) (fun s i m => F.relations_mix_eq_rel (T₀ := T₀) s ▸ ⟨Class.inf _ (oC m) (oR m (by simp) le_rfl), oR m (by simp) le_rfl⟩) (mono Z (by simp)) (by
      convert mono Z' (by simp) using 2 with s; have := l s; order) (cube Z (by simp)).2 (cube Z' (by simp)).2 (fun s a => ?_) k).trans (add_le_add_right ?_ _)
  swap
  · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (p := 2 * (2 ^ Fintype.card I * ((∏ i, ρ i : ℕ) * (c + Fintype.card E * δ + Fintype.card E * δ)))) (by linarith))
    rw [ENNReal.ofReal_mul (by simp), ENNReal.ofReal_mul (by simp), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; simp
  let Y := F.corner T s ⊓ sᶜ.inf fun i => (σ i).Γ (a i)
  have lY : Y ≤ joint (F.mix T T₀ s) := F.joint_mix T T₀ s ▸ inf_le_inf_left _ (inf_mono_fun fun i _ => lΓ i _)
  have lR : F.rel T s ≤ F.forestDiagonalSum (F.mix T T₀ s) univ := F.relations_mix_eq_rel (T₀ := T₀) s ▸ sup_mono (subset_univ _)
  rw [inf_right_comm (F.corner T s)]
  refine ⟨inf_le_inf lY (sup_le_sup_left lR _), inf_le_inf (inf_le_of_left_le lY) (sup_le_sup_left lR _), fun box => ?_⟩
  replace good (i) (m : i ∈ sᶜ) := good i (a i) (by simpa [mem_compl.1 m] using box i)
  have miss (B) (m : B ∈ ({⊥, Z s, Z' s} : Set _)) : F.Misses (F.mix T T₀ s) Y B (F.present s)ᶜ δ := fun b e k n => by
    obtain ⟨i, p, q⟩ := mem_biUnion.1 (F.compl_present s ▸ k)
    rw [Forest.diag, mix_src, mix_target_eq_ite, ite_eq_right (mem_compl.1 k)]
    refine (excess_mono₃ (inf_le_inf_right _ (le_inf lY (inf_le_of_right_le (inf_le p)))) le_rfl).trans
      ((good i p).2 e q ⟨⟨s, mem_compl.1 p⟩, ⟨B, m⟩, b⟩ (On.mono (oB m (fun v z => (d ?_).subset_compl_right)
        fun f z => (subs ..).trans (d (F.injective.ne (ne_of_mem_of_not_mem z n))).subset_compl_right) (Set.compl_subset_compl.2 (sub _).2)))
    rintro rfl; simp [F.colour_target_eq_some_iff.2 q] at z
  have count : #(F.present s)ᶜ * δ ≤ Fintype.card E * δ := by grw [card_le_univ]
  have ker (B m) := ((miss B m).excess_le_card_mul disjoint_compl_left).trans count
  simp only [union_comm _ (F.present s), union_compl, F.relations_mix_eq_rel] at ker
  have onto := (excess_mono₃ le_rfl (sup_le_sup_right (sup_mono (subset_univ _)) _)).trans <| (miss ⊥ (by simp)).excess_sup_le₃ (c := c) lY
    (F.compl_present s ▸ biUnion_subset.2 fun i _ => F.subset i) <| (rank s).trans_eq <| by
    have mul {x : I → _} (h : ∀ i, On (H i ∪ Q i) (x i)) : exc (F.corner T s ⊓ sᶜ.inf x) (F.forestDiagonalSum (F.mix T T₀ s) (F.thin \ (F.present s)ᶜ)) =
        exc (F.corner T s) (F.forestDiagonalSum (F.mix T T₀ s) (F.thin \ (F.present s)ᶜ)) * ∏ i ∈ sᶜ, rk (x i) := by
      have r {X : K.Sub Unit} := Room.rk_inf_pow (X := X) (s := sᶜ) ⟨cH, room, h⟩
      simp only [Lin.Sub.pow_unit] at r
      rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, r fun _ => oC, r fun i m => Class.inf _ (oC m) (by simpa using oR (B := ⊥) (a := F.thin \ (F.present s)ᶜ) m (by simp) (by simp)),
        excess_eq_rank_sub_rank_inf₂, sub_mul]
    have apart : Pairwise fun u v => Disjoint (T₀ u).sites (T₀ v).sites := fun u v n => (d n).mono (sub u).2 (sub v).2
    rw [joint_mix, mul fun i => On.inl (On.mono ((F.room apart).on_space i) (Set.iUnion₂_mono fun _ _ => (sub _).2)), mul fun i => (σ i).on_Γ _, mul_assoc]
    congr 2
    rw [compl_present, prod_biUnion (F.disjoint.set_pairwise _), ← prod_mul_distrib]
    refine prod_congr rfl fun i m => ?_
    rw [(good i m).1, mul_comm, prod_congr rfl fun e k => by rw [mix_target_eq_ite, ite_eq_right fun h => mem_compl.1 m (F.mem_present.1 h i k)]]
    simpa [ratio] using F.ratio_mul apart 1 i
  refine And.symm ⟨le_trans ?_ ((ker (Z' s) (by simp)).trans (le_add_of_nonneg_left (by positivity))), ?_⟩
  · exact excess_mono₃ (inf_le_inf inf_le_left inf_le_right) le_rfl
  change exc _ (_ ⊔ Y ⊓ _) ≤ _
  replace ker := ker (Z s) (by simp)
  change exc _ (F.forestDiagonalSum _ univ ⊔ _) ≤ _ at onto
  generalize F.forestDiagonalSum (F.mix T T₀ s) univ = B, joint (F.mix T T₀ s) = J at lY ker onto
  exact (quotRank_inf_sup_le_add lY ..).trans (add_le_add (onto.trans (add_le_add_right count c)) ker)

end SteinbergForms.Twigs
