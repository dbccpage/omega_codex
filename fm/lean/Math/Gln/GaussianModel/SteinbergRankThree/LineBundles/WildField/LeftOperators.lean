import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.LatticeModels
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Coding

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory
open Curve (sites)

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ α : Type} [Fintype α]
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂} {τ : Twist K} {a : Bop K}

theorem Tests.exists_model {𝒯 : Tests K} {I S e} {φ : (weights α).S →+* Module.End (UnitBallSubring₆ K) L.Fun} (ρ : Curves.State _ (UnitBallSubring₆ K) e)
    (Of : K.Sub Unit → Pieces φ → Prop) (apart : Curve.Apart I) (free : ∀ a : Bop K, a.On S → L.Avoids a ∧ ∀ s, Commute (restrictScalarsIntegral K _ (L.left a)) (φ s))
    (size : ∀ P A, Of P A → A.Lattices ∧ A.rank ρ = 𝒯.ν I P ∧ Of ⊥ ⊥)
    (ex : ∀ {P U}, 𝒯.Mem I P → On (sites I ∪ S \ U) P → U ⊆ S → ∃ A, Of P A ∧ ∀ a : Bop K, a.IntOn U → ∀ d, (A.obj d).map (restrictScalarsIntegral K _ (L.left a)) ≤ A.obj d)
    (le : ∀ {P Q A B} {a : Bop K}, Of P A → Of Q B → a.On S → (Bop.val a).image P ≤ Q → ∃ t, ∀ d, deep t ((A.obj d).map (restrictScalarsIntegral K _ (L.left a))) ≤ B.obj d)
    (pair : ∀ {P Q}, 𝒯.Pair I P Q → On (sites I ∪ S) P → On (sites I ∪ S) Q →
      ∃ A B T, Of P A ∧ Of Q B ∧ Of (P ⊓ Q) (A ⊓ B) ∧ Of (P ⊔ Q) (A ⊔ B) ∧ Of (I.inf 𝒯.V) T ∧ A ≤ T ∧ T ⊓ A.span ≤ A) : Nonempty (𝒯.Model I S) := by
  have off {a : Bop K} (o : a.On S) := (free a o).1.off
  have one : restrictScalarsIntegral K _ (L.left (Bop.power K 1)) = mulPower K _ 1 := LinearMap.ext fun x => Jets.Fun.ext fun y =>
    ((off (Bop.on_power S 1)).left_apply x y).trans ((Bop.on_power ∅ 1).central _)
  have pow (n : ℕ) (A : Submodule (UnitBallSubring₆ K) L.Fun) : A.map (restrictScalarsIntegral K _ (L.left (Bop.power K 1)) ^ n) = deep n A := by
    induction n with
    | zero => simp [Module.End.one_eq_id]
    | succ n h => rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp, h, one, ← deep, deep_deep, add_comm, Nat.cast_succ]
  refine Tests.Lattices.model (φ := φ) (ρ := ρ) ⟨fun a => restrictScalarsIntegral K _ (L.left a), by rw [Jets.left_one, map_one],
    fun x y => by rw [(off x).left_add (off y), map_add], fun x y => by rw [(off x).left_mul (off y), map_mul], fun s o => (free _ o).2 s, Of,
    fun _ _ => one ▸ deep_le zero_le_one, fun {P A B} n h e => ?_, ex, fun p q o l => ?_, fun p o l d => ?_, fun h p q => ?_⟩ apart
  · have ⟨h, r, _⟩ := size P A h
    have p : 0 ≤ constant α n := constant_nonneg n
    refine ⟨_, ?_, h.toFlat.mod.good p (zero_sub_negConstWeight n), r ▸ h.size_mod_quot_uniformizerPowWeight ρ n⟩
    convert A.presents_quot p (zero_sub_negConstWeight n) using 1 <;> ext1 <;> funext b
    exacts [by simp, by rw [e, pow]; exact h.3 n b]
  · obtain ⟨t, h⟩ := le p q o l
    exact ⟨⌈t⌉₊, fun b => by rw [Module.End.mul_eq_comp, Submodule.map_comp, pow]; exact (deep_mono (Nat.le_ceil t) le_rfl).trans (h b)⟩
  · obtain ⟨t, h⟩ := le p (size _ _ p).2.2 o l.le
    exact Submodule.map_injective_of_injective (mulPower_injective t) ((le_bot_iff.1 (h d)).trans (Submodule.map_bot _).symm)
  · obtain ⟨A, B, T, a, b, i, s, t, l, sat⟩ := pair h p q
    refine ⟨_, _, _, _, _, a, b, i, s, t, rfl, rfl, l, fun d x m n k => sat d ⟨m, ?_⟩⟩
    have : deep n (UnitBallSubring₆ K ∙ x) ≤ A.obj d := by rwa [← pow, Submodule.map_le_iff_le_comap, Submodule.span_singleton_le_iff_mem]
    exact mem_span_iff_eventually.2 ((Filter.eventually_ge_atTop (n : ℝ)).mono fun t l =>
      this (deep_mono l le_rfl ⟨x, Submodule.mem_span_singleton_self x, rfl⟩))

theorem ThickGraphForest.lattices_le_comap_left {κ B : Type} [Fintype B] [DecidableEq α] (D : ThickGraphForest σ α κ) {L : Label K (Pt α B) (ProductGroup α B) (Tr α B)} (h : a.IntOn L.allSitesᶜ) (w 𝔉 t) :
    D.forestLattices L w 𝔉 t ≤ (D.forestLattices L w 𝔉 t).comap (restrictScalarsIntegral K _ (L.left a)) := by
  rw [ThickGraphForest.forestLattices, Finset.sup_apply]
  refine Finset.sup_le fun F k => le_trans (fun _ m => ?_) (Submodule.comap_mono (Finset.le_sup k))
  have := Label.left_mem_lat (t := 0) (Cuts.avoids_self h.2) (by simpa using h.1) m
  rwa [Label.lat_bulk, neg_zero, deep_zero] at this

theorem Twist.Over.Coding.left_pieces [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁] {X : τ.Over L α} {X₁ : τ.Over L₁ α} {j ρ j₁ ρ₁ N A j₂}
    (C : X.Coding X₁ j ρ j₁ ρ₁) (t : X.IsTest j ρ N A) {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {h : IsProduct e L L₁ L₂} {T : L₂.Source j₂}
    (q : C.spread = h.tens T.sec) (d : Disjoint T.sites L₁.allSites) (p : a.On L.allSitesᶜ) (o : a.On T.sitesᶜ) (c : X₁.setup.Central (L₁.left a))
    (s : ∀ t, N t ≤ (N t).comap (restrictScalarsIntegral K _ (L.left a))) (b) : ((C.pieces t).obj b).map (restrictScalarsIntegral K _ (L₁.left a)) ≤ (C.pieces t).obj b := by
  have e (x) : C.spread (L₁.left a x) = L.left a (C.spread x) := Jets.Fun.ext fun z => by
    have := h.tens_apply fun y => (T.on_sec y).mono d.subset_compl_right
    rw [(Cuts.off p).left_apply, q, this, this, (Cuts.off (p.mono (Set.compl_subset_compl.2 h.subset))).left_apply]
    exact (o.commute (T.on_sec _) disjoint_compl_left).symm.left_comm _
  rw [C.pieces_obj]
  refine Submodule.map_le_iff_le_comap.2 fun _ => c.twist ?_
  rintro _ ⟨x, m, rfl⟩
  exact ⟨L.left a x, s _ m, by rw [← C.code_spread (L₁.left a _), e, C.spread_code_of_mem t m]⟩

end SteinbergRankThree.Bundles
