import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TwistedKunneth
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Twist.Over
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Function
open scoped NNReal

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ I I₁ I₂ : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂} [Fintype I] [Fintype I₁] [Fintype I₂]
  {τ : Twist K} {X : τ.Over L I} {X₁ : τ.Over L₁ I₁} {X₂ : τ.Over L₂ I₂} {S : Set Site}
  {p : Polarisation P Γ} {p₁ : Polarisation P₁ Γ₁} {p₂ : Polarisation P₂ Γ₂} {j : Cocycle σ P Γ} {j₁ : Cocycle σ P₁ Γ₁} {j₂ : Cocycle σ P₂ Γ₂}
  {ρ : σ → H → P → ℝ≥0} {ρ₁ : σ → H₁ → P₁ → ℝ≥0} {ρ₂ : σ → H₂ → P₂ → ℝ≥0} {π : Map P Γ H P₁ Γ₁ H₁}

@[simps] def _root_.SteinbergRankThree.Lam.Factors.proj (e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂) [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁] : Map P Γ H P₁ Γ₁ H₁ :=
  ⟨.mk' _ e.fst_mul, e.leaf.fst, e.base.fst, e.leaf.isFn_fst, e.continuous_fst,
    by lamination_instances P Γ H; lamination_instances P₁ Γ₁ H₁; exact e.continuous_fst.measurable, e.leaf_fst_smul, e.base_fst_smul⟩

structure Above (X : τ.Over L I) (X₁ : τ.Over L₁ I₁) (π : Map P Γ H P₁ Γ₁ H₁) (u : I₁ → I) : Prop where
  hom (γ : Γ) : (Map.factors u).hom (X.map.hom γ) = X₁.map.hom (π.hom γ)
  leaf (z : P) : (Map.factors u).leaf (X.map.leaf z) = X₁.map.leaf (π.leaf z)
  base (g : H) : (Map.factors u).base (X.map.base g) = X₁.map.base (π.base g)

namespace Above

variable {u : I₁ → I} (h : X.Above X₁ π u)
include h

theorem eq : (Map.factors u).comp X.map = X₁.map.comp π := by
  unfold Map.comp; congr 1; exacts [MonoidHom.ext h.hom, funext h.leaf, funext h.base]

theorem line (μ) : X.map.line ((weightsHom u).φ μ).1 = π.line (X₁.map.line μ.1) := congr(($h.eq).line μ.1)
theorem sect (s) : X.map.sect ((Map.factors u).sect s) = π.sect (X₁.map.sect s) := congr(($h.eq).sect s)
theorem y (a k) : X.setup.y (u a) k = π.character (X₁.setup.y a k) := congr(($h.eq).character (.y (a, k)))

theorem cocycle (t) : ∏ a, ∏ k, (X.setup.y (u a) k).cocycle t = π.cocycle (X₁.setup.cocycle t) := by
  simp only [Setup.cocycle, map_prod]; exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun k _ => congr(($(h.y a k)).cocycle t)

theorem weight (t) : ∏ a, ∏ k, (X.setup.y (u a) k).weight t = π.weight (X₁.setup.weight t) := by
  simp only [Setup.weight, map_prod]; exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun k _ => congr(($(h.y a k)).weight t)

end Above

variable [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁] [IsLamination P₂ Γ₂ H₂] (f : RealForm) (ε : I → ℤˣ)

theorem uses (g : IsGood p j ρ) (s : X.Slow j) (c : S.Countable) (l : L.allSites ⊆ S) (k : ∀ a, X.copy a '' τ.sites ⊆ S) : (X.pieces g).Uses S := by
  have a {u : Bop K} (o : u.On Sᶜ) : L.Avoids u := ⟨_, o, disjoint_compl_left.mono_right l⟩
  have b {u : Bop K} (o : u.On Sᶜ) : X.setup.Central (L.left u) := ⟨fun m => (a o).off.commute_app m.isOper, fun i _ p => by
    have b := Cuts.Avoids.off (L := L.toCuts) ⟨_, p, X.avoid i⟩
    rw [commute_iff_eq, ← (a o).off.left_mul b, ← b.left_mul (a o).off, (o.commute p (disjoint_compl_left.mono_right (k i))).eq]⟩
  exact ⟨X.lattices g s, L.actsOff c l, fun _ u o n _ => (b o).twist (L.stableOff_lat l u o n),
    fun s _ o x => congr($((X.commute_act (b o) (fun s => (s.commute_left one_pos (a o)).symm) s).eq) x).symm⟩

theorem slice_act (h : IsProduct e L L₁ L₂) {u} (m : X.Above X₁ e.proj u) (c : ∀ a, X.copy (u a) = X₁.copy a) {r} (o : L.only .univ r = r) (s) :
    h.slices (X.act ((weightsHom u).ring s) r) = fun w => X₁.act s (h.slice w r) := by
  refine map_eval (((restrictScalarsIntegral K _).comp X.act).comp (weightsHom u).ring) ((onFamilies P₂).comp ((restrictScalarsIntegral K _).comp X₁.act)) h.slices
    (U := fun r => L.only .univ r = r) (fun _ _ o => X.only_act o _) (fun a r o => funext fun w => ?_) s o
  change h.slice w (X.act (MvPolynomial.rename _ (.X a)) r) = X₁.act (.X a) (h.slice w r)
  rw [MvPolynomial.rename_X, act_X, act_X]
  obtain a | a := a
  · simp only [Sum.map_inl, gen, Map.sect_gen, m.sect]; exact (h.lifts_scalar ((X₁.map.sect a.sect).isScalar one_pos)).slice o w
  · exact Factors.Takes.slice (X := X.setup) (X₁ := X₁.setup) ⟨c, fun a k z => congr($(m.y a k) z)⟩ h ..

theorem number_mul (h : IsProduct e L L₁ L₂) (u : I₁ ⊕ I₂ ≃ I) (m₁ : X.Above X₁ e.proj fun a => u (.inl a)) (m₂ : X.Above X₂ e.symm.proj fun a => u (.inr a))
    (c₁ : ∀ a, X.copy (u (.inl a)) = X₁.copy a) (c₂ : ∀ a, X.copy (u (.inr a)) = X₂.copy a) (g : IsGood p j ρ) (g₁ : IsGood p₁ j₁ ρ₁) (g₂ : IsGood p₂ j₂ ρ₂)
    (s : X.Slow j) (s₁ : X₁.Slow j₁) (s₂ : X₂.Slow j₂) (ej : j = e.cocycle j₁ j₂) (eρ : ρ = e.weight ρ₁ ρ₂) :
    f.number ε (X.pieces g).mod = f.number (fun a => ε (u (.inl a))) (X₁.pieces g₁).mod * f.number (fun a => ε (u (.inr a))) (X₂.pieces g₂).mod := by
  classical
  let S := L₁.allSites ∪ ⋃ a, X₁.copy a '' τ.sites
  have c : S.Countable := (L₁.countable.union L₁.chart.sites.countable_toSet).union (Set.countable_iUnion fun _ => τ.countable.image _)
  have l (a : I₁) : X₁.copy a '' τ.sites ⊆ S := fun _ m => .inr (Set.mem_iUnion.2 ⟨a, m⟩)
  have v (a : I) := Set.disjoint_union_right.1 (h.allSites ▸ X.avoid a)
  have d : Disjoint L₂.allSites S := h.disjoint.symm.union_right (Set.disjoint_iUnion_right.2 fun a => c₁ a ▸ (v _).2.symm)
  have k (b : I₂) : Disjoint (X₂.copy b '' τ.sites) S := c₂ b ▸ (v _).1.union_right (Set.disjoint_iUnion_right.2 fun a => c₁ a ▸ X.apart (by simp))
  have U := X₁.uses g₁ s₁ c Set.subset_union_left l
  let F₁ := weightsHom fun a => u (.inl a)
  let F₂ := weightsHom fun a => u (.inr a)
  have t (b : (weights I₂).nef) (a : (weights I₁).nef) : h.IsTensor S (X.obj j ρ (F₂.φ b + F₁.φ a)) (X₁.obj j₁ ρ₁ a) (X₂.obj j₂ ρ₂ b) := by
    have f₁ := (g₁.isNefApproximable_of_isGood.mul ((X₁.map.nef a.2.1).isFair_of_nef 1)).mul (X₁.setup.isFair_cocycle_weight τ.margin)
    have f₂ := (g₂.isNefApproximable_of_isGood.mul ((X₂.map.nef b.2.1).isFair_of_nef 1)).mul (X₂.setup.isFair_cocycle_weight τ.margin)
    have n : X.map.line (F₂.φ b + F₁.φ a).1 = e.symm.proj.line (X₂.map.line b.1.1) + e.proj.line (X₁.map.line a.1.1) :=
      (X.map.line.map_add ..).trans (congrArg₂ _ (m₂.line _) (m₁.line _))
    unfold obj Setup.lat
    convert IsProduct.IsTensor.twist (h := h) (X := X.setup) (X₁ := X₁.setup) (X₂ := X₂.setup) ⟨U.acts, Set.subset_union_left, L₁.stableOff_lat Set.subset_union_left,
      L₂.offLat_lat f₂ c d, h.map_slices f₁ f₂ c Set.subset_union_left d⟩ X.regular u ⟨c₁, fun a k z => congr($(m₁.y a k) z)⟩
      ⟨c₂, fun a k z => congr($(m₂.y a k) z)⟩ l d k (Finsupp.equivFunOnFinite.symm fun i => ((F₂.φ b + F₁.φ a).2 i).toNat) using 2
    · have r {M : Type} [CommMonoid M] (a b c d x y : M) : a * b * (d * c) * (x * y) = a * c * x * (b * d * y) := by ac_rfl
      rw [n, ej, eρ, Setup.cocycle, Setup.weight, ← u.prod_comp, ← u.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, m₁.cocycle, m₂.cocycle,
        m₁.weight, m₂.weight, Line.add_cocycle, Line.add_weight]
      exact congrArg₂ _ (r (e.proj.cocycle j₁) (e.symm.proj.cocycle j₂) ..) (r (e.proj.weight ρ₁) (e.symm.proj.weight ρ₂) ..)
    all_goals simp [F₁, F₂, Map.wt_snd, Pi.single_apply]
  refine f.number_eq_mul ε (X₂.flat g₂ s₂) (X.flat g s) (fun a => u (.inr a)) (Finset.univ.toList.map fun a => u (.inl a)) ?_ fun {a b δ} p w => ?_
  · rw [← Multiset.map_coe, Finset.coe_toList, ← Multiset.map_univ_val_equiv u, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, add_comm]
    simp only [Multiset.map_add, Multiset.map_map, comp_def]
  have q : OffPair S ((X₂.obj j₂ ρ₂ b).map L₂.family) ((X₂.obj j₂ ρ₂ a).map L₂.family) := ⟨(t b 0).off, (t a 0).off, Submodule.map_mono ((X₂.pieces g₂).mono p w),
    let ⟨n, l⟩ := X₂.exists_deep g₂ w; ⟨n, by rw [← map_deep]; exact Submodule.map_mono (by simpa only [add_zero] using l 0)⟩⟩
  have z := F₂.up_sub w 0
  rw [zero_add, zero_add] at z
  rw [f.size_comap ε (X.flat g s) _ _ (F₂.nonneg p) z, RealForm.state, Pieces.start_quot p w, mul_comm, rlen,
    ← relLength_map_eq (f := L₂.family) DFunLike.coe_injective]
  refine .trans (.symm ?_) (U.size_tensor _ q)
  exact ((Pieces.presents_modulo (U.tensor _) (U.tensor _)).of_map (A := ((X.pieces g).shift (F₂.up b)).comap F₁) (B := ((X.pieces g).shift (F₂.up a)).comap F₁) (f := h.slices)
    (fun _ _ m => slice_act h m₁ c₁ (X.only_obj m)) (fun _ _ _ => (map_eq_zero_iff _ h.slices_injective).1)
    (fun _ => (X.pieces g).mono (F₂.nonneg p) ((add_sub_add_right_eq_sub ..).trans z)) (fun c => (t b c).eq) fun c => (t a c).eq).size_eq
    (((X.pieces g).presents_quot (F₂.nonneg p) z).comap F₁) (((X.flat g s).good (F₂.nonneg p) z).comap F₁) _

theorem number_copy {k : Equiv.Perm Site} (h : IsCopy π k L₁ L) (u : I₁ ≃ I) (m : X.Above X₁ π u) (c : ∀ a, ∀ s ∈ τ.sites, k (X₁.copy a s) = X.copy (u a) s)
    (g : IsGood p j ρ) (g₁ : IsGood p₁ j₁ ρ₁) (s : X.Slow j) (s₁ : X₁.Slow j₁) (ej : j = π.cocycle j₁) (eρ : ρ = π.weight ρ₁) :
    f.number ε (X.pieces g).mod = f.number (ε ∘ u) (X₁.pieces g₁).mod := f.number_congr ε (X₁.flat g₁ s₁) (X.flat g s) u fun p w => by
  classical
  have t μ : X.obj j ρ ((weightsHom u).φ μ) = h.equiv.lat (X₁.obj j₁ ρ₁ μ) := by
    rw [obj, obj, Setup.Matches.lat_lat h (X := X₁.setup) (X' := X.setup) ⟨m.y, c⟩, m.line, ej, eρ]
    exact congrArg _ (Finsupp.ext (u.surjective.forall.2 fun a => by simp [Map.wt_snd, Pi.single_apply]))
  have z := (weightsHom u).up_sub w 0
  rw [zero_add, zero_add] at z
  rw [Pieces.length_quot p w, Pieces.length_quot ((weightsHom u).nonneg p) z]
  simp only [add_zero]; exact (congrArg₂ _ (t _) (t _)).trans (SiteEquiv.relLength_lat ..)

end SteinbergRankThree.Bundles.Twist.Over
