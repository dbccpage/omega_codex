import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.VanishingFunctions
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Topology Function MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : DisjointFramings K (Fin 4)} {g : G} {p : Hs} {ψ : Fin 4 → Profile 𝔾}
  {f : T.label.Fun} {a : Fin 4} {τ η : ℝ} {M X Z : K.Sub Unit} {Y : Set G} {c : Bop K}

include σ in
theorem image_le_of_on {S} (o : c.On S) (k : On Sᶜ X) : (Bop.val c).image X ≤ X := (o.image_eq k disjoint_compl_right).trans_le inf_le_right

omit [Datum] in
theorem apply_of_idem (e : c * c = c) {x} (m : x ∈ (Bop.val c).range) : Bop.val c x = x := by
  obtain ⟨y, rfl⟩ : ∃ y, Bop.val c y = x := by simpa using m
  exact congrArg (Bop.val · y) e

theorem le_preimage_proj {Q} (h : ∀ a, X ≤ (T a).source.space ∨ On (T a).source.sitesᶜ X) (l : T.source.space ⊓ X ≤ Q) :
    X ≤ (Bop.val T.source.proj).preimage Q := by
  refine Lin.Map.image_le_iff.1 (l.trans' (le_inf (Lin.Map.image_mono _ le_top) ?_))
  rw [show T.source.proj = _ from Label.Source.proj_pi _ T.disjoint]
  refine Lin.Map.image_le_iff.2 (Bop.prod_induction (fun c => X ≤ (Bop.val c).preimage X) (fun x m => by simpa) (fun c d h k x m => ?_) fun a _ => ?_)
  · simpa using h (show Bop.val d x ∈ X by simpa using k m)
  · refine (h a).elim (fun l x m => ?_) fun o => Lin.Map.image_le_iff.1 (image_le_of_on (T a).source.on_proj o)
    simpa [apply_of_idem (T a).source.proj_mul_proj (l m)]

theorem excess_le_of_preimage {Q} (m : M ≤ T.source.space) (l : X ≤ (Bop.val T.source.proj).preimage Q) : exc M Q ≤ exc M X := by
  have : M ⊓ X ≤ Q := fun x h => by simpa [apply_of_idem T.source.proj_mul_proj (m (inf_le_left (b := X) h))] using l (inf_le_right (a := M) h)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (le_inf inf_le_left this)) _

theorem exists_sub_eq (m : M ≤ T.source.space) : ∃ A, T.source.sub A = M := by
  refine ⟨(opsIn M).comap T.source.code, le_antisymm (opSpan_le_iff.2 ?_) (le_of_ranges fun c l => ?_)⟩
  · rintro _ ⟨f, h, rfl⟩; simpa [opsIn, columnsOf] using h.2
  have e : T.source.code (MulOpposite.op c • T.source.sec) = c := (map_smul ..).trans <|
    Bop.val_injective (DFunLike.ext _ _ fun x => apply_of_idem T.source.proj_mul_proj (m (l (show Bop.val c x ∈ _ by simp))))
  exact le_opSpan ⟨_, ⟨Submodule.smul_mem _ _ T.source.sec_mem, by rw [SetLike.mem_coe, Submodule.mem_comap, e]; simpa [opsIn, columnsOf]⟩, e⟩

theorem excess_sub_finsetInf_le_sum (m : M ≤ T.source.space) {ι : Type} (S : Finset ι) (A : ι → T.label.Sub) :
    exc M (T.source.sub (S.inf A)) ≤ ∑ j ∈ S, exc M (T.source.sub (A j)) := by
  induction S using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2 m]
  | cons j S n ih => grw [Finset.inf_cons, Finset.sum_cons, T.source.sub_inf, excess_inf_le₂, ih]

theorem K_le_preimage {x χ} {Q : T.label.Sub} (l : (T.label.boxKer [a] (fun _ => x) fun _ => (χ : Profile 𝔾)) ≤ Q) :
    (T a).frame.K x χ ≤ (Bop.val T.source.proj).preimage (T.source.sub Q) :=
  le_preimage_proj (fun b => (eq_or_ne a b).imp (fun e : a = b => e ▸ (T a).frame.K_le ..) fun n => On.compl ((T a).frame.on_K ..) (T.disjoint (Ne.symm n)))
    ((T.sub_boxKer_single ..).ge.trans (T.source.sub_mono l))

theorem D_le_preimage {χ : Profile 𝔾} {Q : T.label.Sub} (n : 0 ≠ a) (o : 0 < η) (l : T.label.graphKer 0 a (χ.lower η) ≤ Q) :
    (T 0).frame.D (T a).frame χ ≤ (Bop.val T.source.proj).preimage (T.source.sub Q) := by
  refine le_preimage_proj (fun b => ?_) ((T.D_le_sub_graphKer n χ o).trans (T.source.sub_mono l))
  obtain rfl | h := eq_or_ne 0 b; exact .inl (Frame.D_le_left ..)
  obtain rfl | k := eq_or_ne a b; exact .inl (Frame.D_le_right ..)
  exact .inr (On.compl (Frame.on_D ..) ((T.disjoint h).union_left (T.disjoint k)).symm)

theorem measurable_eval (y : MeasurableSet Y) : MeasurableSet (eval a ⁻¹' Y : Set (Fin 4 → G)) := measurable_pi_apply a y

theorem pointJets_eq : T.label.pointJets a Y p τ f = T.label.along a (fun _ => p) τ (T.label.only (eval a ⁻¹' Y) f) := only_app _ (isOper_point ..) _

theorem along_eq_zero {χ} (m : f ∈ T.label.boxKer [a] (fun _ => place g p) fun _ => χ) (y : MeasurableSet Y) (l : ∀ h ∈ Y, τ ≤ χ (onLeaf (G.toGt g) h)) :
    T.label.along a (fun _ => p) τ (T.label.only (eval a ⁻¹' Y) f) = 0 := by
  rw [← pointJets_eq]
  simpa using mem_boxKer.1 m (fun _ => Y) (fun _ => p) (fun _ => τ) fun _ _ => ⟨y, _, smul_inv_smul .., l⟩

theorem mem_near_of_only (n : a ≠ 3) (e : T.label.only (eval a ⁻¹' leaves g (ψ a)) f = 0) : f ∈ near T g p ψ :=
  mem_near_of_jets n le_rfl (by rw [pointJets_eq, e, map_zero])

theorem mem_near_of_along (l : (ψ 0).peak ≤ τ) (e : T.label.along 0 (fun _ => p) τ f = 0) : f ∈ near T g p ψ :=
  mem_near_of_jets (a := 0) (by decide) l (by rw [pointJets, Module.End.mul_apply, e, map_zero])

theorem IsPassiveFactor.only_mem_sup (z : IsPassiveFactor T Z) (y : MeasurableSet Y) (m : f ∈ T.passive Z ⊔ near T g p ψ) :
    T.label.only (eval 0 ⁻¹' Y) f ∈ T.passive Z ⊔ near T g p ψ := by
  obtain ⟨a, h, b, k, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add]; exact Submodule.add_mem_sup (z.only_mem (by decide) y h) (only_mem_near (measurable_eval y) k)

theorem sub_only_eq {U V : Set (Fin 4 → G)} (u : MeasurableSet U) (v : MeasurableSet V) :
    T.label.only U f - T.label.only U (T.label.only V f) = T.label.only (U \ V) f := by
  rw [sub_eq_iff_eq_add, only_only u v, ← LinearMap.add_apply, ← only_union (u.diff v) (u.inter v) Set.disjoint_sdiff_inter, Set.sdiff_union_inter]

end SteinbergRankThree.Rotations
