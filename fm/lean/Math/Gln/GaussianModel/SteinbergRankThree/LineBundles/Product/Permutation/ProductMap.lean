import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.Composition

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Set

variable {K : Lin} [Tensor K] [ValuedField K] {ι ι' : Type} {g : Equiv.Perm Site}

theorem _root_.SteinbergRankThree.Bop.perm_prod (g : Equiv.Perm Site) (F) (x : ι → Bop K) : g • Bop.prod F x = .prod F fun a => g • x a :=
  List.smul_prod'.trans (congrArg _ List.map_map)

theorem exists_pi_equiv (u : ι ≃ ι') (X : ι' → Type) (x : ∀ a, X (u a)) : ∃ y : ∀ a, X a, ∀ a, y (u a) = x a := ⟨u.piCongrLeft X x, by simp⟩

variable [Datum] {σ : Scale} [AdicField σ K] [Fintype ι] [Fintype ι']

section
variable {P Γ H : ι → Type} [∀ a, Leaf (P a)] [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)] [∀ a, Group (Γ a)]
  [∀ a, MulAction (Γ a) (P a)] [∀ a, MulAction (Γ a) (H a)]
  {P' Γ' H' : ι' → Type} [∀ a, Leaf (P' a)] [∀ a, TopologicalSpace (H' a)] [∀ a, MeasureSpace (H' a)] [∀ a, Group (Γ' a)]
  [∀ a, MulAction (Γ' a) (P' a)] [∀ a, MulAction (Γ' a) (H' a)] (u : ι ≃ ι') (f : ∀ a, Map (P' (u a)) (Γ' (u a)) (H' (u a)) (P a) (Γ a) (H a))

variable (P' Γ' H') in
@[simps -fullyApplied] protected def Map.pi : Map (∀ a, P' a) (∀ a, Γ' a) (∀ a, H' a) (∀ a, P a) (∀ a, Γ a) (∀ a, H a) where
  hom := .mk' (fun γ a => (f a).hom (γ (u a))) fun _ _ => funext fun _ => map_mul ..
  leaf z a := (f a).leaf (z (u a))
  base x a := (f a).base (x (u a))
  isFn := isFn_pi fun a => (f a).isFn.comp (isFn_apply _)
  continuous := continuous_pi fun a => (f a).continuous.comp (continuous_apply _)
  measurable := measurable_pi_iff.2 fun a => (f a).measurable.comp (measurable_pi_apply _)
  leaf_smul _ _ := funext fun a => (f a).leaf_smul ..
  base_smul _ _ := funext fun a => (f a).base_smul ..

variable {f}

protected theorem Map.IsIso.pi (h : ∀ a, (f a).IsIso) : (Map.pi P' Γ' H' u f).IsIso where
  hom := (Surjective.piMap (h · |>.hom)).comp (u.piCongrLeft Γ').symm.surjective
  leaf := (Bijective.piMap (h · |>.leaf)).comp (u.piCongrLeft P').symm.bijective
  base := (Bijective.piMap (h · |>.base)).comp (u.piCongrLeft H').symm.bijective
  isFn m := isFn_pi (u.surjective.forall.2 fun a => (h a).isFn ((isFn_apply a).comp m))
  measurable m := measurable_pi_iff.2 (u.surjective.forall.2 fun a => (h a).measurable ((measurable_pi_apply a).comp m))
  mem_region := by simp only [mem_region_pi, u.surjective.forall, Map.pi_leaf, (h _).mem_region, implies_true]

variable {L : ∀ a, Label K (P a) (Γ a) (H a)} {L' : ∀ a, Label K (P' a) (Γ' a) (H' a)} (d : Apart L) (d' : Apart L')

namespace IsCopy

include d' in
theorem prod_eq {x : ι → Bop K} {x' : ι' → Bop K} (o : ∀ a, (x' a).On (L' a).allSites) (e : ∀ a, x' (u a) = g • x a) :
    Bop.prod .univ x' = g • Bop.prod .univ x := by
  rw [← Finset.map_univ_equiv u, Bop.prod_map d' o, Bop.perm_prod]; exact Bop.prod_congr fun a _ => e a

variable [∀ a, IsLamination (P a) (Γ a) (H a)] [∀ a, IsLamination (P' a) (Γ' a) (H' a)] (h : ∀ a, IsCopy (f a) g (L a) (L' (u a)))
include h

theorem cut_pi {Y} (m : MeasurableSet Y) : d'.cut ((Map.pi P' Γ' H' u f).base ⁻¹' Y) = g • d.cut Y := by
  let F := Map.pi P' Γ' H' u f
  refine sub_eq_zero.1 <| eq_zero_of_generators (f := fun Y => d'.cut (F.base ⁻¹' Y) - g • d.cut Y) (μ := (Apart.law L').map F.base + Apart.law L)
    generateFrom_pi.symm isPiSystem_pi ⟨fun _ => univ, by simp⟩ ?_ (fun Z Z' m m' e => ?_) (fun Z m => ?_) Y m
  · rintro _ ⟨Z, m, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at m
    obtain ⟨Z', e⟩ := exists_pi_equiv u (Set <| H' ·) fun a => (f a).base ⁻¹' Z a
    rw [show F.base ⁻¹' .pi univ Z = .pi univ Z' by ext; simp [F, u.surjective.forall, e], d.cut_box m,
      d'.cut_box (u.surjective.forall.2 fun a => e a ▸ (f a).measurable (m a)), sub_eq_zero]
    exact prod_eq u d' (fun a => (L' a).cut_on_allSites _) fun a => e a ▸ (h a).cut (m a)
  · rw [preimage_union, d.isCutting.union m m' e, d'.isCutting.union (F.measurable m) (F.measurable m') (e.preimage _), smul_add, add_sub_add_comm]
  · rw [measureReal_add_apply, map_measureReal_apply F.measurable m, ← d.isCutting.rank_eq m, ← d'.isCutting.rank_eq (F.measurable m), ← Bop.rank_perm g (d.cut Z)]
    exact Bop.rank_sub_le ..

protected theorem pi [DecidableEq ι] [DecidableEq ι'] : IsCopy (.pi P' Γ' H' u f) g (.pi L d) (.pi L' d') where
  iso := .pi u (h · |>.iso)
  allSites := by
    have k := (u.surjective.iUnion_comp fun a => (L' a).allSites).symm.trans ((iUnion_congr (h · |>.allSites)).trans image_iUnion.symm)
    simpa [Cuts.allSites, Label.pi, iUnion_union_distrib] using k
  window := by ext; simp [Label.pi, u.surjective.forall, (h _).window]
  cut := cut_pi u d d' h
  move _ _ := prod_eq u d' (fun a => (L' a).on_move ..) fun a => (h a).move ..
  jets := by
    choose e c j using (h · |>.jets)
    let E (i) := (u.piCongrLeft fun a => (L' a).Idx i).symm.trans (.piCongrRight (e · i))
    have k (i v a) : E i v a = e a i (v (u a)) := rfl
    refine ⟨E, show (Chart.pi _ d'.charts).Renames ((Chart.pi _ d.charts).move g) E from ⟨?_, fun i v w x y => ?_⟩, fun 𝕜 θ o i z (v : ∀ a, (L' a).Idx i) => ?_⟩
    · ext; simp only [Chart.move_sites, Chart.pi_sites, Finset.biUnion_image, Finset.mem_biUnion, Finset.mem_univ, u.surjective.exists, (c _).sites]
    · simp only [Chart.joins_move, Chart.joins_pi, u.surjective.forall, (c _).joins, k]
    change (Jets.pi _ d'.charts).jet i z _ v = (Jets.pi _ d.charts).jet i _ θ (E i v)
    let F := Map.pi P' Γ' H' u f
    have n : IsFn 𝕜 F.leaf := F.isFn.mono bot_le
    refine outer_induction (f := θ) o (fun b m θ o => ?_) fun θ θ' o o' p q => ?_
    · obtain ⟨θ', t⟩ := exists_pi_equiv u (P' · → Cl) fun a y => θ a ((f a).leaf y)
      have o' : ∀ a, IsFn ⊥ (θ' a) := u.surjective.forall.2 fun a => t a ▸ (o a).comp (f a).isFn
      rw [show (fun y => (b • Lam.outer θ) (F.leaf y)) = b • Lam.outer θ' by ext; simp [F, Lam.outer, ← u.prod_comp, t],
        Jets.jet_const_smul _ m ((isFn_outer o).mono bot_le), Jets.jet_const_smul _ m ((isFn_outer o').mono bot_le), Jets.jet_outer _ _ o, Jets.jet_outer _ _ o']
      simp only [Pi.smul_apply, ← u.prod_comp, t, j _ _ _ (o _)]; rfl
    · rw [Jets.jet_fn_add _ o o']; exact (congrFun ((Jets.pi _ d'.charts).jet_fn_add (o.comp n) (o'.comp n) i z) v).trans (congrArg₂ (· + ·) p q)

end IsCopy

end

variable [DecidableEq ι] [DecidableEq ι']

theorem IsCopy.power {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]
    {L : ι → Label K P Γ H} {L' : ι' → Label K P Γ H} (u : ι ≃ ι') (d : Apart L) (d' : Apart L') (h : ∀ a, IsCopy .id g (L a) (L' (u a))) :
    IsCopy (.power P Γ H u) g (.pi L d) (.pi L' d') := .pi u d d' h

variable [TatePeriod] {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem IsCopy.pt {L : ∀ c : ι ⊕ κ, Label K (LeafOf c) (GroupOf c) (BaseOf c)} {L' : ∀ c : ι' ⊕ κ', Label K (LeafOf c) (GroupOf c) (BaseOf c)}
    (u : ι ≃ ι') (v : κ ≃ κ') (d : Apart L) (d' : Apart L') (x : ∀ a, IsCopy (.id : Map Hs Γ G _ _ _) g (L (.inl a)) (L' (.inl (u a))))
    (y : ∀ b, IsCopy (.id : Map Clˣ Period Odometer _ _ _) g (L (.inr b)) (L' (.inr (v b)))) : IsCopy (.pull u v) g (.pi L d) (.pi L' d') := by
  convert IsCopy.pi (g := g) (u.sumCongr v) d d' (f := fun | .inl _ => (.id : Map Hs Γ G _ _ _) | .inr _ => (.id : Map Clˣ Period Odometer _ _ _))
    (Sum.rec x y) using 1
  unfold Map.pull Map.pi
  congr 1
  exacts [MonoidHom.ext fun _ => ProductGroup.ext (fun _ => rfl) fun _ => rfl, funext fun _ => Pt.ext (fun _ => rfl) fun _ => rfl, funext fun _ => Tr.ext (fun _ => rfl) fun _ => rfl]

end SteinbergRankThree.Bundles
