import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Bipartitions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Slices

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal Pointwise
open Set

variable {ι ι₁ ι₂ : Type} (u : ι₁ ⊕ ι₂ ≃ ι)

def Halves.pi (X : ι → Type) : Halves (∀ a, X a) (∀ a, X (u (.inl a))) (∀ a, X (u (.inr a))) :=
  ⟨fun x _ => x _, fun x _ => x _, fun x y => u.piCongrLeft X (Sum.rec x y), by simp, by simp, fun _ => funext (u.surjective.forall.2 (by simp))⟩

theorem Halves.exists_pi {X : ι → Type} (x : ∀ a, X (u (.inl a))) (y : ∀ a, X (u (.inr a))) :
    ∃ z : ∀ a, X a, (fun a => z (u (.inl a))) = x ∧ (fun a => z (u (.inr a))) = y :=
  ⟨(pi u X).pair x y, (pi u X).fst_pair x y, (pi u X).snd_pair x y⟩

variable [Fintype ι] [Fintype ι₁] [Fintype ι₂] {K : Lin} [Tensor K] [ValuedField K]

theorem _root_.SteinbergRankThree.Bop.prod_halves {S : ι → Set Site} (d : Pairwise fun a b => Disjoint (S a) (S b)) {x : ι → Bop K} (o : ∀ a, (x a).On (S a)) :
    Bop.prod .univ x = (Bop.prod .univ fun a => x (u (.inl a))) * .prod .univ fun a => x (u (.inr a)) := by
  classical
  have d' : Pairwise fun a b => Disjoint (S (u a)) (S (u b)) := d.comp_of_injective u.injective
  rw [← Finset.map_univ_equiv u, Bop.prod_map d o, ← Finset.univ_disjSum_univ]
  induction (Finset.univ : Finset ι₁) using Finset.induction with
  | empty => simpa using Bop.prod_map d' (fun _ => o _) .inr .univ
  | insert a F n ih =>
    rw [show (insert a F).disjSum (.univ : Finset ι₂) = insert (.inl a) (F.disjSum .univ) by ext (_ | _) <;> simp]
    refine (Bop.prod_insert d' (fun _ => o _) (by simpa)).trans ((congrArg _ ih).trans ?_)
    rw [Bop.prod_insert (S := fun a => S (u (.inl a))) (d'.comp_of_injective Sum.inl_injective) (fun _ => o _) n, mul_assoc]

variable [Datum] {σ : Scale} [AdicField σ K] [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂]

section
variable {P Γ H : ι → Type} [∀ a, Leaf (P a)] [∀ a, TopologicalSpace (H a)] [∀ a, MeasureSpace (H a)] [∀ a, Group (Γ a)] [∀ a, MulAction (Γ a) (P a)]
  [∀ a, MulAction (Γ a) (H a)] [∀ a, IsLamination (P a) (Γ a) (H a)] {L : ∀ a, Label K (P a) (Γ a) (H a)}
  (d : Apart L) (d₁ : Apart fun a => L (u (.inl a))) (d₂ : Apart fun a => L (u (.inr a)))

theorem Apart.cut_half {Z} (m : MeasurableSet Z) : d.cut ((Halves.pi u H).fst ⁻¹' Z) = d₁.cut Z * d₂.cut univ := by
  have k : Measurable (Halves.pi u H).fst := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  refine sub_eq_zero.1 (eq_zero_of_generators (μ := (law L).map (Halves.pi u H).fst + law fun a => L (u (.inl a)))
    (f := fun Z => d.cut ((Halves.pi u H).fst ⁻¹' Z) - d₁.cut Z * d₂.cut univ) generateFrom_pi.symm isPiSystem_pi ⟨fun _ => univ, by simp⟩ ?_
    (fun Z Z' m n e => ?_) (fun Z m => ?_) Z m)
  · rintro _ ⟨Z, m, rfl⟩
    obtain ⟨Z, rfl, e⟩ := Halves.exists_pi u (X := fun a => Set (H a)) Z fun _ => univ
    rw [funext_iff] at e
    replace m (a) : MeasurableSet (Z (u (.inl a))) := m a trivial
    rw [show (Halves.pi u H).fst ⁻¹' _ = univ.pi Z by ext; simp [u.surjective.forall, Halves.pi, e], d.cut_box (u.surjective.forall.2 (by simp [e, m])),
      d₁.cut_box m, d₂.cut_univ, Bop.prod_halves u d fun a => (L a).cut_on_allSites _]
    simp [e]
  · rw [preimage_union, d.isCutting.union (k m) (k n) (e.preimage _), d₁.isCutting.union m n e, add_mul, add_sub_add_comm]
  · grw [Bop.rank_sub_le, Bop.rank_mul_le_left, d.isCutting.rank_eq (k m), d₁.isCutting.rank_eq m, measureReal_add_apply, map_measureReal_apply k m]

theorem Apart.jet_halves {𝕜} {f₁ : (∀ a, P (u (.inl a))) → Cl} {f₂ : (∀ a, P (u (.inr a))) → Cl} (a : IsFn 𝕜 f₁) (b : IsFn 𝕜 f₂) (i z v) :
    (Jets.pi (fun a => (L a).toJets) d.charts).jetMap i z ((f₁ ∘ (Halves.pi u P).fst) * f₂ ∘ (Halves.pi u P).snd) v =
      (Jets.pi (fun a => (L (u (.inl a))).toJets) d₁.charts).jetMap i (fun _ => z _) f₁ (fun _ => v _) *
        (Jets.pi (fun a => (L (u (.inr a))).toJets) d₂.charts).jetMap i (fun _ => z _) f₂ fun _ => v _ := by
  refine outer_induction (P := fun a => P (u (.inl a))) (f := f₁) a (fun c _ f a => ?_) fun _ _ _ _ x y => by simp only [Pi.add_comp, add_mul, map_add, Pi.add_apply, x, y]
  refine outer_induction (P := fun a => P (u (.inr a))) (f := f₂) b (fun c' _ g b => ?_) fun _ _ _ _ x y => by simp only [Pi.add_comp, mul_add, map_add, Pi.add_apply, x, y]
  obtain ⟨f, rfl, rfl⟩ := Halves.exists_pi u (X := fun a => P a → Cl) f g
  have k : ∀ a, IsFn ⊥ (f a) := u.surjective.forall.2 (Sum.rec a b)
  simp only [Pi.smul_comp, smul_mul_smul, map_smul, Pi.smul_apply]
  rw [show (Lam.outer fun a => f (u (.inl a))) ∘ (Halves.pi u P).fst * (Lam.outer fun a => f (u (.inr a))) ∘ (Halves.pi u P).snd = Lam.outer f from
    funext fun z => ((u.prod_comp fun a => f a (z a)).symm.trans (Fintype.prod_sum_type _)).symm,
    Jets.jetMap_eq _ (isFn_outer k), Jets.jetMap_eq _ (isFn_outer a), Jets.jetMap_eq _ (isFn_outer b)]
  refine congrArg _ ((congrFun (Jets.jet_outer (fun a => (L a).toJets) d.charts k i z) v).trans (((u.prod_comp _).symm.trans (Fintype.prod_sum_type _)).trans ?_))
  exact (congrArg₂ _ (congrFun (Jets.jet_outer (fun _ => (L _).toJets) d₁.charts a i fun _ => z _) fun _ => v _)
    (congrFun (Jets.jet_outer (fun _ => (L _).toJets) d₂.charts b i fun _ => z _) fun _ => v _)).symm

theorem isProduct_pi (e : Factors (∀ a, P a) (∀ a, Γ a) (∀ a, H a) (∀ a, P (u (.inl a))) (∀ a, Γ (u (.inl a))) (∀ a, H (u (.inl a)))
      (∀ a, P (u (.inr a))) (∀ a, Γ (u (.inr a))) (∀ a, H (u (.inr a))))
    (h₁ : ∀ a, (∀ z, e.leaf.fst z a = z (u (.inl a))) ∧ (∀ z, e.group.fst z a = z (u (.inl a))) ∧ ∀ z, e.base.fst z a = z (u (.inl a)))
    (h₂ : ∀ a, (∀ z, e.leaf.snd z a = z (u (.inr a))) ∧ (∀ z, e.group.snd z a = z (u (.inr a))) ∧ ∀ z, e.base.snd z a = z (u (.inr a))) :
    IsProduct e (.pi L d) (.pi _ d₁) (.pi _ d₂) := by
  have D : Disjoint (Label.pi _ d₁).allSites (Label.pi _ d₂).allSites := by
    simp only [Apart.allSites_pi, disjoint_iUnion_left, disjoint_iUnion_right]; exact fun _ _ => d (by simp)
  refine ⟨D, ?_, ?_, fun {Y Z} m n => ?_, fun γ z => ?_, ?_, fun i => .pi u fun a => (L a).Idx i, fun i v w x y => ?_, fun 𝕜 f g a b i z v => ?_⟩
  · ext; simp [u.surjective.exists]
  · ext; simp [u.surjective.forall, h₁, h₂]
  · rw [show e.base.fst = (Halves.pi u H).fst from funext₂ fun _ _ => (h₁ _).2.2 _, show e.base.snd = (Halves.pi u H).snd from funext₂ fun _ _ => (h₂ _).2.2 _]
    refine (d.isCutting.inter (measurable_pi_iff.2 (fun _ => measurable_pi_apply _) m) (measurable_pi_iff.2 (fun _ => measurable_pi_apply _) n)).trans
      ((congrArg₂ _ (d.cut_half u d₁ d₂ m) (d.cut_half ((Equiv.sumComm ..).trans u) d₂ d₁ n)).trans ?_)
    change d₁.cut Y * d₂.cut univ * (d₂.cut Z * d₁.cut univ) = d₁.cut Y * d₂.cut Z
    have c : Commute (d₁.cut univ) (d₂.cut Z) := ((Label.pi _ d₁).cut_on_allSites _).commute ((Label.pi _ d₂).cut_on_allSites _) D
    rw [mul_assoc, ← mul_assoc (d₂.cut _), ← d₂.isCutting.inter .univ n, univ_inter, ← c.eq, ← mul_assoc, ← d₁.isCutting.inter m .univ, inter_univ]
  · simpa only [Apart.move_pi, h₁, h₂] using Bop.prod_halves u d fun a => (L a).on_move (γ a) (z a)
  · ext; simp [Label.pi, u.surjective.exists]
  · exact (Chart.joins_pi _ d.charts).trans ((u.surjective.forall.trans Sum.forall).trans
      (and_congr (Chart.joins_pi _ d₁.charts).symm (Chart.joins_pi _ d₂.charts).symm))
  · rw [Jets.jet_eq _ a, Jets.jet_eq _ b, Jets.jet_eq _ (f := e.leaf.outer f g) ((a.comp (e.leaf.isFn_fst.mono bot_le)).mul (b.comp (e.leaf.isFn_snd.mono bot_le)))]
    unfold LeafHalves.outer
    rw [show e.leaf.fst = (Halves.pi u P).fst from funext₂ fun _ _ => (h₁ _).1 _, show e.leaf.snd = (Halves.pi u P).snd from funext₂ fun _ _ => (h₂ _).1 _]
    exact d.jet_halves u d₁ d₂ a b i z v

end

variable (K) in
private structure Packed where
  {P Γ H : Type}
  [leaf : Leaf P] [top : TopologicalSpace H] [meas : MeasureSpace H] [group : Group Γ] [act : MulAction Γ P] [act' : MulAction Γ H] [lam : IsLamination P Γ H]
  L : Label K P Γ H

section
attribute [local instance] Packed.leaf Packed.top Packed.meas Packed.group Packed.act Packed.act' Packed.lam

private theorem isProduct_packed (F : ι → Packed K) (F₁ : ι₁ → Packed K) (F₂ : ι₂ → Packed K) (e₁ : ∀ a, F₁ a = F (u (.inl a))) (e₂ : ∀ a, F₂ a = F (u (.inr a)))
    (d : Apart fun a => (F a).L) (d₁ : Apart fun a => (F₁ a).L) (d₂ : Apart fun a => (F₂ a).L)
    (e : Factors (∀ a, (F a).P) (∀ a, (F a).Γ) (∀ a, (F a).H) (∀ a, (F₁ a).P) (∀ a, (F₁ a).Γ) (∀ a, (F₁ a).H) (∀ a, (F₂ a).P) (∀ a, (F₂ a).Γ) (∀ a, (F₂ a).H))
    (h₁ : ∀ a, (∀ z, e.leaf.fst z a ≍ z (u (.inl a))) ∧ (∀ z, e.group.fst z a ≍ z (u (.inl a))) ∧ ∀ z, e.base.fst z a ≍ z (u (.inl a)))
    (h₂ : ∀ a, (∀ z, e.leaf.snd z a ≍ z (u (.inr a))) ∧ (∀ z, e.group.snd z a ≍ z (u (.inr a))) ∧ ∀ z, e.base.snd z a ≍ z (u (.inr a))) :
    IsProduct e (.pi _ d) (.pi _ d₁) (.pi _ d₂) := by
  obtain rfl := funext e₁; obtain rfl := funext e₂
  exact isProduct_pi u d d₁ d₂ e (by simpa only [heq_eq_eq] using h₁) (by simpa only [heq_eq_eq] using h₂)

end

local macro "same" : term => `(⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl⟩)

variable {A A₁ A₂ B B₁ B₂ : Type} [Fintype A] [Fintype A₁] [Fintype A₂] [Fintype B] [Fintype B₁] [Fintype B₂]
  [DecidableEq A] [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B] [DecidableEq B₁] [DecidableEq B₂]

theorem isProduct_power {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]
    (u : A₁ ⊕ A₂ ≃ A) {L : A → Label K P Γ H} {L₁ L₂} (d : Apart L) (d₁ : Apart L₁) (d₂ : Apart L₂)
    (e₁ : ∀ a, L₁ a = L (u (.inl a))) (e₂ : ∀ a, L₂ a = L (u (.inr a))) : IsProduct (.power P Γ H u) (.pi L d) (.pi L₁ d₁) (.pi L₂ d₂) := by
  obtain rfl := funext e₁; obtain rfl := funext e₂
  exact isProduct_pi u d d₁ d₂ _ (by simp) (by simp)

variable [TatePeriod] {L : ∀ c : A ⊕ B, Label K (LeafOf c) (GroupOf c) (BaseOf c)}

theorem isProduct_kinds {L₁ : A → Label K Hs Γ G} {L₂ : B → Label K Clˣ Period Odometer} (d : Apart L) (d₁ : Apart L₁) (d₂ : Apart L₂)
    (e₁ : ∀ a, L₁ a = L (.inl a)) (e₂ : ∀ b, L₂ b = L (.inr b)) : IsProduct (Pt.kinds A B) (.pi L d) (.pi L₁ d₁) (.pi L₂ d₂) :=
  isProduct_packed (.refl _) (fun a => ⟨L a⟩) (fun a => ⟨L₁ a⟩) (fun a => ⟨L₂ a⟩) (fun a => congrArg Packed.mk (e₁ a)) (fun a => congrArg Packed.mk (e₂ a))
    d d₁ d₂ (Pt.kinds A B) (fun _ => same) fun _ => same

theorem isProduct_factors (u : A₁ ⊕ A₂ ≃ A) (v : B₁ ⊕ B₂ ≃ B)
    {L₁ : ∀ c : A₁ ⊕ B₁, Label K (LeafOf c) (GroupOf c) (BaseOf c)} {L₂ : ∀ c : A₂ ⊕ B₂, Label K (LeafOf c) (GroupOf c) (BaseOf c)}
    (d : Apart L) (d₁ : Apart L₁) (d₂ : Apart L₂) (x₁ : ∀ a, L₁ (.inl a) = L (.inl (u (.inl a)))) (y₁ : ∀ b, L₁ (.inr b) = L (.inr (v (.inl b))))
    (x₂ : ∀ a, L₂ (.inl a) = L (.inl (u (.inr a)))) (y₂ : ∀ b, L₂ (.inr b) = L (.inr (v (.inr b)))) :
    IsProduct (Pt.factors u v) (.pi L d) (.pi L₁ d₁) (.pi L₂ d₂) :=
  isProduct_packed ((Equiv.sumSumSumComm ..).trans (u.sumCongr v)) (fun a => ⟨L a⟩) (fun a => ⟨L₁ a⟩) (fun a => ⟨L₂ a⟩)
    (fun | .inl a => congrArg Packed.mk (x₁ a) | .inr b => congrArg Packed.mk (y₁ b)) (fun | .inl a => congrArg Packed.mk (x₂ a) | .inr b => congrArg Packed.mk (y₂ b))
    d d₁ d₂ (Pt.factors u v) (fun | .inl _ | .inr _ => same) fun | .inl _ | .inr _ => same

theorem isProduct_extra (u : A₁ ⊕ A₂ ≃ A) {L₁ : ∀ c : A₁ ⊕ B, Label K (LeafOf c) (GroupOf c) (BaseOf c)} {L₂ : A₂ → Label K Hs Γ G}
    (d : Apart L) (d₁ : Apart L₁) (d₂ : Apart L₂) (x₁ : ∀ a, L₁ (.inl a) = L (.inl (u (.inl a)))) (y₁ : ∀ b, L₁ (.inr b) = L (.inr b))
    (x₂ : ∀ a, L₂ a = L (.inl (u (.inr a)))) : IsProduct (Pt.extra B u) (.pi L d) (.pi L₁ d₁) (.pi L₂ d₂) :=
  isProduct_packed ((Equiv.sumComm ..).trans ((Equiv.sumAssoc ..).symm.trans (((Equiv.sumComm ..).trans u).sumCongr (.refl B))))
    (fun a => ⟨L a⟩) (fun a => ⟨L₁ a⟩) (fun a => ⟨L₂ a⟩) (fun | .inl a => congrArg Packed.mk (x₁ a) | .inr b => congrArg Packed.mk (y₁ b))
    (fun a => congrArg Packed.mk (x₂ a)) d d₁ d₂ (Pt.extra B u) (fun | .inl _ | .inr _ => same) fun _ => same

end SteinbergRankThree.Lam
