import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Values
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K K' : Lin} [Tensor K] [Tensor K'] {P Q ι κ α : Type} [Finite ι] [Finite κ] {S : Set Site} {ε : ℝ}

structure Agree (S : Set Site) (l : Filter (Emb K K × Emb K K)) : Prop where
  countable : S.Countable
  near {ι : Type} [Finite ι] (X : K.Sub ι) : Tendsto (fun p => dist (p.1 X) (p.2 X)) l (𝓝 0)
  off {R : Set Site} : R.Countable → Disjoint S R → ∀ᶠ p in l, ∀ {ι : Type} [Finite ι] {X : K.Sub ι}, On R X → p.1 X = p.2 X

namespace Weight

class IsMeanExchangeable (w : Weight P) (A : P → K.Sub ι) : Prop where
  out {S l} : Agree S l → Tendsto (fun p => w fun z => dist (p.1 (A z)) (p.2 (A z))) l (𝓝 0)

namespace IsMeanExchangeable
variable {w v : Weight P} {A A' : P → K.Sub ι} {B : P → K.Sub κ}

theorem of_dist_le {μ : Type} [Finite μ] {C : P → K.Sub μ} (A : P → K.Sub ι) (B : P → K.Sub κ) [a : w.IsMeanExchangeable A] [b : w.IsMeanExchangeable B]
    (h : ∀ (φ ψ : Emb K K) z, dist (φ (C z)) (ψ (C z)) ≤ dist (φ (A z)) (ψ (A z)) + dist (φ (B z)) (ψ (B z))) : w.IsMeanExchangeable C :=
  ⟨fun g => squeeze_zero (fun _ => w.nonneg fun _ => dist_nonneg) (fun p => w.mono (h p.1 p.2)) (by simpa using (a.out g).add (b.out g))⟩

instance const (X : K.Sub ι) : w.IsMeanExchangeable fun _ => X := ⟨fun g => by simpa using (g.near X).const_mul w.mass⟩
instance inf [w.IsMeanExchangeable A] [w.IsMeanExchangeable A'] : w.IsMeanExchangeable fun z => A z ⊓ A' z := of_dist_le A A' (by simp [dist_inf_inf])
instance sup [w.IsMeanExchangeable A] [w.IsMeanExchangeable A'] : w.IsMeanExchangeable fun z => A z ⊔ A' z := of_dist_le A A' (by simp [dist_sup_sup])
protected instance map [w.IsMeanExchangeable A] (f : Mat ι κ) : w.IsMeanExchangeable fun z => (A z).map f := of_dist_le A (fun _ => (⊥ : K.Sub ι)) (by simp [dist_map_le])
protected instance comap [w.IsMeanExchangeable A] (f : Mat κ ι) : w.IsMeanExchangeable fun z => (A z).comap f := of_dist_le A (fun _ => (⊥ : K.Sub ι)) (by simp [dist_comap_le])
protected instance prod [w.IsMeanExchangeable A] [w.IsMeanExchangeable B] : w.IsMeanExchangeable fun z => (A z).prod (B z) := inf
protected instance relImage {R : P → K.Sub (ι ⊕ κ)} [w.IsMeanExchangeable R] [w.IsMeanExchangeable A] : w.IsMeanExchangeable fun z => (R z).relImage (A z) := IsMeanExchangeable.map _

instance finsetInf {β : Type*} (s : Finset β) {A : P → β → K.Sub ι} [∀ a, w.IsMeanExchangeable (A · a)] : w.IsMeanExchangeable fun z => s.inf (A z) := by
  induction s using Finset.cons_induction <;> simp only [Finset.inf_empty, Finset.inf_cons] <;> infer_instance

instance finsetSup {β : Type*} (s : Finset β) {A : P → β → K.Sub ι} [∀ a, w.IsMeanExchangeable (A · a)] : w.IsMeanExchangeable fun z => s.sup (A z) := by
  induction s using Finset.cons_induction <;> simp only [Finset.sup_empty, Finset.sup_cons] <;> infer_instance

protected instance inter [Finite α] {A : P → α → K.Sub ι} [∀ a, w.IsMeanExchangeable (A · a)] : w.IsMeanExchangeable fun z => inter (A z) := finsetInf _
protected instance pi [Finite α] {A : P → α → K.Sub ι} [∀ a, w.IsMeanExchangeable (A · a)] : w.IsMeanExchangeable fun z => Lin.Sub.pi (A z) := IsMeanExchangeable.inter
protected instance left [w.IsMeanExchangeable A] : w.IsMeanExchangeable fun z => (A z).left κ := IsMeanExchangeable.inter
protected instance right [w.IsMeanExchangeable A] : w.IsMeanExchangeable fun z => (A z).right κ := IsMeanExchangeable.inter
protected instance pow {A : P → K.Sub Unit} [w.IsMeanExchangeable A] : w.IsMeanExchangeable fun z => (A z).pow κ := IsMeanExchangeable.inter
protected instance tens [w.IsMeanExchangeable A] [w.IsMeanExchangeable B] : w.IsMeanExchangeable fun z => (A z).tens (B z) := inf

instance (priority := low) of_finite [Finite P] : w.IsMeanExchangeable A := ⟨fun g => by
  have := Fintype.ofFinite P
  simpa [w.apply_fintype] using tendsto_finsetSum .univ fun z _ => (g.near (A z)).const_mul (w.prob {z})⟩

theorem of_le [a : w.IsMeanExchangeable A] {c p} (h : v ≤ w.scale c p) : v.IsMeanExchangeable A := ⟨fun g =>
  squeeze_zero (fun _ => v.nonneg fun _ => dist_nonneg) (fun _ => apply_le h fun _ => dist_nonneg) (by simpa using (a.out g).const_mul c)⟩

protected instance cond [w.IsMeanExchangeable A] (s : Set P) : (w.cond s).IsMeanExchangeable A := of_le (w.cond_le s)
protected instance scale [w.IsMeanExchangeable A] (c p) : (w.scale c p).IsMeanExchangeable A := of_le le_rfl
protected instance restrict [w.IsMeanExchangeable A] (s : Set P) : (w.restrict s).IsMeanExchangeable A := of_le ((w.restrict_le s).trans (show w ≤ w.scale 1 from fun _ _ _ => by simp))

theorem map_iff (e : P → Q) (A : Q → K.Sub ι) : (w.map e).IsMeanExchangeable A ↔ w.IsMeanExchangeable fun z => A (e z) := ⟨fun h => ⟨h.out⟩, fun h => ⟨h.out⟩⟩

instance eval [w.IsMean] [w.IsMeanExchangeable A] {n} (i : Fin n) : (w.pow n).IsMeanExchangeable fun y => A (y i) := (map_iff (fun y : Fin n → P => y i) A).1 (by rwa [map_pow_eval])

protected instance perm [a : w.IsMeanExchangeable A] (g) : w.IsMeanExchangeable fun z => perm g (A z) := ⟨fun {S l} h => by
  have k : Agree (g ⁻¹' S) (l.map fun p => (p.1.comp (perm g), p.2.comp (perm g))) := by
    refine ⟨h.countable.preimage g.injective, fun X => ?_, fun c d => eventually_map.2 ((h.off (c.image g) (Set.disjoint_image_right.2 d)).mono fun _ e _ _ _ o => ?_)⟩
    · simpa only [tendsto_map'_iff, Function.comp_def, Emb.comp_apply] using h.near (perm g X)
    · simpa only [Emb.comp_apply] using e (On.image o g)
  simpa only [tendsto_map'_iff, Function.comp_def, Emb.comp_apply] using a.out k⟩

theorem tendsto_of_near {l : Filter (Emb K K × Emb K K)} (h : ∀ ε > 0, ∃ A' : P → K.Sub ι, (w fun z => dist (A' z) (A z)) < ε ∧
    Tendsto (fun p => w fun z => dist (p.1 (A' z)) (p.2 (A' z))) l (𝓝 0)) : Tendsto (fun p => w fun z => dist (p.1 (A z)) (p.2 (A z))) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le (w.nonneg fun _ => dist_nonneg), fun ε e => ?_⟩
  obtain ⟨A', d, t⟩ := h (ε / 3) (by positivity)
  filter_upwards [t.eventually_lt_const (show 0 < ε / 3 by positivity)] with p q
  have := w.mono fun z => dist_triangle4_left (p.1 (A' z)) (p.2 (A' z)) (p.1 (A z)) (p.2 (A z))
  simp only [map_add, Emb.dist_eq] at this; linarith

theorem of_near (h : ∀ ε > 0, ∃ A', w.IsMeanExchangeable A' ∧ (w fun z => dist (A' z) (A z)) < ε) : w.IsMeanExchangeable A :=
  ⟨fun g => tendsto_of_near fun ε e => (h ε e).imp fun _ h => ⟨h.2, h.1.out g⟩⟩

theorem of_turn [HasLim A] (h : ∀ g, ∀ ε > 0, ∃ Θ, (w fun z => dist (turn Θ (A z)) (perm g (A z))) < ε) : w.IsMeanExchangeable A := ⟨fun a => tendsto_of_near fun ε e => by
  obtain ⟨T, t, o⟩ := HasLim.exists_on A
  obtain ⟨g, d⟩ := Site.exists_disjoint t a.countable
  obtain ⟨Θ, n⟩ := h g⁻¹ ε e
  refine ⟨fun z => perm g (turn Θ (A z)), n.trans_eq' (w.congr fun z => by rw [← (perm g).dist_eq, perm_perm_inv]), squeeze_zero' (.of_forall fun _ => w.nonneg fun _ => dist_nonneg) ?_
    (mul_zero w.mass ▸ (a.near (packAlong ι (perm g Θ))).const_mul w.mass)⟩
  filter_upwards [a.off (t.image g) d] with p e
  refine w.le_mass_mul fun z => ?_
  simp only [map_turn, e (On.image (o z) g), Hom.map_packAlong]
  exact (dist_map_le ..).trans ((dist_inf_inf ..).trans (by simp))⟩

end IsMeanExchangeable
end Weight

theorem exists_exchanges_in {k : SubField K} (rich : k.Rich) (all : ⊤ ≤ old k) {g : Equiv.Perm Site} (s : S.Countable) (f : ∀ x ∉ S, g x = x) :
    ∃ l : Filter (K.Sub (Unit ⊕ Unit)), l.NeBot ∧ (∀ R : Set Site, R.Countable → Disjoint S R → ∀ᶠ Θ in l, k Θ ∧ IsPacking Θ ∧ On Rᶜ Θ) ∧
    ∀ {P ι : Type} [Finite ι] (w : Weight P) (A : P → K.Sub ι) [w.IsMeanExchangeable A], Tendsto (fun Θ => w fun z => dist (turn Θ (A z)) (perm g (A z))) l (𝓝 0) := by
  classical
  have (i : Finset (Σ n, K.Sub (Fin n)) × Finset {R : Set Site // R.Countable ∧ Disjoint S R} × ℕ) :=
    rich.exists_swap_family (X := fun a : i.1 => a.1.2) (fun _ => all trivial) g (i.2.1.countable_toSet.biUnion fun R _ => R.2.1)
      (fun x m => let ⟨R, _, m⟩ := Set.mem_iUnion₂.1 m; f x (Set.disjoint_right.1 R.2.2 m)) (Nat.one_div_pos_of_nat (n := i.2.2))
  choose Θ mem o p d using this
  have off R (c : R.Countable) (d : Disjoint S R) : ∀ᶠ i in atTop, On Rᶜ (Θ i) := (eventually_ge_atTop (∅, {⟨R, c, d⟩}, 0)).mono fun i h =>
    On.mono (o i) (Set.compl_subset_compl.2 fun x m => Set.mem_iUnion₂.2 ⟨_, h.2.1 (Finset.mem_singleton_self _), m⟩)
  refine ⟨atTop.map Θ, inferInstance, fun R c d => (off R c d).mono fun i h => ⟨mem i, p i, h⟩, fun w A a => tendsto_map' ?_⟩
  simp only [Function.comp_def, ← turnEmb_apply (p _)]
  refine tendsto_map'_iff.1 (a.out (l := atTop.map fun i => (turnEmb (p i), perm g)) ⟨s, fun {ι} _ X => tendsto_map' ?_, fun c e => ?_⟩)
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    refine Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun m _ => (eventually_ge_atTop ({⟨n, X.reindex e⟩}, ∅, m)).mono fun i h => ?_
    simpa [← turnEmb_apply (p i)] using (d i ⟨_, h.1 (Finset.mem_singleton_self _)⟩).trans_le (Nat.one_div_le_one_div h.2.2)
  · exact (off _ c e).mono fun i h _ _ X x => (turnEmb_of_indep (p i) ⟨_, x, h⟩).trans (On.fixed x fun x m => f x (Set.disjoint_right.1 e m)).symm

theorem exists_exchanges [IsRich K] {g : Equiv.Perm Site} (s : S.Countable) (f : ∀ x ∉ S, g x = x) : ∃ l : Filter (K.Sub (Unit ⊕ Unit)), l.NeBot ∧
    (∀ R : Set Site, R.Countable → Disjoint S R → ∀ᶠ Θ in l, IsPacking Θ ∧ On Rᶜ Θ) ∧
    ∀ {P ι : Type} [Finite ι] (w : Weight P) (A : P → K.Sub ι) [w.IsMeanExchangeable A], Tendsto (fun Θ => w fun z => dist (turn Θ (A z)) (perm g (A z))) l (𝓝 0) :=
  (exists_exchanges_in rich_top le_baseConstantPart s f).imp fun _ h => ⟨h.1, fun R c d => (h.2.1 R c d).mono fun _ => And.right, h.2.2⟩

theorem turn_value {k F : SubField K} {σ : PartialFieldEmb k K'} {x : Maass.PPoint F K'} (ext : x.Extends σ) {Θ} (t : k Θ) (p : IsPacking Θ) {X : K.Sub ι} (f : F X) :
    turn (σ Θ) (x X) = x (turn Θ X) := by
  have q : IsPacking (σ Θ) := by obtain ⟨Θ, rfl⟩ := k.exists_incl t; exact (SubField.isPacking_of_emb k.incl p).hom σ.toSitedFieldEmbedding.toHom
  have a : σ (packAlong ι Θ) = packAlong ι (σ Θ) := by
    obtain ⟨Θ, rfl⟩ := k.exists_incl t; rw [← Hom.map_packAlong, ← σ.toFEmb_apply, Hom.map_packAlong, σ.toFEmb_apply]
  have m : F (turn Θ X) := F.pack (F.packAlong (ext.le t)) (F.left f)
  refine eq_of_le_of_rk_le ?_ (by rw [x.rk_eq m, ← turnEmb_apply p, ← turnEmb_apply q]; simp [x.rk_eq f])
  have := ext.relImage_le (k.packAlong (κ := ι) t) (F.left f) (by simp [(p.along ι).map_fst, show packBase Θ = ⊤ from rk_eq_card.1 (by simp [p.rk_base])])
  simpa only [a, x.map_left f, turn, pack, relImage, inf_comm] using this

namespace Weight.IsMeanExchangeable
variable {w : Weight P} {A : P → K.Sub ι}

theorem exists_turn_in {k : SubField K} (rich : k.Rich) (all : ⊤ ≤ old k) (w : Weight P) (A : P → K.Sub ι) [HasLim A] [w.IsMeanExchangeable A] (g) (e : 0 < ε) :
    ∃ Θ, (k Θ ∧ IsPacking Θ) ∧ (w fun z => dist (turn Θ (A z)) (perm g (A z))) < ε := by
  classical
  obtain ⟨T, t, o⟩ := HasLim.exists_on A
  let S := ⋃ x ∈ T, {y | g.SameCycle x y}
  let h := Equiv.Perm.ofSubtype (g.subtypePerm (p := (· ∈ S)) (by simp [S]))
  have eq z : perm h (A z) = perm g (A z) := On.congr (o z) fun x m => Equiv.Perm.ofSubtype_subtypePerm_of_mem _ (Set.mem_biUnion m (Equiv.Perm.SameCycle.refl ..))
  obtain ⟨l, _, p, t⟩ := exists_exchanges_in (S := S) (g := h) rich all (t.biUnion fun _ _ => Set.countable_range _) fun _ => Equiv.Perm.ofSubtype_apply_of_not_mem _
  simpa [eq] using ((p ∅ (by simp) (by simp)).and ((t w A).eventually_lt_const e)).exists

theorem exists_turn [IsRich K] (w : Weight P) (A : P → K.Sub ι) [HasLim A] [w.IsMeanExchangeable A] (g) (e : 0 < ε) :
    ∃ Θ, IsPacking Θ ∧ (w fun z => dist (turn Θ (A z)) (perm g (A z))) < ε := (exists_turn_in rich_top le_baseConstantPart w A g e).imp fun _ h => ⟨h.1.2, h.2⟩

theorem point {k : SubField K} (rich : k.Rich) (all : ⊤ ≤ old k) {x : Galois.Point K K'} {σ : PartialFieldEmb k K'} (ext : (x.toPPoint ⊤).Extends σ) [HasLim A] [w.IsMeanExchangeable A] :
    w.IsMeanExchangeable fun z => x (A z) := of_turn fun g _ e => by
  obtain ⟨Θ, ⟨t, p⟩, d⟩ := exists_turn_in rich all w A g e
  refine ⟨σ Θ, (w.mono fun z => ?_).trans_lt d⟩
  rw [show turn (σ Θ) (x (A z)) = x (turn Θ (A z)) from turn_value ext t p trivial, ← x.map_perm]; exact x.dist_le ..

instance emb [IsRich K] [HasLim A] [w.IsMeanExchangeable A] (σ : SitedFieldEmbedding K K') : w.IsMeanExchangeable fun z => σ (A z) := of_turn fun g _ e =>
  let ⟨Θ, _, d⟩ := exists_turn w A g e; ⟨σ Θ, by simpa only [← map_turn, ← σ.map_perm, Emb.dist_eq]⟩

theorem values {k F : SubField K} (h : k.Rich) {σ : PartialFieldEmb k K'} {x : P → Maass.PPoint F K'} (ext : ∀ z, (x z).Extends σ) {X : K.Sub ι} (f : F X)
    (o : old k X) : w.IsMeanExchangeable fun z => x z X := have := hasLim_values x f; of_turn fun g ε e => by
  obtain ⟨δ, e, l⟩ := exists_pos_mul_lt e w.mass
  obtain ⟨Θ, t, p, d⟩ := h.constantElement_iff_exists_packing.1 o g δ e
  refine ⟨σ Θ, (w.le_mass_mul fun z => d.le.trans' ?_).trans_lt l⟩
  rw [turn_value (ext z) t p f, ← (x z).map_perm g f]; exact (x z).dist_le (F.pack (F.packAlong ((ext z).le t)) (F.left f)) (F.perm_mem g f)

end Weight.IsMeanExchangeable

namespace Samp

class HasMeanExchangeableKernel (X : Samp K P) (w : Weight P) : Prop where
  out : w.IsMeanExchangeable X.kernel

attribute [instance] HasMeanExchangeableKernel.out
variable {X Y : Samp K P} {w : Weight P} {N : K.Sub Unit} {A : P → K.Sub Unit}

theorem sampled_old_iff_old_inf [HasLim A] : (sampledSystem₂ N A).HasMeanExchangeableKernel w ↔ w.IsMeanExchangeable fun z => N ⊓ A z := by
  obtain ⟨g, -, a⟩ := exists_perm N A
  exact ⟨fun h => by simpa only [a, perm_inv_perm] using h.out.perm g⁻¹, fun h => ⟨a ▸ h.perm g⟩⟩

instance [HasLim A] [w.IsMeanExchangeable A] : (sampledSystem₂ N A).HasMeanExchangeableKernel w := sampled_old_iff_old_inf.2 inferInstance
instance : (1 : Samp K P).HasMeanExchangeableKernel w := sampled_old_iff_old_inf.2 inferInstance
instance (priority := low) [Finite P] : X.HasMeanExchangeableKernel w := ⟨.of_finite⟩
instance [IsRich K] [X.HasMeanExchangeableKernel w] (σ : SitedFieldEmbedding K K') : (X.map σ.toPoint).HasMeanExchangeableKernel w := inferInstanceAs ((sampledSystem₂ _ fun z => σ (X.kernel z)).HasMeanExchangeableKernel w)

instance [x : X.HasMeanExchangeableKernel w] [y : Y.HasMeanExchangeableKernel w] : (X * Y).HasMeanExchangeableKernel w := by
  obtain ⟨N, A, N', A', _, _, S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  have := sampled_old_iff_old_inf.1 x; have := sampled_old_iff_old_inf.1 y
  simp only [sampledSystem_mul n a n' a', sampled_old_iff_old_inf, ← inf_inf_sup n (a _) n' (a' _)]; infer_instance

instance {β : Type*} (s : Finset β) (X : β → Samp K P) [∀ a, (X a).HasMeanExchangeableKernel w] : (∏ a ∈ s, X a).HasMeanExchangeableKernel w :=
  Finset.prod_induction _ (HasMeanExchangeableKernel · w) (fun _ _ _ _ => inferInstance) inferInstance fun _ _ => inferInstance

instance [X.HasMeanExchangeableKernel w] (m : ℕ) : (X ^ m).HasMeanExchangeableKernel w := by rw [Finset.pow_eq_prod_const]; infer_instance

theorem IsSub.old (h : X.IsSub Y) [y : Y.HasMeanExchangeableKernel w] : X.HasMeanExchangeableKernel w := by
  obtain ⟨J, -, rfl⟩ := isSub_iff.1 (Y.sampled_source_kernel.symm ▸ h); infer_instance

end Samp

theorem _root_.Maass.Sys.values_definedOverBase {k F : SubField K} (h : k.Rich) {σ : PartialFieldEmb k K'} {x : P → Maass.PPoint F K'} (ext : ∀ z, (x z).Extends σ) {X : Sys K}
    (f : F X.kernel) (o : old k X.kernel) (w : Weight P) : (X.values σ x).HasMeanExchangeableKernel w :=
  have := hasLim_values x f; have := Weight.IsMeanExchangeable.values (w := w) h ext f o; Samp.sampled_old_iff_old_inf.2 inferInstance

end RankTwoForms
