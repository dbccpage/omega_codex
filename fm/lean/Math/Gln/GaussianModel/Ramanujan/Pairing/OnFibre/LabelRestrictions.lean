import Gln.GaussianModel.Ramanujan.Pairing.OnFibre.FibreModule
import Gln.GaussianModel.Ramanujan.Lifting.LabelColours
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LocalSplitting
import Gln.GaussianModel.Ramanujan.Sheaf.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Sheaf.CompactPresentation
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong

noncomputable section
namespace RamanujanBound.Pairing.Value
open CategoryTheory Limits Function Variety GrMod
open Lift (under underMap under_module near toNear colour nearMap Presents exact_of_presents)
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {I J : Ideal P.A} [P.Homog I] [P.Homog J] {D D' : LenCat k} {R : Type} [Ring R]
  (U : D' ⥤ ModuleCat.{0} R) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

theorem presents_mod {E F : P.Sheaf D'} {f : E ⟶ F} {b} (h : Presents f.el (J • ⊤) b) :
    Surjective (U.map (f.app b)) ∧ ∀ m, U.map (f.app b) m = 0 → E.of U b m ∈ J • (⊤ : Submodule P.A (E.mod U)) := by
  obtain ⟨n, s, rfl⟩ := Variety.exists_forms (X := P) (IsNoetherian.noetherian J)
  obtain ⟨_, _, e⟩ := exact_of_presents h
  refine ⟨(ModuleCat.epi_iff_surjective _).1 inferInstance, fun m z => ?_⟩
  obtain ⟨w, rfl⟩ := (exact_map_elements U e m).1 z
  dsimp only
  rw [Lift.map_desc, map_sum]
  exact sum_mem fun i _ => by rw [E.of_act U (by simpa using (s i).mem)]; exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial

theorem liesOn_of_presents {𝒜 : P.Alg} {M N : GrMod 𝒜.deg D'} {q : M ⟶ N} (h : ∀ b, Presents (underMap q).el (J • ⊤) b) :
    LiesOn J N ∧ ∀ {Q} (f : M ⟶ Q), LiesOn J Q → ∃ f', q ≫ f' = f := by
  obtain ⟨n, s, rfl⟩ := Variety.exists_forms (X := P) (IsNoetherian.noetherian J)
  choose epi w e using fun b => exact_of_presents (h b)
  replace epi b : Epi (q.app b) := epi b
  refine ⟨liesOn_span (fun i => ⟨_, (s i).mem⟩) fun i a b => ?_, fun {Q} f z => ?_⟩
  · obtain rfl | ne := eq_or_ne a (b - (s i).deg)
    · rw [← cancel_epi (q.app _), ← q.comm, comp_zero]
      exact (biproduct.ι_desc_assoc _ i _).symm.trans ((_ ≫= w b).trans comp_zero)
    · exact N.act_of_ne (𝒜.algebraMap_mem (s i).mem) (mt eq_sub_of_add_eq' ne)
  have this b : ∃ u, q.app b ≫ u = f.app b := @ShortComplex.Exact.desc' _ _ _ _ _ (e b) _ (f.app b) (biproduct.hom_ext' _ _ fun i =>
    (biproduct.ι_desc_assoc ..).trans ((f.comm _ b (algebraMap P.A _ (s i).val)).trans (by
      rw [Algebra.algebraMap_eq_smul_one, z _ (Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial)]; simp))) (epi b)
  choose u e using this
  exact ⟨⟨u, fun a b x => by rw [← cancel_epi (q.app a), ← q.comm_assoc, e, reassoc_of% e, f.comm]⟩, hom_ext e⟩

variable {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {O : π.Operators 𝒞} {p : ℕ}
  [Fact p.Prime] [CharP k p] (L : O.Start p D D') (W : D) {T : π.Piece} (base : P.zeros J ⊆ T.base)

theorem liesOn_module {𝒜 : P.Alg} {E : P.Sheaf D'} (α : 𝒜.Action (.id P) E) (z : ∀ c ∈ J, ∀ t : E.el, c • t = 0) : LiesOn J α.module := fun x m a b => by
  refine Submodule.smul_induction_on (p := (α.act a b · = 0)) m (fun c m x _ => ?_) fun _ _ u v => by rw [map_add, u, v, add_zero]
  refine (FreydMitchellEmbedding D').map_injective (ModuleCat.hom_ext (LinearMap.ext fun t => (α.act_apply t).trans ?_))
  rw [Alg.Action.ρ_smul, (FreydMitchellEmbedding D').map_zero]
  exact (congrArg _ (z c m _)).trans (map_zero _)

theorem liesOn_compact (V : π.Compact) (le : J ≤ Module.annihilator P.A V.V) : LiesOn (𝒜 := O.toAlg) J ((near L V).obj W) :=
  liesOn_module _ fun c m t => by
    have := (L.near W).out V.V V.supp_subset
    have e := congr((L.sheaf.obj W).secLin $(show c • (.id : V.V →ₗ[P.A] V.V) = 0 from LinearMap.ext (Module.mem_annihilator.1 (le m))))
    rw [secLin_smul, secLin_id, secLin_zero] at e
    exact congr($e t)

theorem liesOn_near : LiesOn (𝒜 := O.toAlg) J ((near L (T.cyclic J base)).obj W) := liesOn_compact L W _ Ideal.annihilator_quotient.ge

theorem presents_hom {𝒜 : P.Alg} {E F : P.Sheaf D'} (α : 𝒜.Action (.id P) E) (β : 𝒜.Action (.id P) F) {f : E ⟶ F} {b} (h : Presents f.el (J • ⊤) b)
    (g : α.module ⟶ β.module) (e : ∀ a, g.app a = f.app a) : Presents (underMap g).el (J • ⊤) b := by
  have key {E' F' : P.Sheaf D'} (e : E' = E) (e' : F' = F) (f' : E' ⟶ F') (w : ∀ a, f'.app a ≍ f.app a) : Presents f'.el (J • ⊤) b := by
    subst e e'; rwa [hom_ext fun a => eq_of_heq (w a)]
  exact key (under_module α) (under_module β) _ fun a => heq_of_eq (e a)

theorem isQuotient_near (l : I ≤ J) :
    IsQuotient (J.map (P.cutMap I).ring) (fromPull U (liesOn_mono (liesOn_near L W base) l) ((toNear L base).app W)) := by
  have := (L.near W).out _ (T.cyclic J base).supp_subset
  exact isQuotient_fromPull U _ (liesOn_near L W base) _ <| this.out.mono fun b g => presents_mod U (f := underMap (𝒜 := O.toAlg) ((toNear L base).app W)) <|
    presents_hom _ _ (Lift.presents_toCyclic J _ g) _ fun _ => rfl

theorem flatOn_label [P.Integral] (smooth : P.SmoothAlong π.I) :
    (P.cut I).FlatOn ((P.cutMap I).pt ⁻¹' π.Z) ((P.cutMap I).pull ((under (𝒜 := O.toAlg) (L.module.obj W)).mod U)) := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := P)
  obtain ⟨n, r⟩ := ((isRegular_mod (E := L.sheaf.obj W) (𝟭 D') U).regular hh 0).exists
  refine FlatOn.pull ?_ _
  rw [show under (𝒜 := O.toAlg) (L.module.obj W) = L.sheaf.obj W from under_module _]
  exact (deep_mod (𝟭 D') U (L.deep W hh.ample)).flatOn hh (P.isClosed_zeros _) smooth.regular r

variable [BigLength R] (c : Coords P) {z : P.Point} (hz : z ∈ π.Z) {w : ℝ} (fin : ∀ W, elen (U.obj W) ≠ ⊤)
  (scale : ∀ {A B} (f : A ⟶ B), (erank (U.map f)).toReal = w * rank f)
include fin scale

theorem has_colour (V : π.Compact) (le : z.ideal ≤ Module.annihilator P.A V.V) (piece : V.piece ≤ π.closure z hz 1) {N} (h : LiesOn (𝒜 := O.toAlg) I N)
    {A : 𝒞} {r : (near L V).obj W ⟶ N} {i} (ir : i ≫ r = 𝟙 _) (ri : r ≫ i = (colour L V A).app W) :
    ∀ᶠ g : P.G in P.large, Has₀ (c.fibreColourSections O I hz) ((real U h).twist g) fun A' => w * len W * (V.V.rootEuler p g * 𝒞.mass (A' ⊓ A)) := by
  have := (L.near W).out V.V V.supp_subset
  let α := Lift.secAction (L.action W) V.V
  have reg : ((L.sheaf.obj W).sec V.V).IsRegular := inferInstance
  have : (under (𝒜 := O.toAlg) N).IsRegular := ⟨((under_module α).symm ▸ reg : (under α.module).IsRegular).out.mono fun _ g =>
    g.retract (underMap (𝒜 := O.toAlg) i).el (underMap (𝒜 := O.toAlg) r).el fun m => congr($(show (underMap (𝒜 := O.toAlg) i).el ≫ (underMap r).el = 𝟙 _ by
      rw [← modMap_comp, show underMap (𝒜 := O.toAlg) i ≫ underMap r = 𝟙 _ from hom_ext (GrMod.congr_app ir :), modMap_id]) m)⟩
  let e b A := ((L.colouring W).e V A).app b
  let ι b : N.obj b ⟶ ((L.sheaf.obj W).sec V.V).obj b := i.app b
  let ρ b : ((L.sheaf.obj W).sec V.V).obj b ⟶ N.obj b := r.app b
  have rules b : SetRules (e b) := ((L.colouring W).space V b).rules
  have ιρ b : ι b ≫ ρ b = 𝟙 _ := GrMod.congr_app ir b
  have ρι b : ρ b ≫ ι b = e b A := GrMod.congr_app ri b
  have mono b : Mono (ι b) := mono_of_mono_fac (ιρ b)
  have epi b : Epi (ρ b) := epi_of_epi_fac (ιρ b)
  have comm b A' : (ι b ≫ e b A' ≫ ρ b) ≫ ι b = ι b ≫ e b A' := by
    rw [Category.assoc, Category.assoc, ρι, ← (rules b).inf, inf_comm, (rules b).inf, ← ρι, Category.assoc, reassoc_of% ιρ]
  filter_upwards [has_real U c hz h (liesOn_summand (liesOn_compact L W V le) ir) (fun b => (rules b).of_mono (ι b) (comm b)) fin
    fun {A' s x} b rep => by
      have : α.act b (s.deg + b) x = e b A' ≫ α.act b _ (algebraMap P.A _ s.val) := obj_ext fun m => by
        rw [α.of_act (a := b) (b := s.deg + b) rep.mem rfl, (FreydMitchellEmbedding D').map_comp, ModuleCat.comp_apply, 
          α.of_act (a := b) (b := s.deg + b) (O.algebraMap_mem s.mem) rfl, α.ρ_algebraMap, ← modMap_of]
        exact congr($(L.actsAs W V A' _ _ (rep.mono piece le).vanish) _)
      have nat x : N.act b (s.deg + b) x ≫ ι _ = ι b ≫ α.act _ _ x := i.comm ..
      rw [← cancel_mono (ι _), Category.assoc, nat, nat, ← Category.assoc, comm, this, Category.assoc], reg.out] with g has good
  convert has using 2 with A'
  rw [scale, zero_add, ← rank_comp_mono _ (ι g), comm, ← rank_epi_comp (ρ g), reassoc_of% ρι, ← (rules g).inf, inf_comm,
    ← (L.colouring W).euler_of_good _ good, L.euler]
  ring

theorem restricts (y : (P.cut I).Point) (hy : z ≤ (P.cutMap I).pt y) (base : P.zeros ((P.cutMap I).pt y).ideal ⊆ (π.closure z hz 1).base)
    {M N} (h : LiesOn (𝒜 := O.toAlg) I M) {q : L.module.obj W ⟶ M} (surj : (P.cut I).SurjOn .univ (fromPull U h q)) {f} (e : q ≫ f = (toNear L base).app W)
    {i : N ⟶ M} {r} (ir : i ≫ r = 𝟙 _) {A : 𝒞} (ri : r ≫ i ≫ f = f ≫ (colour L _ A).app W) :
    Restricts (real U (liesOn_summand h ir)) (c.fibreColourSections O I hz) y
      fun g A' => w * len W * (((P.cutMap I).pt y).sheaf.rootEuler p g * 𝒞.mass (A' ⊓ A)) := by
  obtain ⟨N', i', r', ir', ri'⟩ := IsIdempotentComplete.idempotents_split _ ((colour L (Covering.Piece.cyclic _ _ base) A).app W) <| hom_ext fun b =>
    (((L.colouring W).space _ b).rules.inf A A).symm.trans (by rw [inf_idem]; rfl)
  have le : I ≤ ((P.cutMap I).pt y).ideal := (P.range_pt_cut I).le ⟨y, rfl⟩
  have o := liesOn_mono (liesOn_near L W base) le
  have quot := isQuotient_near U L W base le
  rw [← e, ← realLin_fromPull U h] at quot
  refine ⟨_, realMap U _ (liesOn_summand o ir') (i ≫ f ≫ r'), ?_, fun g => ?_⟩
  · convert (quot.of_comp surj).summand _ _ _ _ (realLin_retract U h (liesOn_summand h ir) ir) (realLin_retract U o (liesOn_summand o ir') ir')
      fun m => by rw [realLin_comp, realLin_comp, realLin_comp, realLin_comp, ri, ri']
    · rw [ideal_pt_cut]; exact (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
    · exact LinearMap.ext fun t => by rw [LinearMap.comp_apply, LinearMap.comp_apply, realLin_comp, realLin_comp]
  obtain ⟨s, n, v⟩ := exists_form_large (has_colour U L W c hz fin scale (Covering.Piece.cyclic _ _ base)
    (le_trans (α := Ideal P.A) hy Ideal.annihilator_quotient.ge) le_rfl (liesOn_summand o ir') ir' ri') y g
  exact ⟨(P.cutMap I).form s, n, v⟩

end RamanujanBound.Pairing.Value
