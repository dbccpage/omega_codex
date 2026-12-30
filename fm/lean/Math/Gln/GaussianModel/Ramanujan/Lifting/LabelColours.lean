import Gln.GaussianModel.Ramanujan.Lifting.ColoursOfLift
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Defs

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety TensorProduct Filter GrMod
open scoped PowerSeries

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {P : Variety k} {C : ℕ → LenCat k} {𝒜 : P.Alg} {n : ℕ}

section
variable (F : ∀ n, C n ⥤ GrMod 𝒜.deg (C (n + 1))) {F' : ∀ n, C n ⥤ GrMod 𝒜.deg (C (n + 1))} [∀ n, (F n).Additive] [∀ n, (F n).Linear k]
  [∀ n, (F' n).Additive] [∀ n, (F' n).Linear k]

instance (a) : (eval 𝒜.deg (C n) a).Linear k := ⟨fun _ _ => rfl⟩

def part (a : P.G) : Fam C :=
  ⟨fun n => Act.map (ϖ k) (F n ⋙ eval _ _ a), fun n =>
    ⟨(inferInstance : (Act.map (k := k) (ϖ k) (F n ⋙ eval _ _ a)).Additive), (inferInstance : (Act.map (k := k) (ϖ k) (F n ⋙ eval _ _ a)).Linear k⟦X⟧)⟩⟩

variable {F} in
def partMap {a b : P.G} (η : ∀ n, F n ⋙ eval _ _ a ⟶ F' n ⋙ eval _ _ b) : part F a ⟶ part F' b :=
  ObjectProperty.homMk fun n => ⟨fun _ => ObjectProperty.homMk ⟨(η n).app _, fun _ => (η n).naturality _⟩, fun _ _ _ => Act.hom_ext ((η n).naturality _)⟩

abbrev glue : GrMod 𝒜.deg (Fam C) where
  obj := part F
  act a b := .mk' (fun x => partMap fun n => (flip (F n)).act a b x) fun _ _ => Fam.hom_ext fun n _ => (((F n).obj _).act a b).map_add ..
  act_of_ne h e := Fam.hom_ext fun n _ => ((F n).obj _).act_of_ne h e
  act_one a := Fam.hom_ext fun n _ => ((F n).obj _).act_one a
  act_mul c y h e := Fam.hom_ext fun n _ => ((F n).obj _).act_mul c y h e

theorem glue_val (U : Tors (C n)) : (glue F).map (Fam.val U) = (F n).obj ((Tors.forget _).obj U) := rfl

variable {F} in
abbrev glueMap (η : ∀ n, F n ⟶ F' n) : glue F ⟶ glue F' :=
  ⟨fun _ => partMap fun n => Functor.whiskerRight (η n) _, fun a b x => Fam.hom_ext fun n _ => ((η n).app _).comm a b x⟩

theorem lin_glue (h : ∀ n W, ((F n).obj W).IsLinear k) : Lin (glue F) := ⟨fun a b c x => Fam.hom_ext fun n U =>
  (h n _ a b c x).trans ((Tors.forget _).linear.map_smul ((Fam.ev U).map ((glue F).act a b x)) c).symm⟩

theorem flat_glue [∀ n, PreservesFiniteLimits (F n)] [∀ n, PreservesFiniteColimits (F n)] (a) : Fam.Flat ((glue F).obj a) := fun n _ _ _ _ _ s =>
  Joint.short (F := fun _ : Unit => (Tors.forget _).toFunctor) (fun e => (Tors.forget _).map_injective (e ())) fun _ =>
    ((s.map (Tors.forget _).toFunctor).map (F n)).map (eval _ _ a)

end

theorem under_module {D : Type} [SmallCategory D] [Abelian D] {M : P.Sheaf D} (α : 𝒜.Action (.id P) M) : under α.module = M := by
  cases M; unfold under; congr; ext a b x; exact α.act_algebraMap x

theorem exact_of_presents {D : Type} [SmallCategory D] [Abelian D] {E F : P.Sheaf D} {f : E ⟶ F} {ι : Type} [Fintype ι] {s : ι → P.Form} {b : P.G}
    (p : Presents f.el (Ideal.span (.range fun i => (s i).val) • ⊤) b) :
    Epi (f.app b) ∧ Exact (biproduct.desc fun i => E.act (b - (s i).deg) b (s i).val) (f.app b) := by
  have sum (w) : E.of (FreydMitchellEmbedding D) b ((FreydMitchellEmbedding D).map (biproduct.desc fun i => E.act (b - (s i).deg) b (s i).val) w) =
      ∑ i, (s i).val • E.of (FreydMitchellEmbedding D) _ (sumEquiv (FreydMitchellEmbedding D) _ w i) := by
    rw [map_desc, map_sum]; exact Finset.sum_congr rfl fun i _ => E.of_act _ (by simpa using (s i).mem) _
  refine ⟨(epi_iff_elements (FreydMitchellEmbedding D) _).2 fun m => ?_, Joint.exact (F := fun _ : Unit => 𝟭 D) (· ()) fun _ => ?_⟩
  · obtain ⟨m, d, e⟩ := p.onto _ (F.of_mem _ m)
    obtain ⟨m, rfl⟩ := (mem_deg ..).1 d
    exact ⟨m, by simpa using e⟩
  suffices h : Exact ((FreydMitchellEmbedding D).map (biproduct.desc fun i => E.act (b - (s i).deg) b (s i).val)) ((FreydMitchellEmbedding D).map (f.app b)) from
    ⟨(FreydMitchellEmbedding D).map_injective (by simpa using h.zero), (FreydMitchellEmbedding D).reflects_exact_of_faithful _ h.2⟩
  refine exact_iff_function.2 fun m => ?_
  rw [← F.of_eq_zero, ← modMap_of, p.ker _ (E.of_mem ..), mem_smul_iff s (E.of_mem ..)]
  refine ⟨fun ⟨v, hv, e⟩ => ?_, fun ⟨w, e⟩ => ⟨_, fun _ => of_mem .., e ▸ (sum w).symm⟩⟩
  choose w hw using fun i => (E.mem_deg _).1 (hv i)
  exact ⟨(sumEquiv (FreydMitchellEmbedding D) _).symm w, E.of_injective _ b (by simpa only [sum, LinearEquiv.apply_symm_apply, hw])⟩

variable [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  {O : π.Operators 𝒞} {p : ℕ} [Fact p.Prime] [CharP k p] {D D' : LenCat k} {T T' : π.Piece} {J J' : Ideal P.A} [P.Homog J] [P.Homog J']

def secAction {M : P.Sheaf D} (α : 𝒜.Action (.id P) M) (V : P.Mod) [Module.Finite P.A V] [HasSat .univ (M.tensor V)] : 𝒜.Action (.id P) (M.sec V) where
  ρ := ((M.secEnd V).comp α.toAlgHom).toRingHom
  ρ_algebraMap a m := congr($(((M.secEnd V).comp α.toAlgHom).commutes a) m)
  ρ_mem {g _ _ _} h d := Mod.mem_of_eq _ (M.secEnd_mem V (g := g) (fun _ _ d => Mod.mem_of_eq _ (α.ρ_mem h d) (add_comm ..)) _ _ d) (add_comm ..)
  ρ_op x r := LinearMap.congr_fun (M.secEnd_op V r ▸ Commute.map (x := α.ρ x) (y := (M.op _ r).hom) (LinearMap.ext (α.ρ_op x r)) (M.secEnd V))

section
variable (L : O.Start p D D') (V : π.Compact)

abbrev near : D ⥤ GrMod O.deg D' where
  obj W := (secAction (L.action W) V.V).module
  map f := Alg.Action.hom _ _ ((L.sheaf.map f).sec V.V) fun z => LinearMap.congr_fun <|
    sec_ext (f := ((L.sheaf.map f).sec V.V).el.hom ∘ₗ secEnd _ V.V ((L.action _).ρ z))
      (f' := secEnd _ V.V ((L.action _).ρ z) ∘ₗ ((L.sheaf.map f).sec V.V).el.hom) fun v m => by
        simp only [LinearMap.comp_apply, secEnd_sectionOfElement, sec_sectionOfElement, LinearMap.lTensor_tmul, L.action_map]
  map_id W := hom_ext fun a => by simp [Alg.Action.hom, Hom.sec]
  map_comp f g := hom_ext fun a => show ((L.sheaf.map (f ≫ g)).sec V.V).app a = ((L.sheaf.map f).sec V.V ≫ (L.sheaf.map g).sec V.V).app a by simp [Hom.sec]

instance : (near L V).Additive := ⟨fun {_ _ f g} => hom_ext fun a =>
  show ((L.sheaf.map (f + g)).sec V.V).app a = ((L.sheaf.map f).sec V.V + (L.sheaf.map g).sec V.V).app a by simp [Hom.sec]⟩

instance : (near L V).Linear k := ⟨fun f c => hom_ext fun a =>
  show ((L.sheaf.map (c • f)).sec V.V).app a = (c • (L.sheaf.map f).sec V.V).app a by simp [Hom.sec]⟩

theorem hasSat_quot (z : P.zeros J ⊆ T.base) (W) : HasSat .univ ((L.sheaf.obj W).tensor (P.O.quot J)) :=
  have := (L.near W).out (P.O.quot J) (T.cyclic J z).supp_subset
  inferInstance

theorem isLinear_near (W) : ((near L V).obj W).IsLinear k := fun a b c x => by
  have e : (c • 𝟙 (L.sheaf.obj W)).el.hom = algebraMap P.A _ (algebraMap k P.A c) := linear_ext fun g m => by
    rw [Module.algebraMap_end_apply, smul_of _ _ (SetLike.algebraMap_mem_graded P.deg c) (zero_add g), L.act_algebraMap, modMap_of]; rfl
  replace e := congrArg (secEnd _ V.V) e
  rw [secEnd_elements, AlgHom.commutes, Hom.sec, rTensor_smul, satMap_smul, rTensor_id, satMap_id] at e
  refine (FreydMitchellEmbedding D').map_injective (ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  rw [← Category.comp_id (((near L V).obj W).act a b x), ← Linear.comp_smul, (FreydMitchellEmbedding D').map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine ((secAction ..).act_apply m).trans (.trans ?_ (congrArg _ ((secAction ..).act_apply m).symm))
  rw [← algebraMap_smul P.A, Alg.Action.ρ_smul]
  exact (congrArg _ congr($e _).symm).trans (part_modMap ..)

abbrev colour (A : 𝒞) : near L V ⟶ near L V :=
  ⟨fun W => Alg.Action.hom _ _ ((L.colouring W).e V A) fun z => LinearMap.congr_fun (L.central W V A z).eq.symm,
    fun _ _ f => hom_ext fun a => (GrMod.congr_app (L.e_map f V A).symm a :)⟩

abbrev toNear (z : P.zeros J ⊆ T.base) : L.module ⟶ near L (T.cyclic J z) where
  app W := Alg.Action.hom _ _ (toCyclic J _) fun x m => by
    have := hasSat_quot L z
    rw [toCyclic_apply, toCyclic_apply]; exact (secEnd_sectionOfElement _ (P.O.quot J) ((L.action W).ρ x) (_ ⊗ₜ m)).symm
  naturality _ _ f := hom_ext <| GrMod.congr_app (f := L.sheaf.map f ≫ toCyclic J _) (g := toCyclic J _ ≫ (L.sheaf.map f).sec (T.cyclic J z).V) <|
    hom_ext_el fun m => by
      have := hasSat_quot L z
      simp only [Hom.el, modMap_comp, Mod.hom_comp, LinearMap.comp_apply]
      exact (toCyclic_apply ..).trans ((congrArg _ (toCyclic_apply ..)).trans (sec_sectionOfElement (V' := P.O.quot J) ..)).symm

variable {V} in
abbrev nearMap {V' : π.Compact} (u : V.V ⟶ V'.V) : near L V ⟶ near L V' :=
  ⟨fun W => Alg.Action.hom _ _ ((L.sheaf.obj W).secMap u) fun z => modMap_secMap_eq_secLin (L.sheaf.obj W) u ▸ LinearMap.congr_fun (secLin_secEnd _ _ u.hom _),
    fun _ _ f => hom_ext fun a => by
      have := sec_secHom (a := a) (b := a) (L.sheaf.map f) u.hom
      rwa [← secMap_app, ← secMap_app] at this⟩

end

variable (L : ∀ n, O.Start p (C n) (C (n + 1)))

instance : Lin (glue fun n => (L n).module) := lin_glue _ fun n => (L n).isLinear_module
instance (V) : Lin (glue fun n => near (L n) V) := lin_glue _ fun n => isLinear_near (L n) V

theorem red_glue (U : Tors (C n)) : red (glue fun n => (L n).module) U = (L n).sheaf.obj ((Tors.forget _).obj U) := under_module ((L n).action _)

theorem eventually_good_tensor {h : P.G} (hh : P.Ample h) (V : π.Compact) :
    ∀ᶠ g in far h, ∀ {D D' : LenCat k} (L : O.Start p D D') W, ((L.sheaf.obj W).tensor V.V).el.Good g := by
  obtain ⟨B, hB⟩ := Mod.exists_good_tensor V.V
  filter_upwards [B.eventually_all.2 fun b _ => far_add (eventually_far.2 hh.eventually) b] with g a D D' L W
  exact (good_tensor ..).2 (hB _ (fun x => (em _).imp (L.flat W x) (flatOn_of_disjoint (S := π.Zᶜ)
    (Set.disjoint_compl_left_iff_subset.2 V.supp_subset) x)) g fun b m => L.good W (a b m))

theorem patch {h : P.G} (hh : P.Ample h) (z : P.zeros J ⊆ T.base) :
    Patch h J (glueMap fun n => toNear (L n) z) fun A => glueMap fun n => colour (L n) (T.cyclic J z) A := by
  obtain ⟨_, s, hs⟩ := exists_forms (IsNoetherian.noetherian J)
  have r (n W) := ((L n).colouring W).rules (T.cyclic J z)
  refine ⟨(eventually_good_tensor (O := O) (p := p) hh (T.cyclic J z)).mono fun b good => ?_,
    hom_ext fun a => Fam.hom_ext fun n _ => GrMod.congr_app (r n _).top a, fun A B => hom_ext fun a => Fam.hom_ext fun n _ => GrMod.congr_app ((r n _).inf A B) a,
    fun d => hom_ext fun a => Fam.hom_ext fun n _ => GrMod.congr_app ((r n _).sup d) a⟩
  have j : Joint fun x : Σ n, Tors (C n) => Fam.val x.2 := fun e => Fam.hom_ext fun n U => e ⟨n, U⟩
  have := fun n => hasSat_quot (L n) z
  have x (n W) := exact_of_presents (s := s) (b := b) (f := toCyclic J ((L n).sheaf.obj W)) (by rw [hs]; exact presents_toCyclic J _ (good (L n) W))
  refine (isQuot_iff (s := fun i => (P.extendMap k⟦X⟧).form (s i)) (d := fun i => b - (s i).deg)
    (Eq.trans (by rw [Ideal.map_span, ← Set.range_comp]; rfl) (congrArg (Ideal.map _) hs)) (by simp)).2
    ⟨Joint.epi j fun _ => (x _ _).1, Joint.exact j fun ⟨n, U⟩ => exact_map_desc _ ?_⟩
  refine Eq.subst (motive := fun f => Exact (biproduct.desc f) _) (funext fun i => .symm ?_) (x n ((Tors.forget _).obj U)).2
  exact ((Fam.val U).congr_map ((act_tmul (glue fun n => (L n).module) 1 (s i).val).trans (one_smul ..))).trans
    (((L n).action ((Tors.forget _).obj U)).act_algebraMap (s i).val)

end RamanujanBound.Lift
