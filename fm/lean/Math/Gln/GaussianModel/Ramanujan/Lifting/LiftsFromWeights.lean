import Gln.GaussianModel.Ramanujan.Lifting.LabelColours
import Gln.GaussianModel.Ramanujan.Lifting.GenericFibre

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety Filter GrMod
open scoped PowerSeries LaurentSeries

attribute [local instance] Abelian.hasFiniteBiproducts

theorem isIso_summand {C : Type*} [Category C] {A B A' B' : C} {i : A ⟶ B} {r : B ⟶ A} {i' : A' ⟶ B'} {r' : B' ⟶ A'} {f : B ⟶ B'} [IsIso f]
    (h : i ≫ r = 𝟙 _) (h' : i' ≫ r' = 𝟙 _) (e : r ≫ i ≫ f = f ≫ r' ≫ i') : IsIso (i ≫ f ≫ r') :=
  ⟨i' ≫ inv f ≫ r, by simp [← reassoc_of% e, h], by simp [reassoc_of% e, h']⟩

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ}
  {𝒞 : Colours Ω} [𝒞.Invariant Γ] {O : π.Operators 𝒞} {p : ℕ} [Fact p.Prime] [CharP k p] {T : π.Piece} {J : Ideal P.A} [P.Homog J]
  {C : ℕ → LenCat k} (L : ∀ n, O.Start p (C n) (C (n + 1))) {B : P.Params} {a : B.τ → k⟦X⟧} {h : P.G} {S : Sections k O.deg (eqns O.toAlg B)}

theorem near_act {D D' : LenCat k} (L : O.Start p D D') {V : π.Compact} {x : P.A} (z : ∀ v : V.V, x • v = 0) (W a b) :
    (under ((near L V).obj W)).act a b x = 0 := (FreydMitchellEmbedding D').map_injective <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
  have e := (L.sheaf.obj W).secLin_smul x (.id (M := V.V))
  rw [show x • LinearMap.id = 0 from LinearMap.ext z, secLin_zero, secLin_id] at e
  refine ((secAction ..).act_apply m).trans ((congrArg _ (((secAction ..).ρ_algebraMap x _).trans congr($e _).symm)).trans ?_)
  simp

variable (h S) in
def NearWeights (V : π.Compact) (ν : 𝒞 → P.G → ℝ) : Prop := ∀ᶠ g in far h, ∀ n W A N (r : (near (L n) V).obj W ⟶ N) i, i ≫ r = 𝟙 _ →
  r ≫ i = (colour (L n) V A).app W → S.Weighs (N.twist g) (ν A g * len W)

variable (B a) in
abbrev limitOn (z : P.zeros J ⊆ T.base) : π.Compact := T.cyclic (flatLimit B a J) fun _ l => z (le_flatLimit.trans l)

theorem NearWeights.weights {z : P.zeros J ⊆ T.base} {ν} (H : NearWeights L h S (limitOn B a z) ν) (hh : P.Ample h) (ray : OnRay h S.Δ) (arc : IsArc a) :
    Weights h J a S (fun A => glueMap fun n => colour (L n) (T.cyclic J z) A) ν := by
  intro N' q hq
  obtain ⟨_, s, hs⟩ := exists_forms (IsNoetherian.noetherian (model B a J))
  filter_upwards [H, ray.far (((patch L hh z).isQuot hq).and (eventually_good_tensor (O := O) (p := p) hh (limitOn B a z)))]
    with g H far A N r i ir comm n U thin
  let W := (Tors.forget _).obj U
  let R := mapCoefficientsFunctor O.deg (Fam.val U)
  let u : (T.cyclic J z).V ⟶ (limitOn B a z).V := shrink le_flatLimit
  let w : R.obj (glue fun n => near (L n) (T.cyclic J z)) ⟶ (near (L n) (limitOn B a z)).obj W := (nearMap (L n) u).app W
  have := (epi_iff q).2 (hq · |>.epi)
  have := R.map_epi q
  have mem (i) := hs.le (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨θ, hθ⟩ : ∃ θ, R.map q ≫ θ = w := by
    have x (b) : ∃ f, (R.map q).app b ≫ f = w.app b :=
      have : Epi ((Fam.val U).map (q.app b)) := Functor.map_epi ..
      (((isQuot_iff (d := fun i => b - (s i).deg) hs (by simp)).1 (hq b)).2.map (Fam.val U)).2.desc' _ <| by
        change (Fam.val U).map (biproduct.desc fun i => act _ (b - (s i).deg) b (s i).val) ≫ w.app b = 0
        rw [biproduct.desc_eq, Functor.map_sum, Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Functor.map_comp, Category.assoc, val_act thin]
        exact (_ ≫= (w.comm ..).trans ((_ ≫= near_act (L n) (V := limitOn B a z) (Quotient.ind fun x => (Submodule.Quotient.mk_eq_zero _).2
          (Ideal.mul_mem_right x _ (Ideal.subset_span ⟨_, mem i, rfl⟩))) W _ _).trans comp_zero)).trans comp_zero
    choose f e using x
    exact ⟨⟨f, fun a b x => (cancel_epi ((R.map q).app a)).1 (by rw [← (R.map q).comm_assoc, e, reassoc_of% e, w.comm])⟩, hom_ext e⟩
  have := hasSat_quot (L n) (T := T) (J := flatLimit B a J) fun _ l => z (le_flatLimit.trans l)
  have iso (δ) (m : δ ∈ S.Δ) : IsIso (θ.app (δ + g)) := by
    obtain ⟨quot, good⟩ := far δ m
    generalize δ + g = b at quot good
    obtain ⟨epi, x⟩ := exact_of_presents (s := fun i => specialForm (s i)) (b := b) (f := toCyclic (flatLimit B a J) ((L n).sheaf.obj W))
      (by rw [span_special hs]; exact presents_toCyclic _ _ (good (L n) W))
    have e : (Fam.val U).map (((glueMap fun n => toNear (L n) z) ≫ q).app b) ≫ θ.app b = (toCyclic (flatLimit B a J) ((L n).sheaf.obj W)).app b := by
      rw [comp_app, Functor.map_comp, Category.assoc]
      exact (_ ≫= GrMod.congr_app hθ b).trans (GrMod.congr_app (toCyclic_secMap J ((L n).sheaf.obj W) (le_flatLimit (B := B) (a := a))) b)
    obtain ⟨f, hf⟩ := x.2.desc' ((Fam.val U).map (((glueMap fun n => toNear (L n) z) ≫ q).app b)) <| biproduct.hom_ext' _ _ fun i => by
      have := (Fam.val U).congr_map (quot.kills _ (mem i) (b - (s i).deg))
      rw [Functor.map_comp, val_act thin, Functor.map_zero] at this
      exact (biproduct.ι_desc_assoc ..).trans (((((L n).action W).act_algebraMap _).symm =≫ _).trans (this.trans comp_zero.symm))
    have := quot.epi
    have := mono_of_mono_fac (show θ.app b ≫ f = 𝟙 _ from ((Fam.val U).map_epi (((glueMap fun n => toNear (L n) z) ≫ q).app b)).1 _ _
      ((Category.assoc ..).symm.trans ((e =≫ f).trans (hf.trans (Category.comp_id _).symm))))
    have := @epi_of_epi_fac _ _ _ _ _ _ _ _ epi e
    exact isIso_of_mono_of_epi _
  obtain ⟨N₂, i₂, r₂, ir₂, ri₂⟩ := IsIdempotentComplete.idempotents_split _ ((colour (L n) (limitOn B a z) A).app W)
    (hom_ext fun b => (GrMod.congr_app ((((L n).colouring W).rules (limitOn B a z)).idem A) b :))
  have key : R.map r ≫ R.map i ≫ θ = θ ≫ r₂ ≫ i₂ := by
    rw [← cancel_epi (R.map q), ← R.map_comp_assoc r, ← R.map_comp_assoc, ← comm, R.map_comp_assoc, reassoc_of% hθ, hθ, ri₂]
    refine hom_ext fun b => ?_
    have := ((L n).colouring W).isMap (γ := 1) (u := u.hom) (by
      rw [Covering.Compact.IsMap, one_smul, inf_idem]; exact (supp_subset_of_injective (Submodule.subtype _) Subtype.val_injective).trans (limitOn B a z).supp_le) (hom_mem u b) A
    rwa [one_smul, ← secMap_app] at this
  have := epi_of_epi_fac ir
  replace ir : R.map i ≫ R.map r = 𝟙 _ := by rw [← R.map_comp, ir, R.map_id]
  refine (H n W A N₂ r₂ i₂ ir₂ ri₂).pull ((twistF _ _ g).map (R.map i ≫ θ ≫ r₂)) (fun δ m => ?_)
    (((((onArc hq arcIdeal_le).torsion arc).of_epi r).twist g n U).map (Tors.forget _).toFunctor)
  have := iso δ m
  exact isIso_summand (GrMod.congr_app ir (δ + g)) (GrMod.congr_app ir₂ (δ + g)) (GrMod.congr_app key (δ + g))

variable (S) in
def FibreWeight (g : P.G) (w : ℝ) : Prop :=
  ∀ n W N (q : (L n).module.obj W ⟶ N), (∀ b, Presents (underMap (𝒜 := O.toAlg) q).el (B.ideal • ⊤) b) → S.Weighs (N.twist g) (w * len W)

variable [P.Integral]

theorem exists_assembled (H : Source (glue fun n => (L n).module) B h) (smooth : P.SmoothAlong π.I) (dom : (Average.family B).Horizontal P.generic)
    {Δ box R : Set P.G} (ray : OnRay h Δ) (fin : box.Finite) (hR : R ∈ far h) (bound : P.G → ℝ) :
    ∃ c size, ∀ (S : Sections k O.deg (eqns O.toAlg B)) (D) (_ : S.Lifted C D), S.Δ = Δ → S.box = box → (∀ g ∈ R, ∃ w ≤ bound g, FibreWeight L S g w) →
      ∀ a, IsArc a → ∀ ν : π.Piece → ∀ J [P.Homog J], 𝒞 → P.G → ℝ, (∀ (T : π.Piece) J [P.Homog J] z, B.ideal ≤ J →
        NearWeights L h S (T.cyclic J z) (ν T J) ∧ ∀ g, ∃ c, ∀ A, ν T J A g ≤ c * 𝒞.mass A) →
      ∃ (E : P.Sheaf D) (K : E.Colouring π 𝒞), IsLift B a h c size E ∧
        ∀ (T : π.Piece) J [P.Homog J] z, ∀ᶠ g in far h, ∀ A, K.euler (T.cyclic J z) A g = ν T (flatLimit B a J) A g := by
  have hh := H.polarises
  obtain ⟨G, hG, spec⟩ := (Eventually.and hR (ray.far (H.flat_arc.and H.good_quot))).exists_mem
  have up := far_ray (H := (· ∈ G)) hG
  obtain ⟨c, reg, deep⟩ := ((eventually_far.1 (far_ray up) 0).and (eventually_forall_ge_atTop.2 (fin.eventually_all.2 fun δ _ => H.deep_quot δ))).exists
  have sys (g) : ∃ (n : ℕ) (s : P.System (Fin n)), ∀ j : ℕ, s.deg + g + j • h ∈ G :=
    let ⟨r, gen, l⟩ := (hh.ample.generated.and (eventually_far.1 up g)).exists
    gen.exists_forms.imp fun _ ⟨s, m, i⟩ => ⟨⟨_, s, m, i⟩, add_comm g _ ▸ l⟩
  choose n s hs using sys
  refine ⟨c, fun g => n g * bound ((s g).deg + g), ?_⟩
  rintro S D 𝓣 rfl rfl fibre a arc ν near
  obtain ⟨M, q, hq⟩ := exists_quot (glue fun n => (L n).module) (arcIdeal B a)
  have := (epi_iff q).2 (hq · |>.epi)
  have lin := Lin.of_epi q
  have on := onArc hq le_rfl
  have lattice (g) (m : g ∈ G) : ∃ w ≤ bound g, S.IsLattice (M.twist g) w := (fibre g (spec g m).1).imp fun w => .imp_right fun e =>
    .of_thin (fun δ d => ((spec g m).2 δ d).1 a M q arc (hq _)) ((on.torsion arc).twist g) fun n U t =>
      e n ((Tors.forget _).obj U) _ ((mapCoefficientsFunctor _ (Fam.val U)).map q) fun b => special_arcIdeal arc ▸ (hq b).presents t
  have lat (g) (m : g ∈ G) : S.lattice (M.twist g) := (lattice g m).imp fun _ => And.right
  have thin (g) (m : g ∈ G) (δ) (d : δ ∈ S.box) (n) (U : Tors (C n)) (t : Thin U) : (red M U).el.Good (δ + g) :=
    ((spec g m).2 δ (S.box_le d)).2 n U _ (redMap q U).el fun b => special_arcIdeal arc ▸ (hq b).presents t
  have good {g} (m : ∀ j : ℕ, g + j • h ∈ G) : (𝓣.mod M).Good g := 𝓣.good hh (fun j => lat _ (m j)) fun j => thin _ (m j)
  replace lat := eventually_of_mem hG lat
  obtain ⟨E, isReg, ⟨u⟩⟩ := 𝓣.exists_sat hh lat (up.mono fun _ => good)
  have pres := up.mono fun _ m => (u.presents (good m)).2
  have lift : IsLift B a h c (fun g => n g * bound ((s g).deg + g)) E := by
    refine ⟨fun b b' x => u.act_eq hh.ample lat pres (SetLike.algebraMap_mem_graded P.deg x) P.one_mem (fun b b' => ?_) b b',
      fun b b' v => u.act_eq hh.ample lat pres (B.eqn_mem v) (B.lead_mem _) (on v) b b', u.saturated, isReg,
      fun j => (u.presents (good (zero_add (c • h) ▸ reg j))).1, fun i l j => (H_eq_bot_iff_of_isoOn u.iso i).1 ?_, fun g => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]
      exact (congrArg (M.act b b') ((Algebra.linearMap P.A O.B).map_smul_of_tower x 1)).trans (lin.out ..)
    · refine 𝓣.H_eq_bot hh lat (eventually_of_mem hG thin) (fun δ d n U t => ?_) i l
      rw [show δ + (-(c • h) - j • h) = δ - (c + j) • h by module]
      exact deep _ le_self_add δ d n U _ (redMap q U).el fun b => special_arcIdeal arc ▸ (hq b).presents t
    · obtain ⟨w, le, l⟩ := lattice ((s g).deg + g) (by simpa using hs g 0)
      have := rank_app_le u.saturated (s g) (a := g) rfl (𝟙 E)
      rw [id_app, id_app, rank_id, rank_id, u.len_eq (u.presents (good (hs g))).2 l, Fintype.card_fin] at this
      exact this.trans (by gcongr)
  have near' : E.RegularNear π.Z := regularNear_of_flat E (lift.flatOn arc dom hh smooth)
  have killed {T : π.Piece} {J} [P.Homog J] (z : P.zeros J ⊆ T.base) :=
    near T (flatLimit B a J) (fun _ l => z (le_flatLimit.trans l)) (ideal_le_flatLimit arc)
  have tint (T : π.Piece) (J) [P.Homog J] (z : P.zeros J ⊆ T.base) :=
    have := near'.out (P.O.quot J) (T.cyclic J z).supp_subset
    exists_auxiliaryFunction (u := u) H arc ray (fun n U => red_glue L U ▸ ((L n).flat _).mono fun _ m => (z m).elim fun _ => T.mem_Z) hq lat pres (patch L hh.ample z)
      ((killed z).1.weights L hh.ample ray arc)
  choose e tint rules ranks using tint
  obtain ⟨K, hK⟩ := exists_colouring e rules (fun T J _ z => bounded_of_ray (g := 0) (tint T J z).some.sat.saturated hh.ample <|
      (eventually_far.1 (ranks T J z) 0).frequently.mono fun n r => by simpa only [r] using (killed z).2 _) fun γ T T' J J' _ _ z z' l le A => by
    have := near'.out (P.O.quot J') (T'.cyclic J' z').supp_subset
    have := fun n => hasSat_quot (L n) z'
    let w : (T.cyclic J z).V ⟶ (T'.cyclic J' z').V := shrink l
    refine (tint T J z).some.natural (tint T' J' z').some l (glueMap fun n => nearMap (L n) w)
      (hom_ext fun b => Fam.hom_ext fun n U => (GrMod.congr_app (toCyclic_secMap J ((L n).sheaf.obj ((Tors.forget _).obj U)) l) b :))
      (hom_ext fun b => Fam.hom_ext fun n U => ?_)
    have := ((L n).colouring ((Tors.forget _).obj U)).isMap (γ := γ) (u := w.hom) (by
      rw [Covering.Compact.IsMap, inf_eq_right.2 le]; exact (supp_subset_of_injective (Submodule.subtype _) Subtype.val_injective).trans (T'.cyclic J' z').supp_le) (hom_mem w b) A
    rwa [← secMap_app] at this
  refine ⟨E, K, lift, fun T J _ z => ?_⟩
  filter_upwards [ranks T J z, far_le_large hh (near'.out _ (T.cyclic J z).supp_subset).out] with g r good A
  rw [K.euler_of_good_tensor A good, hK, r]

end RamanujanBound.Lift
