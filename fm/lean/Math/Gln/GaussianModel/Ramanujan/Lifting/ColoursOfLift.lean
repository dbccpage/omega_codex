import Gln.GaussianModel.Ramanujan.Lifting.LatticeOfModel
import Gln.GaussianModel.Ramanujan.Lifting.SheafOfLattice
import Gln.GaussianModel.Ramanujan.Sheaf.ColouringOnPieces

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety TensorProduct Finset Filter GrMod
open scoped PowerSeries LaurentSeries

attribute [local instance] Abelian.hasFiniteBiproducts

theorem exact_map_desc {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (T : C ⥤ D) [T.Additive] {ι : Type} [Finite ι] {A : ι → C}
    {B : C} {W : D} {f : ∀ i, A i ⟶ B} {g : T.obj B ⟶ W} (h : Exact (biproduct.desc fun i => T.map (f i)) g) : Exact (T.map (biproduct.desc f)) g :=
  (exact_congr (T.mapBiproduct A).inv (𝟙 _)).1 (by rwa [biproduct.mapBiproduct_inv_map_desc, Category.comp_id])

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {g h : P.G} {J J' : Ideal P.A} [P.Homog J] [P.Homog J']

section
variable {D : Type} [SmallCategory D] [Abelian D] (E : P.Sheaf D) (J)

def toCyclic : E ⟶ E.sec (P.O.quot J) :=
  ofElementMap (⟨TensorProduct.mk P.A (P.O.quot J) E.el (Submodule.Quotient.mk 1), fun d => Mod.tmul_mem _ _ (cyclic_quot J).mem d (zero_add _)⟩ ≫ E.toSec _)
    fun r m => (E.op_sectionOfElement _ r (_ ⊗ₜ m)).symm

theorem toCyclic_apply (m) : (toCyclic J E).el m = E.sectionOfElement (P.O.quot J) (Submodule.Quotient.mk 1 ⊗ₜ m) :=
  congrArg (fun f : E.el ⟶ _ => f m) (modMap_ofEl _ _)

theorem presents_toCyclic [HasSat .univ (E.tensor (P.O.quot J))] (good : (E.tensor (P.O.quot J)).el.Good g) : Presents (toCyclic J E).el (J • ⊤) g := by
  obtain ⟨i, s⟩ := good.bijOn_hom (good_sat.2 good.higher) ((E.tensor (P.O.quot J)).isoNear_toSatOn _).isoOn
  have b := E.tensorElements_bijective (P.O.quot J) (FreydMitchellEmbedding D)
  let e := quotTensorEquivQuotSMul E.el J
  refine ⟨fun n d => Mod.exists_preimage _ d ?_, fun m d => ?_⟩
  · obtain ⟨t, -, rfl⟩ := s n d
    obtain ⟨t, rfl⟩ := b.2 t
    obtain ⟨⟨m⟩, rfl⟩ := e.symm.surjective t
    exact ⟨m, toCyclic_apply J E m⟩
  · rw [toCyclic_apply, ← Submodule.Quotient.mk_eq_zero, ← e.symm.map_eq_zero_iff]
    refine ⟨fun z => b.1 ((i _ (E.tensorElements_mem _ _ (Mod.tmul_mem _ _ (cyclic_quot J).mem d (zero_add _))) z).trans (map_zero _).symm), fun z => ?_⟩
    exact (congrArg (E.sectionOfElement (P.O.quot J)) z).trans (map_zero _)

theorem toCyclic_secMap [HasSat .univ (E.tensor (P.O.quot J'))] (l : J ≤ J') : toCyclic J E ≫ E.secMap (shrink l) = toCyclic J' E := hom_ext_el fun m => by
  rw [Hom.el, modMap_comp, Mod.hom_comp, LinearMap.comp_apply, modMap_secMap_eq_secLin, toCyclic_apply, toCyclic_apply, secLin_sectionOfElement]; rfl

end

variable {𝒜 : P.Alg} {C : ℕ → LenCat k} {B : P.Params} {a : B.τ → k⟦X⟧} {S : Sections k 𝒜.deg (eqns 𝒜 B)} {D : LenCat k⸨X⸩} {𝓣 : S.Lifted C D}
  {L M N N₂ : GrMod 𝒜.deg (Fam C)} [Lin L] [Lin N] [Lin N₂] {q : L ⟶ M} {E : P.Sheaf D}

def OnRay (h : P.G) (Δ : Set P.G) : Prop := ∃ δ₀, ∀ δ ∈ Δ, ∃ j : ℕ, δ = δ₀ + j • h

omit [P.Projective] in
theorem OnRay.far {Δ : Set P.G} (r : OnRay h Δ) {H : P.G → Prop} (e : ∀ᶠ g in far h, H g) : ∀ᶠ g in far h, ∀ δ ∈ Δ, H (δ + g) :=
  let ⟨δ₀, r⟩ := r
  (far_add (far_ray e) δ₀).mono fun g e δ m => (r δ m).elim fun j z => by convert e j using 1; rw [z]; abel

theorem presents_map {N : GrMod 𝒜.deg (Fam C)} [Lin M] (ray : OnRay h S.Δ) {p : M ⟶ N} (arc : ∀ b, Kills (arcIdeal B a) (𝟙 (M.obj b)))
    (kills : ∀ b, Kills (model B a J) (p.app b)) (quot : ∀ᶠ b in far h, IsQuot (model B a J) p b) (lM : ∀ᶠ g in far h, S.lattice (M.twist g))
    (lN : ∀ᶠ g in far h, S.lattice (N.twist g)) : ∀ᶠ g in far h, Presents (𝓣.map p) (J • ⊤) g := by
  obtain ⟨_, s, hs⟩ := exists_forms (IsNoetherian.noetherian (model B a J))
  let mul (b g) : k⟦X⟧ ⊗[k] P.A →ₗ[k⟦X⟧] (M.twist b ⟶ M.twist g) := ⟨⟨fun y => ⟨fun δ => Lift.act M (δ + b) (δ + g) y,
    fun _ _ z => act_central' M (by simp) z y⟩, fun _ _ => hom_ext fun _ => map_add ..⟩, fun _ _ => hom_ext fun _ => map_smul ..⟩
  have zero (b g y) (m : y ∈ model B a J) : mul b g y ≫ (twistsMap p).app g = 0 := hom_ext fun _ => kills _ y m _
  have tmul (b g l x) : mul b g (l ⊗ₜ x) = (l • 𝟙 _) ≫ (twists M).act b g x := hom_ext fun _ => (act_tmul M l x).trans (by simp)
  have mem (b g y) (sup : y ∈ J.map (P.extendMap k⟦X⟧).ring ⊔ arcIdeal B a) (v) :
      (twists M).of 𝓣.T g (𝓣.T.map (mul b g y) v) ∈ J • (⊤ : Submodule P.A (𝓣.mod M)) := by
    obtain ⟨y, m, z, n, rfl⟩ := Submodule.mem_sup.1 sup
    rw [map_add, show mul b g z = 0 from hom_ext fun _ => (Category.comp_id _).symm.trans (arc _ z n _), add_zero]
    obtain ⟨y, rfl⟩ := (Ideal.map_includeRight_eq (R := k) (A := k⟦X⟧) J).le m
    clear * - tmul
    induction y with
    | add _ _ u v => simpa using add_mem u v
    | tmul l x =>
      rw [LinearMap.lTensor_tmul, tmul, 𝓣.T.map_comp, ModuleCat.comp_apply, ← act_decompose, (twists M).of_act _ (SetLike.coe_mem _)]
      exact Submodule.smul_mem_smul (Variety.Homog.out (I := J) _ x.2) trivial
  have ker : J • ⊤ ≤ (𝓣.map p).hom.ker := Submodule.smul_le.2 fun x j m _ => by
    induction m using mod_induction with
    | add _ _ u v => rw [smul_add]; exact add_mem (u trivial) (v trivial)
    | of b m =>
      refine le_of_forms (J := (𝓣.map p).hom.ker.comap (.toSpanSingleton P.A _ ((twists M).of 𝓣.T b m))) (fun t j => ?_) j
      have := zero b (t.deg + b) (1 ⊗ₜ t.val) (map_le_model (Ideal.mem_map_of_mem (P.extendMap k⟦X⟧).ring j))
      rw [tmul, one_smul, Category.id_comp] at this
      rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_of _ _ t.mem rfl, LinearMap.mem_ker, modMap_of, of_eq_zero,
        ← ModuleCat.comp_apply, ← 𝓣.T.map_comp, this]; simp
  filter_upwards [ray.far quot, lM, lN, eventually_all.2 fun i => far_sub lM (s i).deg] with g quot lM lN ls
  obtain ⟨epi, ex⟩ := 𝓣.coker (f := biproduct.desc fun i => mul (g - (s i).deg) g (s i).val) (u := (twistsMap p).app g)
    (biproduct.hom_ext' _ _ fun i => by rw [biproduct.ι_desc_assoc, comp_zero]; exact zero _ _ _ (hs.le (Ideal.subset_span ⟨i, rfl⟩)))
    (fun δ m => ((isQuot_iff (d := fun i => δ + (g - (s i).deg)) hs (by simp)).1 (quot δ m)).imp_right (exact_map_desc (eval _ _ δ)))
    (Sections.lattice_sum ls) lM lN
  refine ⟨fun m d => ?_, fun m d => ⟨fun z => ?_, (ker ·)⟩⟩ <;> obtain ⟨m, rfl⟩ := (mem_deg ..).1 d
  · obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 epi m
    exact ⟨_, (twists M).of_mem 𝓣.T m, modMap_of ..⟩
  rw [modMap_of, of_eq_zero] at z
  obtain ⟨w, rfl⟩ := (exact_iff_function.1 ex m).1 z
  rw [map_desc, map_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨e, m⟩ := hs.le (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨v, hv⟩ := 𝓣.divisible (ls i) (pow_ne_zero e PowerSeries.X_ne_zero) (sumEquiv 𝓣.T _ w i)
  rw [← hv, ← ModuleCat.comp_apply, ← 𝓣.T.map_comp, Linear.smul_comp, Category.id_comp, ← map_smul]
  exact mem _ _ _ m v

variable {𝔅 : Type} [BooleanAlgebra 𝔅]

variable (h J) in
structure Patch (p : L ⟶ N) (e : 𝔅 → (N ⟶ N)) : Prop where
  quot : ∀ᶠ b in far h, IsQuot (J.map (P.extendMap k⟦X⟧).ring) p b
  rules : SetRules e

variable (S a h J) in
def Weights (e : 𝔅 → (N ⟶ N)) (ν : 𝔅 → P.G → ℝ) : Prop :=
  ∀ N' (q : N ⟶ N'), (∀ b, IsQuot (model B a J) q b) → ∀ᶠ g in far h, ∀ A N'' (r : N' ⟶ N'') (i : N'' ⟶ N'), i ≫ r = 𝟙 _ → e A ≫ q = q ≫ r ≫ i →
    ∀ n (U : Tors (C n)), Thin U → S.Weighs ((N''.twist g).map (Fam.val U)) (ν A g * len U)

variable (a J q) in
structure LiftColouring (u : 𝓣.Sat M E) (p : L ⟶ N) (e : 𝔅 → (N ⟶ N)) (c : 𝔅 → (E.sec (P.O.quot J) ⟶ E.sec (P.O.quot J))) where
  obj : GrMod 𝒜.deg (Fam C)
  inl : M ⟶ obj
  inr : N ⟶ obj
  comm : q ≫ inl = p ≫ inr
  quot (b) : IsQuot (model B a J) inr b
  sat : 𝓣.Sat obj (E.sec (P.O.quot J))
  sat_inl (m) : sat.hom (𝓣.map inl m) = (toCyclic J E).el (u.hom m)
  surj : P.SurjOn .univ (𝓣.map inl).hom
  col : 𝔅 → (obj ⟶ obj)
  inr_col (A) : inr ≫ col A = e A ≫ inr
  sat_col (A m) : (c A).el (sat.hom m) = sat.hom (𝓣.map (col A) m)

variable {u : 𝓣.Sat M E} {p : L ⟶ N} {e : 𝔅 → (N ⟶ N)} {ν : 𝔅 → P.G → ℝ}

theorem Patch.isQuot (patch : Patch h J p e) {N' : GrMod 𝒜.deg (Fam C)} {q : N ⟶ N'} (hq : ∀ b, IsQuot (model B a J) q b) :
    ∀ᶠ b in far h, IsQuot (model B a J) (p ≫ q) b := by
  obtain ⟨_, s, hs⟩ := exists_forms (IsNoetherian.noetherian (model B a J))
  filter_upwards [patch.quot, eventually_all.2 fun i => far_sub patch.quot (s i).deg] with b x y
  refine ⟨epi_comp' x.epi (hq b).epi, (hq b).kills.precomp p, fun z => ?_⟩
  obtain ⟨f, rfl⟩ := x.desc (z.mono map_le_model)
  obtain ⟨f, rfl⟩ := (hq b).desc (f := f) <| (kills_iff (d := fun i => b - (s i).deg) hs (by simp)).2 fun i => (y i).epi.1 _ _ <| by
    rw [← act_comm_assoc, z _ (hs.le (Ideal.subset_span ⟨i, rfl⟩)), comp_zero]
  exact ⟨f, Category.assoc ..⟩

theorem exists_auxiliaryFunction [(E.tensor (P.O.quot J)).IsRegular] (H : Source L B h) (arc : IsArc a) (ray : OnRay h S.Δ)
    (flat : ∀ n (U : Tors (C n)), P.FlatOn (P.zeros J) (red L U).el) (hq : ∀ b, IsQuot (arcIdeal B a) q b) (lM : ∀ᶠ g in far h, S.lattice (M.twist g))
    (hu : ∀ᶠ g in far h, Presents u.hom ⊥ g) (patch : Patch h J p e) (weights : Weights h J a S e ν) :
    ∃ c, Nonempty (LiftColouring J a q u p e c) ∧ SetRules c ∧ ∀ᶠ g in far h, ∀ A, rank ((c A).app g) = ν A g := by
  obtain ⟨N', q', hq'⟩ := exists_quot N (model B a J)
  have := (epi_iff q).2 (hq · |>.epi)
  have := (epi_iff q').2 (hq' · |>.epi)
  have := Lin.of_epi q
  obtain ⟨p', comm⟩ := IsQuot.exists_hom hq (p ≫ q') fun b => ((hq' b).kills.precomp p).mono arcIdeal_le
  choose e' he using fun A => IsQuot.exists_hom hq' (e A ≫ q') fun b => (hq' b).kills.precomp (e A)
  have rules : SetRules e' := patch.rules.of_epi q' (he · |>.symm)
  have cb (b) : q.app b ≫ p'.app b = p.app b ≫ q'.app b := GrMod.congr_app comm b
  have kills (b) : Kills (model B a J) (p'.app b) := .of_epi (f := q) (cb b ▸ (hq' b).kills.precomp p)
  have quot := patch.isQuot hq'
  have lat : ∀ᶠ g in far h, ∀ A, ∃ (N'' : _) (r : N' ⟶ N'') (i : N'' ⟶ N'), i ≫ r = 𝟙 _ ∧ r ≫ i = e' A ∧ S.IsLattice (N''.twist g) (ν A g) := by
    filter_upwards [weights N' q' hq', ray.far (quot.and (H.flat_model a J flat))] with g w f A
    obtain ⟨N'', i, r, ir, ri⟩ := IsIdempotentComplete.idempotents_split _ _ (rules.idem A)
    have := epi_of_epi_fac ir
    exact ⟨N'', r, i, ir, ri, .of_thin (fun δ m => Fam.flat_retract (GrMod.congr_app ir _) ((f δ m).2 _ _ (f δ m).1))
      ((((onArc hq' arcIdeal_le).torsion arc).of_epi r).twist g) (w A _ r i ir (by rw [ri, he]))⟩
  have pres := presents_map (𝓣 := 𝓣) ray (fun b => .of_epi (f := q) (by simpa using (hq b).kills)) kills
    (quot.mono fun b x => ⟨have := x.epi; epi_of_epi_fac (h := (p ≫ q').app b) (cb b), kills b, fun z => (x.desc (z.precomp q)).imp fun f w =>
      (hq b).epi.1 _ _ (by rw [reassoc_of% cb, ← w]; simp)⟩) lM <| lat.mono fun g l => by
      obtain ⟨_, r, i, ir, ri, l⟩ := l ⊤
      exact ⟨_, l.of_iso ((twistF _ _ g).mapIso ⟨i, r, ir, ri.trans rules.top⟩)⟩
  obtain ⟨σ, hσ, bij⟩ := exists_compare H.polarises.ample ((E.tensor (P.O.quot J)).saturated _) pres
    (presents_comp J hu (((E.tensor (P.O.quot J)).isRegular.filter_mono (far_le_large H.polarises)).mono fun _ => presents_toCyclic J E))
  replace hσ (m) : σ (𝓣.map p' m) = (toCyclic J E).el (u.hom m) := hσ m
  have surj := surjOn_of_presents H.polarises.ample pres
  let v : 𝓣.Sat N' (E.sec (P.O.quot J)) := ⟨σ, isoOn_of_presents H.polarises.ample bij, saturated .., fun r => LinearMap.congr_fun <|
    (saturated ..).hom_ext (u := ((twists N').op 𝓣.T r ≫ σ).hom) (v := (σ ≫ GrMod.op _ _ r).hom) surj fun m => by
      simp only [Mod.hom_comp, LinearMap.comp_apply]; rw [← modMap_op, hσ, hσ, u.op, modMap_op]⟩
  choose c hc using fun A => v.exists_hom v (e' A)
  refine ⟨c, ⟨N', p', q', comm, hq', v, hσ, surj, e', he, hc⟩, ⟨v.hom_ext v fun m => ?_, fun _ _ => v.hom_ext v fun m => ?_, fun d => v.hom_ext v fun m => ?_⟩, ?_⟩
  · rw [hc, rules.top, 𝓣.map_id, Hom.el, modMap_id]; rfl
  · rw [hc, rules.inf, 𝓣.map_comp, ← hc, ← hc, Hom.el, Hom.el, Hom.el, modMap_comp]; rfl
  · rw [hc, rules.sup d, 𝓣.map_add', map_add, ← hc, ← hc, Hom.el, Hom.el, Hom.el, modMap_add]; rfl
  filter_upwards [lat, bij] with g l b A
  obtain ⟨_, r, i, ir, ri, l⟩ := l A
  exact v.rank_eq b l ir (ri ▸ hc A)

omit [Lin L] in
theorem LiftColouring.natural [HasSat .univ (E.tensor (P.O.quot J'))] [Epi q] {p₂ : L ⟶ N₂} {e₂ : 𝔅 → (N₂ ⟶ N₂)} {c c₂} (t : LiftColouring J a q u p e c)
    (t₂ : LiftColouring J' a q u p₂ e₂ c₂) (l : J ≤ J') (w : N ⟶ N₂) (hp : p ≫ w = p₂) {A A₂ : 𝔅} (he : e A ≫ w = w ≫ e₂ A₂) :
    c A ≫ E.secMap (shrink l) = E.secMap (shrink l) ≫ c₂ A₂ := by
  obtain ⟨w', hw⟩ := IsQuot.exists_hom t.quot (w ≫ t₂.inr) fun b => ((t₂.quot b).kills.precomp w).mono (model_mono l)
  have := (epi_iff t.inr).2 (t.quot · |>.epi)
  have inl : t.inl ≫ w' = t₂.inl := by rw [← cancel_epi q, reassoc_of% t.comm, hw, reassoc_of% hp, t₂.comm]
  have col : t.col A ≫ w' = w' ≫ t₂.col A₂ := by rw [← cancel_epi t.inr, reassoc_of% t.inr_col, reassoc_of% hw, hw, t₂.inr_col, reassoc_of% he]
  obtain ⟨f, hf⟩ := t.sat.exists_hom t₂.sat w'
  have comp {E F G : P.Sheaf D} (f : E ⟶ F) (g : F ⟶ G) (m) : (f ≫ g).el m = g.el (f.el m) := congr($(modMap_comp (FreydMitchellEmbedding D) f g) m)
  obtain rfl : f = E.secMap (shrink l) := hom_ext_el <| LinearMap.congr_fun <| t₂.sat.saturated.hom_ext (f := 𝓣.map t.inl ≫ t.sat.hom)
    (t.sat.iso.surj.comp t.surj) fun m => (hf _).trans (by rw [← 𝓣.map_comp, inl, t₂.sat_inl, ← toCyclic_secMap J E l, comp, ← t.sat_inl]; rfl)
  exact t.sat.hom_ext t₂.sat fun m => by rw [comp, comp, t.sat_col, hf, hf, t₂.sat_col, ← 𝓣.map_comp, col, 𝓣.map_comp]

end RamanujanBound.Lift
