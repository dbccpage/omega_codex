import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.WildTensorModule
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Complex
import Gln.GaussianModel.AllRanks.Complexes.NullityRules

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory Limits GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand
open Grand.Lift (Carrier)
open Language.Thick (coh)

variable {G B S G' B' S' K R R' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  [OpField K] [Ring R] [BigLength R] [Ring R'] [BigLength R']

theorem derives_of_null (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R')) [T.Additive] [T.PreservesHomology]
    (tor : ∀ M, 𝔸.torsion R M → 𝔸'.torsion R' (T.obj M)) (null : ∀ M : GrMod 𝒜 _, (∀ a, elen (M.obj a) = 0) → ∀ a, elen ((T.obj M).obj a) = 0) : Derives 𝔸 𝔸' T :=
  (derives_iff ..).2 fun L z => by
    have i := 𝔸.isoMod_toCech L
    have s := 𝔸.saturated_cech L
    generalize (𝔸.toCech R).app L = u at i
    have a := (𝔸.isIso_Q_iff u).2 fun j => (i j).imp negligible_of_torsion negligible_of_torsion
    have b := (𝔸'.isIso_Q_iff _).2 fun j => (i.map T tor j).imp negligible_of_torsion negligible_of_torsion
    exact (isZero_Q_iff.2 fun j => (𝔸'.negligible R').prop_of_iso ((((𝔸.cech R).obj L).sc j).mapHomologyIso T).symm <| negligible_of_null <| null _
      fun a' => (objectLength_congr ((((𝔸.cech R).obj L).sc j).mapHomologyIso (GrMod.eval _ _ a'))).symm.trans
        ((cohomologyLength_of_saturated₂ (s a') j).symm.trans (isZero_iff.1 (z.of_iso (@asIso _ _ _ _ _ a).symm) a' j))).of_iso (@asIso _ _ _ _ _ b)

variable (V : Carrier K R) (f : AxesMap 𝔸' 𝔸) (g : G)

abbrev onMod := GrMod.mapCoefficientsFunctor 𝒜 (WildTensorProduct.functor V.φ) ⋙ GrMod.twistF 𝒜 _ g ⋙ f.res R

instance : PreservesFiniteLimits (WildTensorProduct.functor V.φ) := Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits (WildTensorProduct.functor V.φ) := Functor.preservesFiniteColimits_of_preservesHomology _

instance : (onMod V f g).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun _ e =>
  ((e.map (GrMod.mapCoefficientsFunctor 𝒜 (WildTensorProduct.functor V.φ))).map (GrMod.twistF 𝒜 _ g)).map (f.res R)

theorem onMod_act (M) {a b x} (m : x ∈ 𝒜' (b - a)) : ((onMod V f g).obj M).act a b x = (WildTensorProduct.functor V.φ).map (M.act (f.deg a + g) (f.deg b + g) (f.ring x)) :=
  ((M.map (WildTensorProduct.functor V.φ)).twist g).restrict_act _ _ f.mem m

theorem erank_functor {M N : ModuleCat.{0} Kᵐᵒᵖ} (u : M ⟶ N) : erank ((WildTensorProduct.functor V.φ).map u) = moduleLength R V.V * erank u :=
  (objectLength_image _).symm.trans ((objectLength_congr (PreservesImage.iso _ u)).trans ((WildTensorProduct.length_wildTensorProduct V).trans (congrArg _ (objectLength_image u))))

variable [affine : Fact f.Affine]

instance : Derives 𝔸 𝔸' (onMod V f g) := derives_of_null _ (fun M t j a x => by
  have k n := SetLike.pow_mem_graded n (𝔸'.mem j)
  suffices ∀ᶠ n : ℕ in .atTop, ∀ b, ((onMod V f g).obj M).act a b (𝔸'.x j ^ n) x = 0 from this.exists
  refine WildTensorProduct.induction (φ := V.φ) x (fun m v => ?_) fun _ _ p q => (p.and q).mono fun _ h b => by rw [map_add, h.1, h.2, add_zero]
  obtain ⟨n, z⟩ := nilp_of_mem (Set.forall_mem_range.2 𝔸.central) (Set.forall_mem_range.2 t) (affine.1 j).choose_spec _ m
  filter_upwards [Filter.eventually_ge_atTop n] with i l b
  by_cases e : i • 𝔸'.h + a = b; swap; rw [GrMod.act_of_ne _ (k i) e]; rfl
  rw [onMod_act _ _ _ _ (eq_sub_of_add_eq e ▸ k i), ← Nat.sub_add_cancel l, pow_add, map_mul, M.act_mul _ _ (f.mem _ _ (k n)) rfl]
  refine (WildTensorProduct.map_wildTmul ..).trans ?_
  simp [z]) fun _ z _ => (WildTensorProduct.length_wildTensorProduct V).trans (mul_eq_zero_of_right _ (z _))

attribute [local instance] HasDerivedCategory.standard in
omit [BigLength R'] in
theorem exists_saturated (X : 𝔸.Large Kᵐᵒᵖ) : ∃ (L : _) (_ : X ≅ (𝔸.Q _).obj L), (∀ a, 𝔸.Saturated L a) ∧ ∀ a, 𝔸'.Saturated (((onMod V f g).mapHomologicalComplex _).obj L) a := by
  let l := Finset.univ.toList.map 𝔸.form
  let T := GrMod.mapCoefficientsFunctor 𝒜 (WildTensorProduct.functor V.φ)
  have k j i := Cech.isoMod_on (l := l) (z := 𝔸.form i) X.cx (List.mem_map_of_mem (by simp)) j
  have := (𝔸.isIso_Q_iff ((Cech.on _ l).η X.cx)).2 fun j => ⟨negligible_of_torsion (k j · |>.1), negligible_of_torsion (k j · |>.2)⟩
  have e (L) := (𝔸.loc R).prop_iff_of_iso (T.mapDerivedCategoryFactors.app L)
  exact ⟨_, X.complexIso ≪≫ @asIso _ _ _ _ _ this, 𝔸.saturated_of_loc (Cech.induction _ _ (List.forall_mem_map.2 fun i _ _ => 𝔸.loc_of_inverts (𝔸.form i) fun _ t => t _)),
    fun a => (affine.1.saturated_iff (K := (twistComplex 𝒜 R g).obj ((T.mapHomologicalComplex _).obj _))).2 <| saturated_twist.2 <| 𝔸.saturated_of_loc ((e _).1 <|
      Cech.induction X.cx ((𝔸.loc R).inverseImage T.mapDerivedCategory) <| List.forall_mem_map.2 fun i _ _ h => (e _).2 <|
        𝔸.loc_of_inverts (𝔸.form i) (fun _ t => t _) fun n a b w => @Functor.map_isIso _ _ _ _ _ _ (WildTensorProduct.functor V.φ) _ (h n a b w)) _⟩

theorem hl_derive_eq_mlen_mul (X : 𝔸.Large Kᵐᵒᵖ) (a j) : ((derive 𝔸 𝔸' (onMod V f g)).obj X).hl a j = moduleLength R V.V * X.hl (f.deg a + g) j := by
  obtain ⟨L, i, s, t⟩ := exists_saturated V f g X
  rw [cohomologyLength_congr₂ i, cohomologyLength_congr₂ (Functor.mapIso _ i ≪≫ (deriveQ 𝔸 𝔸' (onMod V f g)).app L), cohomologyLength_of_saturated₂ (s _)]
  exact (cohomologyLength_of_saturated₂ (t a) j).trans ((objectLength_congr ((((part 𝒜 _ (f.deg a + g)).obj L).sc j).mapHomologyIso (WildTensorProduct.functor V.φ))).trans (WildTensorProduct.length_wildTensorProduct V))

instance : KeepsFin (derive 𝔸 𝔸' (onMod V f g)) := ⟨fun {X} h => by
  choose N z using fun n : ℕ => exists_degrees h (f.deg (n • 𝔸'.h) + g)
  refine (Large.esize_eq ((Finset.range (r' + 1)).sup N) fun j l n m => ?_).trans_lt (ENNReal.sum_lt_top.2 fun n _ => ?_)
  · rw [hl_derive_eq_mlen_mul, z n j (l.trans_le' (mod_cast Finset.le_sup (Finset.mem_range_succ_iff.2 m))), mul_zero]
  simp only [hl_derive_eq_mlen_mul, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top V.fin.lt_top (((𝔸.exists_tsum_cohomologyLength_le _).choose_spec _ X).trans_lt (ENNReal.mul_lt_top (by simp) h))⟩

abbrev wildTensorOnComplex : 𝔸.Mod Kᵐᵒᵖ ⥤ 𝔸'.Mod R := FinPart.map (derive 𝔸 𝔸' (onMod V f g))

theorem len_coh_onCx (X a j) : len ((coh j ((wildTensorOnComplex V f g).obj X)).obj a) = (moduleLength R V.V).toReal * len ((coh j X).obj (f.deg a + g)) := by
  rw [Language.Thick.len_coh, Language.Thick.len_coh, ← ENNReal.toReal_mul, ← hl_derive_eq_mlen_mul]; rfl

open Language.Thick in
theorem rank_coh_act_onCx (X j) {a b x} (m : x ∈ 𝒜' (b - a)) :
    rank ((coh j ((wildTensorOnComplex V f g).obj X)).act a b x) = (moduleLength R V.V).toReal * rank ((coh j X).act (f.deg a + g) (f.deg b + g) (f.ring x)) := by
  obtain ⟨L, i, s, t⟩ := exists_saturated V f g X.obj
  rw [rank_model i (s _) (s _), rank_model (X := (wildTensorOnComplex V f g).obj X) (Functor.mapIso _ i ≪≫ (deriveQ 𝔸 𝔸' (onMod V f g)).app L) (t _) (t _), ← ENNReal.toReal_mul,
    ← erank_functor, ← onMod_act V f g _ m]
  exact congrArg _ (erank_act ((L.sc j).mapHomologyIso (onMod V f g)) a b x)

theorem nonempty_twist (t : G') (X : 𝔸.Mod Kᵐᵒᵖ) : Nonempty ((wildTensorOnComplex V f g).obj ((Tests.Mods.tw (f.deg t)).obj X) ≅ (Tests.Mods.tw t).obj ((wildTensorOnComplex V f g).obj X)) := by
  have k (a) : f.deg a + g + f.deg t = f.deg (a + t) + g := by rw [map_add, add_right_comm]
  have cast (M : GrMod 𝒜 (ModuleCat.{0} R)) {a a' b b'} (p : a = a') (q : b = b') (x) :
      M.act a b x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a' b' x := by subst p q; simp
  let e : GrMod.twistF 𝒜 _ (f.deg t) ⋙ onMod V f g ≅ onMod V f g ⋙ GrMod.twistF 𝒜' _ t := NatIso.ofComponents
    (fun M => GrMod.isoMk (fun a => eqToIso (congrArg (M.map (WildTensorProduct.functor V.φ)).obj (k a))) (GrMod.homMk (E := (onMod V f g).obj (M.twist (f.deg t)))
      (F := ((onMod V f g).obj M).twist t) (fun a => eqToHom (congrArg (M.map (WildTensorProduct.functor V.φ)).obj (k a))) fun a b x m =>
      (congrArg (· ≫ _) (onMod_act V f g _ m)).trans (.trans (cast (M.map (WildTensorProduct.functor V.φ)) (k a) (k b) (f.ring x)) (congrArg (_ ≫ ·) (onMod_act V f g M (by simpa using m)).symm))).comm)
    fun u => GrMod.hom_ext fun a => eqToHom_naturality ((GrMod.mapCoefficientsFunctor 𝒜 (WildTensorProduct.functor V.φ)).map u).app (k a)
  let m : Axes.Model (derive 𝔸 𝔸' (onMod V f g)) _ := ⟨deriveQ ..⟩
  exact ⟨ObjectProperty.isoMk _ (m.on ((Axes.Model.twist (f.deg t)).on X.obj.complexIso) ≪≫ (𝔸'.Q R).mapIso ((NatIso.mapHomologicalComplex e _).app X.obj.cx) ≪≫
    ((Axes.Model.twist t).on (m.on X.obj.complexIso)).symm)⟩

end FormsAsCovers.Summit.Near.Second
