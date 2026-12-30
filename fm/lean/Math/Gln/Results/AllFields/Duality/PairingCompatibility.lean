import Gln.Results.AllFields.Duality.PairingVerdierFiniteLevel

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Pair

variable {ℓ : ℕ} [Fact ℓ.Prime] {n m d i j : ℕ} {X : Scheme.{0}} (T : TrFam ℓ d) {f : X ⟶ Sp CharactersWithLocalConditions.Qb} {O A A' B B' P : Sh ℤ_[ℓ] X} {u : O ⟶ A}
  (π : P ≅ one ℤ_[ℓ] X) (β : B ≅ (cst ℤ_[ℓ] X).obj (Zn ℓ n)) (β' : B' ≅ (cst ℤ_[ℓ] X).obj (Zn ℓ m))

variable (ℓ n) in
def q : ModuleCat.of ℤ_[ℓ] ℤ_[ℓ] ⟶ Zn ℓ n := ConcreteCategory.ofHom (C := ModuleCat.{0} ℤ_[ℓ]) (LinearMap.toSpanSingleton ℤ_[ℓ] (Zn ℓ n) (1 : ZMod (ℓ ^ n)))

theorem q_apply (x : ℤ_[ℓ]) : (q ℓ n).hom x = pr ℓ n x := mul_one (pr ℓ n x)

theorem q_r (h : m ≤ n) : q ℓ n ≫ Zn.r h = q ℓ m := ModuleCat.hom_ext (LinearMap.ext fun x =>
  (congrArg (Zn.r h).hom (q_apply x)).trans ((RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) x).trans (q_apply x).symm))

theorem q_exact : ∃ w, (ShortComplex.mk (ℓ ^ n • 𝟙 _) (q ℓ n) w).ShortExact := by
  refine ⟨ModuleCat.hom_ext (LinearMap.ext fun x => (q_apply (ℓ ^ n • x)).trans ?_), ShortComplex.ShortExact.mk'
    ((ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_) (mono_nsmul pow_ne) ((ModuleCat.epi_iff_surjective _).2 fun y => ?_)⟩
  · rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  · obtain ⟨c, rfl⟩ := prime_pow_dvd_of_reduction_eq_zero x ((q_apply x).symm.trans hx)
    exact ⟨c, nsmul_eq_mul (ℓ ^ n) c⟩
  · obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective (pr ℓ n) y
    exact ⟨x, q_apply x⟩

theorem pair_red (hf : UnitarySimilitudeShimura.SP d f) (hu : IsQuo (ℓ ^ n) u) (h : j + i = 2 * d) (r : m ≤ n) (s : A ⟶ A') (c : B ⟶ B')
    (hc : c ≫ β'.hom = β.hom ≫ (cst _ X).map (Zn.r r)) {e : Ext.{0} A B i} {e' : Ext.{0} A' B' i} (l : Lin (pr ℓ n) e) (l' : Lin (pr ℓ m) e')
    {x : Ext.{0} O B i} (w : (Ext.mk₀ u).comp e (zero_add i) = x) {u' : O ⟶ A'} (hs : u ≫ s = u')
    (w' : (Ext.mk₀ u').comp e' (zero_add i) = x.comp (Ext.mk₀ c) (add_zero i)) (y : Ext.{0} P A j) :
    Zn.r r (pair T f π β h e y) = pair T f π β' h e' (y.comp (Ext.mk₀ s) (add_zero j)) := by
  have k : ℓ ^ n • 𝟙 B' = 0 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' r
    rw [pow_add, mul_smul, kill' β', smul_zero]
  have := uniq hu k ((l'.mono r).pre s) (l.post c) (by rw [Ext.mk₀_comp_mk₀_assoc, hs, w', ← w, Ext.comp_assoc_of_third_deg_zero])
  rw [pair_apply, pair_apply, T.red f hf, Ext.comp_assoc_of_second_deg_zero, this, ← Ext.comp_assoc_of_third_deg_zero, extPrePostcomp_of_comp_mk, hc, ← extPrePostcomp_comp_mk]
  rfl

theorem pair_pull (hu : IsQuo (ℓ ^ n) u) (h : j + i = 2 * d) (γ : X ⟶ X) (aO : (pb _ γ).obj O ≅ O) (aA : (pb _ γ).obj A ≅ A) (aB : (pb _ γ).obj B ≅ B)
    (aP : (pb _ γ).obj P ≅ P) (hO : u ≫ aA.inv = aO.inv ≫ (pb _ γ).map u) (hB : (pb _ γ).map β.hom ≫ (constantSheafPullbackIso _ γ).hom.app _ = aB.hom ≫ β.hom)
    (hP : (pb _ γ).map π.hom ≫ (constantSheafPullbackIso _ γ).hom.app _ = aP.hom ≫ π.hom) {e e' : Ext.{0} A B i} (l : Lin (pr ℓ n) e) (l' : Lin (pr ℓ n) e')
    {x : Ext.{0} O B i} (w : (Ext.mk₀ u).comp e (zero_add i) = x)
    (w' : (Ext.mk₀ u).comp e' (zero_add i) = cj aO.inv (x.mapExactFunctor (pb _ γ)) aB.hom) (y : Ext.{0} P A j) :
    pair T f π β h e' (cj aP.inv (y.mapExactFunctor (pb _ γ)) aA.hom) = T.t f n (ConstantSheafCohomology.pull γ _ _ (cj π.inv (y.comp e h) β.hom)) := by
  have := uniq hu (kill' β) l' ((l.pb γ).cj aA.inv aB.hom) (by
    rw [w', precomp_prePostComp, hO, ← w, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, cj, cj, Ext.mk₀_comp_mk₀_assoc])
  have hP' : (aP ≪≫ π).inv = ((pb _ γ).mapIso π ≪≫ (constantSheafPullbackIso _ γ).app _).inv := congrArg Iso.inv (Iso.ext hP.symm)
  rw [pair_apply, this, extPrePostcomp_comp, extPrePostcomp_extPrePostcomp, ← hB, ← Ext.mapExactFunctor_comp, ← Iso.trans_inv, hP']
  refine congrArg (T.t f n) ((extPrePostcomp_extPrePostcomp ((constantSheafPullbackIso _ γ).inv.app _) ((pb _ γ).map π.inv) _ _ _).symm.trans ?_)
  rw [← mapExactFunctor_extPrePostcomp]
  rfl

end MainClauses.ArithmeticGeometry.Mixed.Pair
