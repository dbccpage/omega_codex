import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.CutAtAngle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.RoundingRows

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language GenericFibreTheory.Rational
open Rate.Roof (Rows Row toRows isIso_toRows serreQuotientRank hrank_eq serreQuotientRank_map serreQuotientRank_comp_le serreQuotientRank_le_src serreQuotientRank_epi_comp serreQuotientRank_comp_mono free exists_desc ofCycles)
open RamanujanBound.Descent (cone toCone tri_cone)
open FormsAsCovers.Shear (tw sec)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} {Δ : Set G} {g h a b : G} {η : ℝ} {k : ℕ} {P : 𝔸.Large R} {X : 𝔸.Mod R}

structure IsSeed (u : Fin k → (P ⟶ (X ⊞ X).obj)) (z : Fin k → Subring.center B) (a b g : G) (η : ℝ≥0∞) : Prop where
  graph : hrank (biproduct.desc u) b 0 ≤ X.obj.hl b 0 + η
  pair : hrank (biproduct.lift u) b 0 ≤ 2 * X.obj.hl (b + g) 0 + η
  first : ∃ l, X.obj.hl a 0 ≤ hrank (u l ≫ (biprod.fst : X ⊞ X ⟶ X).hom) a 0 + η
  onto : 2 * X.obj.hl (a + g) 0 ≤ hrank (∑ l, u l ≫ (X ⊞ X).obj.times (z l) g) a 0 + η

theorem hl_biprod_self (X : 𝔸.Mod R) (a j) : (X ⊞ X).obj.hl a j = 2 * X.obj.hl a j :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (isFin (𝔸.Large R)).ι
  (cohomologyLength_congr₂ ((isFin _).ι.mapBiprod X X) a j).trans ((cohomologyLength_biprod₂ ..).trans (two_mul _).symm)

theorem serreQuotientRank_le_left {U V W : Serre.Quot (BigLength.null R)} (f : U ⟶ V) (p : V ⟶ W) : serreQuotientRank (f ≫ p) ≤ serreQuotientRank f := by
  conv_lhs => rw [← image.fac f, Category.assoc, serreQuotientRank_epi_comp]
  exact serreQuotientRank_le_src _

theorem Rounding.exists_lift (L : Rounding 𝔸 Δ M) (m : a ∈ Δ) {ι : Type} {Z} (f : ι → (Z ⟶ M)) : ∃ (V : _) (φ : free 𝒜 V a ⟶ Z)
    (ψ : ι → (free 𝒜 V a ⟶ L.K.cycles 0)), Epi (φ.app a) ∧ ∀ i, ψ i ≫ L.K.homologyπ 0 ≫ L.π = φ ≫ f i := by
  have := L.iso a m
  have : Epi ((L.K.homologyπ 0).app a) := (GrMod.eval 𝒜 _ a).map_epi (L.K.homologyπ 0)
  choose s e using (ModuleCat.epi_iff_surjective ((L.K.homologyπ 0).app a ≫ L.π.app a)).1 inferInstance
  obtain ⟨φ, p⟩ := exists_desc (M := Z) (g := a) (ModuleCat.ofHom (Finsupp.linearCombination R id))
  choose ψ q using fun i => exists_desc (M := L.K.cycles 0) (g := a) (ModuleCat.ofHom (Finsupp.linearCombination R fun v => s ((f i).app a v)))
  refine ⟨_, φ, ψ, (ModuleCat.epi_iff_surjective _).2 fun v => ⟨_, (p a (.single v 1) ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩).trans (by simp)⟩,
    fun i => GrMod.hom_ext fun c => ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun v x => ?_)⟩
  refine (congrArg ((L.K.homologyπ 0 ≫ L.π).app c) (q i c v x)).trans (.trans ?_ (congrArg ((f i).app c) (p c v x)).symm)
  refine congr($((L.K.homologyπ 0 ≫ L.π).comm a c x) _).trans (.trans (congrArg (M.act a c x) ?_) congr($((f i).comm a c x) _).symm)
  exact (Finsupp.apply_linearCombination R ((L.K.homologyπ 0 ≫ L.π).app a).hom _ v).trans
    (.trans congr(Finsupp.linearCombination R $(funext fun v => e ((f i).app a v)) v) (Finsupp.apply_linearCombination R ((f i).app a).hom id v).symm)

variable [Module ℝ G] [Algebra ℚ R] {A : Rich 𝔸}

theorem Seed.isSeed (s : Seed M a b g η) (L : Rounding 𝔸 Δ M) (n : b - a ∈ A.nef) (ma : a ∈ Δ) (mb : b ∈ Δ) (ma' : a + g ∈ Δ) (mb' : b + g ∈ Δ) :
    ∃ (P : _) (u : _ → (P ⟶ (L.cx ⊞ L.cx).obj)), IsSeed u s.z a b g (.ofReal η) := by
  obtain ⟨V, φ, ψ, epi, e⟩ := L.exists_lift ma fun i : _ × Bool => s.γ i.1 ≫ s.u i.2
  have row {c} (l : c - a ∈ A.nef) (m : c ∈ Δ) : ∃ α : (Row 𝔸 R c 0).obj ((𝔸.of R).obj (free 𝒜 V a)) ≅ (toQuot R).obj ((free 𝒜 V a).obj c), ∀ i j,
      (Row 𝔸 R c 0).map ((𝔸.Q R).map (ofCycles (ψ (i, j)))) =
        α.hom ≫ (toQuot R).map (φ.app c) ≫ (toQuot R).map ((s.γ i).app c) ≫ (toQuot R).map ((s.u j).app c) ≫ (L.rowIso m).hom := by
    have := isIso_toRows (Resolve.good_cover V l) 0
    refine ⟨(asIso (((toRows 𝔸 R 0).app _).app c)).symm ≪≫ (GrMod.eval 𝒜 _ c ⋙ toQuot R).mapIso (HomologicalComplex.singleObjHomologySelfIso ..), fun i j => ?_⟩
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.eq_inv_comp]
    refine (GrMod.congr_app ((toRows 𝔸 R 0).naturality (ofCycles (ψ (i, j)))) c).symm.trans ?_
    change (toQuot R).map ((HomologicalComplex.homologyMap (ofCycles (ψ (i, j))) 0).app c) ≫ _ = (toQuot R).map _ ≫ _
    rw [← L.π_rowIso m, Rate.Roof.homologyMap_ofCycles]
    simp only [← Functor.map_comp_assoc]
    exact congr((toQuot R).map (((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (free 𝒜 V a)).hom ≫ $(e (i, j))).app c) ≫ _)
  let ι (j : Bool) := (cond j biprod.inl biprod.inr : L.cx ⟶ L.cx ⊞ L.cx).hom
  let π (j : Bool) := (cond j biprod.fst biprod.snd : L.cx ⊞ L.cx ⟶ L.cx).hom
  let u l := ∑ j, (𝔸.Q R).map (ofCycles (ψ (l, j))) ≫ ι j
  have part l j : u l ≫ π j = (𝔸.Q R).map (ofCycles (ψ (l, j))) := by
    cases j <;> simp only [u, ι, π, Fintype.sum_bool, cond, Preadditive.add_comp, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom] <;> simp
  obtain ⟨⟨α, x⟩, β, y⟩ := And.intro (row (by simp) ma) (row n mb)
  refine ⟨_, u, ?_, ?_, s.first.imp fun l k => ?_, ?_⟩
  · grw [L.hl_cx_zero_eq_elen mb, ← s.graph, hrank_eq]
    refine le_of_eq_of_le (congrArg serreQuotientRank ?_) ((serreQuotientRank_comp_le (∑ l, (Row 𝔸 R b 0).map (biproduct.π _ l) ≫ β.hom ≫ (toQuot R).map (φ.app b) ≫ (toQuot R).map ((s.γ l).app b))
      (∑ j, (toQuot R).map ((s.u j).app b) ≫ (L.rowIso mb).hom ≫ (Row 𝔸 R b 0).map (ι j))).trans (serreQuotientRank_le_src _))
    rw [Preadditive.sum_comp]
    simp only [biproduct.desc_eq, u, Functor.map_sum, Functor.map_comp, y, Preadditive.comp_sum, Category.assoc]; rfl
  · grw [L.hl_cx_zero_eq_elen mb', ← s.pair, hrank_eq]
    refine le_of_eq_of_le (congrArg serreQuotientRank ?_) ((serreQuotientRank_comp_le (β.hom ≫ (toQuot R).map (φ.app b)) (∑ l, ∑ j, (toQuot R).map ((s.γ l).app b) ≫ (toQuot R).map ((s.u j).app b) ≫
      (L.rowIso mb).hom ≫ (Row 𝔸 R b 0).map (ι j) ≫ (Row 𝔸 R b 0).map (biproduct.ι (fun _ => (L.cx ⊞ L.cx).obj) l))).trans (serreQuotientRank_le_src _))
    simp only [biproduct.lift_eq, u, Functor.map_sum, Functor.map_comp, y, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  · change _ ≤ hrank (u l ≫ π true) a 0 + _
    rwa [L.hl_cx_zero_eq_elen ma, part, hrank_eq, x, serreQuotientRank_epi_comp, serreQuotientRank_epi_comp, ← Functor.map_comp_assoc, serreQuotientRank_comp_mono, serreQuotientRank_map]
  · obtain ⟨t, act⟩ := Rate.Roof.exists_row_twist (L.cx ⊞ L.cx).obj a g 0
    let p j := t.hom ≫ (Row 𝔸 R (a + g) 0).map (π j) ≫ (L.rowIso ma').inv
    have k j : (Row 𝔸 R a 0).map (∑ l, u l ≫ (L.cx ⊞ L.cx).obj.times (s.z l) g) ≫ p j =
        (α.hom ≫ (toQuot R).map (φ.app a)) ≫ (toQuot R).map (∑ l, (s.γ l ≫ s.u j).app a ≫ M.act a (a + g) (s.z l)) := by
      have c z : ((Rows 𝔸 R 0).obj _).act a (a + g) z ≫ (Row 𝔸 R (a + g) 0).map (π j) = (Row 𝔸 R a 0).map (π j) ≫ _ := ((Rows 𝔸 R 0).map (π j)).comm ..
      rw [Functor.map_sum, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Functor.map_comp, Category.assoc, ← Category.assoc _ t.hom, act, ← Category.assoc _ _ (L.rowIso ma').inv, c, Category.assoc, ← Functor.map_comp_assoc, part, x]
      simp only [Category.assoc]
      rw [← Category.assoc (L.rowIso ma).hom, L.rowIso_act ma ma', Category.assoc, Iso.hom_inv_id]; simp
    grw [L.hl_cx_zero_eq_elen ma', s.onto, ← serreQuotientRank_map, ← serreQuotientRank_epi_comp (α.hom ≫ (toQuot R).map (φ.app a)), hrank_eq]; gcongr
    refine le_of_eq_of_le (congrArg serreQuotientRank ?_) (serreQuotientRank_le_left _ (p true ≫ (toQuot R).map biprod.inl + p false ≫ (toQuot R).map biprod.inr))
    rw [Preadditive.comp_add, ← Category.assoc _ (p true), ← Category.assoc _ (p false), k, k, biprod.lift_eq]
    simp only [Functor.map_add, Functor.map_comp, Preadditive.comp_add, Category.assoc]

variable [NeZero r]

variable (r) in
def roofCostConstant : ℝ := partCostConstant r * ((r + 1) * (r + 3))

theorem roofCostConstant_pos : 0 < roofCostConstant r := mul_pos partCostConstant_pos (by positivity)

theorem IsSeed.exists_isRoof_of_isSeed {u : Fin k → (P ⟶ (X ⊞ X).obj)} {z} (s : IsSeed u z a b g (.ofReal η)) (pos : 0 < η) (am : IsAmple A h) (low : -a ∈ A.nef) (high : b - h ∈ A.nef)
    (reg : ∀ ⦃c⦄, Dom A ((r + 3) • (b - a)) (c - a) → ∀ j ≠ 0, X.obj.hl c j = 0 ∧ X.obj.hl (c + g) j = 0) : ∃ (O : _) (f : O ⟶ X ⊞ X), IsRoof h g (roofCostConstant r * η) f := by
  have x : IsWide A a b X.obj := fun _ d => ⟨cohomologyLength_ne_top₂ X.2 _ _, fun j n => (reg d j n).1⟩
  have n : IsWide A a b (X ⊞ X).obj := fun _ d => ⟨cohomologyLength_ne_top₂ (X ⊞ X).2 _ _, fun j n => by rw [hl_biprod_self, (reg d j n).1, mul_zero]⟩
  have t : IsWide A a b ((𝔸.twist R g).obj (X ⊞ X).obj) := fun _ d =>
    ⟨cohomologyLength_ne_top₂ ((tw 𝔸 R g).obj (X ⊞ X)).2 _ _, fun j n => by rw [cohomologyLength_twist₂, hl_biprod_self, (reg d j n).2, mul_zero]⟩
  have all : IsWide A a b (⨁ fun _ : Fin k => (X ⊞ X).obj) := fun _ d => by
    simp only [cohomologyLength_biproduct]; exact ⟨ENNReal.sum_ne_top.2 fun _ _ => (n d).1, fun j l => Finset.sum_eq_zero fun _ _ => (n d).2 j l⟩
  have fin := (all.row (c := b) (.refl (by convert add_mem (add_mem high am.nef) low using 1; abel))).1
  obtain ⟨T, v, f, e, hull, same⟩ := exists_hull A (biproduct.lift u) fin
  obtain ⟨O, v', f', e', hull', same'⟩ := exists_hull A (biproduct.desc fun l => f ≫ biproduct.π _ l) (cohomologyLength_ne_top₂ (X ⊞ X).2 b 0)
  have part l : v ≫ f ≫ biproduct.π _ l = u l := by rw [reassoc_of% e, biproduct.lift_π]
  have part' l : biproduct.ι (fun _ => T) l ≫ v' ≫ f' = f ≫ biproduct.π _ l := by rw [e', biproduct.ι_desc]
  have small : hrank f' b 0 ≤ hrank (biproduct.desc u) b 0 := by
    have z l : hrank (f ≫ biproduct.π _ l ≫ toCone (biproduct.desc u)) b 0 ≤ 0 := ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top fin (hrank_le_tgt (v ≫ f) b 0)) <|
      (hrank_add_hrank_le (by rw [reassoc_of% part, ← biproduct.ι_desc_assoc (f := fun _ => P) u, (tri_cone _).zero, comp_zero]) b 0).trans (by rw [e, same, add_zero])
    grw [same', hrank_le_comp_add (tri_cone (biproduct.desc u)) (biproduct.desc fun l => f ≫ biproduct.π _ l), biproduct.desc_eq (f := fun _ => T), Preadditive.sum_comp,
      hrank_sum_le, Finset.sum_nonpos fun l _ => by grw [Category.assoc, hrank_comp_le_right, Category.assoc, z], zero_add]
  have ends {y : ℝ} (m : y ∈ Set.Icc (0 : ℝ) 1) : y • h - a ∈ A.nef ∧ b - y • h ∈ A.nef :=
    ⟨sub_eq_add_neg (y • h) a ▸ add_mem (A.nef.smul_mem m.1 am.nef) low, by convert add_mem high (A.nef.smul_mem (sub_nonneg.2 m.2) am.nef) using 1; module⟩
  obtain ⟨F, j, lift, near⟩ := hasParts (Y := (cond · O T)) (X := (cond · X ((tw 𝔸 R g).obj (X ⊞ X))))
    (Bool.rec (f ≫ biproduct.desc fun l => (X ⊞ X).obj.times (z l) g) (f' ≫ (biprod.fst : X ⊞ X ⟶ X).hom)) am (η := (r + 1) * (r + 3) * η) (by positivity) fun i y m => by
      rw [show ENNReal.ofReal ((r + 1) * (r + 3) * η) = (r + 1) * (r + 3) * .ofReal η by rw [ENNReal.ofReal_mul' pos.le]; norm_cast]
      cases i
      · exact hull.near _ all t (((cohomologyLength_twist₂ ..).trans (hl_biprod_self ..)).trans_le (by grw [s.onto, ← biproduct.lift_desc, ← e, Category.assoc, hrank_comp_le_right v]; rfl))
          (same.trans_le (s.pair.trans (add_le_add ((cohomologyLength_twist₂ ..).trans (hl_biprod_self ..)).ge le_rfl))) (ends m).1 (ends m).2
      · obtain ⟨l, q⟩ := s.first
        exact hull'.near _ n x (q.trans <| by rw [← part, ← part']; simp only [Category.assoc]; grw [hrank_comp_le_right v, hrank_comp_le_right (biproduct.ι _ l), hrank_comp_le_right v'])
          (small.trans s.graph) (ends m).1 (ends m).2
  choose γ q using fun l => lift false true (j false ≫ biproduct.ι (fun _ => T) l ≫ v')
  rw [roofCostConstant, mul_assoc]
  refine ⟨F true, ⟨j true ≫ f'⟩, near true _ (Category.assoc ..), F false, k, (⟨γ ·⟩), z, near false _ (((isFin _).ι.map_sum ..).trans ?_)⟩
  change ∑ l, γ l ≫ (j true ≫ f') ≫ (X ⊞ X).obj.times (z l) g = j false ≫ f ≫ biproduct.desc _
  simp only [biproduct.desc_eq, Preadditive.comp_sum, Category.assoc]
  exact Finset.sum_congr rfl fun l _ => by rw [reassoc_of% q]; exact _ ≫= (reassoc_of% part') l _

theorem Seed.exists_isRoof_rounding (s : Seed M a b g η) (L : Rounding 𝔸 Δ M) (pos : 0 < η) (am : IsAmple A h) (low : -a ∈ A.nef) (high : b - h ∈ A.nef)
    (range : ∀ ⦃c⦄, Dom A ((r + 3) • (b - a)) (c - a) → c ∈ Δ ∧ c + g ∈ Δ) : ∃ (O : _) (f : O ⟶ L.cx ⊞ L.cx), IsRoof h g (roofCostConstant r * η) f := by
  have n : b - a ∈ A.nef := by convert add_mem (add_mem high am.nef) low using 1; abel
  have x := range (c := a) (Dom.zero (nsmul_mem n (r + 3))).congr
  have y := range (c := b) ((Dom.zero (nsmul_mem n (r + 2))).add (.refl n)).congr
  obtain ⟨P, u, k⟩ := s.isSeed L n x.1 y.1 x.2 y.2
  exact k.exists_isRoof_of_isSeed pos am low high fun _ d _ l => ⟨L.hl_cx_eq_zero_of_ne (range d).1 l, L.hl_cx_eq_zero_of_ne (range d).2 l⟩

end FormsAsCovers.Summit.Transport
