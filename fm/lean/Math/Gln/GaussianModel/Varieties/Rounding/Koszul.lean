import Gln.GaussianModel.Varieties.Rounding.ToricRootRing
import Gln.GaussianModel.Varieties.Rounding.CohomologicalFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset
variable {r : ℕ} {R : Type} [Ring R] {A C : Type*} [Category A] [Preadditive A] [Category C] [Abelian C]

def central : Toric r →+* Subring.center (Toric r) := (RingHom.id _).codRestrict _ fun _ => Subring.mem_center_iff.2 fun _ => mul_comm ..

@[simps obj] abbrev strictLine (K : GradedComplex (roots r) R) : GrMod (roots r) (GradedComplex (roots r) R) where
  obj a := (twistComplex _ R a).obj K
  act a b := .mk' (fun x => ((twistMultiplication _ _ (central x) a b).mapHomologicalComplex _).app K) fun x y =>
    HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun _ => ((K.X n).act _ _).map_add x y
  act_of_ne h e := HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun _ => (K.X n).act_of_ne h (by grind)
  act_one _ := HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun _ => (K.X n).act_one _
  act_mul _ y h e := HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun _ => (K.X n).act_mul _ y h (by grind)

abbrev Piece (r p : ℕ) := {T : Finset (Fin (r + 1)) // #T + 1 = p}

theorem sum_piece {M : Type*} [AddCommMonoid M] {p} (f : Finset (Fin (r + 1)) → M) (h : ∀ T, #T + 1 ≠ p → f T = 0) : ∑ T : Piece r p, f T = ∑ T, f T :=
  Fintype.sum_of_injective _ Subtype.val_injective _ _ (by simpa) fun _ => rfl

abbrev coef (U T : Finset (Fin (r + 1))) : Toric r := Koszul.coef (toric r).x U T

theorem coef_zero {U T : Finset (Fin (r + 1))} (h : #U ≠ #T + 1) : coef U T = 0 := Koszul.coef_eq_zero _ h

theorem coef_mem {U T} : coef U T ∈ roots r 1 := sum_mem fun j _ => by split_ifs; exacts [zsmul_mem ((toric r).mem j) _, zero_mem _]

section
variable (N : GrMod (roots r) A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

abbrev block (a b : ℚ) (m : ι → κ → Toric r) : Mat A := ⟨fun _ => N.obj a, fun _ => N.obj b, fun i j => N.act a b (m i j)⟩
abbrev piece (a b : ℚ) (p : ℕ) : Mat A := block N a b fun (T : Piece r p) (U : Piece r (p + 1)) => coef U T
abbrev total (a : Finset (Fin (r + 1)) → ℚ) : Mat A := ⟨fun T => N.obj (a T), fun T => N.obj (a T), fun T U => N.act _ _ (coef U T)⟩

variable [HasFiniteBiproducts A] {a b c g : ℚ}

theorem block_comp {m : ι → κ → Toric r} (m' : κ → μ → Toric r) (h : ∀ i j, m i j ∈ roots r g) (e : g + a = b) :
    (block N a b m).hom ≫ (block N b c m').hom = (block N a c fun i k => ∑ j, m' j k * m i j).hom := by
  ext; simp [biproduct.lift_desc, N.act_mul _ _ (h _ _) e]

theorem d_single {S σ : Type} [CommRing S] [LinearOrder σ] [Fintype σ] [DecidableEq (Finset σ)] (x : σ → S) (T U) : Koszul.d x (Pi.single T 1) U = Koszul.coef x U T := by
  simp [Koszul.d_eq_sum, Pi.single_apply]

theorem coef_coef {S σ : Type} [CommRing S] [LinearOrder σ] [Fintype σ] (x : σ → S) (W T) : ∑ U, Koszul.coef x W U * Koszul.coef x U T = 0 := by
  simpa only [Koszul.d_eq_sum _ _ W, d_single] using! congrFun (Koszul.d_d x (Pi.single T (1 : S))) W

theorem piece_comp (e : 1 + a = b) (p) : (piece N a b p).hom ≫ (piece N b c (p + 1)).hom = 0 := by
  have z (T : Piece r p) (W : Piece r (p + 1 + 1)) : ∑ U : Piece r (p + 1), coef W.1 U * coef U T.1 = 0 := by
    rw [sum_piece (fun U => coef W.1 U * coef U T.1) fun U n => by rw [coef_zero (T := T.1) (by omega), mul_zero], coef_coef]
  rw [block_comp N _ (fun _ _ => coef_mem) e]; ext; simp [-map_sum, z]

theorem piece_split (F : A ⥤ C) [F.Additive] (j) (inv : ∀ a b, a + 1 = b → IsIso (F.map (N.act a b ((toric r).x j)))) (e : 1 + a = b) (e' : 1 + b = c) (p) :
    ∃ u v, F.map (piece N b c (p + 1)).hom ≫ u + v ≫ F.map (piece N a b p).hom = 𝟙 _ := by
  let x (a b p) := (block N a b fun T U : Piece r p => if T = U then (toric r).x j else 0).hom
  have mem (p) (T U : Piece r p) : (if T = U then (toric r).x j else 0) ∈ roots r 1 := by split_ifs; exacts [(toric r).mem j, zero_mem _]
  let k (T U : Finset (Fin (r + 1))) : Toric r := Koszul.contract j (Pi.single T 1) U
  have k0 (T U) : k T U ∈ roots r 0 := by
    simp only [k, Koszul.contract, Pi.single_apply]; split_ifs; exacts [zero_mem _, zsmul_mem (SetLike.one_mem_graded _) _, by simp]
  let h (a p) := (block N a a fun (T : Piece r (p + 1)) (U : Piece r p) => k T U).hom
  have iso {a b} (p) (e : 1 + a = b) : IsIso (F.map (x a b p)) := by
    have := inv a b (by linarith)
    rw [(Iso.inv_comp_eq _).1 (Mat.map_hom _ F), show (Mat.map _ F).hom = (biproduct.mapIso fun _ => asIso (F.map (N.act a b ((toric r).x j)))).hom by
      ext U T; by_cases h : T = U <;> simp [h, -toric_x]]
    infer_instance
  have comm : x a b p ≫ (piece N b c p).hom = (piece N a b p).hom ≫ x b c (p + 1) := by
    rw [block_comp N _ (mem p) e, block_comp N _ (fun _ _ => coef_mem) e]; ext; simp [mul_comm]
  have key : (piece N b c (p + 1)).hom ≫ h c (p + 1) + h b p ≫ (piece N b c p).hom = x b c (p + 1) := by
    rw [block_comp N _ (fun _ _ => coef_mem) e', block_comp N _ (fun _ _ => k0 _ _) (zero_add b)]
    ext W T
    simp only [x, Preadditive.add_comp, Preadditive.comp_add, biproduct.matrix_π, biproduct.ι_desc, ← map_add]
    have := Koszul.d_contract (toric r).x j (Pi.single T.1 (1 : Toric r)) W
    rw [sum_piece (fun U => k U W * coef U T) fun U n => mul_eq_zero_of_right _ (coef_zero (by grind)),
      sum_piece (fun U => coef W U * k T U) fun U n => mul_eq_zero_of_left (coef_zero (by grind)) _, add_comm (G := Toric r)]
    refine congrArg _ (.trans (congrArg₂ _ (Koszul.d_eq_sum (toric r).x (k T) W.1).symm ?_) (this.trans (by simp [Pi.single_apply, Subtype.ext_iff, eq_comm])))
    by_cases m : j ∈ W.1 <;> simp [k, Koszul.contract, m, d_single, Pi.single_apply]
  have := iso p e; have := iso (p + 1) e'
  refine ⟨F.map (h c (p + 1)) ≫ CategoryTheory.inv (F.map (x b c _)), F.map (h b p) ≫ CategoryTheory.inv (F.map (x a b _)), (cancel_mono (F.map (x b c _))).1 ?_⟩
  rw [Preadditive.add_comp, Category.assoc _ (F.map _), ← F.map_comp, ← comm]
  simpa using F.congr_map key

end

theorem sum_piece_le [SemiLength C] (N : GrMod (roots r) C) (a : ℕ → ℚ) (n) :
    ∑ p ∈ range n, rank (piece N (a p) (a (p + 1)) p).hom ≤ rank (total N fun T => a (#T + 1)).hom := by
  rw [sum_range, ← rank_biproduct_map]
  refine (congrArg rank ?_).trans_le (rank_comp_comp_le
    (biproduct.desc fun p => biproduct.desc fun T => N.act _ _ 1 ≫ biproduct.ι (fun T => N.obj (a (#T + 1))) T.1) _
    (biproduct.lift fun p => biproduct.lift fun T => biproduct.π (fun T => N.obj (a (#T + 1))) T.1 ≫ N.act _ _ 1))
  refine biproduct.hom_ext' _ _ fun p => biproduct.hom_ext' _ _ fun T => biproduct.hom_ext _ _ fun q => biproduct.hom_ext _ _ fun U => ?_
  obtain rfl | n := eq_or_ne p q
  · simp [act_comp_one N (congrArg a U.2), one_comp_act N (congrArg a T.2.symm)]
  · simp [n, show coef U.1 T.1 = 0 from coef_zero (by grind)]

def sumIso {A' E : Type*} [Category A'] [Preadditive A'] [Category E] [Preadditive E] [HasFiniteBiproducts A] [HasFiniteBiproducts A'] [HasFiniteBiproducts E]
    (F : A ⥤ E) (F' : A' ⥤ E) [F.Additive] [F'.Additive] (ι : Type) [Fintype ι] {X X'} (e : F.obj X ≅ F'.obj X') : F.obj (⨁ fun _ : ι => X) ≅ F'.obj (⨁ fun _ : ι => X') :=
  F.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ => e) ≪≫ (F'.mapBiproduct fun _ => X').symm

theorem sumIso_comm {A' E : Type*} [Category A'] [Preadditive A'] [Category E] [Preadditive E] [HasFiniteBiproducts A] [HasFiniteBiproducts A'] [HasFiniteBiproducts E]
    (F : A ⥤ E) (F' : A' ⥤ E) [F.Additive] [F'.Additive] {ι κ : Type} [Fintype ι] [Fintype κ] {X X' Y Y'} (a : F.obj X ≅ F'.obj X') (b : F.obj Y ≅ F'.obj Y')
    (f : ι → κ → (X ⟶ Y)) (f' : ι → κ → (X' ⟶ Y')) (h : ∀ i j, F'.map (f' i j) ≫ b.inv = a.inv ≫ F.map (f i j)) :
    (sumIso F F' ι a).inv ≫ F.map (biproduct.matrix f) ≫ (sumIso F F' κ b).hom = F'.map (biproduct.matrix f') := by
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  simp only [sumIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [← Iso.eq_inv_comp]; erw [Mat.map_hom ⟨_, _, f⟩ F, Mat.map_hom_assoc ⟨_, _, f'⟩ F', Iso.inv_hom_id_assoc]
  exact (reassoc_of% show biproduct.map (fun _ => a.inv) ≫ biproduct.matrix (fun i j => F.map (f i j)) =
    biproduct.matrix (fun i j => F'.map (f' i j)) ≫ biproduct.map fun _ => b.inv by ext; simp [h]) _

theorem cycles_epi {X Y Z : C} {d : X ⟶ Y} {d' : Y ⟶ Z} (z : d ≫ d' = 0) {E : Type*} [Category E] [Abelian E] (F : C ⥤ E) [F.Additive] [F.PreservesMonomorphisms] :
    (∃ u v, F.map d' ≫ u + v ≫ F.map d = 𝟙 _) → Epi (F.map (kernel.lift d' d z)) := fun ⟨u, v, e⟩ => by
  refine epi_of_epi_fac (f := F.map (kernel.ι _) ≫ v) (h := 𝟙 _) ((cancel_mono (F.map (kernel.ι _))).1 ?_)
  simpa [← F.map_comp, ← F.map_comp_assoc] using F.map (kernel.ι d') ≫= e

variable [BigLength R]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] (𝔸 : Axes 𝒜 r)

theorem short_cycles {X Y Z : C} {d : X ⟶ Y} {d' : Y ⟶ Z} (z : d ≫ d' = 0) (F : C ⥤ GrMod 𝒜 (ModuleCat.{0} R)) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (w)
    (h : ∀ j, letI F := F ⋙ Serre.q (nilp R (𝔸.x j)); ∃ u v, F.map d' ≫ u + v ≫ F.map d = 𝟙 _) : 𝔸.Short ((ShortComplex.mk (kernel.ι d) (kernel.lift d' d z) w).map F) := by
  have e := (ShortComplex.mk _ _ w).exact_of_f_is_kernel (isKernelOfComp (kernel.ι d') d (kernelIsKernel _) w (kernel.lift_ι ..))
  have k (j) : Epi ((Serre.q (nilp R (𝔸.x j))).map ((ShortComplex.mk _ _ w).map F).g) := cycles_epi z (F ⋙ Serre.q (nilp R (𝔸.x j))) (h j)
  have : Mono ((ShortComplex.mk _ _ w).map F).f := F.map_mono (kernel.ι d)
  replace e := e.map F
  generalize (ShortComplex.mk _ _ w).map F = S at *
  exact ⟨ObjectProperty.prop_of_isZero _ (isZero_kernel_of_mono _), ObjectProperty.prop_of_isZero _ (S.exact_iff_isZero_homology.1 e),
    negligible_of_torsion fun j => (ObjectProperty.SerreClassLocalization.epi_map_iff _ (nilp R (𝔸.x j)) S.g).1 (k j)⟩

theorem exists_cycles {K : ℕ → C} (d : ∀ p, K p ⟶ K (p + 1)) (z : ∀ p, d p ≫ d (p + 1) = 0) (F : ℤ → C ⥤ GrMod 𝒜 (ModuleCat.{0} R)) [∀ n, (F n).Additive]
    [∀ n, PreservesFiniteLimits (F n)] [∀ n, PreservesFiniteColimits (F n)] (h : ∀ p n j, letI F := F n ⋙ Serre.q (nilp R (𝔸.x j)); ∃ u v, F.map (d (p + 1)) ≫ u + v ≫ F.map (d p) = 𝟙 _) :
    ∃ (Z : ℕ → C) (i : ∀ p, Z p ⟶ K p) (q : ∀ p, K p ⟶ Z (p + 1)) (w : ∀ p, i p ≫ q p = 0), (∀ p, Mono (i p)) ∧ (∀ p, q p ≫ i _ = d p) ∧
      ∀ p n, 𝔸.Short ((ShortComplex.mk _ _ (w p)).map (F n)) :=
  ⟨_, fun p => kernel.ι (d p), fun p => kernel.lift _ _ (z p), fun _ => zero_of_comp_mono (kernel.ι _) (by simp), inferInstance, by simp, fun p n => short_cycles 𝔸 (z p) (F n) _ (h p n)⟩

theorem isTri_cycles {K : ℕ → GradedComplex 𝒜 R} (d : ∀ p, K p ⟶ K (p + 1)) (z : ∀ p, d p ≫ d (p + 1) = 0) (k : IsZero (K 0))
    (h : ∀ p n j, letI F := HomologicalComplex.eval _ (.up ℤ) n ⋙ Serre.q (nilp (𝒜 := 𝒜) R (𝔸.x j)); ∃ u v, F.map (d (p + 1)) ≫ u + v ≫ F.map (d p) = 𝟙 _)
    {X : ℕ → 𝔸.Mod R} (e : ∀ p, (𝔸.Q R).obj (K p) ≅ (X p).obj) : ∃ (Z : ℕ → 𝔸.Mod R) (i : ∀ p, Z p ⟶ X p) (q : ∀ p, X p ⟶ Z (p + 1)), (∀ p, IsTri (i p) (q p)) ∧
      (∀ p, (q p ≫ i (p + 1)).hom = (e p).inv ≫ (𝔸.Q R).map (d p) ≫ (e _).hom) ∧ ∀ p, IsZero (K p) → IsZero (Z p) := by
  obtain ⟨Z, i, q, w, _, fac, s⟩ := exists_cycles 𝔸 d z (HomologicalComplex.eval _ _) h
  have tri (p) : IsTri ((𝔸.Q R).map (i p)) ((𝔸.Q R).map (q p)) := 𝔸.isTri_Q_of_short (s p)
  have zero (p) (z : IsZero (K p)) := (𝔸.Q R).map_isZero (z.of_mono (i p))
  have fin (p : ℕ) : isFin _ ((𝔸.Q R).obj (Z p)) := p.rec (.of_isZero (zero 0 k)) fun p k => (tri p).isExt.fin₃ k (.of_iso (X p).2 (e p).symm)
  refine ⟨fun p => ⟨_, fin p⟩, fun p => ObjectProperty.homMk ((𝔸.Q R).map (i p) ≫ (e p).hom), fun p => ObjectProperty.homMk ((e p).inv ≫ (𝔸.Q R).map (q p)),
    fun p => FinPart.isTri_iff.2 ((tri p).of_iso (.refl _) (e p) (.refl _)), fun p => ?_, fun p z => FinPart.isZero_iff.2 (zero p z)⟩
  exact (Category.assoc ..).trans (_ ≫= ((𝔸.Q R).map_comp_assoc ..).symm.trans (by rw [fac]))

abbrev T (a : ℚ) : (toric r).Mod R ⥤ (toric r).Mod R := FinPart.map ((toric r).twist R a)

abbrev line (X : (toric r).Mod R) : GrMod (roots r) ((toric r).Mod R) where
  obj a := (T a).obj X
  act a b := .mk' (fun x => ObjectProperty.homMk (((toric r).mul R (central x) a b).app X.obj)) fun x y =>
    ObjectProperty.hom_ext _ ((Strict.mul X.obj.complexIso).eq ((Strict.mul _).add (.mul _)) (((strictLine X.obj.cx).act a b).map_add x y))
  act_of_ne h e := ObjectProperty.hom_ext _ ((Strict.mul X.obj.complexIso).eq .zero ((strictLine X.obj.cx).act_of_ne h e))
  act_one a := ObjectProperty.hom_ext _ ((Strict.mul X.obj.complexIso).eq (.id _) ((strictLine X.obj.cx).act_one a))
  act_mul c y h e := ObjectProperty.hom_ext _ ((Strict.mul X.obj.complexIso).eq ((Strict.mul _).comp (.mul _)) ((strictLine X.obj.cx).act_mul c y h e))

theorem line_natural {X Y : (toric r).Mod R} (f : X ⟶ Y) (a b x) : (T a).map f ≫ (line Y).act a b x = (line X).act a b x ≫ (T b).map f :=
  ObjectProperty.hom_ext _ (((toric r).mul R (central x) a b).naturality f.hom)

theorem exists_syzygies (X : (toric r).Mod R) (a : ℕ → ℚ) (h : ∀ p, 1 + a p = a (p + 1)) :
    ∃ (Z : ℕ → (toric r).Mod R) (i : ∀ p, Z p ⟶ ⨁ fun _ : Piece r p => (T (a p)).obj X) (q : ∀ p, _ ⟶ Z (p + 1)), (∀ p, IsTri (i p) (q p)) ∧
      (∀ p, q p ≫ i (p + 1) = (piece (line X) (a p) (a (p + 1)) p).hom) ∧ ∀ p, IsEmpty (Piece r p) → IsZero (Z p) := by
  obtain ⟨K, ⟨m⟩⟩ : ∃ K, Nonempty (X.obj ≅ ((toric r).Q R).obj K) := ⟨_, ⟨X.obj.complexIso⟩⟩
  have := Abelian.hasFiniteBiproducts (C := GradedComplex (roots r) R)
  let Q := (toric r).Q R
  have zero (p) (_ : IsEmpty (Piece r p)) : IsZero (⨁ fun _ : Piece r p => (strictLine K).obj (a p)) := (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ isEmptyElim)
  let e (p) := sumIso Q (isFin _).ι (Piece r p) (X := (strictLine K).obj (a p)) (X' := (T (a p)).obj X) ((Model.twist (a p)).on m).symm
  obtain ⟨Z, i, q, t, c, z⟩ := isTri_cycles (toric r) (fun p => (piece (strictLine K) (a p) (a (p + 1)) p).hom) (fun p => piece_comp _ (h p) p) (zero 0 ⟨by grind⟩)
    (fun p n j => piece_split (strictLine K) (HomologicalComplex.eval _ _ n ⋙ Serre.q (nilp R ((toric r).x j))) j
      (fun _ _ e => (Serre.isIso_q _ _).2 (isoModSerre_twistMultiplication (x := central ((toric r).x j)) ((toric r).mem j) e _)) (h p) (h _) p) e
  refine ⟨Z, i, q, t, fun p => ObjectProperty.hom_ext _ ((c p).trans ?_), fun p k => z p (zero p k)⟩
  exact sumIso_comm Q (isFin _).ι _ _ (piece (strictLine K) _ _ p).entry (piece (line X) _ _ p).entry fun _ _ => Strict.mul m

theorem koszul_le [SemiLength C] {H : (toric r).Mod R ⥤ C} [H.Additive] (h : Exact H) (X) {a : Finset (Fin (r + 1)) → ℚ} (n : ℚ) (ha : ∀ U, a U = n + #U) {e : ℝ} (e0 : 0 ≤ e)
    (small : ∀ U (j : ℤ), j ≠ 0 → |j| ≤ r + 3 → len (H.obj (((T (a U)).obj X)⟦j⟧)) ≤ e) :
    ∀ m : ∀ S U, (T (a S)).obj X ⟶ (T (a U)).obj X, (∀ S U, m S U = (line X).act _ _ (coef U S)) → (Mat.mk _ _ m).homology (ranks H) ≤ 2 ^ (r + 2) * (r + 3) ^ 2 * e := fun m hm => by
  obtain rfl := funext₂ hm
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℕ → ℚ, (∀ p, 1 + b p = b (p + 1)) ∧ a = fun U => b (#U + 1) := ⟨fun p => n + p - 1, by grind, by grind⟩
  obtain ⟨Z, i, q, t, c, z⟩ := exists_syzygies X b hb
  have card (U : Finset (Fin (r + 1))) : #U ≤ r + 1 := by simpa using U.card_le_univ
  have key := h.tower t (N := r + 3) (fun p l => z p ⟨fun U => by grind [card U.1]⟩) (e := 2 ^ (r + 1) * e) (by positivity) fun p j n l => by
    refine (len_congr ((shiftFunctor _ j ⋙ H).mapBiproduct _)).trans_le ((len_biproduct _).trans_le ((sum_le_card_nsmul _ _ e fun ⟨U, k⟩ _ => by subst k; exact small U j n l).trans ?_))
    rw [nsmul_eq_mul]; gcongr; exact mod_cast (Fintype.card_subtype_le _).trans (by simp)
  have l := sum_piece_le ((line X).map H) b (r + 3)
  have s : ∑ p ∈ range (r + 3), len (H.obj (⨁ fun _ : Piece r p => (T (b p)).obj X)) = ∑ U : Finset (Fin (r + 1)), len (H.obj ((T (b (#U + 1))).obj X)) := by
    rw [← sum_fiberwise_of_maps_to' (g := (#· + 1)) (t := range (r + 3)) (fun U _ => by grind [card U]) fun p => len (H.obj ((T (b p)).obj X))]
    exact sum_congr rfl fun p _ => (len_congr (H.mapBiproduct _)).trans (by simp [Fintype.card_subtype])
  simp only [sum_sub_distrib, ← mul_sum, c, Mat.rank_map, s] at key
  rw [Mat.homology_ranks, len_biproduct]
  exact ((sub_le_sub_left (mul_le_mul_of_nonneg_left l zero_le_two) _).trans key).trans_eq (by push_cast; ring)

end GaussianVarieties.Round
