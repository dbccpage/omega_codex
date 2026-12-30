import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.RegularisingSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.GenericMatrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Descent GenericFibreTheory.Rational FormsAsCovers.Rate.Fast
open FormsAsCovers.Rate (Moves Commutes Swap isTri_operation)
open CochainComplex (mappingCone)
open Hall.Angles.Regular (pow)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {α β : Type} [Fintype α] [Fintype β] {K L : GradedComplex 𝒜 R} {X : 𝔸.Mod R} {a b g : G}

set_option quotPrecheck false in
local notation "𝓜" => GrMod 𝒜 (ModuleCat.{0} R)

@[reducible] def powers (α : Type) : 𝓜 ⥤ 𝓜 where
  obj M :=
    { obj a := .of R (α → M.obj a)
      act a b := .mk' (fun x => ModuleCat.ofHom ((M.act a b x).hom.compLeft α)) fun _ _ => by ext; simp
      act_of_ne m h := by ext; simp [M.act_of_ne m h]; rfl
      act_one _ := by ext; simp
      act_mul c y m h := by ext; simp [M.act_mul c y m h] }
  map f := ⟨fun a => ModuleCat.ofHom ((f.app a).hom.compLeft α), fun a b x => by ext v j; exact congr($(f.comm a b x) (v j))⟩

instance : (powers (𝒜 := 𝒜) (R := R) α).Additive := ⟨rfl⟩

open Classical in
variable (α K) in
def isSum : IsSum α K (((powers α).mapHomologicalComplex _).obj K) where
  ι i := ⟨fun n => ⟨fun a => ModuleCat.ofHom (.single R (fun _ => (K.X n).obj a) i), fun _ _ _ => by ext v; funext j; by_cases h : j = i <;> simp [h]⟩, fun _ _ _ =>
    GrMod.hom_ext fun _ => by ext v; funext j; by_cases h : j = i <;> simp [h]⟩
  π i := ⟨fun n => ⟨fun a => ModuleCat.ofHom (.proj (φ := fun _ => (K.X n).obj a) i), fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  total := HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun _ => by
    rw [sum_f_app]; exact ModuleCat.hom_ext (LinearMap.ext fun v => by rw [ModuleCat.hom_sum, LinearMap.sum_apply]; exact univ_sum_single v)
  same _ := HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun _ => by ext; simp
  ne n := HomologicalComplex.hom_ext _ _ fun _ => GrMod.hom_ext fun _ => by ext; simp [n]

theorem IsSum.saturated (s : IsSum α K L) (h : 𝔸.Saturated K a) : 𝔸.Saturated L a := fun j => by
  have := h j
  refine ⟨∑ i, (𝔸.ComplexHypercohomology R a j).map (s.π i) ≫ inv ((𝔸.toH R a j).app _) ≫ (PartCohomology 𝒜 R a j).map (s.ι i), ?_, ?_⟩
  · simp only [Preadditive.comp_sum, ← NatTrans.naturality_assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_sum, s.total, CategoryTheory.Functor.map_id]
  · simp only [Preadditive.sum_comp, Category.assoc, NatTrans.naturality, IsIso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_sum, s.total, CategoryTheory.Functor.map_id]

def matHom {M N : 𝓜} (f : β → α → (M ⟶ N)) : (powers α).obj M ⟶ (powers β).obj N := ⟨fun a => ModuleCat.ofHom (blk fun j i => ((f j i).app a).hom), fun a b x =>
  ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun j => by simp; exact sum_congr rfl fun i _ => congr($((f j i).comm a b x) (v i))⟩

theorem matHom_comm {M N M' N' : 𝓜} {f : β → α → (M ⟶ N)} {f' : β → α → (M' ⟶ N')} {u v} (h : ∀ j i, u ≫ f' j i = f j i ≫ v) :
    (powers α).map u ≫ matHom f' = matHom f ≫ (powers β).map v := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j =>
  by simp [matHom]; exact sum_congr rfl fun i _ => congr($(h j i).app a (x i))

theorem isSum_matHom {n} (f : β → α → (K.X n ⟶ L.X n)) (i j) : ((isSum α K).ι i).f n ≫ matHom f ≫ ((isSum β L).π j).f n = f j i := GrMod.hom_ext fun a => by
  ext v; simp [isSum, matHom]; rw [Fintype.sum_eq_single i] <;> simp +contextual

variable (M : Moves 𝒜 .univ)

variable (𝔸 R) in
abbrev copies (n : ℕ) (b : G) : 𝓜 ⥤ 𝓜 := M.res 𝔸 R b ⋙ powers (Fin n)

instance (n) : Derives 𝔸 𝔸 (copies 𝔸 R M n b) := (derives_iff ..).2 fun K z => (IsZero.iff_id_eq_zero _).2 <|
  ((isSum (Fin n) (((M.res 𝔸 R b).mapHomologicalComplex _).obj K)).map (𝔸.Q R)).total.symm.trans <| sum_eq_zero fun _ _ =>
    (_ ≫= ((derives_iff 𝔸 𝔸 (M.res 𝔸 R b)).1 inferInstance K z).eq_of_src _ 0).trans comp_zero

theorem nonempty_copies (n b) (X : 𝔸.Mod R) : Nonempty ((pow ((M.on b).obj X) n).obj ≅ (derive 𝔸 𝔸 (copies 𝔸 R M n b)).obj X.obj) :=
  let ⟨_, _, t, c⟩ := (HasCopies.self (O := (M.on b).obj X)).pow n
  ⟨((t.map (isFin _).ι).left ((model 𝔸 𝔸 (M.res 𝔸 R b)).on X.obj.complexIso)).iso ((isSum (Fin n) _).map (𝔸.Q R)) (Fintype.equivOfCardEq (by simp [c])) ≪≫
    ((model 𝔸 𝔸 (copies 𝔸 R M n b)).on X.obj.complexIso).symm⟩

instance (n) : KeepsFin (derive 𝔸 𝔸 (copies 𝔸 R M n b)) := ⟨fun {X} h => isFin.of_iso (pow ((M.on b).obj ⟨X, h⟩) n).2 (nonempty_copies M n b _).some⟩

structure Factor extends Step G where
  x : Fin b → Fin a → {s : B // ∀ x, Commute s (M.map x)}

namespace Factor
variable {M} (f : Factor M)

variable (𝔸 R) in
def nat : copies 𝔸 R M f.a 0 ⟶ copies 𝔸 R M f.b f.g :=
  ⟨fun N => matHom fun j i => (M.act 𝔸 R f.g (f.x j i)).app N, fun _ _ u => matHom_comm fun _ _ => NatTrans.naturality _ u⟩

def map (X : 𝔸.Mod R) : (FinPart.map (derive 𝔸 𝔸 (copies 𝔸 R M f.a 0))).obj X ⟶ (FinPart.map (derive 𝔸 𝔸 (copies 𝔸 R M f.b f.g))).obj X :=
  ObjectProperty.homMk ((deriveMap 𝔸 𝔸 (f.nat 𝔸 R)).app X.obj)

def on (X : 𝔸.Mod R) : 𝔸.Mod R := cone (f.map X)

def iso (e : X.obj ≅ (𝔸.Q R).obj K) : (f.on X).obj ≅ (𝔸.Q R).obj ((naturalConeFunctor (f.nat 𝔸 R)).obj K) := (coneObj _).symm ≪≫ Operation.coneIso (f.nat 𝔸 R) e

theorem isExt (X : 𝔸.Mod R) : IsExt (pow ((M.on 0).obj X) f.a) (pow ((M.on f.g).obj X) f.b) (f.on X) :=
  (ext_cone (f.map X)).of_iso (ObjectProperty.isoMk _ (nonempty_copies ..).some.symm) (ObjectProperty.isoMk _ (nonempty_copies ..).some.symm) (.refl _)

theorem models (m : Models 𝔸 K X) : Models 𝔸 ((naturalConeFunctor (f.nat 𝔸 R)).obj K) (f.on X) := ⟨m.iso.map f.iso, fun a =>
  have k n b := (isSum (Fin n) _).saturated (a := a) (((M.hom 𝔸).saturated_res_iff (K := (twistComplex 𝒜 R b).obj K)).2 (saturated_twist.2 (m.2 _)))
  saturated_mapping _ (k _ 0) (k _ f.g)⟩

variable (𝔸 R) in
def swap (a : G) : Swap (f.nat 𝔸 R) (GrMod.twistF 𝒜 _ a) := ⟨Functor.isoWhiskerRight (M.swap 0 a) (powers _), Functor.isoWhiskerRight (M.swap f.g a) (powers _),
  fun N => (matHom_comm fun j i => ((M.swapAct (𝔸 := 𝔸) f.g (f.x j i) a).comm N).symm).symm⟩

theorem swap_mul (K) (x : Subring.center B) (m : x.1 ∈ 𝒜 (b - a)) : ((twistMultiplication 𝒜 _ x a b).mapHomologicalComplex _).app ((naturalConeFunctor (f.nat 𝔸 R)).obj K) ≫ ((f.swap 𝔸 R b).iso K).hom =
    ((f.swap 𝔸 R a).iso K).hom ≫ (naturalConeFunctor (f.nat 𝔸 R)).map (((twistMultiplication 𝒜 _ x a b).mapHomologicalComplex _).app K) :=
  Swap.natural _ _ _ (fun N => congrArg (powers _).map (M.swap_mul (𝔸 := 𝔸) 0 x m N)) (fun N => congrArg (powers _).map (M.swap_mul (𝔸 := 𝔸) f.g x m N)) K

theorem commutes : Commutes (f.on (𝔸 := 𝔸) (R := R)) :=
  .of (naturalConeFunctor (f.nat 𝔸 R)) f.iso (fun u => isTri_operation (.cone 𝔸 _) (𝔸.isTri_cone u)) (fun K a => (f.swap 𝔸 R a).iso K) fun K _ _ => f.swap_mul K
end Factor

def rowIso (K : GradedComplex 𝒜 R) (a j) : (PartCohomology 𝒜 R a j).obj K ≅ (K.homology j).obj a := (K.sc j).mapHomologyIso (GrMod.eval 𝒜 _ a)

theorem elength_homology_cone (f : K ⟶ L) (j a) : elen (((mappingCone f).homology j).obj a) + erank ((PartCohomology 𝒜 R a j).map f) + erank ((PartCohomology 𝒜 R a (j + 1)).map f) =
    elen ((PartCohomology 𝒜 R a j).obj L) + elen ((PartCohomology 𝒜 R a (j + 1)).obj K) := by
  have t := HomotopyCategory.mappingCone_triangleh_distinguished f
  have shuffle (a b c d : ENNReal) : a + b + c + d = c + a + (b + d) := by ring
  have e j : PartCohomology 𝒜 R a j ≅ (HomotopyCategory.quotient _ _ ⋙ naive 𝒜 R j) ⋙ GrMod.eval 𝒜 _ a :=
    Serre.homologyIso (GrMod.eval 𝒜 _ a) j ≪≫ Functor.isoWhiskerRight (HomotopyCategory.homologyFunctorFactors _ (.up ℤ) j).symm _
  rw [← NatIso.naturality_2 (e j) f, ← NatIso.naturality_2 (e (j + 1)) f, imageLength_epi_comp, imageLength_comp_mono, imageLength_epi_comp, imageLength_comp_mono, objectLength_congr ((e j).app L),
    objectLength_congr ((e (j + 1)).app K), ← elen_naive_eq_elen_homology]
  refine (congrArg (· + _ + _) (elen_eq_erank_add_of_exact ((naive 𝒜 R 0).homologySequence_exact₃ _ t j _ rfl) a)).trans (.trans ?_
    (congrArg₂ _ (elen_eq_erank_add_of_exact ((naive 𝒜 R 0).homologySequence_exact₂ _ t j) a) (elen_eq_erank_add_of_exact ((naive 𝒜 R 0).homologySequence_exact₁ _ t j _ rfl) a)).symm)
  exact shuffle _ _ _ _

variable [Gauged R]
local notation "ℓ" => Gauged.gauge (R := R)

def IsSum.equiv {V A : ModuleCat.{0} R} (s : IsSum α V A) : (α → V) ≃ₗ[R] A := .ofLinearMap (∑ i, (s.ι i).hom ∘ₗ .proj i) (.pi (s.π · |>.hom))
  (LinearMap.ext fun v => by simpa [ModuleCat.hom_sum] using congr($(s.total).hom v)) <| LinearMap.ext fun v => funext fun j => by
    simpa using! (Fintype.sum_eq_single j fun i n => congr($(s.ne n) (v i))).trans congr($(s.same j) (v j))

theorem IsSum.elength_eq_card_mul_of_isSum {V A : ModuleCat.{0} R} (s : IsSum α V A) : elen A = Fintype.card α * elen V := by
  rw [Gauged.eq, Gauged.eq, ← QuaternionForms.Gauge.congr _ s.equiv, ← gauge_pi, Submodule.pi_top]

theorem len_mapping {K₀ K₁ A A' : GradedComplex 𝒜 R} (fin : ∀ j, HasRows (K.homology j)) (f : A ⟶ A') (s : IsSum α K₀ A) (t : IsSum β K₁ A') (x : β → α → B)
    (e₀ : ∀ j, (PartCohomology 𝒜 R a j).obj K₀ ≅ (PartCohomology 𝒜 R (a + 0) j).obj K) (e₁ : ∀ j, (PartCohomology 𝒜 R a j).obj K₁ ≅ (PartCohomology 𝒜 R (a + g) j).obj K)
    (h : ∀ j k i, (PartCohomology 𝒜 R a j).map (s.ι i ≫ f ≫ t.π k) ≫ (e₁ j).hom =
      (e₀ j).hom ≫ HomologicalComplex.homologyMap (((Language.Thick.actNat 𝒜 R (a + 0) (a + g) (x k i)).mapHomologicalComplex _).app K) j) (j) :
    (elen (((mappingCone f).homology j).obj a)).toReal = cokerOf (K.homology j) g x a + kerOf (K.homology (j + 1)) g x a := by
  have _i j := short (fin j)
  let s' j := ((s.map (PartCohomology 𝒜 R a j)).left (e₀ j)).left (rowIso K _ j); let t' j := ((t.map (PartCohomology 𝒜 R a j)).left (e₁ j)).left (rowIso K _ j)
  have rank j : erank ((PartCohomology 𝒜 R a j).map f) = ℓ (mat (K.homology j) (a + 0) (a + g) x).range ⊥ := by
    have e k i : (s' j).ι i ≫ (PartCohomology 𝒜 R a j).map f ≫ (t' j).π k = (K.homology j).act _ _ (x k i) := by
      replace h := h j k i =≫ (rowIso K _ j).hom
      simp only [Functor.map_comp, Category.assoc] at h
      simp only [s', t', IsSum.left_ι, IsSum.left_π, IsSum.map_ι, IsSum.map_π, Category.assoc]
      rw [h, Iso.inv_hom_id_assoc]
      exact (NatTrans.app_homology (Language.Thick.actNat 𝒜 R (a + 0) (a + g) (x k i)) (K.sc j)).symm
    rw [show mat (K.homology j) (a + 0) (a + g) x = (t' j).equiv.symm.toLinearMap ∘ₗ ((PartCohomology 𝒜 R a j).map f).hom ∘ₗ (s' j).equiv.toLinearMap from
      LinearMap.ext fun v => funext fun k => by simp [← e, IsSum.equiv], LinearMap.range_comp, LinearEquiv.range_comp, QuaternionForms.Gauge.map_bot, LinearEquiv.ker, Sub.erank_eq]
  have e := elength_homology_cone f j a
  rw [rank, rank, (t' j).elength_eq_card_mul_of_isSum, (s' _).elength_eq_card_mul_of_isSum, add_zero a] at e
  have p := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card β)) (fin j (a + g)); have q := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card α)) (fin (j + 1) a)
  obtain ⟨u, v⟩ := ENNReal.add_ne_top.1 (e.trans_ne (ENNReal.add_ne_top.2 ⟨p, q⟩))
  apply_fun ENNReal.toReal at e
  rw [ENNReal.toReal_add u v, ENNReal.toReal_add (ENNReal.add_ne_top.1 u).1 (ENNReal.add_ne_top.1 u).2, ENNReal.toReal_add p q, Gauged.eq ((K.homology _).obj _),
    Gauged.eq ((K.homology _).obj _)] at e
  have k := submoduleLength_range_add_ker ℓ (mat (K.homology (j + 1)) a (a + g) x)
  simp only [cokerOf, kerOf, co, length_top_pi_eq_card_mul] at k ⊢
  simp only [ln, ENNReal.toReal_mul, ENNReal.toReal_natCast] at k e ⊢
  linarith only [k, e]

open Language.Thick (coh len_coh)

theorem len_models (m : Models 𝔸 K X) (j a) : len ((coh j X).obj a) = (elen ((K.homology j).obj a)).toReal := by rw [m.elen_homology_eq_len_rows, ENNReal.toReal_ofReal (len_nonneg _)]; rfl

theorem Factor.len_on {M : Moves 𝒜 .univ} (f : Factor M) (m : Models 𝔸 K X) (j a) :
    len ((coh j (f.on X)).obj a) = cokerOf (K.homology j) f.g (f.x · ·) a + kerOf (K.homology (j + 1)) f.g (f.x · ·) a := by
  classical
  refine (len_models (f.models m) j a).trans (len_mapping (fun j => (m.rows j).1) _ (isSum _ (((M.res 𝔸 R 0).mapHomologicalComplex _).obj K))
    (isSum _ (((M.res 𝔸 R f.g).mapHomologicalComplex _).obj K)) _ (fun _ => .refl _) (fun _ => .refl _) (fun j k i => ?_) j)
  have e : (isSum _ _).ι i ≫ ((f.nat 𝔸 R).mapHomologicalComplex _).app K ≫ (isSum _ _).π k = ((M.act 𝔸 R f.g (f.x k i)).mapHomologicalComplex _).app K :=
    HomologicalComplex.hom_ext _ _ fun n => isSum_matHom (K := ((M.res 𝔸 R 0).mapHomologicalComplex _).obj K) (L := ((M.res 𝔸 R f.g).mapHomologicalComplex _).obj K)
      (fun j i => (M.act 𝔸 R f.g (f.x j i)).app (K.X n)) i k
  exact (Category.comp_id _).trans ((congrArg (PartCohomology 𝒜 R a j).map e).trans (Category.id_comp _).symm)

theorem exists_scalars {x : Arrow (Mat_ (GenericFibreTheory.Rational.Deg 𝒜))} (s : IsSum α (line 𝒜 0) x.left) (t : IsSum β (line 𝒜 g) x.right) :
    ∃ y : β → α → Subring.center B, (∀ k i, (y k i).1 ∈ 𝒜 g) ∧ ∀ {K} {X : 𝔸.Mod R}, Models 𝔸 K X → ∀ j a,
      len ((coh j (Ordinary.apply [x] X)).obj a) = cokerOf (K.homology j) g (y · ·) a + kerOf (K.homology (j + 1)) g (y · ·) a := by
  refine ⟨fun k i => ((s.ι i ≫ x.hom ≫ t.π k) ⟨⟩ ⟨⟩).1, fun k i => (congrArg (_ ∈ 𝒜 ·) (sub_zero g)).mp ((s.ι i ≫ x.hom ≫ t.π k) ⟨⟩ ⟨⟩).2, fun {K X} m j a => ?_⟩
  refine (len_models ⟨apply_model [x] m.1.some, saturated_apply [x] m.2⟩ j a).trans (len_mapping (fun j => (m.rows j).1) ((onComplex K).map x.hom)
    ((s.map (onComplex K)).left (onComplexIso K _)) ((t.map (onComplex K)).left (onComplexIso K _)) _ (fun _ => .refl _) (fun _ => .refl _) (fun j k i => ?_) j)
  refine (Category.comp_id _).trans (.trans (congrArg (PartCohomology 𝒜 R a j).map (.trans ?_ ((Iso.inv_comp_eq _).2 (onComplexIso_comm K ((s.ι i ≫ x.hom ≫ t.π k) ⟨⟩ ⟨⟩))))) (Category.id_comp _).symm)
  change _ = _ ≫ (onComplex K).map (s.ι i ≫ x.hom ≫ t.π k) ≫ _
  rw [(onComplex K).map_comp, (onComplex K).map_comp]; simp only [IsSum.left_ι, IsSum.left_π, Category.assoc]; rfl

end FormsAsCovers.Summit.Robustness.Exact
