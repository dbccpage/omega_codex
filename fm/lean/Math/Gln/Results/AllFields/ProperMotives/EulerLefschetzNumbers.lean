import Gln.Results.AllFields.ProperMotives.Steps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Resolution
import Gln.Results.Clauses.Schemes.Modifications.OpenInSmoothProjective
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyFunctoriality
import Gln.Results.Clauses.EtaleCohomology.Mixed.Filtrations
import Gln.Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import Gln.Results.Clauses.EtaleCohomology.Mixed.BaseChange
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.TraceAdditivity
import Gln.Results.Clauses.EtaleCohomology.Mixed.LongExactSequence
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.Excision
import Gln.Results.Clauses.EtaleCohomology.Mixed.ChangeOfCoefficients
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExcisionTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.Devissage

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function Filter EtaleCohomologyTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Mixed MainClauses.ArithmeticGeometry.Mixed.Tr

namespace MainClauses.ArithmeticGeometry.Complete

open Proper.Euler (Good IsLongExactSequenceOfTowers euler_iso)

namespace Lefschetz

theorem relLaws : St_Rels := rels subs (hrs subs) (longExactSequence_of_openClosedFunctorLaws subs (hrs subs)) extLaws (towerLimitLaws_holds filt)

theorem excision : ExcisionOverField := excisionOverField_of_steps baseChange_laws (chg subs (hrs subs)) relLaws (exc subs (hrs subs))

end Lefschetz

open Lefschetz in
theorem finiteness : St_Finiteness := by
  intro k X f _ U ℓ _
  have hf : IsSeparatedOfFiniteType f := ⟨inferInstance, inferInstance, inferInstance⟩
  have T := towerLimitLaws_holds filt Gal(CharactersWithLocalConditions.Qb/k) ℓ
  have R := relLaws k ℓ
  obtain ⟨⟨d, hd⟩, dev⟩ := devissage baseChange_laws (MainClauses.ArithmeticGeometry.SchemeModifications.modification' BlowUps.chow MainClauses.ArithmeticGeometry.Proper.resolution baseChange_laws) k f hf
  exact dev True (fun _ _ f U => ∃ χ, Good (relTower f U ℓ) χ)
    { bot := fun _ _ => ⟨_, .bot fun i _ => (hrs subs _).bot _ _ i rfl⟩
      mono := fun _ _ _ => id
      mid := fun f _ _ _ _ _ t ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mid T Proper.additive (Proper.Euler.isLES_relTower_of_isTriple R f t) h'⟩
      left := fun f _ _ _ _ _ t ⟨_, h'⟩ ⟨_, h⟩ => ⟨_, h.left T Proper.additive (Proper.Euler.isLES_relTower_of_isTriple R f t) h'⟩
      exc := fun f π V hf _ p e ⟨_, h⟩ => ⟨_, h.iso T fun i => ⟨_, R.pull π rfl V _ i le_rfl, excision k ℓ f π V hf.1 p e i⟩⟩
      base := fun Y _ j _ hj => ⟨_, (Proper.Euler.variety R Y).iso T fun i =>
        have := hj trivial
        have := (R.preimage (f := Y.g) j rfl ⊤).2.1.isIso_snd_of_isIso
        T.trans (T.symm ⟨_, R.pull j rfl ⊤ ⊤ i le_top, fun _ => Proper.Euler.pull_bijective (hrs subs _) _ _ i⟩) (R.top Y.g i).1⟩ }
    ⟨hf, fun _ => inferInstance⟩ d U ((topologicalKrullDim_subspace_le X U).trans hd)

namespace Lefschetz

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] {A B : Pair k}

theorem act_fst (A : Pair k) (g) : A.act g ≫ pullback.fst A.f _ = pullback.fst A.f _ ≫ (show A.X ⟶ A.X from A.e) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (gal_fst A.f g)).trans (bcMap_fst₂ _ A.comm))

theorem act_snd (A : Pair k) (g : Gal(CharactersWithLocalConditions.Qb/k)) : A.act g ≫ pullback.snd A.f _ = pullback.snd A.f _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (gal_snd g)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (bc_snd _ A.comm))))

theorem act_le {U} (h : A.Keeps U) (g) : A.act g ⁻¹ᵁ fibreOpen A.f U ≤ fibreOpen A.f U :=
  (congrArg (fun t : Mixed.fibre A.f ⟶ A.X => t ⁻¹ᵁ U) (act_fst A g)).le.trans fun _ hx => h hx

theorem act_comp_baseChangeMap {π : B.X ⟶ A.X} (h : B.IsMap A π) (g) : B.act g ≫ UnitarySimilitudeShimura.bcMap _ π h.1 = UnitarySimilitudeShimura.bcMap _ π h.1 ≫ A.act g := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, act_fst, bcMap_fst₂, ← Category.assoc, ← Category.assoc, act_fst, bcMap_fst₂, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) h.2
  · rw [Category.assoc, Category.assoc, act_snd, bc_snd, ← Category.assoc, bc_snd, act_snd]

theorem keeps {π : B.X ⟶ A.X} (h : B.IsMap A π) {U} (hU : A.Keeps U) : B.Keeps (π ⁻¹ᵁ U) :=
  (congrArg (fun t : B.X ⟶ A.X => t ⁻¹ᵁ U) h.2).le.trans fun _ hx => hU hx

theorem lawful {U} (h : A.Keeps U) (i) : (A.tower U ℓ i).Lawful where
  refl n x := (congrArg (RelativeEtaleCohomology₂.map _ · i x) (zn_r_refl n)).trans ((hrs subs _).map_id _ _ i x)
  trans r r' x := ((hrs subs _).map_comp _ _ _ i x).symm.trans (congrArg (RelativeEtaleCohomology₂.map _ · i x) (zn_r_comp r r'))
  act g _ _ r x := ((hrs subs _).pull_map (A.act g) _ _ (Zn.r r) i x (act_le h g)).symm

theorem hom (γ : Mixed.fibre B.f ⟶ Mixed.fibre A.f) (comm : ∀ g, B.act g ≫ γ = γ ≫ A.act g) {U V} (hU : A.Keeps U) (hV : B.Keeps V)
    (le : γ ⁻¹ᵁ fibreOpen A.f U ≤ fibreOpen B.f V) (i) :
    (A.tower U ℓ i).IsHom (B.tower V ℓ i) fun n => RelativeEtaleCohomology₂.pull γ (fibreOpen A.f U) (fibreOpen B.f V) (Zn ℓ n) i where
  left := lawful hU i
  right := lawful hV i
  red r x := ((hrs subs _).pull_map _ _ _ (Zn.r r) i x le).symm
  act g n x := ((hrs subs _).pull_comp _ _ _ _ _ _ i x (act_le hU g) le).symm.trans
    ((congrArg (RelativeEtaleCohomology₂.pull · _ _ (Zn ℓ n) i x) (comm g).symm).trans ((hrs subs _).pull_comp _ _ _ _ _ _ i x le (act_le hV g)))

theorem triple {X Z : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f' : Z ⟶ Spec (.of k)} {i : Z ⟶ X} (e : i ≫ f = f') {V' V W} (h : IsTriple i V' V W) :
    IsTriple (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) i e) (fibreOpen f V') (fibreOpen f V) (fibreOpen f' W) := by
  subst e
  exact Rel.triple f h

theorem bijective {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)} {f' : Y ⟶ Spec (.of k)} {π : Y ⟶ X} (e : π ≫ f = f') [IsProper f] {V} (p : IsRelProj f π)
    (h : IsIso (π ∣_ V)) (i n) : Bijective (relPull f ℓ π e V (π ⁻¹ᵁ V) i n) := by
  subst e
  exact excision k ℓ f π V ⟨inferInstance, inferInstance, inferInstance⟩ p h i n

theorem sequence {i : B.X ⟶ A.X} (h : B.IsMap A i) {V' V W} (t : IsTriple i V' V W) (hV' : A.Keeps V') (hV : A.Keeps V) :
    IsLongExactSequenceOfTowers (A.tower V' ℓ) (A.tower V ℓ) (B.tower W ℓ) := by
  have hW : B.Keeps W := t.2.2 ▸ keeps h hV
  obtain ⟨δ, hδ⟩ := longExactSequence_of_openClosedFunctorLaws subs (hrs subs) ℤ_[ℓ]
  obtain ⟨h₁, h₂, h₃⟩ := hδ _ _ _ _ (triple h.1 t)
  exact ⟨_, _, fun m n => δ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) i h.1) (fibreOpen A.f V') (fibreOpen A.f V) (fibreOpen B.f W) (Zn ℓ n) m,
    hom (𝟙 _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) hV' hV fun _ hx => (t.2.1.le hx).1,
    hom _ (act_comp_baseChangeMap h) hV hW (Rel.bcMap_preimage_fibreOpen_le i h.1 t.2.2.ge), fun _ => (h₁ _).1, fun m => ⟨⟨lawful hW _, lawful hV' _, fun r x => (h₂ (Zn.r r) m x).symm, fun g n x =>
      h₃ _ _ _ _ (triple h.1 t) (A.act g) (B.act g) (act_comp_baseChangeMap h g) (act_le hV g) (act_le hV' g) (Zn ℓ n) m x⟩, fun _ => (h₁ _).2 m⟩⟩

section

variable {G : Type}

def withAct (T : Tower G ℓ) (a : G → ∀ n, T.M n →ₗ[ℤ_[ℓ]] T.M n) : Tower G ℓ := ⟨T.M, T.red, a⟩

theorem withAct_lawful {T : Tower G ℓ} (h : T.Lawful) {a : G → ∀ n, T.M n →ₗ[ℤ_[ℓ]] T.M n}
    (ha : ∀ g n m (r : m ≤ n) x, T.red r (a g n x) = a g m (T.red r x)) : (withAct T a).Lawful := ⟨h.refl, h.trans, fun g _ _ => ha g _ _⟩

theorem withAct_good {T : ℕ → Tower G ℓ} {χ} (h : Good T χ) (a : ∀ i, G → ∀ n, (T i).M n →ₗ[ℤ_[ℓ]] (T i).M n) : ∃ ψ, Good (fun i => withAct (T i) (a i)) ψ :=
  ⟨_, h.finite, h.fg, h.zero, .of_forall fun _ _ => rfl⟩

theorem withAct_iso {T : Tower G ℓ} {a : G → ∀ n, T.M n →ₗ[ℤ_[ℓ]] T.M n} {V : ModuleCat.{0} ℚ_[ℓ]} {b : G → Module.End ℚ_[ℓ] V} (e : T.space.V ≃ₗ[ℚ_[ℓ]] V)
    (h : ∀ g x, e (T.spaceMap T (a g) x) = b g (e x)) : (withAct T a).space.Iso ⟨V, b⟩ := ⟨e, h⟩

end

variable (A ℓ) in
def absolute (i : ℕ) : Tower Gal(CharactersWithLocalConditions.Qb/k) ℓ := withAct (etaleCohomologyTower A.f ℓ i) fun g n => ConstantSheafCohomology.pull (A.act g) (Zn ℓ n) i

theorem tower_eq (A : Pair k) (U) :
    A.tower U ℓ = fun i => withAct (relTower A.f U ℓ i) fun g n => RelativeEtaleCohomology₂.pull (A.act g) (fibreOpen A.f U) (fibreOpen A.f U) (Zn ℓ n) i := rfl

theorem space_eq (A : Pair k) (i) : A.space ℓ i = ⟨(cohomology A.f ℓ i).V, fun g => (W ℓ).pull (A.act g) i⟩ := rfl

theorem forget (A : Pair k) (i) : (A.tower ⊤ ℓ i).IsHom (absolute ℓ A i) fun n => RelativeEtaleCohomology₂.forget (fibreOpen A.f ⊤) (Zn ℓ n) i where
  left := lawful le_top i
  right := withAct_lawful (etaleCohomologyTower_lawful ℓ i A.f) fun g _ _ h x => (ConstantSheafCohomology.pull_map (A.act g) (Zn.r h) i x).symm
  red r x := ((hrs subs _).forget_map _ (Zn.r r) i x).symm
  act g _ x := (hrs subs _).forget_pull _ _ _ _ i x (act_le le_top g)

theorem space (A : Pair k) (i) : (absolute ℓ A i).space.Iso (A.space ℓ i) := by
  rw [space_eq, absolute]
  exact withAct_iso (spaceEquiv ℓ i A.f) fun g x => spaceEquiv_pull ℓ i (A.act g) x

theorem good (A : Pair k) (U) : ∃ ψ, Good (A.tower U ℓ) ψ := by
  obtain ⟨_, h⟩ := finiteness k A.f A.proper U ℓ
  rw [tower_eq]
  exact withAct_good h _

theorem iso (A : Pair k) (i) : (A.tower ⊤ ℓ i).Iso (absolute ℓ A i) := ⟨_, forget A i, fun n => (hrs subs _).top (fibreOpen A.f ⊤) (Zn ℓ n) i rfl⟩

theorem top (A : Pair k) : Good (A.tower ⊤ ℓ) (Proper.euler (A.space ℓ)) :=
  (good A ⊤).elim fun _ h => ⟨h.finite, h.fg, h.zero, .of_forall fun n g =>
    (euler_iso (fun i => ((towerLimitLaws_holds filt _ ℓ).iso (iso A i)).1) n g).trans (euler_iso (space A) n g)⟩

variable (ℓ) in
def virtualLefschetzNumber (L : List ({B : Pair k // ∃ d, IsVariety d B.f} × ℤ)) (n : ℕ) (g : Gal(CharactersWithLocalConditions.Qb/k)) : ℚ_[ℓ] :=
  (L.map fun t => (t.2 : ℚ_[ℓ]) * Proper.euler (t.1.1.space ℓ) n g).sum

variable (L L' : List ({B : Pair k // ∃ d, IsVariety d B.f} × ℤ))

theorem virtualLefschetzNumber_append : virtualLefschetzNumber ℓ (L ++ L') = fun n g => virtualLefschetzNumber ℓ L n g + virtualLefschetzNumber ℓ L' n g := by
  funext n g
  rw [virtualLefschetzNumber, virtualLefschetzNumber, virtualLefschetzNumber, List.map_append, List.sum_append]

theorem virtualLefschetzNumber_append_neg : virtualLefschetzNumber ℓ (L ++ L'.map fun t => (t.1, -t.2)) = fun n g => virtualLefschetzNumber ℓ L n g - virtualLefschetzNumber ℓ L' n g := by
  rw [virtualLefschetzNumber_append]
  funext n g
  rw [sub_eq_add_neg, virtualLefschetzNumber, virtualLefschetzNumber, virtualLefschetzNumber, List.sum_neg, List.map_map, List.map_map]
  congr 3
  funext t
  simp only [comp_apply, Int.cast_neg, neg_mul]

theorem virt_singleton_eq_euler (B : {B : Pair k // ∃ d, IsVariety d B.f}) : virtualLefschetzNumber ℓ [(B, 1)] = Proper.euler (B.1.space ℓ) := by
  funext n g
  rw [virtualLefschetzNumber, List.map_singleton, List.sum_singleton, Int.cast_one, one_mul]

end Lefschetz

open Lefschetz in
theorem euler (free : St_Free) (periodic : St_Periodic) : St_Euler := by
  intro k A hA
  obtain ⟨L, h⟩ := periodic k (fun A U => ∃ L, ∀ (ℓ : ℕ) [Fact ℓ.Prime], Good (A.tower U ℓ) (virtualLefschetzNumber ℓ L))
    { free := fun A V h h' => ⟨[], fun ℓ _ => free k A V h h' ℓ⟩
      mid := fun _ _ _ _ _ _ m t hV' hV ⟨L, h⟩ ⟨L', h'⟩ =>
        ⟨_, fun ℓ _ => virtualLefschetzNumber_append (ℓ := ℓ) L L' ▸ (h ℓ).mid (towerLimitLaws_holds filt _ ℓ) Proper.additive (sequence m t hV' hV) (h' ℓ)⟩
      left := fun _ _ _ _ _ _ m t hV' hV ⟨L', h'⟩ ⟨L, h⟩ =>
        ⟨_, fun ℓ _ => virtualLefschetzNumber_append_neg (ℓ := ℓ) L L' ▸ (h ℓ).left (towerLimitLaws_holds filt _ ℓ) Proper.additive (sequence m t hV' hV) (h' ℓ)⟩
      exc := fun A _ π _ m p e hV ⟨L, h⟩ => ⟨L, fun ℓ _ => (h ℓ).iso (towerLimitLaws_holds filt _ ℓ) fun i =>
        have := A.proper
        ⟨_, hom _ (act_comp_baseChangeMap m) hV (keeps m hV) (Rel.bcMap_preimage_fibreOpen_le π m.1 le_rfl) i, bijective m.1 p e i⟩⟩
      base := fun A d hd => ⟨_, fun ℓ _ => virt_singleton_eq_euler (ℓ := ℓ) ⟨A, d, hd⟩ ▸ top A⟩ } A hA
  exact ⟨L, fun ℓ _ => ((h ℓ).eq.and (top A).eq).mono fun _ e g => (e.2 g).symm.trans (e.1 g)⟩

end MainClauses.ArithmeticGeometry.Complete
