import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.IteratedCone
import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Chart

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Function CochainComplex Variety Axes
open ObjectProperty (homMk)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  {ι : Type*} {τ : ι → CatCenter D} {X Y Z : D} {η : X ⟶ Y}

theorem Koszul.comp (k : Koszul τ η) (f : Y ⟶ Z) [IsIso f] : Koszul τ (η ≫ f) := by
  cases k with
  | iso => exact .iso _ inferInstance
  | cone i k t => rw [Category.assoc]; exact k.cone i (t.comp_iso f)

theorem Koszul.isZero (k : Koszul τ η) (z : IsZero X) : IsZero Y := by
  induction k with
  | iso e => exact z.of_iso (asIso e).symm
  | cone _ _ t z => exact t.isIso_left.1 (z.isIso z _)

end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G₀ B₀ σ₀ : Type} [AddCommGroup G₀] [DecidableEq G₀] [Ring B₀] [SetLike σ₀ B₀] [AddSubgroupClass σ₀ B₀] {𝒜₀ : G₀ → σ₀} [GradedRing 𝒜₀] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {𝔸₀ : Axes 𝒜₀ r} {R : Type} [Ring R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B] (β : 𝔸.Base X) {T : X.Params}
  {φ : Hom 𝔸 𝔸₀} {P K : GradedComplex 𝒜 R} {g : G}

theorem exists_untwist (M : GrMod 𝒜 (ModuleCat.{0} R)) (g : G) :
    ∃ θ : Tot (M.twist g) ≃ₗ[B] Tot M, ∀ a m, θ (Tot.of (M.twist g) a m) = Tot.of M (a + g) m := by
  obtain ⟨θ, h⟩ : ∃ θ : Tot (M.twist g) →ₗ[R] Tot M, ∀ a m, θ (Tot.of (M.twist g) a m) = Tot.of M (a + g) m :=
    ⟨Tot.desc (M.twist g) fun a => Tot.of M (a + g), fun _ => Tot.desc_of _ _⟩
  have part a t : Tot.of M _ (Tot.part M (a + g) (θ t)) = θ (Tot.of _ a (Tot.part _ a t)) := by
    induction t using Tot.induction with
    | add _ _ u v => simp only [map_add, u, v]
    | of b m => rw [Tot.of_part_of, h, Tot.of_part_of, apply_ite θ, h]; simp
  refine ⟨.ofBijective { θ with map_smul' x t := ?_ } ⟨(injective_iff_map_eq_zero θ).2 fun t z => tot_ext fun a => ?_, fun t => ?_⟩, h⟩
  · change θ _ = x • θ t
    induction t using Tot.induction with
    | add _ _ u v => simp [u, v]
    | of a m =>
      induction x using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add _ _ u v => simp only [add_smul, map_add, u, v]
      | homogeneous x => rw [Tot.smul_of _ x.2 rfl, h, h, Tot.smul_of M x.2 (add_assoc ..).symm]
  · exact (Tot.of_eq_zero M).1 ((h a (Tot.part _ a t)).symm.trans (by simp [← part, z]))
  · refine LinearMap.mem_range (f := θ).1 (t.induction ((add_right_surjective g).forall.2 fun a m => ⟨_, h a m⟩) fun _ _ => add_mem)

theorem multiplies {s : X.A} (m : algebraMap X.A B s ∈ 𝒜 g) (i : (twistComplex 𝒜 R g).obj P ≅ K) :
    Multiplies s (K₁ := P) (((toTwistF 𝒜 _ (toCentre B s) g).mapHomologicalComplex _).app P ≫ i.hom) := by
  choose θ h using fun n => exists_untwist (P.X n) g
  let e n : Tot (K.X n) ≃ₗ[X.A] Tot ((P.X n).twist g) := .ofBijective (lin X (i.inv.f n)) ⟨Tot.map_injective (i.inv.f n), Tot.map_surjective (i.inv.f n)⟩
  have d m n t : Tot.map (P.d m n) (θ m t) = θ n (Tot.map ((GrMod.twistF 𝒜 _ g).map (P.d m n)) t) := by
    induction t using Tot.induction with
    | add _ _ u v => simp only [map_add, u, v]
    | of a m => rw [h, Tot.map_of, Tot.map_of]; exact (h ..).symm
  have u n t : Tot.map (M := P.X n) (N := (P.X n).twist g) ((toTwistF 𝒜 _ (toCentre B s) g).app _) (θ n t) = s • t := by
    induction t using Tot.induction with
    | add _ _ u v => simp only [map_add, smul_add, u, v]
    | of a y => rw [h, Tot.map_of, ← algebraMap_smul B, Tot.smul_of _ m (add_comm g a)]; rfl
  refine ⟨fun n => e n ≪≫ₗ (θ n).restrictScalars X.A, fun m n t => (d ..).trans (congrArg (θ n) ?_), fun n t => ?_⟩
  · exact (Tot.map_map ..).trans (congr(Tot.map $(i.inv.comm m n) t).trans (Tot.map_map ..).symm)
  · refine (Tot.map_map _ (i.hom.f n) _).symm.trans ((congrArg _ (u n (e n t))).trans ((Tot.map_base_smul ..).trans (congrArg (s • ·) ?_)))
    exact (Tot.map_map (i.inv.f n) _ t).trans (by rw [← HomologicalComplex.comp_f, i.inv_hom_id]; simp)

variable [BigLength R]

theorem exists_cones (E : Chart R β T) (i : E.obj.obj ≅ (𝔸.Q R).obj P) (l : List T.τ) :
    ∃ (K : GradedComplex 𝒜 R) (η : P ⟶ K) (ρ : _) (F : Chart R β T) (f : E ⟶ F) (j : F.obj.obj ≅ (𝔸.Q R).obj K), Koszul (param R β T) f ∧
      f.hom.hom ≫ j.hom = i.hom ≫ (𝔸.Q R).map η ∧
      Resolution (.ofList (l.map T.eqn)) {x | (∀ v ∈ l, T.eqn v ∈ x.ideal) → ∀ n, RegularAt x.ideal.primeCompl (Tot (P.X n)) (l.map T.eqn)} η ρ := by
  induction l with
  | nil => exact ⟨P, 𝟙 _, fun _ => 𝟙 _, E, 𝟙 _, i, .iso _ inferInstance, by simp, by simp, by simp, by simp +contextual⟩
  | cons v l ih =>
    obtain ⟨K, η, ρ, F, f, j, k, e, h⟩ := ih
    obtain ⟨K₁, ⟨w⟩⟩ : ∃ K₁, Nonempty ((twistComplex 𝒜 R (β.deg (T.deg (T.block v)))).obj K₁ ≅ K) :=
      ⟨(twistComplex 𝒜 R _).obj K, ⟨(NatIso.mapHomologicalComplex (twistAddF 𝒜 _ _ _ 0 (neg_add_cancel _) ≪≫ twistZeroF 𝒜 _) _).app K⟩⟩
    let o : (𝔸.twist R _).obj ((𝔸.Q R).obj K₁) ≅ F.obj.obj := (𝔸.twistQ R _).app K₁ ≪≫ (𝔸.Q R).mapIso w ≪≫ j.symm
    obtain ⟨u, mul, hu⟩ : ∃ u : K₁ ⟶ K, Multiplies (T.eqn v) u ∧ (𝔸.Q R).map u = eqn β T v _ ≫ o.hom ≫ j.hom :=
      ⟨_, multiplies (β.mem (T.eqn_mem v)) w, ((𝔸.Q R).map_comp _ w.hom).trans <| by
        simp only [o, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]; exact (toTwist_Q_assoc ..).symm⟩
    clear_value o
    have : IsIso (lead β T (T.block v) ((𝔸.Q R).obj K₁)) := by
      rw [← isIso_iff_of_reflects_iso _ (𝔸.twist R (β.deg (T.deg (T.block v)))), ← mulBy_twist]; exact isIso_mulBy o.symm (F.property _)
    have t : IsTri ((param R β T v).app F).hom.hom (j.hom ≫ (𝔸.Q R).map (mappingCone.inr u)) :=
      (𝔸.isTri_cone u).of_iso (asIso (lead β T (T.block v) _) ≪≫ o) j.symm (.refl _) (by
        have a : eqn β T v _ ≫ lead β T (T.block v) _ = lead β T _ ((𝔸.Q R).obj K₁) ≫ eqn β T v _ := (comp_mulBy _).trans (by rw [← mulBy_twist])
        rw [hu, ← cancel_mono (lead β T (T.block v) F.obj.obj)]
        simp only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.trans_hom, asIso_hom, param_lead, comp_mulBy o.hom]
        exact (reassoc_of% a) _)
    let H : 𝔸.Mod R := ⟨_, t.isExt.fin₃ F.obj.property F.obj.property⟩
    have t' : IsTri (C := H) ((param R β T v).app F).hom (homMk _) := FinPart.isTri_iff.2 t
    let H' : Chart R β T := ⟨H, (chart R β T).ext_of_isTriangulatedClosed₃ _ t'.choose_spec F.property F.property⟩
    refine ⟨_, _, _, H', _, .refl _, k.cone v ((isTri_map_iff (chart R β T).ι (C := H') (g := homMk _)).1 t'), ?_,
      h.cone mul fun x m z => ?_⟩
    · rw [Functor.map_comp, ← Category.assoc i.hom, ← e, Category.assoc]; exact Category.comp_id _
    refine ⟨fun a n => (m (List.forall_mem_cons.2 ⟨z, a⟩) n).1, fun n t => ?_⟩
    by_cases! a : ∀ v ∈ l, T.eqn v ∈ x.ideal
    · exact (m (List.forall_mem_cons.2 ⟨z, a⟩) n).2 t
    · obtain ⟨v, m, a⟩ := a
      exact fun _ => ⟨_, a, Submodule.smul_mem_smul (Ideal.subset_span (List.mem_map_of_mem m)) trivial⟩

variable (R T φ) in
structure Reduction where
  regular : X.RegularSeq B (T.forms.map Variety.Form.val)
  zero (v) : φ.ring (algebraMap X.A B (T.eqn v)) = 0
  faithful : (φ.res R).FullyFaithful
  F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜₀ (ModuleCat.{0} R)
  [additive : F.Additive]
  q (M) : M ⟶ (φ.res R).obj (F.obj M)
  natural {M N} (f : M ⟶ N) : q M ≫ (φ.res R).map (F.map f) = f ≫ q N
  epi (M) : Epi (q M)
  ker (M t) : Tot.map (q M) t = 0 ↔ t ∈ T.ideal • (⊤ : Submodule X.A _)

attribute [instance] Reduction.additive

namespace Reduction
variable (H : Reduction R T φ)

abbrev cx : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜₀ R := H.F.mapHomologicalComplex _

def quot (P : GradedComplex 𝒜 R) : P ⟶ ((φ.res R).mapHomologicalComplex _).obj (H.cx.obj P) := ⟨fun _ => H.q _, fun _ _ _ => H.natural _⟩

instance : Epi (H.quot P) := HomologicalComplex.epi_of_epi_f _ fun _ => H.epi _

include H in
theorem eqn_push (v E) : eqn β T v ((φ.push R).obj E) = 0 := by
  have : 𝔸₀.toTwist R 0 (φ.deg (β.deg (T.deg (T.block v)))) = 0 := left_eq_add.1 (.trans (by rw [add_zero]) (toTwist_add (x := 0) (y := 0) ..))
  rw [eqn, mulBy, ← φ.push_toTwist (R := R) rfl (x := toCentre B _) (y := 0) (β.mem (T.eqn_mem v)) (H.zero v), this]; simp

include H in
theorem chart_push (E) : chart R β T ((FinPart.map (φ.push R)).obj E) :=
  isIso_lead β T fun v => ⟨1, _, 0, by simpa using β.mem (T.eqn_mem v), by rw [pow_one, comp_zero]; exact (H.eqn_push β v _).symm⟩

abbrev push : 𝔸₀.Mod R ⥤ Chart R β T := (chart R β T).lift _ (H.chart_push β)

variable (𝒜 R T) in
abbrev flat := regularOn 𝒜 R (X.zeros T.ideal) (Finset.univ.toList.reverse.map T.eqn)

omit [BigLength R] in
include H in
theorem enough : Enough (flat 𝒜 R T) := enough_regularOn fun x m => regularAt_of_isWeaklyRegular <| by
  simpa [Params.forms, comp_def] using H.regular x (by simpa [Ideal.span_le, Set.subset_def, Params.forms, Params.ideal] using m)

theorem exists_unit (p : ∀ n, flat 𝒜 R T (P.X n)) (E : Chart R β T) (i : E.obj.obj ≅ (𝔸.Q R).obj P) :
    ∃ (h : isFin _ ((𝔸₀.Q R).obj (H.cx.obj P))) (η : E ⟶ (H.push β).obj ⟨_, h⟩), Koszul (param R β T) η ∧
      η.hom.hom = i.hom ≫ (𝔸.Q R).map (H.quot P) ≫ (φ.localisationCompPushIso R).inv.app _ := by
  obtain ⟨K, η, ρ, F, f, j, k, e, h⟩ := exists_cones β E i Finset.univ.toList.reverse
  rw [show Ideal.ofList (Finset.univ.toList.reverse.map T.eqn) = T.ideal by simp [Ideal.ofList, Params.ideal, Set.range]] at h
  obtain ⟨ψ, w, _⟩ := Resolution.exists_isIso β ⟨h.1, h.2, fun x _ => h.3 x fun a n => p n x (Ideal.span_le.2 (Set.range_subset_iff.2 (by simpa using a)))⟩
    (H.quot P) fun _ => H.ker _
  let o : F.obj.obj ≅ (φ.push R).obj ((𝔸₀.Q R).obj (H.cx.obj P)) := j ≪≫ asIso ((𝔸.Q R).map ψ) ≪≫ ((φ.localisationCompPushIso R).app _).symm
  have fin : isFin _ ((𝔸₀.Q R).obj (H.cx.obj P)) := (φ.esize_push ..).symm.trans_lt (isFin.of_iso F.obj.property o)
  refine ⟨fin, _, k.comp (ObjectProperty.isoMk _ (ObjectProperty.isoMk _ o)).hom, ?_⟩
  rw [← w, Functor.map_comp_assoc, ← Category.assoc i.hom, ← e, Category.assoc]; rfl

include β in
theorem nonempty_iso (p : ∀ n, flat 𝒜 R T (P.X n)) (q : ∀ n, flat 𝒜 R T (K.X n)) (i : (𝔸.Q R).obj P ≅ (𝔸.Q R).obj K) :
    Nonempty ((𝔸₀.Q R).obj (H.cx.obj P) ≅ (𝔸₀.Q R).obj (H.cx.obj K)) := by
  have key {P K : GradedComplex 𝒜 R} (p : ∀ n, flat 𝒜 R T (P.X n)) (q : ∀ n, flat 𝒜 R T (K.X n)) (f : P ⟶ K) (i : IsIso ((𝔸.Q R).map f)) :
      IsIso ((𝔸₀.Q R).map (H.cx.map f)) := by
    obtain ⟨E, z⟩ := HasZeroObject.zero (C := Chart R β T)
    obtain ⟨_, _, k, -⟩ := H.exists_unit β (H.enough.summable.cone f p q) E (((Chart.ι R β T).map_isZero z).iso ((𝔸.isTri_cone f).isIso_left.1 i))
    exact (𝔸₀.isTri_cone _).isIso_left.2 <| (esize_eq_zero.1 ((φ.esize_push ..).symm.trans (esize_eq_zero.2 ((Chart.ι R β T).map_isZero (k.isZero z))))).of_iso
      ((𝔸₀.Q R).mapIso (mappingCone.mapHomologicalComplexIso f H.F).symm)
  obtain ⟨L, f, g, l, j, e⟩ := H.enough.exists_roof i.hom
  have := key l q f (e ▸ inferInstance)
  have := key l p g j
  exact ⟨(asIso ((𝔸₀.Q R).map (H.cx.map g))).symm ≪≫ asIso ((𝔸₀.Q R).map (H.cx.map f))⟩

theorem exists_isFibre : ∃ L, IsFibre (param R β T) (H.push β) L := by
  obtain ⟨L, iso⟩ : ∃ L : Chart R β T → 𝔸₀.Mod R, ∀ E {P : GradedComplex 𝒜 R}, (∀ n, flat 𝒜 R T (P.X n)) → ((𝔸.Q R).obj P ≅ E.obj.obj) →
      Nonempty ((𝔸₀.Q R).obj (H.cx.obj P) ≅ (L E).obj) := by
    choose P p i using fun E : Chart R β T => H.enough.exists_iso E.obj.obj
    exact ⟨fun E => ⟨_, (H.exists_unit β (p E) E (i E).some.symm).1⟩, fun E _ q j => H.nonempty_iso β q (p E) (j ≪≫ (i E).some.symm)⟩
  refine ⟨L, fun E v => ?_, fun z => ?_, fun {A C E} x => ?_, fun E => ?_, fun ⟨E, fin⟩ => ?_⟩
  · ext; exact zero_of_comp_mono _ ((param_lead v ((H.push β).obj E)).trans (H.eqn_push β v _))
  · exact FinPart.isZero_iff.2 (esize_eq_zero.1 ((φ.esize_push ..).symm.trans (esize_eq_zero.2 ((Chart.ι R β T).map_isZero z))))
  · obtain ⟨P, K, f, p, q, ⟨a, c, e⟩⟩ := H.enough.exists_cone (x.map (Chart.ι R β T))
    exact FinPart.isExt_iff.2 <| (𝔸₀.isTri_cone (H.cx.map f)).isExt.of_iso (iso A p a).some (iso C q c).some
      ((𝔸₀.Q R).mapIso (mappingCone.mapHomologicalComplexIso f H.F).symm ≪≫ (iso E (H.enough.summable.cone f p q) e).some)
  · obtain ⟨P, p, ⟨i⟩⟩ := H.enough.exists_iso E.obj.obj
    obtain ⟨h, η, k, -⟩ := H.exists_unit β p E i.symm
    exact ⟨_, k.comp ((H.push β).map (ObjectProperty.isoMk _ (iso E p i).some : ⟨_, h⟩ ≅ L E).hom)⟩
  obtain ⟨K, rfl⟩ := E.exists_Q
  obtain ⟨P, f, _, p, -⟩ := H.enough.out (((φ.res R).mapHomologicalComplex _).obj K)
  let i : (𝔸.Q R).obj P ≅ (φ.push R).obj ((𝔸₀.Q R).obj K) := asIso ((𝔸.Q R).map f) ≪≫ ((φ.localisationCompPushIso R).app K).symm
  obtain ⟨h, η, k, e⟩ := H.exists_unit β p ((H.push β).obj ⟨_, fin⟩) i.symm
  have j : ⟨_, h⟩ ≅ L ((H.push β).obj ⟨_, fin⟩) := ObjectProperty.isoMk _ (iso _ p i).some
  have kills M : T.ideal ≤ Module.annihilator X.A (Tot ((φ.res R).obj M)) := Ideal.span_le.2 <| Set.range_subset_iff.2 fun v =>
    Module.mem_annihilator.2 <| Tot.induction (fun a m => by
      rw [← algebraMap_smul B, Tot.smul_of _ (β.mem (T.eqn_mem v)) rfl, Tot.of_eq_zero]
      exact congr($(GrMod.restrict_act φ.deg φ.ring φ.mem M (by simpa using β.mem (T.eqn_mem v))) m).trans (by rw [H.zero, map_zero]; rfl))
      fun _ _ a b => by rw [smul_add, a, b, add_zero]
  have := H.faithful.full
  have := H.faithful.faithful
  obtain ⟨c, hc⟩ := ((φ.res R).mapHomologicalComplex _).map_surjective <| Abelian.epiDesc (H.quot P) f <| HomologicalComplex.hom_ext _ _ fun n =>
    Tot.map_ext fun t => by
      have z : Tot.map ((H.quot P).f n) (Tot.map ((kernel.ι (H.quot P)).f n) t) = 0 := by
        rw [Tot.map_map, ← HomologicalComplex.comp_f, kernel.condition]; simp
      simpa using Submodule.smul_le (P := ⊥).2 (fun a m t _ => Module.mem_annihilator.1 (kills _ m) t) (map_mem_smul (lin X (f.f n)) ((H.ker ..).1 z))
  refine ⟨_, j.inv ≫ homMk ((𝔸₀.Q R).map c), k.comp ((H.push β).map j.hom), ?_⟩
  rw [Category.assoc, ← Functor.map_comp, j.hom_inv_id_assoc]
  have n : (𝔸.Q R).map (((φ.res R).mapHomologicalComplex _).map c) ≫ _ = _ ≫ (φ.push R).map ((𝔸₀.Q R).map c) := (φ.localisationCompPushIso R).inv.naturality c
  ext
  refine (e =≫ (φ.push R).map ((𝔸₀.Q R).map c)).trans ((Category.assoc ..).trans (.trans (_ ≫= ?_) i.inv_hom_id))
  refine (Category.assoc ..).trans ((_ ≫= n.symm).trans ?_)
  rw [hc, ← Functor.map_comp_assoc, Abelian.comp_epiDesc]; rfl

end Reduction
end RamanujanBound.Pairing
