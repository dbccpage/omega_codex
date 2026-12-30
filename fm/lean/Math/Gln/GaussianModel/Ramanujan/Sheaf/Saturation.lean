import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules
import Gln.GaussianModel.Ramanujan.Sheaf.LinearFormulas

namespace RamanujanBound.GrMod
open CategoryTheory Limits Function Variety
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D] {E F H : X.Sheaf C}
  {Z : Set X.Point} {f : E ⟶ F} (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

def IsoNear (Z : Set X.Point) (f : E ⟶ F) : Prop := ∀ a, ∀ x ∈ Z, ∃ s : X.Form, s.val ∉ x.ideal ∧
  (∀ m ∈ E.el.deg a, f.el m = 0 → s.val • m = 0) ∧ ∀ n ∈ F.el.deg a, ∃ m, f.el m = s.val • n

theorem IsoNear.isoOn (h : IsoNear Z f) : X.IsoOn Z f.el.hom :=
  .mk (Mod.injOn_of_deg _ fun x hx a m hm e => let ⟨_, n, p, _⟩ := h a x hx; ⟨_, n, p m hm e⟩)
    (Mod.surjOn_of_deg _ fun x hx a m hm => let ⟨_, n, _, p⟩ := h a x hx; ⟨_, n, p m hm⟩)

theorem IsoNear.mono {Z' : Set X.Point} (h : IsoNear Z f) (l : Z' ⊆ Z) : IsoNear Z' f := fun a x m => h a x (l m)

theorem IsoNear.of_isIso (f : E ⟶ F) [i : IsIso f] : IsoNear Z f := fun a x _ =>
  have b := (isIso_iff_mod (FreydMitchellEmbedding C) f).1 i
  ⟨1, x.ideal.one_notMem, fun m _ e => by simpa using (map_eq_zero_iff _ b.1).1 e, fun n _ => b.2 _⟩

theorem IsoNear.comp {g : F ⟶ H} (h : IsoNear Z f) (h' : IsoNear Z g) : IsoNear Z (f ≫ g) := fun a x hx => by
  obtain ⟨s, n, i, o⟩ := h' a x hx
  obtain ⟨t, n', i', o'⟩ := h (s.deg + a) x hx
  refine ⟨t * s, x.isPrime.mul_notMem n' n, fun m hm e => (mul_smul ..).trans (i' _ (E.el.smul_mem s.mem hm) ?_), fun p hp => ?_⟩
  · simpa using i _ (f.el.map_mem hm) (by simpa using e)
  · obtain ⟨q, hq, e⟩ := Mod.exists_preimage g.el (H.el.smul_mem s.mem hp) (o p hp)
    exact (o' q hq).imp fun m e' => by simp [e', e, mul_smul]

section
variable {R : Type*} [Ring R] (U : C ⥤ ModuleCat.{0} R) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {A B W : C}

theorem kills_ker_iff (u : A ⟶ B) (v : A ⟶ W) : (∀ m, U.map u m = 0 → U.map v m = 0) ↔ U.map (kernel.ι u ≫ v) = 0 := by
  have a : Function.Exact (U.map (kernel.ι u)) (U.map u) := exact_map_elements U (ShortComplex.exact_kernel u)
  simp [a _, ModuleCat.hom_ext_iff, LinearMap.ext_iff]

theorem kills_coker_iff (u : A ⟶ B) (v : W ⟶ B) : (∀ n, ∃ m, U.map u m = U.map v n) ↔ U.map (v ≫ cokernel.π u) = 0 := by
  have b : Function.Exact (U.map u) (U.map (cokernel.π u)) := exact_map_elements U (ShortComplex.exact_cokernel u)
  simp [ModuleCat.hom_ext_iff, LinearMap.ext_iff, b _]
end

theorem smul_ker_iff (f : E ⟶ F) (s : X.Form) (a : X.G) :
    (∀ m ∈ E.el.deg a, f.el m = 0 → s.val • m = 0) ↔ kernel.ι (f.app a) ≫ E.act a (s.deg + a) s.val = 0 := by
  rw [← (FreydMitchellEmbedding C).map_eq_zero_iff, ← kills_ker_iff]; simp [mem_deg, E.smul_of _ s.mem rfl]

theorem smul_coker_iff (f : E ⟶ F) (s : X.Form) (a : X.G) :
    (∀ n ∈ F.el.deg a, ∃ m, f.el m = s.val • n) ↔ F.act a (s.deg + a) s.val ≫ cokernel.π (f.app _) = 0 := by
  rw [← (FreydMitchellEmbedding C).map_eq_zero_iff, ← kills_coker_iff]
  simp only [mem_deg, forall_exists_index, forall_apply_eq_imp_iff, F.smul_of _ s.mem rfl]
  exact forall_congr' fun n => ⟨fun h => by simpa using (mem_range_modMap _ f).1 h (s.deg + a), fun ⟨m, e⟩ => ⟨E.of _ _ m, by simpa⟩⟩

theorem smul_ker_map {s : X.Form} {a : X.G} (h : ∀ m ∈ E.el.deg a, f.el m = 0 → s.val • m = 0) :
    ∀ m ∈ (E.map T).el.deg a, ((mapCoefficientsFunctor _ T).map f).el m = 0 → s.val • m = 0 := by
  have := comp_preservesFiniteLimits T (FreydMitchellEmbedding D)
  have := comp_preservesFiniteColimits T (FreydMitchellEmbedding D)
  rw [smul_ker_iff] at h
  refine (smul_ker_iff ((mapCoefficientsFunctor _ T).map f) s a).2 ((FreydMitchellEmbedding D).map_eq_zero_iff.1 ((kills_ker_iff ..).1 ?_))
  exact (kills_ker_iff (T ⋙ FreydMitchellEmbedding D) _ _).2 (((T ⋙ FreydMitchellEmbedding D).congr_map h).trans (Functor.map_zero ..))

theorem smul_coker_map {s : X.Form} {a : X.G} (h : ∀ n ∈ F.el.deg a, ∃ m, f.el m = s.val • n) :
    ∀ n ∈ (F.map T).el.deg a, ∃ m, ((mapCoefficientsFunctor _ T).map f).el m = s.val • n := by
  have := comp_preservesFiniteLimits T (FreydMitchellEmbedding D)
  have := comp_preservesFiniteColimits T (FreydMitchellEmbedding D)
  rw [smul_coker_iff] at h
  refine (smul_coker_iff ((mapCoefficientsFunctor _ T).map f) s a).2 ((FreydMitchellEmbedding D).map_eq_zero_iff.1 ((kills_coker_iff ..).1 ?_))
  exact (kills_coker_iff (T ⋙ FreydMitchellEmbedding D) _ _).2 (((T ⋙ FreydMitchellEmbedding D).congr_map h).trans (Functor.map_zero ..))

theorem IsoNear.map (h : IsoNear Z f) : IsoNear Z ((mapCoefficientsFunctor _ T).map f) :=
  fun a x hx => (h a x hx).imp fun _ c => ⟨c.1, smul_ker_map T c.2.1, smul_coker_map T c.2.2⟩

theorem saturated_mod (h : X.SaturatedOn Z E.el) {D : Type*} [Category D] [Abelian D] (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] {R : Type*} [Ring R] (U : D ⥤ ModuleCat.{0} R) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [IsNoetherianRing X.A] : X.SaturatedOn Z ((E.map T).mod U) := by
  classical
  have inj {ι : Type} [Fintype ι] {s : ι → X.Form} (av : X.Avoids Z s) a :=
    Mod.Solves.map (E := E) (U := FreydMitchellEmbedding C) (p := Empty.elim) (q := fun _ : Unit => a) (r := fun i => (s i).deg + a) (f := fun _ _ => 0)
      (g := fun _ i => (s i).val) (fun m _ e => ⟨0, fun _ => h.cancel av fun i => by simpa using (e i).symm⟩) (by simp)
      (fun _ i => by simpa using (s i).mem) T U
  have sum {ι : Type} [Fintype ι] (s : ι → X.Form) (M : X.Mod) (m : ι → M) (l : ι × ι) :
      ∑ i, ((if i = l.2 then (s l.1).val else 0) - if i = l.1 then (s l.2).val else 0) • m i = (s l.1).val • m l.2 - (s l.2).val • m l.1 := by
    simp [sub_smul, ite_smul]
  have glue {ι : Type} [Fintype ι] {s : ι → X.Form} (av : X.Avoids Z s) a :=
    Mod.Solves.map (E := E) (U := FreydMitchellEmbedding C) (p := fun _ : Unit => a) (q := fun i => (s i).deg + a) (r := fun l : ι × ι => (s l.1).deg + (s l.2).deg + a)
      (f := fun _ i => (s i).val) (g := fun i l => (if i = l.2 then (s l.1).val else 0) - if i = l.1 then (s l.2).val else 0)
      (fun m _ e => let ⟨n, c⟩ := h.glue s m av fun i j => sub_eq_zero.1 ((sum s _ m (i, j)).symm.trans (e _)); ⟨fun _ => n, by simpa⟩)
      (fun _ i => by simpa using (s i).mem) (fun i l => by apply sub_mem <;> split_ifs with e <;> simp [e, Form.mem]) T U
  generalize (E.map T).mod U = M at inj glue
  have zero {m : M} (e : ∀ x ∈ Z, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m = 0) : m = 0 := by
    obtain ⟨t, av⟩ := Avoids.exists_finset (s := fun s : {s : X.Form // s.val • m = 0} => s.1) fun x hx => let ⟨s, a, b⟩ := e x hx; ⟨⟨s, b⟩, a⟩
    refine M.mem_of_proj_mem (S := ⊥) fun a => ?_
    simpa [eq_comm] using inj av a (fun _ => M.proj a m) (by simp) fun i => by simp [← M.proj_add_smul i.1.1.mem, i.1.2]
  refine ⟨zero, fun {ι} _ s m av e => ?_⟩
  have := Fintype.ofFinite ι
  choose n hn using fun a => glue av a (fun i => M.proj ((s i).deg + a) (m i)) (by simp) fun l => by
    rw [sum, ← M.proj_add_smul (s _).mem, ← M.proj_add_smul (s _).mem, e, add_left_comm, sub_self]
  simp only [Fintype.sum_unique] at hn
  refine ⟨∑ a ∈ Finset.univ.biUnion fun i => (M.degrees (m i)).image (· - (s i).deg), n a default, fun i => ?_⟩
  simp only [Finset.smul_sum, hn]
  rw [← Finset.sum_image (f := fun a => M.proj a (m i)) (add_right_injective (s i).deg).injOn]
  refine (Finset.sum_subset (fun a ha => ?_) (by simp +contextual)).symm.trans (M.sum_proj _)
  exact Finset.mem_image.2 ⟨_, Finset.mem_biUnion.2 ⟨i, by simp, Finset.mem_image_of_mem _ ha⟩, by simp⟩

structure IsSat (Z : Set X.Point) (f : E ⟶ F) : Prop where
  saturated : X.SaturatedOn Z F.el
  near : IsoNear Z f

class HasSat (Z : Set X.Point) (E : X.Sheaf C) : Prop where
  out : ∃ (F : X.Sheaf C) (f : E ⟶ F), IsSat Z f

private theorem exists_sat (Z : Set X.Point) (E : X.Sheaf C) : ∃ (F : X.Sheaf C) (f : E ⟶ F), IsoNear Z f ∧ (HasSat Z E → IsSat Z f) := by
  by_cases h : HasSat Z E
  · obtain ⟨F, f, s⟩ := h.out; exact ⟨F, f, s.near, fun _ => s⟩
  · exact ⟨E, 𝟙 E, .of_isIso _, fun n => (h n).elim⟩

def satOn (E : X.Sheaf C) (Z : Set X.Point) : X.Sheaf C := (exists_sat Z E).choose
def toSatOn (E : X.Sheaf C) (Z : Set X.Point) : E ⟶ E.satOn Z := (exists_sat Z E).choose_spec.choose
abbrev sat (E : X.Sheaf C) : X.Sheaf C := E.satOn .univ
abbrev toSat (E : X.Sheaf C) : E ⟶ E.sat := E.toSatOn _

theorem isoNear_toSatOn (E : X.Sheaf C) (Z : Set X.Point) : IsoNear Z (E.toSatOn Z) := (exists_sat Z E).choose_spec.choose_spec.1
theorem isSat (E : X.Sheaf C) (Z : Set X.Point) [h : HasSat Z E] : IsSat Z (E.toSatOn Z) := (exists_sat Z E).choose_spec.choose_spec.2 h
theorem saturated (E : X.Sheaf C) (Z : Set X.Point) [HasSat Z E] : X.SaturatedOn Z (E.satOn Z).el := (E.isSat Z).saturated
theorem IsSat.hasSat (h : IsSat Z f) : HasSat Z E := ⟨_, _, h⟩
theorem IsSat.id (h : X.SaturatedOn Z E.el) : IsSat Z (𝟙 E) := ⟨h, .of_isIso _⟩
instance [HasSat Z E] : HasSat Z (E.satOn Z) := (IsSat.id (E.saturated Z)).hasSat
theorem IsoNear.hasSat (h : IsoNear Z f) [HasSat Z F] : HasSat Z E := IsSat.hasSat ⟨F.saturated Z, h.comp (F.isoNear_toSatOn Z)⟩

theorem cancel_of_surjOn (h : X.SurjOn Z f.el.hom) (s : X.SaturatedOn Z H.el) {u v : F ⟶ H} (e : f ≫ u = f ≫ v) : u = v :=
  hom_ext_el (LinearMap.congr_fun (s.hom_ext h fun m => by simpa using congr(modMap (FreydMitchellEmbedding C) $e m)))

variable [IsNoetherianRing X.A]

theorem exists_extend (h : X.IsoOn Z f.el.hom) (s : X.SaturatedOn Z H.el) (u : E ⟶ H) : ∃ v, f ≫ v = u := by
  obtain ⟨v, e⟩ := s.exists_hom h u.el
  exact ⟨ofElementMap v fun r => LinearMap.congr_fun (s.hom_ext (u := v.hom ∘ₗ (F.op _ r).hom) (v := (H.op _ r).hom ∘ₗ v.hom) h.surj
    fun m => by simp [← modMap_op, e]), hom_ext_el (by simpa)⟩

theorem isIso_of_isoOn (h : X.IsoOn Z f.el.hom) (s : X.SaturatedOn Z E.el) (s' : X.SaturatedOn Z F.el) : IsIso f :=
  (isIso_iff_mod (FreydMitchellEmbedding C) f).2 (s.bijective s' h)

theorem IsSat.exists_iso {g : E ⟶ H} (h : IsSat Z f) (h' : IsSat Z g) : ∃ e : F ≅ H, f ≫ e.hom = g := by
  obtain ⟨v, rfl⟩ := exists_extend h.near.isoOn h'.saturated g
  have := isIso_of_isoOn (f := v) (.of_comp_right (by simpa using h'.near.isoOn) h.near.isoOn.surj) h.saturated h'.saturated
  exact ⟨asIso v, rfl⟩

theorem isIso_toSatOn (s : X.SaturatedOn Z E.el) : IsIso (E.toSatOn Z) :=
  have := (IsSat.id s).hasSat; isIso_of_isoOn (E.isoNear_toSatOn Z).isoOn s (E.saturated Z)

theorem IsSat.map (h : IsSat Z f) : IsSat Z ((mapCoefficientsFunctor _ T).map f) := ⟨saturated_mod h.saturated T _, h.near.map T⟩

instance [HasSat Z E] : HasSat Z (E.map T) := ((E.isSat Z).map T).hasSat

open Classical in
def satMap (Z : Set X.Point) (f : E ⟶ F) : E.satOn Z ⟶ F.satOn Z := epsilon fun g => E.toSatOn Z ≫ g = f ≫ F.toSatOn Z

@[reassoc (attr := simp)] theorem toSatOn_satMap [HasSat Z F] (f : E ⟶ F) : E.toSatOn Z ≫ satMap Z f = f ≫ F.toSatOn Z :=
  Classical.epsilon_spec (exists_extend (E.isoNear_toSatOn Z).isoOn (F.saturated Z) _)

omit [IsNoetherianRing X.A] in
theorem sat_ext [HasSat Z F] {u v : E.satOn Z ⟶ F.satOn Z} : E.toSatOn Z ≫ u = E.toSatOn Z ≫ v → u = v :=
  cancel_of_surjOn (E.isoNear_toSatOn Z).isoOn.surj (F.saturated Z)

variable [HasSat Z F]

@[simp] theorem satMap_id : satMap Z (𝟙 F) = 𝟙 _ := sat_ext (by simp)
@[simp] theorem satMap_comp [HasSat Z H] (f : E ⟶ F) (g : F ⟶ H) : satMap Z (f ≫ g) = satMap Z f ≫ satMap Z g := sat_ext (by simp)
@[simp] theorem satMap_zero : satMap Z (0 : E ⟶ F) = 0 := sat_ext (by simp)
@[simp] theorem satMap_add (f g : E ⟶ F) : satMap Z (f + g) = satMap Z f + satMap Z g := sat_ext (by simp)
@[simp] theorem satMap_smul {K : Type*} [Field K] [Linear K C] (c : K) (f : E ⟶ F) : satMap Z (c • f) = c • satMap Z f := sat_ext (by simp)

theorem isIso_satMap [HasSat Z E] (h : X.IsoOn Z f.el.hom) : IsIso (satMap Z f) := by
  refine isIso_of_isoOn (.of_comp_right ?_ (E.isoNear_toSatOn Z).isoOn.surj) (E.saturated Z) (F.saturated Z)
  rw [← Mod.hom_comp, ← modMap_comp, toSatOn_satMap, modMap_comp]
  exact (F.isoNear_toSatOn Z).isoOn.comp h

variable (F Z) in
def satIso : (F.map T).satOn Z ≅ (F.satOn Z).map T := (((F.map T).isSat Z).exists_iso ((F.isSat Z).map T)).choose

@[reassoc (attr := simp)] theorem toSatOn_satIso : (F.map T).toSatOn Z ≫ (F.satIso Z T).hom = (mapCoefficientsFunctor _ T).map (F.toSatOn Z) :=
  (((F.map T).isSat Z).exists_iso ((F.isSat Z).map T)).choose_spec

@[reassoc] theorem satMap_satIso [HasSat Z E] (f : E ⟶ F) :
    satMap Z ((mapCoefficientsFunctor _ T).map f) ≫ (F.satIso Z T).hom = (E.satIso Z T).hom ≫ (mapCoefficientsFunctor _ T).map (satMap Z f) :=
  cancel_of_surjOn (isoNear_toSatOn _ Z).isoOn.surj ((F.isSat Z).map T).saturated <| by
    rw [toSatOn_satMap_assoc, toSatOn_satIso, toSatOn_satIso_assoc, ← (mapCoefficientsFunctor _ T).map_comp, ← (mapCoefficientsFunctor _ T).map_comp, toSatOn_satMap]

end
end RamanujanBound.GrMod
