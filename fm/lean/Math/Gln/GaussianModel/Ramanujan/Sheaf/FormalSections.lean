import Gln.GaussianModel.Ramanujan.Sheaf.WeakLefschetz
import Gln.GaussianModel.Ramanujan.Sheaf.Sections
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LocalSplitting
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Defs

namespace RamanujanBound
open CategoryTheory Limits Function Variety Filter TensorProduct
noncomputable section

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]

namespace GrMod
variable (E : X.Sheaf C) {F : X.Sheaf C} {V V' : X.Mod} [Module.Finite X.A V] [Module.Finite X.A V'] {Z : Set X.Point} (w : X.O ⟶ V)

@[simps!] def toTensor : E ⟶ E.tensor V := homMk (fun a => E.tmul V a a (w 1)) fun _ _ _ h => (E.act_tmul h _).trans (E.tmul_act V h _).symm

variable (Z) in
def jet : E.satOn Z ⟶ E.sec V := Classical.epsilon fun j => E.toSatOn Z ≫ j = E.toTensor w ≫ (E.tensor V).toSat

theorem saturated_sec [HasSat .univ (E.tensor V)] (l : X.supp V ⊆ Z) : X.SaturatedOn Z (E.sec V).el :=
  (saturated _ _).of_killed (Module.annihilator X.A V) (fun a h m => by
    have e : a • LinearMap.id = (0 : V →ₗ[X.A] V) := LinearMap.ext (Module.mem_annihilator.1 h)
    simpa using congr(E.secLin $e m)) (supp_eq_zeros.ge.trans l)

omit [Module.Finite X.A V] in
variable {w} in
theorem exists_tmul (s : Surjective w.hom) (t : V ⊗[X.A] E.el) : ∃ m, w 1 ⊗ₜ m = t := by
  induction t with
  | add _ _ a b => obtain ⟨m, rfl⟩ := a; obtain ⟨n, rfl⟩ := b; exact ⟨_, tmul_add ..⟩
  | tmul v m => obtain ⟨a, rfl⟩ := s v; exact ⟨(show X.A from a) • m, by rw [← smul_tmul, ← map_smul, smul_eq_mul, mul_one]⟩

end GrMod

namespace Variety.SaturatedOn
open GrMod
variable {E F : X.Sheaf C} {V V' : X.Mod} [Module.Finite X.A V] [Module.Finite X.A V'] {Z : Set X.Point} (S : X.SaturatedOn Z (E.sec V).el) (w : X.O ⟶ V)
include S

@[reassoc] theorem toSatOn_jet : E.toSatOn Z ≫ E.jet Z w = E.toTensor w ≫ (E.tensor V).toSat :=
  Classical.epsilon_spec (GrMod.exists_extend (E.isoNear_toSatOn Z).isoOn S _)

theorem jet_toSatOn_eq_sectionOfElement (m) : modMap (FreydMitchellEmbedding C) (E.jet Z w) (modMap (FreydMitchellEmbedding C) (E.toSatOn Z) m) = E.sectionOfElement V (w 1 ⊗ₜ m) := by
  induction m using mod_induction with
  | add m n a b => simp only [map_add, TensorProduct.tmul_add, a, b]
  | of a m => rw [E.sectionOfElement_tmul V (w.map_mem X.one_mem) (zero_add a)]; simpa using congr((FreydMitchellEmbedding C).map $(congr_app (S.toSatOn_jet w) a) m)

theorem jet_ext {u v : F.satOn Z ⟶ E.sec V} (h : ∀ m, u.el ((F.toSatOn Z).el m) = v.el ((F.toSatOn Z).el m)) : u = v :=
  hom_ext_el (LinearMap.congr_fun (S.hom_ext (F.isoNear_toSatOn Z).isoOn.surj h))

@[reassoc] theorem jet_secMap [HasSat .univ (E.tensor V')] (S' : X.SaturatedOn Z (E.sec V').el) (u : V ⟶ V') :
    E.jet Z w ≫ E.secMap u = E.jet Z (w ≫ u) := S'.jet_ext (by simp [S.jet_toSatOn_eq_sectionOfElement, S'.jet_toSatOn_eq_sectionOfElement])

@[reassoc] theorem satMap_jet [HasSat Z E] [HasSat .univ (E.tensor V)] (S' : X.SaturatedOn Z (F.sec V).el) (f : F ⟶ E) :
    satMap Z f ≫ E.jet Z w = F.jet Z w ≫ f.sec V :=
  cancel_of_surjOn (F.isoNear_toSatOn Z).isoOn.surj S (by rw [toSatOn_satMap_assoc]; exact hom_ext_el (by simp [S.jet_toSatOn_eq_sectionOfElement, S'.jet_toSatOn_eq_sectionOfElement]))

@[reassoc] theorem jet_secIso [HasSat Z E] [HasSat .univ (E.tensor V)] (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    jet (E.map T) Z w ≫ (E.secIso V T).hom = (E.satIso Z T).hom ≫ (mapCoefficientsFunctor _ T).map (E.jet Z w) :=
  have S' : X.SaturatedOn Z (sec (E.map T) V).el :=
    (saturated_mod S T _).of_equiv (.ofBijective (E.secIso V T).hom.el.hom ((isIso_iff_mod (FreydMitchellEmbedding D) _).1 inferInstance))
  cancel_of_surjOn (isoNear_toSatOn _ Z).isoOn.surj (saturated_mod S T _) <| by
    rw [S'.toSatOn_jet_assoc, toSat_secIso, toSatOn_satIso_assoc, ← (mapCoefficientsFunctor _ T).map_comp, S.toSatOn_jet w, (mapCoefficientsFunctor _ T).map_comp, ← Category.assoc]
    exact (GrMod.hom_ext fun _ => tmul_tensorMap ..) =≫ _

theorem jet_eq_zero {e : (E.satOn Z).el} (h : ∀ x ∈ Z, e ∈ x.near (w.hom.ker • ⊤)) : (E.jet Z w).el e = 0 := by
  have : w.hom.ker • ⊤ ≤ (E.jet Z w).el.hom.ker := Submodule.smul_le.2 fun a (z : w a = 0) e _ => (map_smul ..).trans <|
    LinearMap.congr_fun (S.hom_ext (u := a • (E.jet Z w).el.hom) (v := 0) (E.isoNear_toSatOn Z).isoOn.surj fun m => by
      rw [LinearMap.smul_apply, S.jet_toSatOn_eq_sectionOfElement w, ← map_smul, smul_tmul', ← map_smul, smul_eq_mul, mul_one, z]; simp) e
  exact S.eq_zero fun x z => (Point.mem_near.1 (h x z)).imp fun s c => ⟨c.1, (map_smul ..).symm.trans (this c.2)⟩

variable {w} (s : Surjective w.hom)
include s

theorem surjOn_jet : X.SurjOn .univ (E.jet Z w).el.hom := Variety.surjOn_iff.2 fun x z p => by
  obtain ⟨a, n, t, e⟩ := Variety.surjOn_iff.1 (E.isoOn_sectionOfElement V).surj x z p
  obtain ⟨m, rfl⟩ := E.exists_tmul s t
  exact ⟨a, n, _, (S.jet_toSatOn_eq_sectionOfElement w m).trans e⟩

theorem near_of_jet {e : (E.satOn Z).el} (h : (E.jet Z w).el e = 0) {x : X.Point} (z : x ∈ Z) : e ∈ x.near (w.hom.ker • ⊤) := by
  obtain ⟨a, n, m, p⟩ := (Mod.surjOn_iff _).1 (E.isoNear_toSatOn Z).isoOn.surj x z e
  obtain ⟨b, n', q⟩ := (Mod.injOn_iff (E.toSec V)).1 (E.isoOn_sectionOfElement V).inj x trivial (w 1 ⊗ₜ m)
    ((S.jet_toSatOn_eq_sectionOfElement w m).symm.trans (by rw [p, map_smul, h, smul_zero]))
  refine Point.near_of_smul n (p ▸ Mod.map_near_smul (Point.mem_near.2 ⟨b, n', (Submodule.Quotient.mk_eq_zero _).1 ?_⟩) _)
  have := congr(quotTensorEquivQuotSMul E.el w.hom.ker ((w.hom.quotKerEquivOfSurjective s).symm.toLinearMap.rTensor _ $q))
  rwa [map_smul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply, ← TensorProduct.tmul_smul, map_zero, map_zero,
    show (Submodule.Quotient.mk 1 : X.A ⧸ w.hom.ker) = 1 from rfl, quotTensorEquivQuotSMul_mk_one_tmul] at this

end Variety.SaturatedOn

def Variety.Mod.FractionsGlueOn (N : X.Mod) (Z : Set X.Point) (I : Ideal X.A) (b : X.G) (n n' : ℕ) : Prop :=
  ∀ {ι : Type} [Finite ι] (t : ι → X.Form) (m : ι → N), X.Avoids Z t → (∀ i, m i ∈ N.deg ((t i).deg + b)) →
    (∀ i j, ∀ x ∈ Z, (t i).val • m j - (t j).val • m i ∈ x.near (I ^ n' • ⊤)) → ∃ e ∈ N.deg b, ∀ i, ∀ x ∈ Z, (t i).val • e - m i ∈ x.near (I ^ n • ⊤)

namespace GrMod
variable (E : X.Sheaf C) {Z : Set X.Point} {I : Ideal X.A} [X.Homog I] {b : X.G} {n n' r : ℕ}

theorem surjOn_jet {V : X.Mod} [Module.Finite X.A V] {w : X.O ⟶ V} [HasSat .univ (E.tensor V)] (l : X.supp V ⊆ Z) (s : Surjective w.hom) :
    X.SurjOn .univ (E.jet Z w).el.hom := (E.saturated_sec l).surjOn_jet s

theorem mono_jet {z : X.Point} (p : (E.satOn Z).el.Detects b z n) (hz : z ∈ Z) (S : X.SaturatedOn Z (E.sec (X.O.quot I)).el)
    (le : I ≤ z.near (z.ideal ^ n)) : Mono ((E.jet Z (X.O.toQuot I)).app b) := by
  refine (mono_iff_elements (FreydMitchellEmbedding C) _).2 ((injective_iff_map_eq_zero _).2 fun m e => ?_)
  refine (of_eq_zero _ _).1 (p _ (of_mem _ _ m) (Point.near_le (Submodule.smul_le.2 fun a m e _ => ?_)
    (S.near_of_jet (w := X.O.toQuot I) I.mkQ_surjective (by simpa) hz)))
  obtain ⟨s, n, m⟩ := Point.mem_near.1 (le ((Submodule.Quotient.mk_eq_zero I).1 m))
  exact Point.mem_near.2 ⟨s, n, by rw [← smul_assoc]; exact Submodule.smul_mem_smul m trivial⟩

omit [X.Projective] in
theorem supp_thickening (n : ℕ) : X.supp (X.O.quot (I ^ n)) ⊆ X.zeros I := supp_quot_ring.le.trans fun x => x.isPrime.le_of_pow_le

variable (Z I b n n') in
def Retracts : Prop := ∃ q, (E.jet Z (X.O.toQuot (I ^ n'))).app b ≫ q = 𝟙 _ ∧ ∀ {V : X.Mod} [Module.Finite X.A V] (u : X.O.quot (I ^ n') ⟶ V),
  X.supp V ⊆ X.zeros I → I ^ n ≤ (X.O.toQuot _ ≫ u).hom.ker → q ≫ (E.jet _ (X.O.toQuot _ ≫ u)).app b = (E.secMap u).app b

theorem retracts (R : E.RegularNear (X.zeros I)) (S : ∀ {V : X.Mod} [Module.Finite X.A V], X.supp V ⊆ X.zeros I → X.SaturatedOn Z (E.sec V).el)
    (le : n ≤ r) (le' : r ≤ n') {z : X.Point} (hz : z ∈ Z) (zero : z ∈ X.zeros I) (det : (E.satOn Z).el.Detects b z r)
    (mend : (E.satOn Z).el.FractionsGlueOn Z I b r n') : E.Retracts Z I b n n' := by
  have l := supp_thickening (I := I)
  have _ n := R.out _ (l n)
  have key m : ∃ e, ∀ {V : X.Mod} [Module.Finite X.A V] (u : X.O.quot (I ^ n') ⟶ V), X.supp V ⊆ X.zeros I → I ^ r ≤ (X.O.toQuot _ ≫ u).hom.ker →
      (FreydMitchellEmbedding C).map ((E.jet Z (X.O.toQuot _ ≫ u)).app b) e = (FreydMitchellEmbedding C).map ((E.secMap u).app b) m := by
    choose s a p d e using fun x : Z => ((Mod.surjOn_iff _).1 ((S (l n')).surjOn_jet (w := X.O.toQuot _) (I ^ n').mkQ_surjective) x trivial
      (of _ _ b m)).imp fun s c => And.intro c.1 (Mod.exists_preimage _ (Mod.smul_mem _ s.mem (of_mem _ _ m)) c.2)
    obtain ⟨A, av⟩ := Avoids.exists_finset (s := s) fun x z => ⟨⟨x, z⟩, a ⟨x, z⟩⟩
    obtain ⟨_, d, c⟩ := mend _ (fun x : A => p x) av (fun _ => d _) fun i j x z => Point.near_mono (Submodule.smul_mono_left (I ^ n').ker_mkQ.le)
      ((S (l n')).near_of_jet (w := X.O.toQuot _) (I ^ n').mkQ_surjective (by rw [map_sub, map_smul, map_smul, e, e, smul_comm, sub_self]) z)
    obtain ⟨y, rfl⟩ := (mem_deg _ _).1 d
    refine ⟨y, fun {V} _ u l' k => ?_⟩
    have := R.out _ l'
    refine of_injective _ _ b ((S l').cancel av fun x => ?_)
    have := (S l').jet_eq_zero (X.O.toQuot _ ≫ u) fun y z => Point.near_mono (Submodule.smul_mono_left k) (c x y z)
    rw [map_sub, sub_eq_zero, map_smul] at this
    rw [← modMap_of, ← modMap_of, this, ← map_smul, ← e, ← (S (l n')).jet_secMap _ (S l'), Hom.el, modMap_comp]; rfl
  choose e he using key
  let u : X.O.quot (I ^ n') ⟶ X.O.quot (I ^ r) := Mod.quotMap (𝟙 _) _ _ (Ideal.pow_le_pow_right le')
  have m : Mono ((E.jet Z (X.O.toQuot _ ≫ u)).app b) := E.mono_jet det hz (S (l r)) ((Ideal.pow_right_mono zero r).trans Point.le_near)
  have i := (mono_iff_elements (FreydMitchellEmbedding C) _).1 m
  have c m := he m u (l r) (I ^ r).ker_mkQ.ge
  obtain ⟨q, hq⟩ := exists_hom_of_range (ρ := (· • ·)) ((FreydMitchellEmbedding C).map ((E.secMap u).app b)).hom.toAddMonoidHom
    (φ := ((FreydMitchellEmbedding C).map ((E.jet Z (X.O.toQuot _ ≫ u)).app b)).hom.toAddMonoidHom) i (fun m => ⟨_, c m⟩) (by simp) (by simp)
  have f {V : X.Mod} [Module.Finite X.A V] (u : X.O.quot (I ^ n') ⟶ V) l k : q ≫ (E.jet _ (X.O.toQuot _ ≫ u)).app b = (E.secMap u).app b :=
    hom_ext_elements (FreydMitchellEmbedding C) fun m => by rw [← he m u l k, i ((c m).trans (hq m).symm), Functor.map_comp]; rfl
  refine ⟨q, m.right_cancellation _ _ ?_, fun u l k => f u l ((Ideal.pow_le_pow_right le).trans k)⟩
  rw [Category.assoc, f u (l r) (I ^ r).ker_mkQ.ge, ← comp_app, (S (l n')).jet_secMap _ (S (l r)), Category.id_comp]

end GrMod

variable (X) in
structure Variety.CMBound where
  (h g g' : X.G)
  polarises : X.Polarises h
  generated : X.Generated h

structure GrMod.IsCM (E : X.Sheaf C) (β : X.CMBound) : Prop where
  isRegular : E.IsRegular
  regular : E.el.Regular β.h β.g
  deep : E.el.Deep X.dim β.h β.g'

namespace GrMod
variable {E : X.Sheaf C} {I : Ideal X.A} {β : X.CMBound} {z : X.Point}

theorem IsCM.map (h : E.IsCM β) (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] : IsCM (E.map T) β :=
  have := h.isRegular; ⟨inferInstance, regular_map T β.polarises h.regular, deep_map T h.deep⟩

variable [X.Integral]

theorem IsCM.flatOn (h : E.IsCM β) (reg : X.RegularAlong I) : X.FlatOn (X.zeros I) E.el :=
  h.deep.flatOn β.polarises (isClosed_zeros I) reg h.regular

theorem IsCM.regularNear (h : E.IsCM β) (reg : X.RegularAlong I) : E.RegularNear (X.zeros I) :=
  have := h.isRegular; E.regularNear_of_flat (h.flatOn reg)

variable (reg : X.RegularAlong I) (β)
include reg

theorem exists_framed : ∃ (a : X.G) (n : ℕ) (c : Fin n → X.Form), X.Avoids (X.zeros I) c ∧ ∀ {Φ M N : X.Mod} {φ : X.O ⟶ Φ} {f : M ⟶ N},
    X.SaturatedOn (X.zeros I) Φ → X.IsoOn (X.zeros I) φ.hom → X.SaturatedOn (X.zeros I) N → X.IsoOn (X.zeros I) f.hom →
      M.Regular β.h β.g → M.Deep X.dim β.h β.g' → ∀ l, Mod.Framed φ f a (c l) := by
  obtain ⟨r, J, _, d, h⟩ := Mod.exists_split β.polarises (isClosed_zeros I) reg β.generated β.g β.g'
  obtain ⟨n, c, m, av⟩ := exists_forms_of_closed (P := (·.val ∈ J)) (isClosed_zeros I) fun x z =>
    (exists_form (d.notMem_of_mem_right z)).imp fun _ => .symm
  refine ⟨β.g + r • β.h, n, c, av, fun {Φ M N φ f} sat iso S i a b l => ?_⟩
  obtain ⟨null, -, h⟩ := h M a b
  obtain ⟨ι, v, u, e⟩ := h _ (m l)
  exact Mod.framed_of_split sat iso S (j := M.incl _) (i.comp (isoOn_subtype.2 (by simp [null.supp_eq]))) v u e

theorem exists_killer (b : X.G) (hz : z ∈ X.zeros I) : ∃ s : X.Form, s.val ∉ z.ideal ∧
    ∀ {M : X.Mod}, M.Regular β.h β.g → M.Deep X.dim β.h β.g' → ∀ m ∈ M.deg b, m ∈ z.killed M → s.val • m = 0 := by
  obtain ⟨r, J, _, d, h⟩ := Mod.exists_split β.polarises (isClosed_zeros I) reg β.generated β.g β.g'
  obtain ⟨c, hc, nc⟩ := exists_form (d.notMem_of_mem_right hz)
  obtain ⟨n, le, gen⟩ := ((eventually_ge_atTop r).and (β.polarises.ample.eventually_generated (β.g - b))).exists
  obtain ⟨t, ht, nt⟩ := gen z
  have : X.O.Homog (z.near ⊥) := X.O.homog_of_proj fun g a h => Point.mem_near.2 <| (Point.mem_near.1 h).imp fun s c =>
    ⟨c.1, (X.O.proj_add_smul s.mem g a).symm.trans ((congrArg _ c.2).trans (map_zero _))⟩
  obtain ⟨s, ns, hs⟩ := (X.O.sub (z.near ⊥)).notMem_supp_of_finite.1 <| (Mod.notMem_supp (x := z) _).2 fun m =>
    (Point.mem_near.1 m.2).imp fun _ c => ⟨c.1, Subtype.ext c.2⟩
  refine ⟨s * (c * ⟨_, t, ht⟩), z.isPrime.mul_notMem ns (z.isPrime.mul_notMem nc nt), fun {M} p q m dm ⟨a, na, ha⟩ => ?_⟩
  obtain ⟨a, na, ha⟩ := M.exists_form_smul_mem (S := ⊥) dm na ha
  obtain ⟨-, span, h⟩ := h M p q
  obtain ⟨ι, v, u, e⟩ := h c hc
  let y : M.sub (M.spanDeg {β.g + r • β.h}) := ⟨t • m, span n le _ (M.smul_mem' ht dm)⟩
  have zero : a.val • u y = 0 := by rw [← map_smul, show a.val • y = 0 from Subtype.ext ((smul_comm a.val t m).trans (smul_eq_zero_of_right t ha)), map_zero]
  have : s.val • u y = 0 := Finsupp.ext fun i =>
    congrArg Subtype.val (hs ⟨Finsupp.lapply (R := X.A) i (u y), Point.mem_near.2 ⟨a, na, DFunLike.congr_fun zero i⟩⟩)
  exact (mul_smul ..).trans ((congrArg _ ((mul_smul ..).trans (e y).symm)).trans ((v.hom.map_smul ..).symm.trans ((congrArg v this).trans (map_zero _))))

variable [X.Homog I] (w : X.WeakLefschetz₃ I)
include w

variable {β} in
theorem IsCM.hasSat (h : E.IsCM β) : HasSat (X.zeros I) E := by
  obtain ⟨Φ, φ, sat, iso⟩ := X.O.exists_saturation (X.zeros I)
  obtain ⟨N, f, S, i⟩ := E.el.exists_saturation (X.zeros I)
  obtain ⟨a, n, c, av, F⟩ := exists_framed β reg
  refine hasSat_of_bounded f S fun b x z => ?_
  obtain ⟨l, nc⟩ := av x z
  obtain ⟨s, ns, p⟩ := Mod.framed_poles sat iso w a b z (c l)
  obtain ⟨t, nt, q⟩ := exists_killer β reg b z
  refine ⟨s * c l * t, x.isPrime.mul_notMem (x.isPrime.mul_notMem ns nc) nt, fun m d e => ?_, fun e d => ?_⟩
  · rw [Form.val_mul, mul_smul, q h.regular h.deep m d (Variety.injOn_iff.1 i.inj x z m e), smul_zero]
  · obtain ⟨m, p⟩ := p (F sat iso S i h.regular h.deep l) e d
    exact ⟨t.val • m, by rw [map_smul, p, smul_comm, ← mul_smul]; rfl⟩

theorem eventually_detects (b : X.G) (hz : z ∈ X.zeros I) : ∀ᶠ n in atTop, ∀ {C : Type} [SmallCategory C] [Abelian C] {E : X.Sheaf C}, E.IsCM β →
    (E.satOn (X.zeros I)).el.Detects b z n := by
  obtain ⟨Φ, φ, sat, iso⟩ := X.O.exists_saturation (X.zeros I)
  obtain ⟨a, n, c, av, F⟩ := exists_framed β reg
  refine (Mod.framed_detects sat iso w a b av hz).mono fun n p C _ _ E h => ?_
  have := h.hasSat reg w
  exact p (E.saturated _) (F sat iso (E.saturated _) (E.isoNear_toSatOn _).isoOn h.regular h.deep)

theorem eventually_fractionsGlue (b : X.G) (n : ℕ) : ∀ᶠ n' in atTop, ∀ {C : Type} [SmallCategory C] [Abelian C] {E : X.Sheaf C}, E.IsCM β →
    (E.satOn (X.zeros I)).el.FractionsGlue I b n n' := by
  obtain ⟨Φ, φ, sat, iso⟩ := X.O.exists_saturation (X.zeros I)
  obtain ⟨a, _, c, av, F⟩ := exists_framed β reg
  refine (Mod.framed_fractionsGlue sat iso w a b av n).mono fun n p C _ _ E h ι _ => ?_
  have := h.hasSat reg w
  exact p (E.saturated _) (F sat iso (E.saturated _) (E.isoNear_toSatOn _).isoOn h.regular h.deep) (ι := ι)

end GrMod
end
end RamanujanBound
