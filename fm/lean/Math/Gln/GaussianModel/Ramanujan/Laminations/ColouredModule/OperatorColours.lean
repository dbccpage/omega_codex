import Gln.GaussianModel.Ramanujan.Laminations.Operators.Action
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Restriction
import Gln.GaussianModel.Ramanujan.Sheaf.RankBounds
import Gln.GaussianModel.Ramanujan.Sheaf.HilbertPolynomial

noncomputable section

namespace RamanujanBound

open CategoryTheory TensorProduct Variety Covering GrMod

variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] {D : Type} [SmallCategory D] [Abelian D]

namespace GrMod

variable (M : X.Sheaf D) {M' : X.Sheaf D} (V : X.Mod) {V' : X.Mod} [Module.Finite X.A V] [Module.Finite X.A V'] [HasSat .univ (M.tensor V)]

theorem exists_secEnd : ∃ Ψ : Module.End X.A M.el →ₐ[X.A] Module.End X.A (M.sec V).el, ∀ u t, Ψ u (M.sectionOfElement V t) = M.sectionOfElement V (u.lTensor V t) := by
  have (u : Module.End X.A M.el) : ∃ f : Module.End X.A (M.sec V).el, ∀ t, f (M.sectionOfElement V t) = M.sectionOfElement V (u.lTensor V t) :=
    ((M.tensor V).saturated .univ).exists_extend (f := M.toSec V) (M.isoOn_sectionOfElement V) (M.sectionOfElement V ∘ₗ u.lTensor V)
  choose Ψ h using this
  exact ⟨.ofLinearMap ⟨⟨Ψ, fun _ _ => sec_ext (by simp [h])⟩, fun _ _ => sec_ext (by simp [h])⟩ (sec_ext (by simp [h]))
    fun _ _ => sec_ext (by simp [h]), h⟩

def secEnd : Module.End X.A M.el →ₐ[X.A] Module.End X.A (M.sec V).el := (M.exists_secEnd V).choose

@[simp] theorem secEnd_sectionOfElement (u t) : M.secEnd V u (M.sectionOfElement V t) = M.sectionOfElement V (u.lTensor V t) := (M.exists_secEnd V).choose_spec u t

theorem secEnd_op (r) : M.secEnd V (M.op _ r).hom = ((M.sec V).op _ r).hom := sec_ext fun _ _ => by rw [secEnd_sectionOfElement, op_sectionOfElement]

theorem secEnd_elements (f : M ⟶ M) : M.secEnd V f.el.hom = (f.sec V).el.hom := sec_ext fun _ _ => (secEnd_sectionOfElement ..).trans (sec_sectionOfElement ..).symm

theorem secEnd_mem {g u} (h : u ∈ M.el.homDeg M.el g) : M.secEnd V u ∈ (M.sec V).el.homDeg (M.sec V).el g :=
  ((M.tensor V).saturated .univ).mem_homDeg (f := M.toSec V) (fun x h => (M.isoOn_sectionOfElement V x h).2) fun d t ht => by
    rw [secEnd_sectionOfElement]
    refine (M.toSec V).map_mem (Submodule.span_le (p := ((V.tensor M.el).deg (d + g)).comap ((u.lTensor V).restrictScalars k)).2 ?_ ht)
    rintro _ ⟨a, b, v, hv, m, hm, rfl, rfl⟩
    exact V.tmul_mem M.el hv (h _ _ hm)

theorem secLin_secEnd [HasSat .univ (M.tensor V')] (f : V →ₗ[X.A] V') (u) : M.secLin f ∘ₗ M.secEnd V u = M.secEnd V' u ∘ₗ M.secLin f :=
  sec_ext (by simp)

end GrMod

def Variety.Alg.Action.toAlgHom {𝒜 : X.Alg} {M : X.Sheaf D} (α : 𝒜.Action (.id X) M) : 𝒜.B →ₐ[X.A] Module.End X.A M.el :=
  ⟨α.ρ, fun a => LinearMap.ext (α.ρ_algebraMap a)⟩

namespace Variety.Covering.Operators

variable {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {C : X.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] (O : C.Operators 𝒞)
  {M M' : X.Sheaf D} [M.RegularNear C.Z] [M'.RegularNear C.Z] (α : O.Action (.id X) M) {α' : O.Action (.id X) M'}

def ActsAs (V : C.Compact) (B : 𝒞) (e : Module.End X.A (M.sec V.V).el) : Prop :=
  ∀ (s : X.A) z, s • O.colour B - C.toGerms z ∈ C.vanish _ V.piece (Module.annihilator X.A V.V) → M.secEnd V.V (α.ρ z) = s • e

theorem exists_rep (V : C.Compact) (B : 𝒞) (y : X.Point) :
    ∃ (s : X.Form) (z : O.B), s.val ∉ y.ideal ∧ s.val • O.colour B - C.toGerms z ∈ C.vanish _ V.piece (Module.annihilator X.A V.V) := by
  obtain ⟨s, h, hs⟩ := exists_form y.relevant
  obtain ⟨n, z, -, e⟩ := exists_numerator (M := O.mod) O.flat (supp_eq_zeros.ge.trans V.supp_le) (O.colour_mem B) (Ideal.le_radical h)
  exact ⟨s ^ n, z, fun h => hs (y.isPrime.mem_of_pow_mem n h), e⟩

variable {O α}

theorem _root_.RamanujanBound.Variety.Covering.rep_agree {B N : Type} [AddCommGroup B] [Module X.A B] [AddCommGroup N] [Module X.A N] {T : C.Piece}
    {J : Ideal X.A} [X.Homog J] (base : X.zeros J ⊆ T.base) (sat : X.SaturatedOn .univ N) (l : B →ₗ[X.A] N) (kill : ∀ a ∈ J, ∀ z, a • l z = 0)
    {φ : C.Germs B} {s s' : X.A} {z z'} (h : s • φ - C.toGerms z ∈ C.vanish _ T J) (h' : s' • φ - C.toGerms z' ∈ C.vanish _ T J) :
    s' • l z = s • l z' := sat.eq fun y _ => by
  have : C.toGerms (s' • z - s • z') ∈ C.vanish _ T J := by
    convert sub_mem (Submodule.smul_mem _ s h') (Submodule.smul_mem _ s' h) using 1
    simp only [map_sub, map_smul]; module
  obtain ⟨t, ht, e⟩ := mem_torsion_iff_forms.1 ((toGerms_mem_vanish_iff base).1 this) y
  have := Submodule.smul_le (P := l.ker).2 (fun a h z _ => by simpa using kill a h z) ((Submodule.Quotient.mk_eq_zero _).1 e)
  exact ⟨t, ht, by simpa [smul_sub, sub_eq_zero] using this⟩

namespace ActsAs

variable {V V' : C.Compact} {B : 𝒞} {γ : Γ}

theorem comm {e e'} (h : O.ActsAs α V B e) (h' : O.ActsAs α' V' (γ • B) e') (l : (M.sec V.V).el →ₗ[X.A] (M'.sec V'.V).el)
    (c : ∀ z, l ∘ₗ M.secEnd V.V (α.ρ z) = M'.secEnd V'.V (α'.ρ z) ∘ₗ l) (J : Ideal X.A) [X.Homog J] (kill : ∀ a ∈ J, a • l = 0)
    (base : X.zeros J ⊆ (γ • V.piece ⊓ V'.piece).base) (j : Module.annihilator X.A V.V ≤ J) (j' : Module.annihilator X.A V'.V ≤ J) (m) :
    l (e m) = e' (l m) := ((M'.tensor V'.V).saturated .univ).eq fun y _ => by
  obtain ⟨s, z, hs, r⟩ := O.exists_rep V B y
  obtain ⟨s', z', hs', r'⟩ := O.exists_rep V' (γ • B) y
  have : s'.val • l (M.secEnd V.V (α.ρ z) m) = s.val • l (M.secEnd V.V (α.ρ z') m) :=
    rep_agree base ((M'.tensor V'.V).saturated .univ) (l ∘ₗ .applyₗ m ∘ₗ ((M.secEnd V.V).comp α.toAlgHom).toLinearMap)
      (fun a h z => congr($(kill a h) _))
      (vanish_mono inf_le_left j (shift_mem_vanish.1 (by rwa [map_sub, map_smul, O.colour_shift]))) (vanish_mono inf_le_right j' r')
  rw [← l.comp_apply (M.secEnd V.V (α.ρ z')), c, h _ _ r, h' _ _ r'] at this
  exact ⟨s * s', y.isPrime.mul_notMem hs hs', by simpa [smul_smul, mul_comm] using this⟩

theorem secLin {e e'} (h : O.ActsAs α V B e) (h' : O.ActsAs α V' (γ • B) e') {u g} (hu : u ∈ V.V.homDeg V'.V g) (map : V.IsMap γ V' u) (m) :
    M.secLin u (e m) = e' (M.secLin u m) := by
  have : X.Homog (Module.annihilator X.A u.range) :=
    (fun N : X.Mod => (inferInstance : X.Homog (Module.annihilator X.A N))) (.image (Variety.Mod.ofHom V.V (V'.V.twist g) u hu))
  have mem {a} : a ∈ Module.annihilator X.A u.range ↔ ∀ v, a • u v = 0 := Submodule.mem_annihilator.trans Set.forall_mem_range
  refine h.comm h' _ (fun _ => secLin_secEnd ..) (Module.annihilator X.A u.range) (fun a h => ?_) (supp_eq_zeros.ge.trans map)
    (fun a h => mem.2 fun v => by rw [← map_smul, Module.mem_annihilator.1 h, map_zero]) (fun a h => mem.2 fun _ => Module.mem_annihilator.1 h _) m
  rw [← secLin_smul, show a • u = 0 from LinearMap.ext (mem.1 h), secLin_zero]

theorem hom {e : M.sec V.V ⟶ _} {e' : M'.sec V.V ⟶ _} (h : O.ActsAs α V B e.el.hom) (h' : O.ActsAs α' V B e'.el.hom) (f : M ⟶ M')
    (c : ∀ z m, f.el (α.ρ z m) = α'.ρ z (f.el m)) : e ≫ f.sec V.V = f.sec V.V ≫ e' := hom_ext_el fun m => by
  simp only [Hom.el, modMap_comp]
  exact h.comm (γ := 1) (V' := V) (by rwa [one_smul]) (f.sec V.V).el.hom (fun z => sec_ext (by simp [c])) _
    (fun a h => sec_ext fun v m => by rw [LinearMap.smul_apply, ← map_smul, ← map_smul, smul_tmul', Module.mem_annihilator.1 h]; simp)
    (by simpa [supp_eq_zeros] using V.supp_le) le_rfl le_rfl m

end ActsAs

theorem exists_colouring [SemiLength D] {u : 𝒞 → (M ⟶ M)} (rules : SetRules u) (i : ∀ V : C.Compact, M.sec V.V ≅ M.sec V.V)
    (h : ∀ V B, O.ActsAs α V B ((i V).hom ≫ (u B).sec V.V ≫ (i V).inv).el.hom)
    (r : ∀ (V : C.Compact) B a, rank ((rTensor V.V (u B)).app a) = 𝒞.mass B * len ((M.tensor V.V).obj a)) : ∃ K : M.Colouring C 𝒞,
      (∀ V B, K.e V B = (i V).hom ≫ (u B).sec V.V ≫ (i V).inv) ∧ ∀ V B g, K.euler V B g = 𝒞.mass B * (M.tensor V.V).euler g := by
  have large (V : C.Compact) :
      ∀ᶠ a in X.large, ∀ B, rank (((i V).hom ≫ (u B).sec V.V ≫ (i V).inv).app a) = 𝒞.mass B * len ((M.tensor V.V).obj a) := by
    filter_upwards [(M.tensor V.V).isRegular] with a good B
    have := isIso_toSat_app good
    rw [← r, comp_app, comp_app, rank_epi_comp, rank_comp_mono]
    exact (rank_congr (asIso ((M.tensor V.V).toSat.app a)) (asIso ((M.tensor V.V).toSat.app a)) (GrMod.congr_app (toSatOn_satMap _) a)).symm
  refine ⟨⟨fun V B => (i V).hom ≫ (u B).sec V.V ≫ (i V).inv, fun V => ⟨?_, fun A B => ?_, fun d => ?_⟩, fun V => ?_,
    fun B m hu map => (h _ B).secLin (h _ _) hu map m⟩, fun _ _ => rfl, fun V B =>
      congrFun (((M.tensor V.V).isHilbert.smul (𝒞.mass B)).congr ((large V).mono fun _ e => (e B).symm)).hilbert_eq⟩
  · simp [Hom.sec, rules.top]
  · simp [Hom.sec, rules.inf]
  · simp [Hom.sec, rules.sup d]
  obtain ⟨g, hg⟩ := Projective.exists_polarises (X := X)
  exact bounded_of_ray ((M.tensor V.V).saturated .univ) hg.ample
    (((hg.tendsto_large 0).eventually (large V)).mono fun _ e => ⟨_, fun B => ((e B).trans (mul_comm ..)).le⟩).frequently

end Variety.Covering.Operators

end RamanujanBound
