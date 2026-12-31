import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.AwayFromEll
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

noncomputable section
namespace MainClauses.ArithmeticGeometry.Place
open LocalCorrespondence (LF LocalFieldModel)
open LocalCorrespondence.LF (deg)

namespace GrothendieckMonodromyTheorem
variable {x : LF} (M : LocalFieldModel x)

theorem inertia (w : x.W) : deg w = 0 ↔ (M.θ w).val ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P := by
  rw [← M.deg]
  exact (WeilDeligneTheory.weil.ker M.pt _ (M.θ w).2).1

theorem frobenius (Φ : x.W) : deg Φ = -1 ↔ CharactersWithLocalConditions.IsFrob M.pt.k M.pt.P (M.θ Φ).val⁻¹ := by
  rw [← (WeilDeligneTheory.weil.ker M.pt _ (inv_mem (M.θ Φ).2)).2, LocalCorrespondence.WeilGroupIsoSurjective.deg_inv (M.θ Φ).2, M.deg, neg_eq_iff_eq_neg]

theorem lift {g : CharactersWithLocalConditions.G} (h : g ∈ M.pt.W) : ∃ w, (M.θ w).val = g := (M.θ.surjective ⟨g, h⟩).imp fun _ => congrArg _

theorem smooth {E : Type} [Field E] (i : E →+* ℂ) {n : ℕ} (ρ : x.W →* Matrix (Fin n) (Fin n) E) :
    IsOpen {w | ρ w = 1} ↔ WeilDeligneTheory.Smooth (ρ.comp M.θ.symm.toMonoidHom) :=
  have e (A : Matrix (Fin n) (Fin n) E) : i.mapMatrix A = 1 ↔ A = 1 := map_eq_one_iff _ (Matrix.map_injective i.injective)
  (iff_of_eq (congrArg IsOpen (Set.ext fun _ => (e _).symm))).trans ((M.sm n (i.mapMatrix.toMonoidHom.comp ρ)).trans
    (exists_congr fun _ => and_congr_right fun _ => forall₃_congr fun _ _ _ => e _))

theorem continuous : Continuous (fun w => (M.θ w).val) ∧
    Continuous fun g : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P => M.θ.symm ⟨g, (WeilDeligneTheory.weil.le M.pt).1 g.2⟩ := by
  obtain ⟨res, eq, a, b⟩ := LocalCorrespondence.dw1 LocalCorrespondence.cof LocalCorrespondence.emb LocalCorrespondence.resInj x _ _ _ M.pre
  have e (w : x.W) : (res w.1.1).val = (M.θ w).val := AlgEquiv.ext fun z => M.ι.injective ((eq _ z).trans (M.eq w z).symm)
  refine ⟨(continuous_subtype_val.comp (a.comp (continuous_fst.comp continuous_subtype_val))).congr e, continuous_induced_rng.2 (continuous_prodMk.2
    ⟨(b.comp (continuous_inclusion ((WeilDeligneTheory.weil.le M.pt).1.trans (WeilDeligneTheory.weil.le M.pt).2))).congr fun g => ?_, (continuous_const (y := 1)).congr fun g => ?_⟩)⟩
  · exact res.symm_apply_eq.2 (Subtype.ext ((e _).trans (congrArg _ (M.θ.apply_symm_apply ⟨g, (WeilDeligneTheory.weil.le M.pt).1 g.2⟩))).symm)
  · exact ((inertia M _).2 (by rw [M.θ.apply_symm_apply]; exact g.2)).symm

theorem coe {A B : Type} [Group A] [Group B] {H : Subgroup A} {H' : Subgroup B} (θ : H ≃* H') (Φ s : H) (a : ℤ) :
    (θ (Φ ^ a * s)).val = (θ Φ).val ^ a * (θ s).val := by simp

theorem isGrothendieck_iff {y : WeilDeligneTheory.Pt} (h : M.pt = y) {ℓ r : ℕ} [Fact ℓ.Prime] {R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)}
    {S : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} (along : ∀ w, S (M.θ w).val = (R w.1.1).val) {V U} (flat : AgreesOnModel (y := y) M V U) :
    IsGrothendieck R V ↔ WeilDeligneTheory.IsAttachedWeilDeligne y.k y.P S U := by
  subst h
  have le := (WeilDeligneTheory.weil.le M.pt).1
  constructor
  · rintro ⟨Φ, t, dΦ, add, cont, ⟨s₀, d₀, ne⟩, eq⟩
    let t' := WeilDeligneTheory.subgroupExtendByZero₃ fun g : M.pt.W => t (M.θ.symm g)
    have e' (g : M.pt.W) : t' g.val = t (M.θ.symm g) := dite_eq_left g.2
    have e (w : x.W) : t' (M.θ w).val = t w := (e' _).trans (congrArg t (M.θ.symm_apply_apply w))
    refine ⟨(M.θ Φ).val, t', (frobenius M Φ).1 dΦ, ⟨fun a ha b hb => ?_, ?_, _, (inertia M s₀).1 d₀, (e s₀).trans_ne ne⟩, fun a s hs w hw => ?_⟩
    · obtain ⟨a, rfl⟩ := lift M (le ha)
      obtain ⟨b, rfl⟩ := lift M (le hb)
      rw [← Subgroup.coe_mul, ← map_mul, e, e, e, add a b ((inertia M a).2 ha) ((inertia M b).2 hb)]
    · exact continuousOn_iff_continuous_domRestrict.2 ((cont.comp_continuous (continuous M).2 fun g =>
        (inertia M _).2 (by rw [M.θ.apply_symm_apply]; exact g.2)).congr fun g => (e' ⟨g, le g.2⟩).symm)
    · obtain ⟨s, rfl⟩ := lift M (le hs)
      rw [← coe M.θ] at hw
      rw [flat.2 _ w hw, hw, along, e, flat.1, eq a s ((inertia M s).2 hs)]
  · rintro ⟨F, t, frob, ⟨add, cont, s₀, d₀, ne⟩, eq⟩
    obtain ⟨Φ, rfl⟩ := lift M (inv_mem_iff.1 (Subgroup.subset_closure frob : F⁻¹ ∈ M.pt.W))
    obtain ⟨s₀, rfl⟩ := lift M (le d₀)
    refine ⟨Φ, fun w => t (M.θ w).val, (frobenius M Φ).2 frob, fun a b ha hb => ?_,
      cont.comp (continuous M).1.continuousOn fun w => (inertia M w).1, ⟨s₀, (inertia M s₀).2 d₀, ne⟩, fun a s hs => ?_⟩
    · exact (congrArg (fun g : M.pt.W => t g.val) (M.θ.map_mul a b)).trans (add _ ((inertia M a).1 ha) _ ((inertia M b).1 hb))
    · rw [← along, eq a _ ((inertia M s).1 hs) _ (coe M.θ Φ s a), flat.2 _ _ rfl, flat.1]

end GrothendieckMonodromyTheorem
open GrothendieckMonodromyTheorem

theorem st_flat : St_flat := by
  rintro x M _ rfl
  refine ⟨fun w => (lift M w.2).imp fun _ => .symm, fun _ => ⟨_, rfl⟩, fun w => ⟨M.deg w, inertia M w⟩,
    fun s s' h => inv_mul_eq_one.1 (LocalCorrespondence.resInj x M.ι _ fun z => s.symm_apply_eq.2 (h z).symm), fun E _ i n => ⟨fun V => ?_, fun U => ?_⟩⟩
  · refine ⟨⟨V.ρ.comp M.θ.symm.toMonoidHom, V.N, (smooth M i _).1 V.smooth, V.nil, fun w => ?_⟩, rfl,
      fun w w' h => congrArg V.ρ (M.θ.symm_apply_eq.2 (Subtype.ext h))⟩
    have h := V.rel (M.θ.symm w)
    rwa [← M.deg, ← M.q, M.θ.apply_symm_apply] at h
  · refine ⟨⟨U.ρ.comp M.θ.toMonoidHom, U.N, (smooth M i _).2 (U.smooth.imp fun _ h => ⟨h.1, fun g a b => ?_⟩), U.nil, fun w => ?_⟩, rfl,
      fun w w' h => congrArg U.ρ (Subtype.ext h)⟩
    · exact (congrArg U.ρ (M.θ.apply_symm_apply g)).trans (h.2 g a b)
    · rw [← M.deg, ← M.q]
      exact U.rel (M.θ w)

theorem st_grothendieck : St_grothendieck := by
  intro x M k _ u h ℓ r _ R S along
  obtain ⟨-, onto, -, -, flat⟩ := st_flat x M _ h
  have same (w : x.W) : matrixOf S (M.θ w).val = (R w.1.1).val := by
    obtain ⟨w', e⟩ := onto w
    obtain ⟨g, hg⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := k) ((WeilDeligneTheory.weil.le _).2 w'.2).2
    rw [along w.1.1 g fun z => (congrArg M.ι (AlgEquiv.congr_fun (hg.trans e) z)).trans (M.eq w z), ← e, ← hg, ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict]
  refine ⟨fun V U => isGrothendieck_iff M h same, fun cont away => ?_⟩
  obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨down, up⟩ := flat _ ι.toRingHom r
  refine ⟨?_, fun V V' hV hV' => ?_⟩
  · obtain ⟨U, hU⟩ := exists_isWeilDeligne_of_ne_residueChar (v := u) cont fun e => away ((FontaineMazurTheory.Automorphy.Completion.natCast_mem_iff u ℓ).2 e.dvd)
    exact (up U).imp fun V f => (isGrothendieck_iff M h same f).2 hU
  obtain ⟨U, f⟩ := down V
  obtain ⟨U', f'⟩ := down V'
  have := (WeilDeligneTheory.ptV k u).max
  obtain ⟨X, a, b⟩ := WeilDeligneTheory.iso_of_isAttachedWeilDeligne (fun m => away ((WeilDeligneTheory.ptV k u).ov.le (by rwa [← map_natCast (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb)] at m)))
    ((isGrothendieck_iff M h same f).1 hV) ((isGrothendieck_iff M h same f').1 hV')
  refine ⟨X, (f.1 ▸ f'.1 ▸ a.symm : V'.N * X.val = X.val * V.N), fun w => ?_⟩
  obtain ⟨w', e⟩ := onto w
  exact (f.2 w w' e ▸ f'.2 w w' e ▸ (b w').symm : V'.ρ w * X.val = X.val * V.ρ w)

end MainClauses.ArithmeticGeometry.Place
