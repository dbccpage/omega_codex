import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.LineQuotient
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.KoszulHomology
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.CompleteIntersection

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Excess exteriorPower
variable {k : Type} [CommRing k] {X : Variety k} {E : X.Mod} {c : ℕ} {J : Ideal X.A} {x : X.Point} {S : Set X.Point}

theorem IsLocalCompleteIntersectionOf.reg (h : X.IsLocalCompleteIntersectionOf J c) (hx : x ∈ X.zeros J) : Reg x.ideal J c := by
  obtain ⟨l, h, e⟩ := h x hx
  obtain ⟨s, rfl⟩ : ∃ s : Fin c → X.Form, .ofFn s = l := e ▸ ⟨_, List.ofFn_get l⟩
  refine ⟨fun j => algebraMap X.A _ (s j).val, ?_, fun j => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.ideal _).2 (hx (h.mem _ (by simp))), ?_⟩
  · simpa [comp_def] using (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff x.Ring x.Ring _).2 h.regular
  · exact h.map_eq.symm.trans (congrArg Ideal.span (by ext; simp))

theorem _root_.RamanujanBound.Excess.down_one (φ : E →ₗ[X.A] X.A) (z) : zeroEquiv X.A E (down φ 0 z) = φ (oneEquiv X.A E z) := by
  induction z using pow_induction with
  | of w => rw [oneEquiv_ιMulti, ιMulti_succ, down_up (contraction_of_degree_zero ..)]; simp
  | _ => simp only [map_zero, map_add, map_smul, *]

theorem Mod.wedgeChain_zero [X.Homog J] (v : E ⟶ X.O) (le : v.hom.range ≤ J) (z) : (E.wedgeZero.hom ≫ X.O.toQuot J) ((wedgeChain v).d 0 z) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (le ⟨_, (down_one v.hom z).symm⟩)

theorem BundleOfRank.resolves [X.Homog J] (h : X.BundleOfRank E c) (v : E ⟶ X.O) (r : X.IsLocalCompleteIntersectionOf J c) (le : v.hom.range ≤ J)
    (s : ∀ x ∈ S, ∀ a ∈ J, ∃ b ∉ x.ideal, b * a ∈ v.hom.range) : (Mod.wedgeChain v).Resolves (E.wedgeZero.hom ≫ X.O.toQuot J) S := by
  have zero := Mod.wedgeChain_zero v le
  refine ⟨zero, .of_surjective (J.mkQ_surjective.comp (zeroEquiv X.A E).surjective), (exactOn_iff zero).2 fun x hx z hz => ?_,
    fun n => (exactOn_iff (down_down v.hom)).2 fun x hx z hz => ?_⟩
  · obtain ⟨b, hb, m, q⟩ := s x hx _ ((Submodule.Quotient.mk_eq_zero _).1 hz)
    exact ⟨b, hb, (oneEquiv X.A E).symm m, (zeroEquiv X.A E).injective ((down_one ..).trans (by rw [LinearEquiv.apply_symm_apply, map_smul]; exact q))⟩
  by_cases m : J ≤ x.ideal
  · have := h.finite
    have := h.flat.free (Set.mem_univ x)
    exact ((r.reg m).of_le le (s x hx)).exact (h.rank x) hz
  · obtain ⟨a, ha, n⟩ := SetLike.not_le_iff_exists.1 m
    obtain ⟨b, hb, m, q⟩ := s x hx a ha
    exact ⟨_, q ▸ x.isPrime.mul_notMem hb n, _, down_up congr($(hz).1) m⟩

theorem IsAdditive.eulerClass_of_isLocalCompleteIntersectionOf [IsNoetherianRing X.A] {B : Type*} [AddCommGroup B] {l : X.Mod → B} (hl : IsAdditive .univ l)
    (h : X.BundleOfRank E c) (v : E ⟶ X.O) (r : X.IsLocalCompleteIntersectionOf v.hom.range c) : E.eulerClass l = l (Mod.coker v) := by
  have : X.Homog v.hom.range := .of_mod inferInstance
  have := h.finite
  rw [← (h.resolves v r le_rfl fun x _ a h => ⟨1, x.ideal.one_notMem, by rwa [one_mul]⟩).altSum_eq hl (onAll _)]
  exact (Chain.altSum_H (K := Mod.wedgeChain v) hl ⟨fun n => onAll (E.wedge n), (Filter.eventually_gt_atTop c).mono fun _ => h.null_wedge⟩).symm

end RamanujanBound.Variety
