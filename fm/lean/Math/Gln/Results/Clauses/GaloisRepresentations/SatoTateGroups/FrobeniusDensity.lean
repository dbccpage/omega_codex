import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ShapiroLemma
import Gln.Reciprocity.LocalLanglands.WeilGroups.LocalMaps
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Uniqueness

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)

theorem s_dense : St_dense := fun k _ ℓ hℓ => by
  have ev : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, (ℓ : 𝓞 k) ∉ v.asIdeal :=
    (Ideal.finite_factors (I := .span {(ℓ : 𝓞 k)}) (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 hℓ.out.ne_zero))).subset
      fun v h => Ideal.dvd_span_singleton.2 (not_not.1 h)
  refine ⟨ev, dense_iff_inter_open.2 fun O o ⟨g, hg⟩ => ?_⟩
  obtain ⟨C, clopen, mem, sub⟩ := compact_exists_isClopen_in_isOpen o hg
  by_contra no
  have e := ReciprocityAllWeights.GaloisAwayFromEll.eq_of_frobenius ((continuous_boolIndicator_iff_isClopen C).2 clopen) (continuous_const (y := false))
    (ev.mono fun v a 𝔓 max lies s acts => (C.notMem_iff_boolIndicator _).1 fun m => no ⟨_, sub m, v, a, 𝔓, max, lies, by rwa [inv_inv]⟩)
  exact (C.notMem_iff_boolIndicator g).2 (congrFun e g) mem

theorem Generic.frobenius {P : Ideal (𝓞 Qb)} [P.IsMaximal] {p f : ℕ} (hp : p.Prime) (m : (p : 𝓞 Qb) ∈ P) {τ : GQ} (h : Deg P (p ^ f) τ 1) (x) : τ • x - x ^ p ^ f ∈ P := by
  obtain ⟨a, b, e, h⟩ := WeilAux.deg_iff.1 h
  obtain rfl : a = b + 1 := by omega
  have := Fact.mk hp
  have : CharP (𝓞 Qb ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
  refine pow_eq_zero_iff (pow_ne_zero (f * b) hp.ne_zero) |>.1 ?_
  rw [sub_pow_char_pow, pow_mul p, h, pow_succ' (p ^ f), pow_mul _ (p ^ f), sub_self]

theorem s_gal : St_gal := fun D k _ c => by
  let γ : Transfer.Grp D k →ₜ* AbsGaloisGroupOf k := ⟨(LGroupGaloisRepresentations.gal c).symm.toMonoidHom.comp (D.gal.subgroupComap (Gal k)),
    (LGroupGaloisRepresentations.ShapiroLemma₂.continuous_gal_symm c).comp (((WeilAux.gal_cont D).comp continuous_subtype_val).subtype_mk _)⟩
  have app (z a) : γ z (c a) = c (D.gal z a) := congrArg (fun b => c (D.gal z b)) (c.symm_apply_apply a)
  refine ⟨γ, (LGroupGaloisRepresentations.gal c).symm.surjective.comp (D.gal.subgroupComap_surjective _ D.onto), app, ?_⟩
  rintro v z ⟨p, x, σ, u, w, e⟩
  obtain ⟨max, m⟩ := WeilAux.prime_max D p x
  obtain ⟨f, hf⟩ := WeilAux.absNorm_eq v p.2 ((w.1 _).2 (by rwa [map_natCast]))
  let j := RingOfIntegers.mapRingEquiv c.symm.toRingEquiv
  refine ⟨(D.prime p x).comap j, Ideal.comap_isMaximal_of_surjective j j.surjective, ⟨Ideal.ext fun a => (w.1 a).trans ?_⟩, fun y => ?_⟩
  · rw [show RingOfIntegers.mapRingHom (inc k) a = j (algebraMap _ _ a) from RingOfIntegers.ext (c.symm.commutes a).symm]
    rfl
  have d := WeilAux.deg_inv w.2.2
  rw [neg_neg, hf] at d
  have act : j ((γ z)⁻¹ • y) = σ⁻¹ • j y := RingOfIntegers.ext <| by
    have := app z⁻¹ (c.symm y)
    rw [c.apply_symm_apply, map_inv, Subgroup.coe_inv, map_inv, e, WeilAux.loc_gal D p x σ u (WeilAux.inW_of_weil D k _ v p x σ _ w)] at this
    exact c.symm_apply_eq.2 this
  rw [Ideal.mem_comap, map_sub, map_pow, act, hf]
  exact Generic.frobenius p.2 m d _

end MainClauses.ArithmeticGeometry.Name
