import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.Characters.QuasiCharacters

open NumberField Filter Matrix Topology
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory.Chars
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf isobaricSupport localComponentClass sat tens)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem supp_hecke (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : supp (localComponentClass χ.cusp v) = {BaseChangeAndInduction.ch (lch χ v)} := by
  rw [show localComponentClass χ.cusp v = BaseChangeAndInduction.ch (lch χ v) from CuspFormLocalComponents₂.loc_uniq _ v (χ.isLoc v)]
  exact (cuspidal_charClass (CuspFormLocalComponents₂.continuous_localChar χ v)).supp
def gq {x : Pt} (a : Cl x) : ℂ := BaseChangeAndInduction.cc a (SymplecticTransfer.unif x.v)
theorem gq_ch_nu_eq_cpow_neg {x : Pt} (z : ℂ) : gq (BaseChangeAndInduction.ch (nu x z)) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z) := by
  rw [gq, centralChar_charClass (nu_cont z), nu_unif]
theorem sat_hecke (G : BaseChangeAndInduction.Glob) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) {z : ℂ} (h : lch χ v = nu _ z) :
    (χ.cusp.loc v).Sph ∧ sat (χ.cusp.loc v) = {(SymplecticTransfer.qv v : ℂ) ^ (-z)} := by
  have hz := (G k 1 χ.cusp v one_pos).2.2.2.2.2.2.2.2.2.2.1
  have e : supp (localComponentClass χ.cusp v) = ({z} : Multiset ℂ).map fun z => BaseChangeAndInduction.ch (nu _ z) := by
    rw [supp_hecke, h]; rfl
  obtain ⟨s, e'⟩ := hz _ e (by simp)
  exact ⟨s, e'.trans (by simp)⟩
theorem satake_isobaricOfHecke (G : BaseChangeAndInduction.Glob) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) {z : ℂ} (h : lch χ v = nu _ z) :
    SphI (isobaricOfHecke χ) v ∧ satI (isobaricOfHecke χ) v = {(RamanujanSelberg.q v : ℂ) ^ (-z)} :=
  ⟨fun π m => by rw [Multiset.mem_singleton.1 m]; exact (sat_hecke G χ v h).1,
    (Multiset.singleton_bind _ _).trans (sat_hecke G χ v h).2⟩
theorem unr_ae (G : BaseChangeAndInduction.Glob) (χ : Hecke k) : ∀ᶠ v in cofinite, ∃ z, lch χ v = nu _ z := by
  filter_upwards [CuspFormLocalComponents₂.sph_ae χ.cusp] with v s
  obtain ⟨-, Z, -, hp⟩ := (G k 1 χ.cusp v one_pos).2.2.2.2.2.2.2.2.2.1 s
  rw [supp_hecke] at hp
  obtain ⟨z, -, e⟩ := Multiset.mem_map.1 (hp ▸ Multiset.mem_singleton_self _)
  exact ⟨z, (charClass_injective e).symm⟩
theorem sat_tw (G : BaseChangeAndInduction.Glob) (χ : Hecke k) (π : CF k) (v : AutomorphicTensorProduct.Pl k) {z : ℂ} (h : lch χ v = nu _ z) (s : (π.f.loc v).Sph)
    (s' : ((π.f.tw χ).loc v).Sph) : sat ((π.f.tw χ).loc v) = (sat (π.f.loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-z)) := by
  obtain ⟨-, Z, hZ, hp⟩ := (G k π.rk π.f v π.2).2.2.2.2.2.2.2.2.2.1 s
  obtain ⟨-, Z', hZ', hp'⟩ := (G k π.rk (π.f.tw χ) v π.2).2.2.2.2.2.2.2.2.2.1 s'
  rw [CuspFormLocalComponents₂.localComponent_twist, supp_tw (CuspFormLocalComponents₂.continuous_localChar χ v) (CuspFormLocalComponents₂.rank_localComponent_pos π v), hp, h] at hp'
  have e := congrArg (Multiset.map gq) hp'
  rw [Multiset.map_map, Multiset.map_map, Multiset.map_map] at e
  rw [hZ, hZ', Multiset.map_map]
  refine (Multiset.map_congr rfl fun y _ => (gq_ch_nu_eq_cpow_neg (x := ptV k v) y).symm).trans (e.symm.trans (Multiset.map_congr rfl fun y _ => ?_))
  show gq (BaseChangeAndInduction.tw _ (BaseChangeAndInduction.ch _)) = _ * _
  rw [twist_charClass, ← nu_add, gq_ch_nu_eq_cpow_neg, neg_add, add_comm]
  exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ v))
theorem weakTensor_heckeTwist₂ (G : BaseChangeAndInduction.Glob) (χ : Hecke k) (A : Isob k) : AutomorphicTensorProduct.IsWeakTensorProduct₂ A (isobaricOfHecke χ) (twI χ A) := by
  have a : ∀ᶠ v in cofinite, ∀ π ∈ A.toFinset, (π.f.loc v).Sph ∧ ((π.f.tw χ).loc v).Sph :=
    (eventually_all_finset _).2 fun π _ => (CuspFormLocalComponents₂.sph_ae π.f).and (CuspFormLocalComponents₂.sph_ae (π.f.tw χ))
  filter_upwards [a, unr_ae G χ] with v hv ⟨z, hz⟩
  rw [(satake_isobaricOfHecke G χ v hz).2, tens, satI, satI, twI, Multiset.bind_map, Multiset.bind_assoc]
  refine Multiset.bind_congr fun π m => ?_
  have s := hv π (Multiset.mem_toFinset.2 m)
  refine (sat_tw G χ π v hz s.1 s.2).trans ?_
  simp only [Multiset.map_singleton, Multiset.bind_singleton]
  rfl
theorem cusp_tw (χ η : Hecke k) : η.cusp.tw χ = (η.mul χ).cusp := Subtype.ext (by
  rw [Cusp.tw_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g; simp [mulFn, Hecke.mul, mul_comm])
theorem unit_isobaricOfHecke {χ : Hecke k} (h : UH χ) : AutomorphicTensorProduct.Unit (isobaricOfHecke χ) := fun π m => by
  rw [Multiset.mem_singleton.1 m]
  show χ.cusp.Unitary
  rw [← χ.one_tw]
  exact CuspFormLocalComponents₂.tw_unitary _ χ h (UC.one k).2.2
end LocalLanglandsTheory.Chars
