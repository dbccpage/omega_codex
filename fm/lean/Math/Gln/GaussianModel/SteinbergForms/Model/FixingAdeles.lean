import Gln.GaussianModel.SteinbergForms.Legs.Main
import Gln.GaussianModel.SteinbergForms.Legs.Points.Basic
import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition

noncomputable section

namespace SteinbergForms
open NumberField GaussianFoundations GaussianFoundations.Ideles CM

variable [Datum]

def Full.toAddr : (Full D)ˣ →* Addrˣ := Units.map Full.addr.toMonoidHom

def Full.toGc : NormOneGroup D FullAdeleRing →* LeafGroup := G.toGc.comp Full.toG

@[simp] theorem Full.toAddr_val (g : NormOneGroup D FullAdeleRing) : Full.toAddr g.1 = (Full.toG g).1 := rfl
@[simp] theorem Full.toGc_toG (g) : G.toGc (Full.toG g) = Full.toGc g := rfl
@[fun_prop] theorem Full.continuous_toAddr : Continuous Full.toAddr := Units.continuous_map Full.continuous_addr

theorem Full.isOpenQuotientMap_toGc : IsOpenQuotientMap Full.toGc :=
  G.isOpenQuotientMap_toGc.comp ⟨toG_surjective, continuous_toG, toG.isOpenMap_of_sigmaCompact toG_surjective continuous_toG⟩

theorem Full.fin_addr_eq_iff {v} (h : v ∉ lams) {x : Full D} {r : v.adicCompletion F} :
    Addr.fin v h (Full.addr x) = algebraMap _ _ r ↔ Addr.fin v (Finset.notMem_empty v) x = algebraMap _ _ r := by
  have k {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] (y : Alg B Scal) :
      Addr.fin v h y = algebraMap _ _ r ↔ Scal.single lams v 1 • y = Scal.single lams v 1 • algebraMap Scal _ (Scal.single lams v r) := by
    rw [← Addr.single_fin h, ← Addr.single_fin h, (Function.LeftInverse.injective (Addr.fin_single h)).eq_iff]; simp
  rw [k, Full.addr_apply, ← agree.commutes, ← map_smul agree, ← map_smul agree, agree.injective.eq_iff, ← k]
  exact iff_of_eq (congrArg (· = _) (Alg.ext_coord fun i => by simp [Alg.coord_map]))

def Theta.Pattern.AtLevel {K : Lin} [Tensor K] (p : Theta.Pattern K D) : Prop :=
  ∃ k, addrLevel ^ k • p.probe ∈ lattice 1 ∧ ∀ a, addrLevel ^ k • p.site a ∈ lattice 1

namespace Model

theorem dilate_add (s t) : dilate (s + t) = dilate s * dilate t := by simp only [dilate, neg_add, add_div, realIdele_add, map_mul]
theorem dilate_comm (t g) : dilate t * g = g * dilate t := Units.ext (Algebra.commutes ..)

@[fun_prop] theorem continuous_dilate : Continuous dilate :=
  continuous_central.comp ((Units.continuous_map Away.continuous_proj).comp (continuous_realIdele.comp (by fun_prop)))

theorem dilate_mem (t) : dilate t ∈ CM.units := fun v _ => by simp [dilate, ev_realIdele]
theorem mem_units (g : NormOneGroup D FullAdeleRing) : g.1 ∈ CM.units := fun v _ => by simp

theorem modulus_dilate (t) : modulus (dilate t) = Real.exp t := by
  have : Away.idele (unitReducedNorm (dilate t)) = realIdele F (-t / n) ^ n :=
    Units.ext (Adele.ext (by simp [Away.val_idele, dilate, ← Away.inf_apply]) fun v => by
      simp [Away.val_idele, dilate, Away.ev_idem, ← Away.fin_apply (Finset.notMem_empty v)])
  refine (congrArg inorm this).trans ?_
  rw [map_pow, inorm_realIdele, ← Real.exp_nat_mul, neg_div, neg_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n_ne_zero)]

theorem conj_central (z g) : LeafGroup.conj (Full.toAddr (central z)) g = g := by
  obtain ⟨g, rfl⟩ := Full.isOpenQuotientMap_toGc.surjective g
  refine congrArg G.toGc (Subtype.ext (mul_inv_eq_of_eq_mul ?_))
  exact (Commute.map (Units.ext (Algebra.commutes ..) : Commute (central z) g.1) Full.toAddr).eq

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] (C : TrueCover O) [C.Large] {p : NeutralPattern O}

set_option maxHeartbeats 400000 in
theorem farValue_unseen (l : p.AtLevel) {h : NormOneGroup D FullAdeleRing} (e : Full.toGc h = 1) (g t) : C.farValue p (h.1 * g, t) = C.farValue p (g, t) := by
  obtain ⟨j, a, b⟩ := l
  obtain ⟨k, r, e⟩ : ∃ k : NormOneGroup D FullAdeleRing, g * k.1 = h.1 * g ∧ Full.toGc k = 1 := ⟨G.conj g⁻¹ h, show g * (g⁻¹ * h.1 * g⁻¹⁻¹) = _ by group,
    G.toGc_eq_one.2 (show Full.toAddr (g⁻¹ * h.1 * g⁻¹⁻¹) ∈ _ by
      rw [map_mul, map_mul, map_inv _ g⁻¹]; exact Subgroup.Normal.conj_mem inferInstance _ (G.toGc_eq_one.1 e) _)⟩
  obtain ⟨-, s, one⟩ := G.mem_unseen.1 (G.toGc_eq_one.1 e)
  refine C.farValue_congr _ fun x B => ?_
  simp only [← r, CM.far, ← mul_assoc]
  refine val_mul_central O.W (p.map (GaussianFoundations.Integers.constants O.L).incl) (mem_units k) (fun w => ?_) (coprime_addrLevel.pow_left j) (fun v _ m => ?_)
    (Set.forall_mem_insert.2 ⟨a, Set.forall_mem_range.2 b⟩) (x * g) B 1 t
  · obtain ⟨r, one, s⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (ArchimedeanGroup.ofD_eq_one.1 ((proj_toG k).symm.trans (by simp [e])) w)
    refine Eq.subst (motive := (· ∈ Matrix.unitaryGroup (Fin n) ℂ)) s ?_
    simp [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one one Fintype.card_ne_zero]
  rw [mem_primesOverEll] at m
  obtain ⟨r, f⟩ := s v (notMem_excludedPlaces m) m
  exact ⟨r, (Full.fin_addr_eq_iff _).1 f, (pow_eq_one_iff_of_nonneg (norm_nonneg r) n_ne_zero).1 (by simpa using congr(‖reducedNorm₂ $f.symm‖)),
    fun q => (algebraMap _ (Alg D' (v.adicCompletion F))).injective (by rw [← f, one v _ (v.isPrime.mem_of_pow_mem j (by simpa using q)), map_one])⟩

end Model
end SteinbergForms
