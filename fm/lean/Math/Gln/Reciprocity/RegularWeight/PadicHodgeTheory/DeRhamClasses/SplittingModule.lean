import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.OpenSubgroupCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.ArtinConductorInduction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.FreeModulesOverPGroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.PadicCompletion
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.PadicLogarithm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.AdditiveMapCount
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.SenTheorem
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.ContinuityAndComponents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.MatrixFiltration
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.CocycleBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.LowerBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ExtensionVanishing
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.PositiveSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.AdmissibleSummands
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.TermsToOneIndex
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.BoundedBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
section

set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace PhiModuleTheory.X.SplittingModuleConstruction
variable {W Q J : Type} [Group W] [Group Q] [AddCommGroup J]

structure Data (π : W →* Q) (a : Representation ℤ W J) (r : W → J) (t : Q → W) : Prop where
  sec : ∀ q, π (t q) = q
  one : t 1 = 1
  add : ∀ m n, π m = 1 → π n = 1 → r (m * n) = r m + r n
  eqv : ∀ g n, π n = 1 → r (g * n * g⁻¹) = a g (r n)
  sur : ∀ j, ∃ n, π n = 1 ∧ r n = j

variable {π : W →* Q} {a : Representation ℤ W J} {r : W → J} {t : Q → W}

theorem Data.r_one (h : Data π a r t) : r 1 = 0 := by
  have := h.add 1 1 (map_one _) (map_one _)
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem Data.triv (h : Data π a r t) {n : W} (hn : π n = 1) (j : J) : a n j = j := by
  obtain ⟨m, hm, rfl⟩ := h.sur j
  have e := h.add (n * m * n⁻¹) n (by simp [hn, hm]) hn
  rw [inv_mul_cancel_right, h.add n m hn hm, h.eqv n m hm, add_comm] at e
  exact (add_right_cancel e).symm

theorem Data.a_eq (h : Data π a r t) {g g' : W} (e : π g = π g') (j : J) : a g j = a g' j := by
  have : g = g * g'⁻¹ * g' := by simp
  rw [this, map_mul, Module.End.mul_apply, h.triv (by simp [e])]

variable (π r t) in
def factorSet₂ (g : W) (q : Q) : J := r (g * t q * (t (π g * q))⁻¹)

theorem Data.factorSet_mul (h : Data π a r t) (g g' : W) (q : Q) :
    factorSet₂ π r t (g * g') q = a g (factorSet₂ π r t g' q) + factorSet₂ π r t g (π g' * q) := by
  unfold factorSet₂
  rw [← h.eqv _ _ (by simp [h.sec]), ← h.add _ _ (by simp [h.sec, mul_assoc]) (by simp [h.sec, mul_assoc])]
  congr 1
  simp [mul_assoc]

theorem factorSet_of_mem_ker {n : W} (hn : π n = 1) (q : Q) : factorSet₂ π r t n q = r n := by
  simp [factorSet₂, hn]

variable [Fintype Q]

variable (π a r t) in
def splittingModuleAction (g : W) : (J × (Q → ℤ)) →ₗ[ℤ] (J × (Q → ℤ)) where
  toFun x := (a g x.1 + ∑ q, x.2 q • factorSet₂ π r t g q, fun q => x.2 ((π g)⁻¹ * q))
  map_add' x y := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply, smul_add,
      Finset.smul_sum, smul_eq_mul, mul_smul]

theorem splittingModuleAction_apply (g : W) (x : J × (Q → ℤ)) : splittingModuleAction π a r t g x =
    (a g x.1 + ∑ q, x.2 q • factorSet₂ π r t g q, fun q => x.2 ((π g)⁻¹ * q)) := rfl

variable (J Q) in
def splittingModuleAugmentation : (J × (Q → ℤ)) →ₗ[ℤ] ℤ where
  toFun x := ∑ q, x.2 q
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem augm_apply_eq_sum (x : J × (Q → ℤ)) : splittingModuleAugmentation Q J x = ∑ q, x.2 q := rfl

theorem augm_actM (g : W) (x : J × (Q → ℤ)) : splittingModuleAugmentation Q J (splittingModuleAction π a r t g x) = splittingModuleAugmentation Q J x :=
  Equiv.sum_comp (Equiv.mulLeft (π g)⁻¹) x.2

theorem Data.act_mul (h : Data π a r t) (g g' : W) (x : J × (Q → ℤ)) :
    splittingModuleAction π a r t (g * g') x = splittingModuleAction π a r t g (splittingModuleAction π a r t g' x) := by
  refine Prod.ext ?_ (funext fun q => by simp [splittingModuleAction_apply, mul_assoc])
  simp only [splittingModuleAction_apply, h.factorSet_mul, map_add, map_sum, map_zsmul, smul_add, Finset.sum_add_distrib,
    map_mul, Module.End.mul_apply, add_assoc]
  congr 2
  rw [← Equiv.sum_comp (Equiv.mulLeft (π g')) fun q => x.2 ((π g')⁻¹ * q) • factorSet₂ π r t g q]
  simp

theorem Data.act_ker (h : Data π a r t) {n : W} (hn : π n = 1) (x : J × (Q → ℤ)) :
    splittingModuleAction π a r t n x = x + (splittingModuleAugmentation Q J x • r n, 0) := by
  refine Prod.ext ?_ (funext fun q => by simp [splittingModuleAction_apply, hn])
  simp only [splittingModuleAction_apply, factorSet_of_mem_ker hn, h.triv hn, Prod.fst_add, augm_apply_eq_sum, Finset.sum_smul]

theorem Data.act_eq (h : Data π a r t) {g g' : W} (e : π g = π g') {x : J × (Q → ℤ)}
    (hx : splittingModuleAugmentation Q J x = 0) : splittingModuleAction π a r t g x = splittingModuleAction π a r t g' x := by
  have : g = g * g'⁻¹ * g' := by simp
  rw [this, h.act_mul, h.act_ker (by simp [e]), augm_actM, hx, zero_smul]
  exact add_zero _

variable (J Q) in
abbrev Spl : Type := LinearMap.ker (splittingModuleAugmentation Q J)

def Data.rho (h : Data π a r t) : Representation ℤ Q (Spl Q J) where
  toFun q := (splittingModuleAction π a r t (t q)).restrict fun x hx => by
    rw [LinearMap.mem_ker, augm_actM]; exact hx
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    show splittingModuleAction π a r t (t 1) x = x
    rw [h.one, h.act_ker (map_one _), h.r_one, smul_zero]
    exact add_zero _)
  map_mul' q q' := LinearMap.ext fun x => Subtype.ext (by
    show splittingModuleAction π a r t (t (q * q')) x = splittingModuleAction π a r t (t q) (splittingModuleAction π a r t (t q') x)
    rw [← h.act_mul]
    exact h.act_eq (by simp [h.sec]) x.2)

theorem Data.rho_val (h : Data π a r t) (g : W) (x : Spl Q J) :
    (h.rho (π g) x : J × (Q → ℤ)) = splittingModuleAction π a r t g x := h.act_eq (h.sec _) x.2

variable (Q) in
def inj0 : J →+ Spl Q J where
  toFun j := ⟨(j, 0), by simp [augm_apply_eq_sum]⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (by simp)

theorem splittingModuleInclusion_injective : Function.Injective (inj0 Q : J → Spl Q J) := fun _ _ e =>
  congrArg (fun x : Spl Q J => x.1.1) e

theorem Data.rho_inj (h : Data π a r t) (g : W) (j : J) : h.rho (π g) (inj0 Q j) = inj0 Q (a g j) :=
  Subtype.ext ((h.rho_val g _).trans (Prod.ext (by simp [splittingModuleAction_apply, inj0]) rfl))

variable (π a r t) in
def universalCocycle₂ (g : W) : Spl Q J := ⟨splittingModuleAction π a r t g (0, Pi.single 1 1) - (0, Pi.single 1 1), by
  rw [LinearMap.mem_ker, map_sub, augm_actM, sub_self]⟩

theorem Data.d_mul (h : Data π a r t) (g g' : W) :
    universalCocycle₂ π a r t (g * g') = universalCocycle₂ π a r t g + h.rho (π g) (universalCocycle₂ π a r t g') := Subtype.ext (by
  rw [Submodule.coe_add, h.rho_val]
  simp only [universalCocycle₂, h.act_mul, map_sub]
  abel)

theorem Data.d_ker (h : Data π a r t) {n : W} (hn : π n = 1) : universalCocycle₂ π a r t n = inj0 Q (r n) :=
  Subtype.ext (by
    simp only [universalCocycle₂, h.act_ker hn, add_sub_cancel_left, augm_apply_eq_sum]
    simp [inj0])

theorem Data.d_val (h : Data π a r t) (g : W) : (universalCocycle₂ π a r t g : J × (Q → ℤ)) =
    (r (g * (t (π g))⁻¹), Pi.single (π g) 1 - Pi.single 1 1) := by
  refine Prod.ext ?_ (funext fun q => ?_)
  · simp [universalCocycle₂, splittingModuleAction_apply, Pi.single_apply, factorSet₂, h.one]
  · simp [universalCocycle₂, splittingModuleAction_apply, Pi.single_apply, inv_mul_eq_one, eq_comm (a := π g)]

theorem Data.gen (h : Data π a r t) (P : AddSubgroup (Spl Q J)) (hP : ∀ g, universalCocycle₂ π a r t g ∈ P)
    (x : Spl Q J) : x ∈ P := by
  obtain ⟨n, hn, e⟩ := h.sur x.1.1
  have : x = universalCocycle₂ π a r t n + ∑ q, x.1.2 q • universalCocycle₂ π a r t (t q) := Subtype.ext (by
    have hx : ∑ q, x.1.2 q = 0 := x.2
    rw [h.d_ker hn, e, Submodule.coe_add, Submodule.coe_sum]
    refine Prod.ext ?_ (funext fun q => ?_)
    · simp [inj0, Prod.fst_sum, h.d_val, h.sec, h.r_one]
    · simp [inj0, Prod.snd_sum, h.d_val, h.sec, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
        ← Finset.sum_mul, hx])
  rw [this]
  exact P.add_mem (hP _) (P.sum_mem fun q _ => P.zsmul_mem (hP _) _)

theorem quot_iso : Nonempty ((Spl Q J ⧸ (inj0 Q : J →+ Spl Q J).range) ≃+ (Fin (Fintype.card Q - 1) → ℤ)) := by
  let f : Spl Q J →+ ({q : Q // q ≠ 1} → ℤ) :=
    { toFun := fun x q => x.1.2 q, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have sp : ∀ u : Q → ℤ, ∑ q, u q = u 1 + ∑ q : {q : Q // q ≠ 1}, u q := fun u =>
    Fintype.sum_eq_add_sum_subtype_ne u 1
  have hs : Function.Surjective f := fun v => by
    refine ⟨⟨(0, fun q => if h : q = 1 then -∑ q', v q' else v ⟨q, h⟩), ?_⟩, funext fun q => dif_neg q.2⟩
    rw [LinearMap.mem_ker, augm_apply_eq_sum, sp]
    simp only []
    rw [dif_pos trivial, neg_add_eq_zero]
    exact Finset.sum_congr rfl fun q _ => by rw [dif_neg q.2]
  have hk : (inj0 Q : J →+ Spl Q J).range = f.ker := by
    ext x
    refine ⟨fun ⟨j, e⟩ => e ▸ rfl, fun hx => ⟨x.1.1, Subtype.ext (Prod.ext rfl (funext fun q => ?_))⟩⟩
    have h0 : ∀ q : {q : Q // q ≠ 1}, x.1.2 q = 0 := fun q => congrFun hx q
    by_cases hq : q = 1
    · have hx : ∑ q, x.1.2 q = 0 := x.2
      rw [sp, Finset.sum_eq_zero fun q _ => h0 q, add_zero] at hx
      exact hq ▸ hx.symm
    · exact (h0 ⟨q, hq⟩).symm
  have hc : Fintype.card {q : Q // q ≠ 1} = Fintype.card Q - 1 := by
    simp [Fintype.card_subtype_compl]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective f hs).trans
      (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFinOfCardEq hc).symm).toAddEquiv)⟩
end PhiModuleTheory.X.SplittingModuleConstruction
end
end
section

open scoped Classical
noncomputable section
namespace PhiModuleTheory.X.SplittingModuleConstruction
variable {W Q J : Type} [Group W] [Group Q] [AddCommGroup J]
variable {π : W →* Q} {a : Representation ℤ W J} {r : W → J} {t : Q → W} [Fintype Q]

variable (π r t) in
def transferSum (g : W) : J := ∑ q, r (t q * g * (t (q * π g))⁻¹)

theorem Data.d_left (h : Data π a r t) {n : W} (hn : π n = 1) (g : W) :
    universalCocycle₂ π a r t (n * g) = inj0 Q (r n) + universalCocycle₂ π a r t g := by
  rw [h.d_mul, h.d_ker hn, hn, map_one, Module.End.one_apply]

theorem Data.norm_universalCocycle_eq_transferSum (h : Data π a r t) (g : W) :
    ∑ q, h.rho q (universalCocycle₂ π a r t g) = inj0 Q (transferSum π r t g) := by
  have : ∀ q, h.rho q (universalCocycle₂ π a r t g) = inj0 Q (r (t q * g * (t (q * π g))⁻¹)) +
      (universalCocycle₂ π a r t (t (q * π g)) - universalCocycle₂ π a r t (t q)) := fun q => by
    have e := h.d_mul (t q) g
    have e' := h.d_left (n := t q * g * (t (q * π g))⁻¹) (by simp [h.sec]) (t (q * π g))
    rw [inv_mul_cancel_right, e, h.sec] at e'
    rw [← add_sub_assoc, ← e', add_sub_cancel_left]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, transferSum, map_sum]
  rw [show ∑ q, universalCocycle₂ π a r t (t (q * π g)) = ∑ q, universalCocycle₂ π a r t (t q) from
    Equiv.sum_comp (Equiv.mulRight (π g)) fun q => universalCocycle₂ π a r t (t q), sub_self, add_zero]

theorem Data.splittingModule_condition_of_transferSum (h : Data π a r t) (hS : ∀ j, (∀ g, a g j = j) → ∃ g, transferSum π r t g = j)
    (hI : ∀ (B : Type) [CommGroup B] (φ : W →* B), (∀ n, π n = 1 → r n = 0 → φ n = 1) →
      ∀ g, transferSum π r t g = 0 → φ g = 1) : NBr h.rho := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have c : ∀ q, x.1.2 q = x.1.2 1 := fun q => by
      have := congrArg (fun y : Spl Q J => y.1.2 1) (hx (π (t q⁻¹)))
      simp only [h.rho_val] at this
      simpa [splittingModuleAction_apply, h.sec] using this
    have h0 : ∑ q, x.1.2 q = 0 := x.2
    rw [Finset.sum_congr rfl fun q _ => c q, Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at h0
    have h1 : x.1.2 1 = 0 := h0.resolve_left (by simp)
    have e : x = inj0 Q x.1.1 := Subtype.ext (Prod.ext rfl (funext fun q => (c q).trans h1))
    obtain ⟨g, hg⟩ := hS x.1.1 fun g => splittingModuleInclusion_injective (Q := Q) (by rw [← h.rho_inj, ← e, hx])
    exact ⟨_, by rw [h.norm_universalCocycle_eq_transferSum, hg, ← e]⟩
  · set I := AddSubgroup.closure {z | ∃ g y, z = h.rho g y - y} with hIdef
    have hq : ∀ g y, (QuotientAddGroup.mk (h.rho g y) : Spl Q J ⧸ I) = QuotientAddGroup.mk y := fun g y =>
      QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure ⟨g, y, rfl⟩)
    let φ : W →* Multiplicative (Spl Q J ⧸ I) := MonoidHom.mk'
      (fun g => Multiplicative.ofAdd (QuotientAddGroup.mk (universalCocycle₂ π a r t g))) fun g g' => by
        rw [h.d_mul, QuotientAddGroup.mk_add, hq, ofAdd_add]
    have hN : ∀ y ∈ I, ∑ q, h.rho q y = 0 := fun y hy => by
      induction hy using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨g, y, rfl⟩ := hz
        simp only [map_sub, Finset.sum_sub_distrib, ← Module.End.mul_apply, ← map_mul]
        exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.mulRight g) fun q => h.rho q y)
      | zero => simp
      | add y z _ _ a b => simp [Finset.sum_add_distrib, a, b]
      | neg y _ a => simp [a]
    obtain ⟨g, hg⟩ : Multiplicative.ofAdd (QuotientAddGroup.mk x : Spl Q J ⧸ I) ∈ φ.range :=
      h.gen ((AddSubgroup.toSubgroup.symm φ.range).comap (QuotientAddGroup.mk' I))
        (fun g => show φ g ∈ φ.range from ⟨g, rfl⟩) x
    have h1 : universalCocycle₂ π a r t g - x ∈ I := QuotientAddGroup.eq_iff_sub_mem.1 hg
    have h2 := hN _ h1
    simp only [map_sub, Finset.sum_sub_distrib, hx, sub_zero, h.norm_universalCocycle_eq_transferSum] at h2
    have h3 := hI _ φ (fun n hn e => by
      show Multiplicative.ofAdd (QuotientAddGroup.mk (universalCocycle₂ π a r t n)) = 1
      rw [h.d_ker hn, e, map_zero]; rfl) g (splittingModuleInclusion_injective (h2.trans (map_zero _).symm))
    exact (QuotientAddGroup.eq_zero_iff x).1 (hg.symm.trans h3)

theorem Data.univ (h : Data π a r t) {A : Type} [AddCommGroup A] (τ : Representation ℤ Q A) (z : W → A)
    (hz : ∀ g g', z (g * g') = z g + τ (π g) (z g')) (h0 : ∀ n, π n = 1 → r n = 0 → z n = 0) :
    ∃ F : EquivariantLinearMap h.rho τ, ∀ g, F.1 (universalCocycle₂ π a r t g) = z g := by
  have zk : ∀ n g, π n = 1 → z (n * g) = z n + z g := fun n g hn => by
    rw [hz, hn, map_one, Module.End.one_apply]
  have z1 : z 1 = 0 := h0 1 (map_one _) h.r_one
  have wd : ∀ m n, π m = 1 → π n = 1 → r m = r n → z m = z n := fun m n hm hn e => by
    have e1 := h.add (m * n⁻¹) n (by simp [hm, hn]) hn
    rw [inv_mul_cancel_right, e] at e1
    have e2 := zk (m * n⁻¹) n (by simp [hm, hn])
    rwa [inv_mul_cancel_right, h0 _ (by simp [hm, hn]) (right_eq_add.1 e1), zero_add] at e2
  choose s hs using h.sur
  let zJ : J →+ A := AddMonoidHom.mk' (fun j => z (s j)) fun i j => by
    rw [← zk _ _ (hs i).1]
    exact wd _ _ (hs _).1 (by simp [(hs _).1]) (by rw [h.add _ _ (hs _).1 (hs _).1, (hs _).2, (hs _).2, (hs _).2])
  have hJ : ∀ n, π n = 1 → zJ (r n) = z n := fun n hn => wd _ _ (hs _).1 hn (hs _).2
  let F : Spl Q J →+ A := AddMonoidHom.mk' (fun x => zJ x.1.1 + ∑ q, x.1.2 q • z (t q)) fun x y => by
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul,
      Finset.sum_add_distrib]
    abel
  have hF : ∀ g, F (universalCocycle₂ π a r t g) = z g := fun g => by
    have e := zk (g * (t (π g))⁻¹) (t (π g)) (by simp [h.sec])
    rw [inv_mul_cancel_right] at e
    show zJ _ + _ = _
    rw [h.d_val, hJ _ (by simp [h.sec]), e]
    simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, h.one, z1]
  refine ⟨⟨F.toIntLinearMap, fun q x => ?_⟩, hF⟩
  refine h.gen ((F.comp (h.rho q).toAddMonoidHom).eqLocus ((τ q).toAddMonoidHom.comp F)) (fun g => ?_) x
  show F (h.rho q _) = τ q (F _)
  have e := congrArg F (h.d_mul (t q) g)
  rw [map_add, hF, hF, hz, h.sec] at e
  rw [hF]
  exact (add_left_cancel e).symm

theorem Data.pack (h : Data π a r t) (hS : ∀ j, (∀ g, a g j = j) → ∃ g, transferSum π r t g = j)
    (hI : ∀ (B : Type) [CommGroup B] (φ : W →* B), (∀ n, π n = 1 → r n = 0 → φ n = 1) →
      ∀ g, transferSum π r t g = 0 → φ g = 1) :
    ∃ (S : Type) (_ : AddCommGroup S) (ρ : Representation ℤ Q S) (i : J →+ S),
      NBr ρ ∧ Function.Injective i ∧ (∀ g j, ρ (π g) (i j) = i (a g j)) ∧
      Nonempty ((S ⧸ i.range) ≃+ (Fin (Fintype.card Q - 1) → ℤ)) ∧
      ∃ d : W → S, ∀ (A : Type) [AddCommGroup A] (τ : Representation ℤ Q A) (z : W → A),
        (∀ g g', z (g * g') = z g + τ (π g) (z g')) → (∀ n, π n = 1 → r n = 0 → z n = 0) →
        ∃ F : EquivariantLinearMap ρ τ, ∀ g, F.1 (d g) = z g :=
  ⟨Spl Q J, inferInstance, h.rho, inj0 Q, h.splittingModule_condition_of_transferSum hS hI, splittingModuleInclusion_injective, h.rho_inj, quot_iso, universalCocycle₂ π a r t,
    fun _ _ τ z hz h0 => h.univ τ z hz h0⟩

omit [Fintype Q] in
theorem ex_sec (hπ : Function.Surjective π) : ∃ t : Q → W, (∀ q, π (t q) = q) ∧ t 1 = 1 := by
  choose s hs using hπ
  refine ⟨fun q => if q = 1 then 1 else s q, fun q => ?_, if_pos rfl⟩
  beta_reduce
  split_ifs with hq
  · rw [hq, map_one]
  · exact hs q
end PhiModuleTheory.X.SplittingModuleConstruction
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A PolarisedDeformation.GreenbergWilesCohomology.IsPerfectModEll PadicHodge
noncomputable section
namespace PhiModuleTheory.X.FixedFieldUnitsRepresentation
open SplittingModuleConstruction TransferReciprocity
variable {p : ℕ} [Fact p.Prime]

theorem ex_pts {H N : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hN : IsOpen (N : Set (Γ p)))
    (le : N ≤ H) (nm : ∀ g ∈ H, ∀ n ∈ N, g⁻¹ * n * g ∈ N) : ∃ (j : Qb →+* Ql p) (x y : Pt), Ind j x.P ∧
    x.IsLocalExtension y ∧ localGaloisComap j x.k x.P = H ∧ localGaloisComap j y.k y.P = N ∧ ∀ g ∈ x.D, ∀ a ∈ y.k, g a ∈ y.k := by
  have T := PadicHodge.trans p
  let j : Qb →+* Ql p := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql p)).toRingHom
  obtain ⟨P, hP, -, hj⟩ := T.ind j
  have rg := T.range P j hj
  obtain ⟨k, -, fk, ek⟩ := T.exact P j ⊥ hj inferInstance H (fun g _ => ⟨rg.le ⟨g, rfl⟩, by
    rw [Gal, IntermediateField.fixingSubgroup_bot]; trivial⟩) hH
  obtain ⟨k', lk, fk', ek'⟩ := T.exact P j k hj fk N (ek ▸ le) hN
  let M := IntermediateField.normalClosure ℚ k' Qb
  let L : Fld := M ⊓ IntermediateField.fixedField (AutomorphyLiftingStatement.loc k' P)
  have l1 : k' ≤ L := le_inf (IntermediateField.le_normalClosure _) fun a ha =>
    (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 hg.2 a ha
  have fL : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : L ≤ M)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : L ≤ M))
  have eL : AutomorphyLiftingStatement.loc L P = AutomorphyLiftingStatement.loc k' P := le_antisymm (fun g hg => ⟨hg.1, Gal_anti l1 hg.2⟩) fun g hg =>
    ⟨hg.1, mem_Gal.2 fun a ha => (IntermediateField.mem_fixedField_iff _ _).1 ha.2 g hg⟩
  refine ⟨j, ptP k fk P hP, ptP L fL P hP, hj, ⟨lk.trans l1, rfl⟩, ek, ?_, fun g hg a ha => ⟨?_, ?_⟩⟩
  · show (AutomorphyLiftingStatement.loc L P).comap _ = _
    rw [eL]; exact ek'
  · have : Normal ℚ M := normalClosure.normal ℚ k' Qb
    have e : ((g.restrictNormal M ⟨a, ha.1⟩ : M) : Qb) = g a := g.restrictNormal_commutes M ⟨a, ha.1⟩
    exact e ▸ (g.restrictNormal M ⟨a, ha.1⟩).2
  · refine (IntermediateField.mem_fixedField_iff _ _).2 fun h hh => ?_
    obtain ⟨γ, rfl⟩ := rg.ge hg.1
    obtain ⟨η, rfl⟩ := rg.ge hh.1
    have m : γ⁻¹ * η * γ ∈ localGaloisComap j k' P := ek' ▸ nm γ (ek ▸ hg) η (ek' ▸ hh)
    have := (IntermediateField.mem_fixedField_iff _ _).1 ha.2 _ m
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
    exact (AlgEquiv.symm_apply_eq _).1 this

theorem ex_lam {j : Qb →+* Ql p} {x : Pt} (hj : Ind j x.P) :
    ∃ lam : x.W →* localGaloisComap j x.k x.P, ∀ w, res j (lam w) = w := by
  have T := PadicHodge.trans p
  let i : localGaloisComap j x.k x.P →* x.D := ((res j).comp (Subgroup.subtype _)).codRestrict _ fun g => g.2
  have hi : Function.Bijective i := ⟨fun a b e => Subtype.ext ((T.inj j).1 (congrArg Subtype.val e)),
    fun g => by
      obtain ⟨γ, e⟩ := (T.range _ j hj).ge g.2.1
      exact ⟨⟨γ, show res j γ ∈ x.D from e ▸ g.2⟩, Subtype.ext e⟩⟩
  let e := MulEquiv.ofBijective i hi
  exact ⟨e.symm.toMonoidHom.comp (Subgroup.inclusion (weil.le x).2), fun w =>
    congrArg Subtype.val (e.apply_symm_apply (Subgroup.inclusion (weil.le x).2 w))⟩

theorem lam_dense {j : Qb →+* Ql p} {x : Pt} (hj : Ind j x.P) {lam : x.W →* localGaloisComap j x.k x.P}
    (hl : ∀ w, res j (lam w) = w) {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p)))
    (g : localGaloisComap j x.k x.P) : ∃ w, ((lam w)⁻¹ * g).1 ∈ U := by
  obtain ⟨k, -, fk, lk⟩ := ((PadicHodge.trans p).op _ j x.k hj x.fd).2.2 U hU
  obtain ⟨w, hw, e⟩ := weil.dense x k fk (res j g) g.2
  refine ⟨⟨w, hw⟩, lk ⟨((lam ⟨w, hw⟩)⁻¹ * g).2.1, ?_⟩⟩
  show res j (((lam ⟨w, hw⟩ : Γ p))⁻¹ * g) ∈ Gal k
  rwa [map_mul, map_inv, hl]

def fixedUnitsRep {H N : Subgroup (Γ p)} (nm : ∀ g ∈ H, ∀ n ∈ N, g⁻¹ * n * g ∈ N) :
    Representation ℤ H (Additive (fixedFieldUnits N)) where
  toFun g := (MonoidHom.toAdditive (((Units.map (g.1 : Qp p →* Qp p)).comp (fixedFieldUnits N).subtype).codRestrict (fixedFieldUnits N)
    fun u n hn => (AlgEquiv.symm_apply_eq g.1).1 (u.2 _ (nm g g.2 n hn)))).toIntLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

def fixedUnitVal {N : Subgroup (Γ p)} (u : Additive (fixedFieldUnits N)) : Qp p := ((Additive.toMul u : fixedFieldUnits N) : (Qp p)ˣ)

theorem fixedUnitVal_injective {N : Subgroup (Γ p)} : Function.Injective (fixedUnitVal (N := N)) := fun _ _ e =>
  Additive.toMul.injective (Subtype.ext (Units.ext e))

theorem fixedUnitVal_fixedUnitsRep {H N : Subgroup (Γ p)} (nm : ∀ g ∈ H, ∀ n ∈ N, g⁻¹ * n * g ∈ N) (g : H) (u) :
    fixedUnitVal (fixedUnitsRep nm g u) = g.1 (fixedUnitVal u) := rfl

theorem ex_pre {j : Qb →+* Ql p} {x : Pt} {e : x.K →+* Ql p} (h : ClassFieldsTheory.T.Emb x j e) {s : (Ql p)ˣ}
    (hs : ∀ g ∈ localGaloisComap j x.k x.P, g (s : Ql p) = s) : ∃ a : x.Kˣ, e a = s := by
  obtain ⟨a, ha⟩ : (s : Ql p) ∈ e.fieldRange := ClassFieldsTheory.LT.mem_of_fix h.2.1 e.fieldRange (fun a => ⟨a, rfl⟩)
    fun γ H => hs γ ((ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes h).2 fun a => H _ ⟨a, rfl⟩)
  exact ⟨Units.mk0 a (by rintro rfl; exact s.ne_zero (ha.symm.trans (map_zero _))), ha⟩
end PhiModuleTheory.X.FixedFieldUnitsRepresentation
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A PolarisedDeformation.GreenbergWilesCohomology.IsPerfectModEll PadicHodge
noncomputable section
namespace PhiModuleTheory.X.ReciprocityMapTransfer
open SplittingModuleConstruction TransferReciprocity FixedFieldUnitsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem nrm_ker {A Q : Type} [Group A] [Group Q] {H N : Subgroup A} (π : H →* Q) (le : N ≤ H)
    (hk : ∀ g : H, π g = 1 ↔ g.1 ∈ N) : ∀ g ∈ H, ∀ n ∈ N, g⁻¹ * n * g ∈ N := fun g hg n hn =>
  (hk (⟨g, hg⟩⁻¹ * ⟨n, le hn⟩ * ⟨g, hg⟩)).1 (by
    rw [map_mul, map_mul, map_inv, (hk ⟨n, le hn⟩).2 hn, mul_one, inv_mul_cancel])

theorem rep_eq {H N : Subgroup (Γ p)} (nm : ∀ g ∈ H, ∀ n ∈ N, g⁻¹ * n * g ∈ N) {g g' : H}
    (h : (g'⁻¹ * g).1 ∈ N) (u) : fixedUnitsRep nm g u = fixedUnitsRep nm g' u := fixedUnitVal_injective (by
  have : (g'.1⁻¹ * g.1) (fixedUnitVal u) = fixedUnitVal u := (Additive.toMul u).2 _ h
  rw [fixedUnitVal_fixedUnitsRep, fixedUnitVal_fixedUnitsRep]
  exact (AlgEquiv.symm_apply_eq g'.1).1 this)

variable {j : Qb →+* Ql p} {x y : Pt} {e' : y.K →+* Ql p} (he' : ClassFieldsTheory.T.Emb y j e')

def embE : y.Kˣ →* fixedFieldUnits (localGaloisComap j y.k y.P) :=
  (un e').codRestrict _ fun u _ hg => (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes he').1 hg u

theorem fixedUnitVal_embedding (u : y.Kˣ) : fixedUnitVal (Additive.ofMul (embE he' u)) = e' u := rfl

theorem eq_one_of_unitEmbedding_eq_zero {u : y.Kˣ} (h : Additive.ofMul (embE he' u) = 0) : u = 1 := by
  have := congrArg fixedUnitVal h
  rw [fixedUnitVal_embedding] at this
  exact Units.ext (e'.injective (this.trans (map_one e').symm))

variable (l : x.IsLocalExtension y)
def recR (w : x.W) : Additive (fixedFieldUnits (localGaloisComap j y.k y.P)) := Additive.ofMul (ext1 ((embE he').comp (recY l)) w)

theorem reciprocity_apply_of_mem (n : x.W) (h : n ∈ y.W.subgroupOf x.W) :
    recR he' l n = Additive.ofMul (embE he' (recY l ⟨n, h⟩)) := congrArg _ (ext1_of _ h)

variable {lam : x.W →* localGaloisComap j x.k x.P} (hl : ∀ w, res j (lam w) = w)
include l hl

theorem mem_K (g : x.W) : g ∈ y.W.subgroupOf x.W ↔ (lam g).1 ∈ localGaloisComap j y.k y.P := by
  show _ ↔ res j (lam g) ∈ y.D
  rw [hl, Subgroup.mem_subgroupOf, (weil.sub _ _ l).1]
  exact ⟨fun h => ⟨l.2 ▸ ((weil.le x).2 g.2).1, h.2⟩, fun h => ⟨g.2, h.2⟩⟩

theorem fixedUnitVal_reciprocity_conj (st : ∀ g ∈ x.D, ∀ a ∈ y.k, g a ∈ y.k) (g n : x.W) (hn : n ∈ y.W.subgroupOf x.W)
    (hn' : g * n * g⁻¹ ∈ y.W.subgroupOf x.W) :
    fixedUnitVal (recR he' l (g * n * g⁻¹)) = (lam g).1 (fixedUnitVal (recR he' l n)) := by
  have gD := (weil.le x).2 g.2
  obtain ⟨F, c, F1, F2⟩ := rec_conj y g (l.2 ▸ gD.1) (st _ gD) (st _ (inv_mem gD))
  rw [reciprocity_apply_of_mem he' l _ hn, reciprocity_apply_of_mem he' l _ hn', fixedUnitVal_embedding, fixedUnitVal_embedding, subgroupReciprocity_eq_localReciprocity l ⟨n, hn⟩ ⟨n, hn⟩ rfl,
    subgroupReciprocity_eq_localReciprocity l ⟨_, hn'⟩ ⟨(g * n * g⁻¹ : x.W), hn'⟩ rfl, F2 ⟨n, hn⟩ _ rfl]
  refine dense_ext (f := fun b => e' (F b)) (g := fun b => (lam g).1 (e' b)) (he'.2.1.comp c)
    ((ClassFieldsTheory.LT.cont_gal _).comp he'.2.1) (fun b => ?_) _
  rw [F1 b ⟨_, st _ gD _ b.2⟩ rfl, he'.2.2, he'.2.2, ← res_spec, hl]

omit hl in
theorem data {Q : Type} [Group Q] {π : x.W →* Q} (hK : ∀ g, g ∈ y.W.subgroupOf x.W ↔ π g = 1)
    {t : Q → x.W} (ht : ∀ q, π (t q) = q) (t1 : t 1 = 1) (a : Representation ℤ x.W _)
    (ha : ∀ g n : x.W, n ∈ y.W.subgroupOf x.W → g * n * g⁻¹ ∈ y.W.subgroupOf x.W →
      recR he' l (g * n * g⁻¹) = a g (recR he' l n)) : Data π a (recR he' l) t where
  sec := ht
  one := t1
  add m n hm hn := by
    rw [reciprocity_apply_of_mem he' l _ ((hK _).2 hm), reciprocity_apply_of_mem he' l _ ((hK _).2 hn),
      reciprocity_apply_of_mem he' l _ (mul_mem ((hK _).2 hm) ((hK _).2 hn)), ← ofMul_mul, ← map_mul, ← map_mul]
    rfl
  eqv g n hn := ha g n ((hK _).2 hn) ((hK _).2 (by simp [hn]))
  sur u := by
    obtain ⟨b, hb⟩ := ex_pre he' (Additive.toMul u).2
    obtain ⟨n, rfl⟩ := subgroupReciprocity_surjective l b
    exact ⟨n, (hK _).1 n.2, (reciprocity_apply_of_mem he' l _ n.2).trans (fixedUnitVal_injective ((fixedUnitVal_embedding he' _).trans hb))⟩

omit hl in
theorem transfer_reciprocity_eq {Q : Type} [Group Q] [Fintype Q] {π : x.W →* Q} (hK : ∀ g, g ∈ y.W.subgroupOf x.W ↔ π g = 1)
    {t : Q → x.W} (ht : ∀ q, π (t q) = q) {f : x.K →+* y.K} (hf : x.IsExt y f) (g : x.W) :
    transferSum π (recR he' l) t g = Additive.ofMul (embE he' (un f (weilReciprocityMap x g))) := by
  have := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex l
  rw [← recY_tr l hf, ← transfer_map, tr_sec π hK t ht, ofMul_prod]
  rfl

theorem kill (hj : Ind j x.P) {A : Type} [AddCommGroup A] (z : localGaloisComap j x.k x.P → A)
    (hz : ∀ g h : localGaloisComap j x.k x.P, g.1 ∈ localGaloisComap j y.k y.P → z (g * h) = z g + z h) {U : Subgroup (Γ p)}
    (hU : IsOpen (U : Set (Γ p))) (zU : ∀ g : localGaloisComap j x.k x.P, g.1 ∈ U → z g = 0) (n : x.W)
    (hn : n ∈ y.W.subgroupOf x.W) (h0 : recR he' l n = 0) : z (lam n) = 0 := by
  obtain ⟨k, -, fk, lk⟩ := ((PadicHodge.trans p).op _ j x.k hj x.fd).2.2 U hU
  let i : y.W →* x.W := Subgroup.inclusion (W_le l)
  let c : y.W →* Multiplicative A := MonoidHom.mk' (fun w => Multiplicative.ofAdd (z (lam (i w))))
    fun v w => by rw [map_mul, map_mul, hz _ _ ((mem_K l hl (i v)).1 v.2), ofAdd_add]
  obtain ⟨η, -, hη⟩ := fac_rec ClassFieldsTheory.classFieldTheory_of_reciprocity (x := y) c k fun w _ h2 =>
    congrArg Multiplicative.ofAdd (zU (lam (i w)) (lk ⟨(lam (i w)).2.1, by
      show res j (lam (i w)) ∈ Gal k
      rw [hl]; exact h2⟩))
  have h1 := eq_one_of_unitEmbedding_eq_zero he' ((reciprocity_apply_of_mem he' l n hn).symm.trans h0)
  rw [subgroupReciprocity_eq_localReciprocity l _ ⟨n, hn⟩ rfl] at h1
  have h2 := hη ⟨n, hn⟩
  rw [h1, map_one] at h2
  exact h2.symm
end PhiModuleTheory.X.ReciprocityMapTransfer

namespace PhiModuleTheory.X
open SplittingModuleConstruction TransferReciprocity FixedFieldUnitsRepresentation ReciprocityMapTransfer

theorem tateS (p : ℕ) [Fact p.Prime] : TateModuleOfLocalWeilGroup p := by
  unfold TateModuleOfLocalWeilGroup
  intro H N Q _ _ π hH hN le hs hk _
  have nm : ∀ g ∈ H, ∀ n ∈ N, g⁻¹ * n * g ∈ N := nrm_ker π le hk
  obtain ⟨j, x, y, hj, l, rfl, rfl, st⟩ := ex_pts hH hN le nm
  obtain ⟨lam, hl⟩ := ex_lam hj
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb hj
  obtain ⟨e', he'⟩ := ClassFieldsTheory.LT.exists_emb (y := y) (l.2 ▸ hj)
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext x y l).exists
  have ec := ClassFieldsTheory.LT.emb_comp he he' l.1 ((isExt_iff l.1).1 hf)
  have hd : ∀ g, ∃ w, π (lam w) = π g := fun g => (lam_dense hj hl hN g).imp fun w hw => by
    have := (hk _).2 hw
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  obtain ⟨t, ht, t1⟩ := ex_sec (π := π.comp lam) fun q => by
    obtain ⟨g, rfl⟩ := hs q
    exact hd g
  have hK : ∀ g, g ∈ y.W.subgroupOf x.W ↔ π.comp lam g = 1 := fun g => (mem_K l hl g).trans (hk _).symm
  have aeq : ∀ g g' u, π g = π g' → fixedUnitsRep nm g u = fixedUnitsRep nm g' u := fun g g' u h =>
    rep_eq nm ((hk _).1 (by rw [map_mul, map_inv, h, inv_mul_cancel])) u
  have D := data he' l hK ht t1 ((fixedUnitsRep nm).comp lam) fun g n h h' =>
    fixedUnitVal_injective ((fixedUnitVal_reciprocity_conj he' l hl st g n h h').trans (fixedUnitVal_fixedUnitsRep nm _ _).symm)
  obtain ⟨S, _, ρ, i, h1, h2, h3, h4, d, h5⟩ := D.pack (fun u hu => by
    obtain ⟨b, hb⟩ := ex_pre he (s := (Additive.toMul u).1) fun g hg => by
      obtain ⟨w, hw⟩ := hd ⟨g, hg⟩
      exact (fixedUnitVal_fixedUnitsRep nm ⟨g, hg⟩ u).symm.trans (congrArg fixedUnitVal ((aeq _ _ u hw).symm.trans (hu w)))
    obtain ⟨g, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x b
    exact ⟨g, (transfer_reciprocity_eq he' l hK ht hf g).trans (fixedUnitVal_injective ((fixedUnitVal_embedding he' _).trans ((ec _).trans hb)))⟩) fun B _ φ hφ g hg => by
    have := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex l
    refine ker_rec l _ hK t ht φ (fun n hn => hφ n ((hK _).1 n.2) ?_) ?_
    · rw [reciprocity_apply_of_mem he' l _ n.2, show recY l ⟨n.1, n.2⟩ = 1 from hn, map_one, ofMul_one]
    · have h1 := eq_one_of_unitEmbedding_eq_zero he' ((transfer_reciprocity_eq he' l hK ht hf g).symm.trans hg)
      exact Units.ext (f.injective ((congrArg Units.val h1).trans (map_one f).symm))
  refine ⟨S, inferInstance, ρ, i, h1, h2, fun g u v h => ?_, h4, fun A _ _ τ => ?_⟩
  · obtain ⟨w, hw⟩ := hd g
    rw [← hw]
    refine Eq.trans (congrArg _ ?_) (h3 w _).symm
    exact (fixedUnitVal_injective (h.trans (fixedUnitVal_fixedUnitsRep nm g (Additive.ofMul u)).symm)).trans (aeq _ _ _ hw.symm)
  · choose F hF using fun z : {z : localGaloisComap j x.k x.P → A // (∀ g h, z (g * h) = z g + τ (π g) (z h)) ∧
        ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g : localGaloisComap j x.k x.P, g.1 ∈ U → z g = 0} =>
      h5 A τ (fun g => z.1 (lam g)) (fun g g' => by rw [map_mul, z.2.1]; rfl) fun n hn h0 => by
        obtain ⟨U, hU, zU⟩ := z.2.2
        exact kill he' l hl hj z.1 (fun g h m => by
          rw [z.2.1, (hk g).2 m, map_one, Module.End.one_apply]) hU zU n ((hK n).2 hn) h0
    refine ⟨F, fun z z' h => Subtype.ext (funext fun g => ?_)⟩
    obtain ⟨U, hU, zU⟩ := z.2.2
    obtain ⟨U', hU', zU'⟩ := z'.2.2
    obtain ⟨w, hw⟩ := lam_dense hj hl (U := U ⊓ U') (hU.inter hU') g
    rw [← mul_inv_cancel_left (lam w) g, z.2.1, z'.2.1, zU _ hw.1, zU' _ hw.2, ← hF, ← hF, h]
end PhiModuleTheory.X
end
end
section

namespace PhiModuleTheory.X
variable (p : ℕ) [Fact p.Prime]
theorem senFin : SenFinitenessTheorem p := sen_of p (ramAll p)
theorem senE : SenTheoremWithCoefficients p := sen_coeff_of_senFinitenessTheorem p (senFin p)
theorem eulerC : EulerCharacteristicInequality p := cocycle_finrank_bound_of_count_units_tate p (algZ_of p (countingLemmaPadicGroupRing_holds p)) (untAll p) (tateS p)
end PhiModuleTheory.X
end
section

namespace PhiModuleTheory.X
variable (p : ℕ) [Fact p.Prime]
theorem lowB : CocycleLowerBound p := lowerBound_of_bas p (basAll p)
theorem hxsAll : HXs p := geometricH1_tensor_of_hypotheses p (basAll p) (eulerC p) (lowB p) (slopeBelowOneUpperBound_of p (basAll p) (eulerC p) (lowB p)) (frob p)
theorem extS : PeriodExtensionStep p := extension_step_of_sen p (basAll p) (triAll p) (senE p) (hxsAll p)
theorem mono_of (h1 : PhiModuleTheory.I.LatticeModificationClassification p) (h2 : PhiModuleTheory.I.LubinTatePeriodExists p) : Mono p :=
  mono_of0 p (potentialSemistabilityPadicInt_of_periodExtensionStep p (PhiModuleTheory.I.curveClassification_of_latticeModification p h1) (perEx_of p (PhiModuleTheory.I.fundamental_sequence_divisor_of_lubinTate p h2) (unrB p)) (basAll p) (extS p) (endS p))
theorem perEx : PerEx p := perEx_of p (PhiModuleTheory.I.fundamental_sequence_divisor_of_lubinTate p (PhiModuleTheory.C.curveLT p)) (unrB p)
theorem mono : Mono p := mono_of p (PhiModuleTheory.C.classification_of_curve_modifications p) (PhiModuleTheory.C.curveLT p)
end PhiModuleTheory.X
end
section

open PadicHodge

namespace PhiModuleTheory
variable (p : ℕ) [Fact p.Prime]
theorem mono (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (h : DeR H ρ) :
    ∃ H' ≤ H, SSt H' ρ := by
  obtain ⟨H', a⟩ := X.mono p n H ρ h
  exact ⟨H', by tauto, by tauto⟩
end PhiModuleTheory
end
