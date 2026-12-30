import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Units
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.RootsOfUnits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Scheme
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.MatrixAsOperator

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open FilledFibreForms

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {S T : Set Site} {D E F : Divisor n}

namespace Poles
def div : Poles n →+ Divisor n := .mk' (fun D => ∑ k, ∑ i, .single (.coord k i) (D k i)) fun _ _ => by
  simp only [Pi.add_apply, Rat.cast_add, Finsupp.single_add, Finset.sum_add_distrib]
@[simp] theorem div_single (k i δ) : div (Pi.single k (Pi.single i δ) : Poles n) = .single (.coord k i) δ := by
  rw [div, AddMonoidHom.mk'_apply, Fintype.sum_eq_single k fun _ h => by simp [h], Fintype.sum_eq_single i fun _ h => by simp [h]]; simp
theorem deg_div (D : Poles n) (k) : Divisor.deg (div D) k = deg D k := by fin_cases k <;> simp [div, deg_apply]

def gap [NeZero n] : Poles n →+ Divisor n := (Divisor.std n ∘ₗ Divisor.deg).toAddMonoidHom.comp div - div
theorem gap_apply [NeZero n] (D : Poles n) : gap D = .std n (Divisor.deg (div D)) - div D := rfl
@[simp] theorem deg_gap [NeZero n] (D : Poles n) : Divisor.deg (gap D) = 0 := by simp [gap_apply]
end Poles

namespace Forms
variable (Y : Forms n K)

abbrev Germ := Filter.Germ Y.large (Bop K)

def sec (S : Set Site) (D : Divisor n) : AddSubgroup Y.Germ where
  carrier := {g | ∃ a, Y.Integral D a ∧ Off S a ∧ ↑a = g}
  zero_mem' := ⟨0, .zero, .zero, rfl⟩
  add_mem' := by rintro _ _ ⟨a, h, o, rfl⟩ ⟨b, k, p, rfl⟩; exact ⟨_, h.add k, o.add p, rfl⟩
  neg_mem' := by rintro _ ⟨a, h, o, rfl⟩; exact ⟨_, h.neg, o.neg, rfl⟩

def germs (S : Set Site) : Subring Y.Germ := (Y.ringOff S).map (Filter.Germ.coeRingHom _)

structure Monomials [NeZero n] where
  sites : Set Site
  countable : sites.Countable
  unit : AddChar (Poles n) Y.Germ
  mem (D : Poles n) : unit D ∈ Y.sec sitesᶜ D.gap

variable {Y} {a b : Y.Germ}
theorem one_mem_sec : 1 ∈ Y.sec S 0 := ⟨1, .one, .one, rfl⟩
theorem mul_mem_sec (h : a ∈ Y.sec S D) (k : b ∈ Y.sec S E) (e : D + E = F := by first | rfl | abel1) : a * b ∈ Y.sec S F := by
  obtain ⟨⟨a, h, o, rfl⟩, b, k, p, rfl⟩ := And.intro h k
  exact ⟨_, .mul ‹_› ‹_› e, o.mul p, rfl⟩
theorem sec_anti (l : S ⊆ T) : Y.sec T D ≤ Y.sec S D := fun _ ⟨a, h, o, e⟩ => ⟨a, h, o.mono l, e⟩
theorem mem_germs : a ∈ Y.sec S D → a ∈ Y.germs S := fun ⟨a, h, o, e⟩ => ⟨a, ⟨⟨D, h.1⟩, o⟩, e⟩
theorem germs_anti (l : S ⊆ T) : Y.germs T ≤ Y.germs S := fun _ ⟨a, h, e⟩ => ⟨a, ⟨h.1, Off.mono h.2 l⟩, e⟩
theorem commute_germs : a ∈ Y.germs S → b ∈ Y.germs Sᶜ → Commute a b := by
  rintro ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact (Off.commute h.2 fun y => by simpa using k.2 y).map _

theorem exists_fresh (c : S.Countable) {Z : Set (Y.germs S)} (z : Z.Countable) : ∃ T, S ⊆ T ∧ T.Countable ∧ ∀ z ∈ Z, ∀ a ∈ Y.germs T, Commute z.1 a := by
  have := z.to_subtype
  choose f m e using fun z : Z => z.1.2
  obtain ⟨T, t, o⟩ := Y.exists_sites fun z => (m z).1
  exact ⟨S ∪ T, by simp, c.union t, fun z i a h => (commute_germs h ⟨_, ⟨(m ⟨z, i⟩).1, fun y => (o _ y).mono (by rw [compl_compl]; simp)⟩, e _⟩).symm⟩

theorem roomy (c : S.Countable) : Roomy fun D => (Y.sec S D).comap (Y.germs S).subtype.toAddMonoidHom where
  one_mem := one_mem_sec
  mul_mem h k := mul_mem_sec h k
  packing k Z z := by
    obtain ⟨T, l, t, h⟩ := exists_fresh c z
    obtain ⟨P⟩ := nonempty_packing (K := K) (ι := Fin (k + 1)) t
    have u (i) : _ ∈ Y.sec T 0 := ⟨_, .const (P.norm_u i), fun _ => P.on_u i, rfl⟩
    have w (i) : _ ∈ Y.sec T 0 := ⟨_, .const (P.norm_w i), fun _ => P.on_w i, rfl⟩
    let f : Bop K →+* Y.Germ := (Filter.Germ.coeRingHom _).comp (Pi.constRingHom _ _)
    refine ⟨fun i => ⟨f (P.u i), germs_anti l (mem_germs (u i))⟩, fun i => ⟨f (P.w i), germs_anti l (mem_germs (w i))⟩,
      fun i => ⟨sec_anti l (u i), fun z m => Subtype.ext (h z m _ (mem_germs (u i)))⟩,
      fun i => ⟨sec_anti l (w i), fun z m => Subtype.ext (h z m _ (mem_germs (w i)))⟩, fun l i j => Subtype.ext ?_, Subtype.ext (by simpa using congr(f $P.sum))⟩
    obtain rfl | e := eq_or_ne i j
    · simp [← map_mul, P.w_u, P.u_q]
    · simp [← map_mul, P.w_u_ne e, e]
end Forms

variable (K) in
class HasRationals : Prop where
  out : ∃ q : ℚ →+* Bop K, ∀ x, ‖q x‖ ≤ 1

theorem HasRationals.of_adic (σ) [SteinbergRankThree.AdicField σ K] : HasRationals K := ⟨(algebraMap (PadicAlgCl ℓ) _).comp (Rat.castHom _), fun x => by
  obtain rfl | z := eq_or_ne x 0; · simp
  exact (SteinbergRankThree.norm_scalarOp (σ := σ) (t := 0) (c := fun _ => x) (.of_forall fun _ => Rat.cast_ne_zero.2 z)
    (by rw [neg_zero]; exact tendsto_const_nhds.div_atTop σ.tendsto_cast)).trans_le (by simp)⟩

namespace Fibre
variable (Y : Fibre n K)

theorem exists_monomials [NeZero n] (c : S.Countable) : ∃ u : Y.Monomials, Disjoint S u.sites := by
  let f := (Poles.gap (n := n)).toRatLinearMap ∘ₗ (LinearEquiv.curry ℚ ℚ (Fin 2) (Fin n)).toLinearMap
  obtain ⟨φ, m⟩ := (Y.roomy c).exists_char (fun i => f fun j => if i = j then 1 else 0) fun i q Z z => by
    obtain ⟨T, l, t, h⟩ := Y.exists_fresh c z
    obtain ⟨a, b, e, o, p⟩ := Y.exists_unit (D := q • f fun j => if i = j then 1 else 0) (by rw [← map_smul]; exact Poles.deg_gap _) t
    have x : _ ∈ Y.sec T _ := ⟨a, e.1, o, rfl⟩
    have y : _ ∈ Y.sec T _ := ⟨b, e.2, p, rfl⟩
    exact ⟨⟨⟨_, Y.germs_anti l (Y.mem_germs x)⟩, ⟨_, Y.germs_anti l (Y.mem_germs y)⟩, Subtype.ext (Germ.coe_eq.2 e.3), Subtype.ext (Germ.coe_eq.2 e.symm.3)⟩,
      Y.sec_anti l x, Y.sec_anti l y, fun z m => Subtype.ext (h z m _ (Y.mem_germs x))⟩
  have m (D : Poles n) : (φ D.uncurry).1 ∈ Y.sec S D.gap := (f.pi_apply_eq_sum_univ D.uncurry ▸ m _ :)
  choose a i o e using m
  obtain ⟨T, t, h⟩ := Y.exists_sites fun D => ⟨_, (i D).1⟩
  exact ⟨⟨T \ S, t.mono (by simp), ⟨fun D => φ (Function.uncurry D), congrArg Subtype.val φ.2, fun D E => congrArg Subtype.val (φ.3 (Function.uncurry D) (Function.uncurry E))⟩,
    fun D => ⟨a D, i D, fun y => ((h D y).inter (o D y)).mono (compl_compl (T \ S)).ge, e D⟩⟩, Set.disjoint_sdiff_right⟩

variable [h : HasRationals K]

omit [SteinbergRankThree.Datum] h in
theorem _root_.SteinbergForms.Filling.FilledFibreForms.on_rat (q : ℚ →+* Bop K) (x S) : (q x).On S := ⟨∅, by simp, by simp, fun g _ => by
  rw [Hom.map_graph, ← Bop.val_perm, show g • q x = q x from congr($(RingHom.ext_rat ((MulSemiringAction.toRingHom _ _ g).comp q) q) x)]⟩

instance _root_.SteinbergForms.Filling.Forms.algebra (Y : Forms n K) : Algebra ℚ (Y.germs S) :=
  RingHom.toAlgebra' ((((Germ.coeRingHom _).comp (Pi.constRingHom _ _)).comp h.out.choose).codRestrict (Y.germs S)
    fun x => ⟨_, (Y.constOff _ (on_rat h.out.choose x Sᶜ)).2, rfl⟩) fun x a => Subtype.ext (Y.commute_germs a.2 ⟨_, (Y.constOff _ (on_rat h.out.choose x Sᶜᶜ)).2, rfl⟩).symm

abbrev cox (c : S.Countable) : Cox n where
  R := Y.germs S
  sec D := { (Y.sec S D.div).comap (Y.germs S).subtype.toAddMonoidHom with
    smul_mem' := fun x _ m => Y.mul_mem_sec ⟨_, .const (h.out.choose_spec x), fun _ => on_rat .., rfl⟩ m }
  one_mem := by simpa using Y.one_mem_sec
  mul_mem a b := Y.mul_mem_sec a b (_root_.map_add ..).symm
  generates {D k δ} p _ l := fun x ⟨a, i, o, e⟩ => by
    obtain ⟨b, m, s⟩ := Y.graded.exists_sum (k := k) (e := fun _ => δ) (fun _ => rfl) (fun _ => Rat.cast_nonneg.2 p.le)
      (by simpa [Poles.deg_div] using (Rat.cast_le (K := ℝ)).2 l) c (integral_iff.2 i) o
    have m (i) : (b i : Y.Germ) ∈ Y.sec S (Poles.div (D - Pi.single k (Pi.single i δ))) := ⟨_, integral_iff.1 ((m i).1.mono
      (by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height]; simp) (by simp)).integral, (m i).2, rfl⟩
    obtain rfl : ∑ i, ⟨_, Y.mem_germs (m i)⟩ = x :=
      Subtype.ext (.trans (by simpa using ((Germ.coe_eq.2 s).trans (map_sum (Germ.coeRingHom Y.large) b .univ)).symm) e)
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i (m i)

def coxInclusionHom (c : S.Countable) (d : T.Countable) (l : S ⊆ T) : (Y.cox d).Hom (Y.cox c) := ⟨Subring.inclusion (Y.germs_anti l), (Y.sec_anti l ·)⟩
end Fibre

end SteinbergForms.Filling
