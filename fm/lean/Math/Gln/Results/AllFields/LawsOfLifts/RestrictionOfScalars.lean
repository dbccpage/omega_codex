import Gln.Results.AllFields.LawsOfLifts.SatakeElements
import Gln.Results.AllFields.LHomomorphisms.Criterion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI satI)
open BlockLifts (Splitting IsBlockEmbedding)
open Rest.Hom (pull mul_entry)
open SemidirectProduct (inr)

namespace Stage
variable {k K : Fld} {s m : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} (h : k ≤ K) (r' : ComplexLGroup K E n →* GL (Fin m) ℂ)

theorem conj_pow' {G : Type} [Group G] (a t : G) (f : ℕ) : (t⁻¹ * a * t) ^ f = t⁻¹ * a ^ f * t := by simpa only [inv_inv] using conj_pow (a := t⁻¹)

variable (k K E n) in
def above : Subgroup (ComplexLGroup k E n) := (Gal K).comap ((Gal k).subtype.comp SemidirectProduct.rightHom)

def res : above k K E n →* ComplexLGroup K E n :=
  .mk' (fun a => ⟨fun i y => a.1.left i (Subgroup.quotientSubgroupOfEmbeddingOfLE _ (CharactersWithLocalConditions.Gal_anti h) y), ⟨a.1.right, a.2⟩⟩) fun _ _ =>
    SemidirectProduct.ext (funext₂ fun _ y => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      rfl) rfl

def move (a : ComplexLGroup k E n) (t t' : Gal k) (p : (t : GQ)⁻¹ * a.right * t' ∈ Gal K) : above k K E n := ⟨inr t⁻¹ * a * inr t', p⟩

theorem move_left (a : ComplexLGroup k E n) (t t' : Gal k) (i y) : (inr t⁻¹ * a * inr t').left i y = a.left i (t • y) :=
  (mul_one _).trans ((one_mul _).trans (congrArg (fun g => a.left i (g • y)) (Subtype.ext (inv_inv _) : t⁻¹⁻¹ = t)))

theorem shapiro_iff {u : ComplexLGroup k E n →* _} : IsShapiro r' u ↔ (∀ a, (u a).right = a.right) ∧ ∀ a : above k K E n, (u a).left 0 (1 : Gal k) = r' (res h a) := by
  refine and_congr_right fun _ => ⟨fun p a => p _ _ rfl fun i t t' e => ?_, fun p a a' e q => (p ⟨a, show (a.right : GQ) ∈ Gal K from e ▸ a'.right.2⟩).trans (congrArg r' ?_)⟩
  · obtain rfl : t = Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h) t' := Subtype.ext e
    rfl
  · refine SemidirectProduct.ext (funext₂ fun i y => ?_) (Subtype.ext e)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact q i (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h) y) y rfl

include h

theorem exists_shapiro : ∃ u : ComplexLGroup k E n →* _, IsShapiro r' u := by
  obtain ⟨σ, one, e⟩ : ∃ σ : Emb k K → Gal k, σ (1 : Gal k) = 1 ∧ ∀ y, (σ y : Emb k K) = y :=
    ⟨fun y => if y = (1 : Gal k) then 1 else y.out, ite_eq_left rfl, fun y => by
      beta_reduce
      split_ifs with q
      exacts [q.symm, y.out_eq]⟩
  let c (a : ComplexLGroup k E n) (y) := move a (σ y) (σ (a.right⁻¹ • y)) ((FunctorialityConsequences.fix_iff _ _ _).1 (by rw [e, e]))
  have mul (a b y) : c (a * b) y = c a y * c b (a.right⁻¹ • y) := Subtype.ext (by
    simp only [c, move, Subgroup.coe_mul, map_inv, show (a * b).right⁻¹ = b.right⁻¹ * a.right⁻¹ from Subtype.ext (_root_.mul_inv_rev _ _), mul_smul]
    group)
  refine ⟨.mk' (fun a => ⟨fun _ y => r' (res h (c a y)), a.right⟩) fun a b => SemidirectProduct.ext (funext₂ fun _ y => ?_) rfl,
    (shapiro_iff h r').2 ⟨fun _ => rfl, fun a => congrArg (fun b => r' (res h b)) (Subtype.ext ?_)⟩⟩
  · exact (congrArg (fun b => r' (res h b)) (mul a b y)).trans (map_mul (r'.comp (res h)) _ _)
  · simp only [c, move, (LGroupRepresentations.smul_one_iff a.1.right⁻¹).2 (inv_mem a.2), one, map_inv, map_one]
    group

variable {r'} {u : ComplexLGroup k E n →* _} (hu : IsShapiro r' u)
include hu

theorem left_eq (a) (j) (t : Gal k) (p) : (u a).left j t = (u (inr t)).left j t * r' (res h (move a t t p)) * ((u (inr t)).left j t)⁻¹ := by
  obtain rfl := Subsingleton.elim 0 j
  have mul (a b) (t' : Gal k) (q : (t : GQ)⁻¹ * a.right * t' ∈ Gal K) : (u (a * b)).left 0 t = (u a).left 0 t * (u b).left 0 t' := by
    rw [map_mul, ← (FunctorialityConsequences.fix_iff a.right t t').2 q, ← hu.1]
    rfl
  rw [← ((shapiro_iff h r').1 hu).2, ← mul _ _ 1 (by simp), eq_mul_inv_iff_mul_eq, ← mul _ _ t p]
  simp only [move, map_inv]
  group

theorem left_one {g t : Gal k} (j) (p : (t : GQ)⁻¹ * g * t ∈ Gal K) (q : r' ⟨1, ⟨_, p⟩⟩ = 1) : (u ⟨1, g⟩).left j t = 1 := by
  have e : res h (move (⟨1, g⟩ : ComplexLGroup k E n) t t p) = ⟨1, ⟨_, p⟩⟩ := SemidirectProduct.ext (funext₂ fun i _ => move_left ⟨1, g⟩ t t i _) rfl
  rw [left_eq h hu ⟨1, g⟩ j t p, e, q, mul_one, mul_inv_cancel]

theorem left_dual (a) (j) (t : Gal k) : (u ⟨a, 1⟩).left j t =
    (u (inr t)).left j t * r' ⟨fun i y => a i (t • Subgroup.quotientSubgroupOfEmbeddingOfLE _ (CharactersWithLocalConditions.Gal_anti h) y), 1⟩ * ((u (inr t)).left j t)⁻¹ :=
  have o : (t : GQ)⁻¹ * 1 * t = 1 := by group
  (left_eq h hu ⟨a, 1⟩ j t (Set.mem_of_eq_of_mem o (one_mem (Gal K)))).trans
    (congrArg (fun b => _ * r' b * _) (SemidirectProduct.ext (funext₂ fun i _ => move_left ⟨a, 1⟩ t t i _) (Subtype.ext o)))

theorem lHom [NumberField K] (alg : IsAlgebraicLGroupRep r') : IsLHomomorphism u := by
  obtain ⟨⟨N, fd, one⟩, alg⟩ := alg
  refine Rest.Hom.lHom hu.1 ⟨LGroupRepresentations.exists_field (S := {g | (u ⟨1, g⟩).left = 1}) ?_, fun j y p q => ?_⟩
  · refine (eventually_all.2 fun y => ?_ : ∀ᶠ g in nhds (1 : Gal k), ∀ y j, (u ⟨1, g⟩).left j y = 1).mono fun g p => funext₂ fun j y => p y j
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective y
    have c : Continuous fun g : Gal k => (t : GQ)⁻¹ * g * t := by fun_prop
    filter_upwards [((N ⊔ K).fixingSubgroup_isOpen.preimage c).mem_nhds (by simp)] with g p j
    replace p : (t : GQ)⁻¹ * g * t ∈ Gal (N ⊔ K) := p
    exact left_one h hu j (CharactersWithLocalConditions.Gal_anti le_sup_right p) (one _ (CharactersWithLocalConditions.Gal_anti le_sup_left p))
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective y
  simp only [left_dual h hu, Units.val_mul]
  refine mul_entry (mul_entry (fun _ _ => algebraMap_mem _ _) fun b c => ?_) (fun _ _ => algebraMap_mem _ _) p q
  exact pull (S := Rest.Hom.regularFunctionsOnDual₂ k E n) (fun (a : ComplexDualGroup k E n) i y => a i (t • Subgroup.quotientSubgroupOfEmbeddingOfLE _ (CharactersWithLocalConditions.Gal_anti h) y))
    (fun i y b c => ⟨Algebra.subset_adjoin ⟨i, _, b, c, .inl rfl⟩, Algebra.subset_adjoin ⟨i, _, b, c, .inr rfl⟩⟩) (alg b c)

omit hu in
theorem satake [NumberField k] [NumberField K] [∀ i, NumberField (E i)] (h' : ∀ i, K ≤ E i) (A : ∀ i, Isob (E i)) : ∀ᶠ v in cofinite, ∀ a : ComplexLGroup k E n,
    IsSatake (fun i => h.trans (h' i)) A v a → ∀ (t : Gal k) w, (ptV K w).P = (t : GQ)⁻¹ • (ptV k v).P → ∃ p, IsSatake h' A w (res h (move (a ^ AutomorphicTensorProduct.fd h w) t t p)) := by
  filter_upwards [frobenius_pow h] with v fr a sa t w e
  have p := fr _ sa.1 sa.2.1 t w e
  rw [← SubmonoidClass.coe_pow, ← right_pow] at p
  refine ⟨((weil.le (ptV K w)).2 p.1).2, p.1, p.2, fun i t' x e' => ?_⟩
  obtain rfl := (degree (h' i) ⟨h' i, inv_mem t'.2, e'⟩).1
  rw [← sa.2.2 i (t * Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h) t') x (by rw [e', e, ← mul_smul, ← _root_.mul_inv_rev]; rfl), BaseChangeAndInduction.fd_trans h (h' i), pow_mul, ← map_pow]
  refine congrArg (fun g : GL (Fin (n i)) ℂ => g.val.charpoly.roots) (.trans (congrArg (fun b : ComplexLGroup k E n => b.left i _) ?_) (move_left _ t t i _))
  show (inr t⁻¹ * _ * inr t) ^ _ = _
  rw [map_inv, conj_pow']
end Stage
open Stage

theorem stages (AA : AlmostAll) (T : Transfers) (I : Induction) : Stages := fun K _ s E _ h' k _ h n m r' alg => by
  refine ⟨exists_shapiro h r', fun u hu => ⟨lHom h hu alg, fun A Y => ?_⟩⟩
  replace T rk := T k s E (fun i => h.trans (h' i)) 1 _ (fun _ => h) A n _ u rk (lHom h hu alg)
  have L rk := ((AA K s E h').2 A n rk).2 m r' alg
  have key (Y) (y : IsLiftAlongRepresentation r' A Y) : IsTransferAlongLHomomorphism A u fun _ => Y := ((T y.1).2 _).1 (by
    filter_upwards [((AA k s E fun i => h.trans (h' i)).2 A n y.1).1, satake h h' A, (BaseChangeAndInduction.ev_ov' (h := h)).1 (((L y.1).2 Y).1 y).2] with v ⟨_, ⟨a, sa⟩, _⟩ p q
    refine ⟨a, sa, hu.1 a ▸ sa.1, hu.1 a ▸ sa.2.1, fun j t w e => ?_⟩
    obtain ⟨o, p⟩ := p a sa t w e
    rw [← map_pow, left_eq h hu _ j t o, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]
    exact q w (degree h ⟨h, inv_mem t.2, e⟩).1 _ p)
  refine ⟨⟨fun b => ?_, key Y⟩, fun l ι Z y st => ?_⟩
  · obtain ⟨Y', y, -⟩ := (L b.1).1
    rwa [show Y = Y' from congrFun ((T b.1).1.unique b (key Y' y)) 0]
  · obtain ⟨rk, -, p, -⟩ := ((T y.1).2 _).2 (key Y y)
    exact (p l ι Z (((representations k 1 _ (fun _ => h) _ 0).2.2 l ι).1 st).2.1).trans (I k 1 _ (fun _ => h) _ _ l ι 0 Z rk st).1

end SectionsAndComplements.Close.LawsOfLifts
