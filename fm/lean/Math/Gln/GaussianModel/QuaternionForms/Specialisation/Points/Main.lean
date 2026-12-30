import Gln.GaussianModel.QuaternionForms.Specialisation.Points.ValueFieldFactor
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Matrix
import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent Function Set
open GaussianFoundations.Galois (Point SitedFieldEmbedding SubField)

variable {L L' E E' : Type} [CField L] [CField L'] [OpField E] [OpField E'] {Λ Λ' Ω Ω' : Lin} {ι : Type} [Finite ι] [Tensor Λ] [Tensor Ω]

namespace Special

theorem IsPoint.of_entire {z : Special L E} {φ : OpsIn L Λ} {x : Point Λ Ω} {ψ : OpsIn E Ω} (h : ∀ a ∈ entire L, HasValue x.toSpec (φ a) (ψ (z a))) :
    z.IsPoint φ x ψ := by
  have v a (f : a ∈ z.finite) : HasValue x.toSpec (φ a) (ψ (z a)) := by
    obtain ⟨q, m, u, n⟩ := z.exists_fraction f
    obtain ⟨w, k⟩ := (h q m).inverse (u.map ψ)
    simpa [z.map_mul f (z.entire_le m), Ring.mul_inverse_cancel_right _ _ w, Ring.mul_inverse_cancel_right _ _ (u.map ψ)] using (h _ n).mul k
  refine fun a b => ⟨fun k => ?_, fun ⟨f, e⟩ => e ▸ v a f⟩
  suffices f : a ∈ z.finite from ⟨f, (v a f).unique k⟩
  obtain ⟨γ, c, ρ, m, r⟩ := z.resolves a
  have e : ψ (z ρ) * (b - ψ (z γ)) = 1 := ((v ρ m).mul (k.sub (v γ (z.finite.const_mem c)))).unique <| by
    rw [← map_sub, ← map_mul, SpecialPoints.mul_symm r, map_one]; exact .one
  have l := rk_mono (e ▸ Op.range_mul_le)
  obtain ⟨d, f, i⟩ := z.exists_inverse (a := ρ) (isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (by simpa using l)))
  simpa [← left_inv_eq_right_inv r i] using add_mem f (z.finite.const_mem c)

namespace IsPoint

variable {z : Special L E} {φ : OpsIn L Λ} {x : Point Λ Ω} {ψ : OpsIn E Ω} (h : z.IsPoint φ x ψ) {a : L}
include h

theorem hasValue (f : a ∈ z.finite) : HasValue x.toSpec (φ a) (ψ (z a)) := (h ..).2 ⟨f, rfl⟩

theorem pol_eq (a : L) : z.pol a = rk ((x (φ a).graph).comap .inr) := by
  obtain ⟨γ, c, ρ, m, r⟩ := z.resolves a
  replace c := z.finite.const_mem c
  have k := (h.hasValue c).rel_resolvent (a' := φ a) (ρ := φ ρ) (by simpa using congrArg φ r) (by simpa using congrArg φ (SpecialPoints.mul_symm r))
  have e : (x (φ a).graph).comap .inr = (ψ (z ρ)).ker := by ext; simp [← Lin.Sub.relImage_bot, k, (h.hasValue m).rel_iff]
  rw [e, Op.rk_ker, ψ.rank_map]
  exact z.pol_of_right m (add_mem (one_mem _) (mul_mem c m)) (neg_mem c) (one_mem _) (by rw [← r]; noncomm_ring) (by noncomm_ring)

theorem range_eq (f : a ∈ z.finite) (i : a * a = a) : x (φ a).range = (ψ (z a)).range := ((h.hasValue f).range_eq (by rw [← map_mul, i])).symm

theorem null_eq {ι : Type} [Fintype ι] {p : Matrix ι ι L} (f : ∀ i j, p i j ∈ z.finite) (i : p * p = p) :
    x (Op.null fun i j => φ (p i j)) = Op.null fun i j => ψ (z (p i j)) :=
  SpecialPoints.value_null (SpecialPoints.onRing φ z.finite.incl) (SpecialPoints.onRing ψ (z.restrict le_rfl)) (x := x.toSpec)
    (p := .of fun i j => .mk _ (f i j)) (fun r => h.hasValue r.mem)
    (Matrix.map_injective (f := z.finite.incl.toRingHom) (fun _ _ => CSubring.Ty.ext) (Matrix.map_mul.trans i))

theorem unique {z' : Special L E} (k : z'.IsPoint φ x ψ) : z = z' :=
  ext_entire fun _ m => SpecialPoints.injective ψ ((h.hasValue (z.entire_le m)).unique (k.hasValue (z'.entire_le m)))

theorem point_unique [Complete Λ] [Products Λ] {y : Point Λ Ω} (k : z.IsPoint φ y ψ) (s : Surjective φ) : x = y := SpecialPoints.ext fun ι _ X => by
  have := Fintype.ofFinite ι
  obtain ⟨p, i, rfl⟩ := SpecialPoints.exists_null s X
  have e {x : Point Λ Ω} (h : z.IsPoint φ x ψ) := SpecialPoints.value_null (SpecialPoints.onRing φ (entire L).incl) (SpecialPoints.onRing ψ z.hom)
    (x := x.toSpec) (fun r => h.hasValue (z.coe_entire_mem r)) i
  exact (e h).trans (e k).symm

end IsPoint

theorem existsUnique_point [Complete Λ] [Products Λ] (z : Special L E) {φ : OpsIn L Λ} (s : Surjective φ) (ψ : OpsIn E Ω) :
    ∃! x : Point Λ Ω, z.IsPoint φ x ψ :=
  let ⟨x, h⟩ := SpecialPoints.exists_point z ψ s
  have h : z.IsPoint φ x ψ := .of_entire fun a m => h (.mk a m)
  ⟨x, h, fun _ k => k.point_unique h s⟩

def point (z : Special L E) : Point (lin L) (lin E) := (z.existsUnique_point (φ := .of (toOp L)) toOp_surjective (.of (toOp E))).exists.choose

section
variable (z : Special L E)

theorem isPoint_point : z.IsPoint (.of (toOp L)) z.point (.of (toOp E)) := Exists.choose_spec (p := (z.IsPoint _ · _)) _
theorem point_graph {a : L} (f : a ∈ z.finite) : z.point (toOp L a).graph = (toOp E (z a)).graph := z.isPoint_point.hasValue f

theorem point_eq {x : Point (lin L) (lin E)} (h : ∀ a ∈ z.finite, x (toOp L a).graph = (toOp E (z a)).graph) : z.point = x :=
  z.isPoint_point.point_unique (.of_entire fun a m => h a (z.entire_le m)) toOp_surjective

theorem ext_point {z z' : Special L E} (h : ∀ (ι : Type) [Finite ι] (X : (lin L).Sub ι), z.point X = z'.point X) : z = z' :=
  z.isPoint_point.unique (SpecialPoints.ext h ▸ z'.isPoint_point)

@[simp] theorem point_map (ψ : E →ₒ E') (X : (lin L).Sub ι) : (z.map ψ).point X = ψ.toLin (z.point X) :=
  congrArg (· X) (point_eq _ (x := SpecialPoints.comp ψ.toLin.toPoint z.point) (by simp +contextual [point_graph]))

@[simp] theorem point_comp (φ : L' →ₒ L) (h) (X : (lin L').Sub ι) : (z.comp φ h).point X = z.point (φ.toLin X) :=
  congrArg (· X) (point_eq _ (x := SpecialPoints.comp z.point φ.toLin.toPoint) (by simp +contextual [point_graph]))

@[simp] theorem point_ofHom (φ : L →ₒ E) (X : (lin L).Sub ι) : (ofHom φ).point X = φ.toLin X :=
  congrArg (· X) (point_eq _ (x := φ.toLin.toPoint) (by simp))

theorem exists_point_eq (x : Point (lin L) (lin E)) (h : ∀ c ∈ consts L, ∃ b, HasValue x.toSpec (toOp L c) b) : ∃ z : Special L E, z.point = x := by
  classical
  obtain ⟨V, e⟩ : ∃ V : L → E → Prop, ∀ {a b}, V a b ↔ HasValue x.toSpec (toOp L a) (toOp E b) := ⟨_, .rfl⟩
  have uniq {a b b'} (h : V a b) (k : V a b') : b = b' := (toOp E).injective ((e.1 h).unique (e.1 k))
  have one : V 1 1 := e.2 (by simpa using .one)
  have add {a a' b b'} (h : V a b) (k : V a' b') : V (a + a') (b + b') := e.2 (by simpa using (e.1 h).add (e.1 k))
  have mul {a a' b b'} (h : V a b) (k : V a' b') : V (a * a') (b * b') := e.2 (by simpa using (e.1 h).mul (e.1 k))
  have smul {a b} (h : V a b) (g : 𝔖) : V (g • a) (g • b) := e.2 (by simpa using SpecialPoints.hasValue_smul (e.1 h) g)
  have ex {a} (h : ∃ b, HasValue x.toSpec (toOp L a) b) : ∃ b, V a b := (toOp_surjective.exists.1 h).imp fun _ => e.2
  let R : CSubring L := {
    carrier := {a | ∃ b, V a b}
    mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, mul h k⟩
    one_mem' := ⟨_, one⟩
    add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, add h k⟩
    zero_mem' := ex (h _ (zero_mem _))
    neg_mem' := fun ⟨_, h⟩ => ex ⟨_, by rw [map_neg]; exact (e.1 h).neg⟩
    const_le := fun c m => ex (h c m)
    smul_mem' := fun g _ ⟨_, h⟩ => ⟨_, smul h g⟩ }
  obtain ⟨f, v, j⟩ : ∃ f : L → E, (∀ {a}, a ∈ R → V a (f a)) ∧ ∀ {a}, a ∉ R → f a = 0 :=
    ⟨fun a => if h : a ∈ R then Exists.choose h else 0, fun h => by simpa only [h, dite_true] using Exists.choose_spec h, fun h => by simp [h]⟩
  have val {a b} (h : V a b) : f a = b := uniq (v ⟨b, h⟩) h
  refine ⟨⟨R, f, j, val one, fun h k => val (add (v h) (v k)), fun h k => val (mul (v h) (v k)), fun g a => ?_, fun {a} u => ?_, fun a => ?_⟩,
    point_eq _ fun a m => e.1 (v m)⟩
  · by_cases m : a ∈ R
    exacts [val (smul (v m) g), by rw [j m, j (by simpa using m), smul_zero]]
  · obtain ⟨w, k⟩ := (e.1 (v (by_contra fun n => u.ne_zero (j n)))).inverse (u.map _)
    replace w : IsUnit a := by simpa [isUnit_iff_rank] using w
    exact ⟨_, ex ⟨_, (congrArg (fun c : Op (lin L) => x c.graph) (SpecialPoints.map_inverse (.of (toOp L)) w)).trans k⟩, Ring.mul_inverse_cancel _ w⟩
  · obtain ⟨γ, g⟩ := (CField.serves L).exists_generic (countable_singleton a)
    obtain ⟨ρ, -, r⟩ := g.resolvent
    exact ⟨γ, γ.mem, ρ, ex (SpecialPoints.finite_resolvent x h g r), r⟩

end

theorem exists_of_point (φ : OpsIn L Λ) (x : Point Λ Ω) (h : ∀ c ∈ consts L, ∃ b, HasValue x.toSpec (φ c) b) :
    ∃ (E : Type) (_ : CField E) (z : Special L E) (ψ : OpsIn E Ω), z.IsPoint φ x ψ ∧ Surjective z ∧ ↑(consts E) = range z.const := by
  obtain ⟨E, _, Ω', _, i, σ, y, e, f⟩ := SpecialPoints.exists_factor φ x h
  obtain ⟨z, rfl⟩ := exists_point_eq y fun c m => (f c).2 (h c m)
  obtain ⟨F, _, j, z, rfl, s, c⟩ := z.exists_residue
  have v a (m : a ∈ z.finite) : i (x (φ a).graph) = σ (toOp E (j (z a))).graph := by rw [← e, point_graph _ (by simpa), map_apply]
  obtain ⟨ψ, p⟩ := SpecialPoints.exists_lift (.of ((toOp E).comp j)) σ i <| s.forall.2 fun a => by
    by_cases n : z a = 0
    exacts [⟨_, (v 0 (zero_mem _)).trans (by simp [n])⟩, ⟨_, v a (z.mem_of_ne_zero n)⟩]
  exact ⟨F, _, z, ψ, .of_entire fun a m => i.eq_iff.1 ((v a (z.entire_le m)).trans (p _).symm), s, c⟩

theorem existsUnique_of_point (φ : OpsIn L Λ) (x : Point Λ Ω) (h : ∀ c ∈ consts L, ∃ b, HasValue x.toSpec (φ c) b) {ψ : OpsIn E Ω} (s : Surjective ψ) :
    ∃! z : Special L E, z.IsPoint φ x ψ := by
  obtain ⟨F, _, z, χ, p, -⟩ := exists_of_point φ x h
  obtain ⟨j, e⟩ : ∃ j : F →+* E, ∀ a, ψ (j a) = χ a :=
    let e := RingEquiv.ofBijective ψ ⟨SpecialPoints.injective ψ, s⟩; ⟨e.symm.toRingHom.comp χ.toRingHom, fun _ => e.apply_symm_apply _⟩
  have k : (z.map ⟨j, fun _ _ => SpecialPoints.injective ψ (by simp [e]), fun _ => by rw [← ψ.rank_map, e, χ.rank_map]⟩).IsPoint φ x ψ := by
    simpa [IsPoint, e] using p
  exact ⟨_, k, fun _ h => h.unique k⟩

end Special

theorem specialisationsAgree : SpecialisationsAgree := fun L E _ _ =>
  ⟨.ofBijective (fun z : Special L E => (⟨z.point, fun _ m => ⟨_, z.point_graph (z.finite.const_mem m)⟩⟩ : Specialisation L E))
    ⟨fun _ _ e => Special.ext_point fun _ _ X => congrArg (fun x : Specialisation L E => x.1 X) e,
      fun x => (Special.exists_point_eq x.1 x.2).imp fun _ => Subtype.ext⟩, Special.isPoint_point⟩

end QuaternionForms
