import Gln.GaussianModel.MaassForms.TwoLegs.Square.ThetaCodes
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Chebotarev

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology
open GaussianFoundations.Ideles (Place pnorm primeClass flow toFlow)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div} {ι : Type} {N : Cover Θ Z} {r ε : ℝ}

theorem exists_act_eq [HasCopies L] {E : SubField L} (lo : Θ.field ≤ E) (hi : E ≤ N.field) (τ : PartialFieldEmb E L) {s : ℝ}
    (const : ∀ (κ : Type) [Finite κ] (X : L.Sub κ), Neutral X → τ X = X) (theta : ∀ t, τ (Θ.A t) = Θ.A (t + s)) :
    ∃ z, Z.pos z = s ∧ ∀ {κ : Type} [Finite κ] {X : L.Sub κ}, E X → N.act z X = τ X := by
  let S : Subgroup Z.ker :=
    { carrier := {g | ∀ (κ : Type) [Finite κ] (X : L.Sub κ), E X → N.act g X = X}
      one_mem' _ _ _ m := N.act.one_apply (hi m)
      mul_mem' a b _ _ _ m := by rw [Subgroup.coe_mul, N.act.mul_apply _ _ (hi m), a _ _ m, b _ _ m]
      inv_mem' {g} a _ _ X m := by nth_rw 1 [← a _ _ m]; simp [hi m, N.act.one_apply] }
  have : CompactSpace S := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <| isClosed_of_closure_subset fun g c κ _ X m =>
    closure_minimal (s := (S : Set Z.ker)) (fun g a => a κ X m) (isClosed_eq ((N.act.continuous (hi m)).comp continuous_subtype_val) continuous_const) c
  have le : fixedBy N.galExt S ≤ E := fun _ _ X m => N.facts.intermediate lo hi ((fixedBy_apply ..).1 m).1 ((fixedBy_apply ..).1 m).2
  obtain ⟨Ω, _, _, j, σ, e⟩ := (facts (subExt N.galExt S) (Θ.constants_le.trans (le_fixedBy ..))).extend (τ.restrict le)
  replace e {κ : Type} [Finite κ] {X : L.Sub κ} (m : E X) : σ X = j (τ X) := e ((fixedBy_apply ..).2 ⟨hi m, fun g a => a _ _ m⟩)
  obtain ⟨g, k⟩ := N.galExt.conjugate (j.compPartialFieldEmb (N.act (Z.real s))) σ fun κ _ X m => by
    rw [e (lo m), fieldOf_ext τ (N.act (Z.real s)) lo N.le (fun n => by rw [const _ _ n, N.act.const _ n]) (fun t => by simp [theta, N.act_theta]) m]; rfl
  exact ⟨g * Z.real s, by simpa using Z.mem_ker.1 g.2, fun m => by simpa [hi m] using (k (hi m)).symm.trans (e m)⟩

variable (N div ι) in
structure Family where
  A : ι → Cl F → L.Sub Unit
  code (i) : IsThetaCode div (A i)
  mem (i c) : N.field (A i c)
  factors : Factors Θ.primes div

namespace Family
variable (C : Family div ι N) {z w : Z} {c : Cl F}

def rel : Subgroup (Z × Cl F) where
  carrier := {p | Z.pos p.1 = Ideles.pos p.2 ∧ ∀ i c, N.act p.1 (C.A i c) = C.A i (c * p.2)}
  one_mem' := ⟨by simp, fun i c => by simp [N.act.one_apply, C.mem]⟩
  mul_mem' a b := ⟨by simp [a.1, b.1], fun i c => by rw [Prod.fst_mul, N.act.mul_apply _ _ (C.mem ..), a.2, b.2, mul_assoc]; rfl⟩
  inv_mem' {p} a := ⟨by simp [a.1], fun i c => by simpa [C.mem, N.act.one_apply] using congrArg (N.act p.1⁻¹ ·) (a.2 i (c * p.2⁻¹)).symm⟩

theorem mem_rel : (z, c) ∈ C.rel ↔ Z.pos z = Ideles.pos c ∧ ∀ i d, N.act z (C.A i d) = C.A i (d * c) := .rfl

theorem act_one {p} (h : p ∈ C.rel) (i) : N.act p.1 (C.A i 1) = C.A i p.2 := by rw [h.2, one_mul]

theorem closed : IsClosed (C.rel : Set (Z × Cl F)) := by
  change IsClosed ({p : Z × Cl F | Z.pos p.1 = Ideles.pos p.2} ∩ {p | ∀ i c, N.act p.1 (C.A i c) = C.A i (c * p.2)})
  simp only [Set.ofPred_forall]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun i => isClosed_iInter fun c =>
    isClosed_eq (N.act.continuous (C.mem i c)).fst' ((C.code i).continuous.comp (by fun_prop)))

variable [Sheaves L] [Places L] [HasCopies L]

theorem exists_finite (I : Finset ι) (c) : ∃ z, Z.pos z = Ideles.pos c ∧ ∀ i ∈ I, ∀ d, N.act z (C.A i d) = C.A i (d * c) := by
  obtain ⟨θ, cls, code⟩ := exists_classes C.factors
  obtain ⟨κ, _, B, b, mem, ⟨f, theta⟩, part⟩ : ∃ (κ : Type) (_ : Finite κ) (B : flow F → L.Sub κ), θ.IsCode B ∧ (∀ z, N.field (B z)) ∧
      (∃ f, ∀ z, (B z).map f = Θ.A ((flow F).pos z)) ∧ ∀ i ∈ I, ∃ f, ∀ d, (B (toFlow F d)).map f = C.A i d := by
    induction I using Finset.cons_induction with
    | empty => exact ⟨_, _, _, θ.isCode_theta, fun _ => N.le (Θ.mem _), ⟨1, fun _ => by ext; simp⟩, by simp⟩
    | cons i I _ h =>
      obtain ⟨κ, _, B, b, mem, ⟨f, theta⟩, part⟩ := h
      have e (f : Mat κ Unit) : ∃ g, ∀ (X : L.Sub κ) (Y : L.Sub Unit), (X.prod Y).map g = X.map f :=
        ⟨f.comp .fst, fun X Y => by rw [← Lin.Sub.map_map]; simp⟩
      exact ⟨_, _, _, b.sum (code _ (C.code i)), fun z => Class.prod _ (mem z) (C.mem ..), (e f).imp fun g e z => by rw [e, theta],
        (Finset.forall_mem_cons ..).2 ⟨⟨.snd, by simp⟩, fun j m => (part j m).elim fun f k => (e f).imp fun g e d => by rw [e, k]⟩⟩
  obtain ⟨Y, i, -, θ', -, pos, range, -, -, -, near, -⟩ := CodeSymmetries.out θ b
  obtain ⟨τ, const, tr⟩ : toFlow F c ∈ symmetries B := by
    refine range.subset (Set.image_subset_range _ _ (((Y.isCompact_preimage_pos (isCompact_closedBall (Ideles.pos c) 1)).image
      (map_continuous i)).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)))
    have p : 0 < min ε 1 / 2 := by positivity
    have far : Tendsto (fun t => toFlow F c * i (Y.real t)) atTop (Filter.comap (flow F).pos atTop) :=
      tendsto_comap_iff.2 (by simpa [Function.comp_def, pos] using tendsto_atTop_add_const_left _ (Ideles.pos c) tendsto_id)
    obtain ⟨t, x, 𝔭, q, o, d⟩ := (far.eventually (hecke C.factors (most_iff.1 (near _ p)) p)).exists
    replace q := (cls 𝔭 x o).2 ▸ q (cls 𝔭 x o).1
    have : dist (toFlow F c) (i (θ'.cls x * (Y.real t)⁻¹)) < min ε 1 := by
      rw [← dist_mul_right _ _ (i (Y.real t)), ← map_mul, inv_mul_cancel_right]
      exact (dist_triangle_right _ _ (toFlow F (primeClass 𝔭))).trans_lt (by rw [dist_comm] at d; linarith)
    refine ⟨_, ⟨_, ?_, rfl⟩, this.trans_le (min_le_left ..)⟩
    rw [Set.mem_preimage, Metric.mem_closedBall', ← pos]
    exact ((flow F).abs_pos_sub_le ..).trans (this.le.trans (min_le_right ..))
  have m z (f : Mat κ Unit) : fieldOf B ((B z).map f) := Class.map _ (fieldOf_self B z)
  have th t : Θ.A t = (B ((flow F).real t)).map f := by simp [theta]
  obtain ⟨z, p, e⟩ := exists_act_eq (N := N) (s := Ideles.pos c) (fieldOf_le.2 ⟨constants_le_fieldOf B, fun t => th t ▸ m _ _⟩)
    (fieldOf_le.2 ⟨N.act.constants_le, mem⟩) τ const fun t => by rw [th t, τ.map_map _ (fieldOf_self B _), tr, theta]; simp
  refine ⟨z, p, fun j k d => ?_⟩
  obtain ⟨g, k⟩ := part j k
  rw [← k, ← k, e (m _ _), τ.map_map _ (fieldOf_self B _), tr, map_mul]

theorem surjective (c) : ∃ z, (z, c) ∈ C.rel := by
  obtain ⟨z, p, h⟩ := (Z.isCompact_preimage_pos (isCompact_singleton (x := Ideles.pos c))).inter_iInter_nonempty
    (fun i => ⋂ d, {z | N.act z (C.A i d) = C.A i (d * c)}) (fun i => isClosed_iInter fun d => isClosed_eq (N.act.continuous (C.mem ..)) continuous_const)
    fun I => (C.exists_finite I c).imp fun z h => by simpa using h
  exact ⟨z, p, by simpa using h⟩

theorem rk_eq (i c) : rk (C.A i c) = rk (C.A i 1) := (C.surjective c).elim fun z h => by rw [← C.act_one h, PartialRankEmbedding.rk_eq _ (C.mem ..)]

theorem dist_period (i d) (e : 0 < ε) : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ c, Z.pos u = Ideles.pos c →
    dist (N.act u (C.A i d)) (C.A i (d * c)) < dist (val x.2 (C.A i (d * c))) (val x.2 (C.A i d)) + ε := by
  filter_upwards [N.dist_period (C.mem i d) e] with x k u m c p
  obtain ⟨z, q, h⟩ := C.surjective c
  have := k u⁻¹ ((periodGroup N x.2).inv_mem m) z (by simp only at q; simp [p, q])
  rwa [← (N.act u).dist_eq (C.mem ..) (N.act.mem _ (C.mem ..)), N.act.apply_apply _ _ (C.mem ..), inv_mul_cancel_right, h, dist_comm (val _ _)] at this

theorem near_frobenius (p : 0 < r) : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → ∀ 𝔭, x ∈ selecting Θ.primes div 𝔭 →
    ∃ z, (z, primeClass 𝔭) ∈ C.rel ∧ dist u z < r := by
  obtain ⟨I, ε, e, h⟩ := exists_finset_forall_le_imp_mem Z.isCompact_ker (Metric.isOpen_thickening (δ := r) (E := {g | (g, 1) ∈ C.rel}))
    (fun (a : ι × Cl F) g => dist (N.act g (C.A a.1 a.2)) (C.A a.1 a.2)) (fun a => (N.act.continuous (C.mem ..)).dist continuous_const)
    fun g z k => Metric.self_subset_thickening p _ (C.mem_rel.2 ⟨by simpa using z, by simpa using k⟩)
  filter_upwards [I.eventually_all.2 fun a _ => (C.dist_period a.1 a.2 (half_pos e)).and ((C.code a.1).likely C.factors a.2 (half_pos e))] with x k u m pos 𝔭 o
  obtain ⟨z, mz⟩ := C.surjective (primeClass 𝔭)
  obtain ⟨q, act⟩ := C.mem_rel.1 mz
  obtain ⟨g, mg, d⟩ := Metric.mem_thickening_iff.1 <| h (u * z⁻¹) (by simp [pos, q, o.1]) fun a i => by
    rw [← (N.act z).dist_eq (N.act.mem _ (C.mem ..)) (C.mem ..), N.act.apply_apply _ _ (C.mem ..), inv_mul_cancel_right, act]
    linarith [(k a i).1 u m (primeClass 𝔭) (by simp [pos, o.1]), (k a i).2 𝔭 o.2]
  exact ⟨g * z, by simpa using mul_mem mg mz, by rwa [← dist_mul_right _ _ z⁻¹, mul_inv_cancel_right]⟩

end Family
end Maass.Legs.Square
