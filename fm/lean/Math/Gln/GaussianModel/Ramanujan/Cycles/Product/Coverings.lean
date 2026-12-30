import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.CartierDivisor
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong

noncomputable section
namespace RamanujanBound.Variety.Covering
open Function TensorProduct
variable {k : Type} [Field k] {X Y W X' Y' W' : Variety k} {Γ Γ' : Type} [Group Γ] [Group Γ'] {C : X.Covering Γ} {D : Y.Covering Γ}
  {E : W.Covering Γ} {C' : X'.Covering Γ'} {D' : Y'.Covering Γ'} {E' : W'.Covering Γ'}

variable (C C') in
abbrev prod : (X.prod X').Covering (Γ × Γ') := (C.comap (X.fst X')).inf (C'.comap (X.snd X'))

theorem mem_prod_Z {z : (X.prod X').Point} : z ∈ (C.prod C').Z ↔ (X.fst X').pt z ∈ C.Z ∧ (X.snd X').pt z ∈ C'.Z :=
  (sup_le_iff (α := Ideal (X.prod X').A)).trans (and_congr (X.fst X').le_pt.symm (X.snd X').le_pt.symm)

instance [X.Projective] [X'.Projective] [h : C.Smooth] [h' : C'.Smooth] : (C.prod C').Smooth := ⟨h.out.prod h'.out⟩

namespace Hom
variable (f : D.Hom C) (f' : D'.Hom C')

section
variable [f.Linear] [f'.Linear]

private theorem pt_pair {T : Variety k} (g : Map T X) (g' : Map T X') [g.Linear] [g'.Linear] (z : T.Point) :
    (X.fst X').pt ((g.pair g').pt z) = g.pt z ∧ (X.snd X').pt ((g.pair g').pt z) = g'.pt z := by
  constructor <;> rw [← Map.pt_comp] <;> congr 1 <;> ext a
  exacts [Algebra.TensorProduct.productMap_left_apply g.alg g'.alg a, congr($(g.deg.coprod_comp_inl g'.deg) a),
    Algebra.TensorProduct.productMap_right_apply g.alg g'.alg a, congr($(g.deg.coprod_comp_inr g'.deg) a)]

def prod : (D.prod D').Hom (C.prod C') where
  toMap := (f.toMap.comp (Y.fst Y')).pair (f'.toMap.comp (Y.snd Y'))
  mem_Z {_} := by simp only [mem_prod_Z, pt_pair, Map.pt_comp, f.mem_Z, f'.mem_Z]
  move_eq z l := by
    simp only [inf_move, comap_move, pt_pair, Map.pt_comp, f.move_eq (mem_prod_Z.1 z).1 (Map.pt_mono _ l),
      f'.move_eq (mem_prod_Z.1 z).2 (Map.pt_mono _ l)]

@[simp] theorem fst_pt_prod (z) : (X.fst X').pt ((f.prod f').pt z) = f.pt ((Y.fst Y').pt z) := (pt_pair ..).1.trans (Map.pt_comp ..)
@[simp] theorem snd_pt_prod (z) : (X.snd X').pt ((f.prod f').pt z) = f'.pt ((Y.snd Y').pt z) := (pt_pair ..).2.trans (Map.pt_comp ..)
@[simp] theorem prod_deg (g : X.G × X'.G) : (f.prod f').deg g = (f.deg g.1, f'.deg g.2) := Prod.ext (add_zero _) (zero_add _)
@[simp] theorem prod_ring_tmul (a : X.A) (b : X'.A) : (f.prod f').ring (a ⊗ₜ b) = f.ring a ⊗ₜ f'.ring b :=
  show (f.ring a ⊗ₜ 1 : Y.A ⊗[k] Y'.A) * 1 ⊗ₜ f'.ring b = _ by simp

theorem prod_ring : (f.prod f').ring = (Algebra.TensorProduct.map f.alg f'.alg).toRingHom := RingHom.ext fun x => by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact prod_ring_tmul ..
  | _ => simp only [map_add, *]

instance : (f.prod f').Linear := inferInstanceAs (Map.Linear (Map.pair _ _))

theorem prod_comp (g : E.Hom D) (g' : E'.Hom D') [g.Linear] [g'.Linear] : (f.prod f').comp (g.prod g') = (f.comp g).prod (f'.comp g') := by
  refine Hom.ext (RingHom.ext fun x => ?_) (AddMonoidHom.ext fun x =>
    ((congrArg _ (prod_deg f f' x)).trans (prod_deg ..)).trans (prod_deg (f.comp g) (f'.comp g') x).symm)
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact ((congrArg _ (prod_ring_tmul ..)).trans (prod_ring_tmul ..)).trans (prod_ring_tmul (f.comp g) (f'.comp g') a b).symm
  | _ => simp only [map_add, *]

theorem prod_id : (Hom.id C).prod (.id C') = .id _ :=
  Hom.ext ((prod_ring ..).trans (congrArg AlgHom.toRingHom Algebra.TensorProduct.map_id)) (AddMonoidHom.ext (prod_deg _ _))

end

instance [h : f.Onto] [h' : f'.Onto] : (f.prod f').Onto where
  deg_bijective := by convert h.deg_bijective.prodMap h'.deg_bijective; exact funext (prod_deg f f')
  surjective := by rw [prod_ring]; exact Algebra.TensorProduct.map_surjective _ _ h.surjective h'.surjective
  le_irr := by
    have a : (f.prod f').ring.comp (X.fst X').ring = (Y.fst Y').ring.comp f.ring :=
      RingHom.ext fun a => (prod_ring_tmul f f' a 1).trans (by rw [map_one]; rfl)
    have b : (f.prod f').ring.comp (X.snd X').ring = (Y.snd Y').ring.comp f'.ring :=
      RingHom.ext fun a => (prod_ring_tmul f f' 1 a).trans (by rw [map_one]; rfl)
    show (X.irr.map (X.fst X').ring * X'.irr.map (X.snd X').ring).map _ ≤ (Y.irr.map (Y.fst Y').ring * Y'.irr.map (Y.snd Y').ring).radical
    rw [Ideal.map_mul, Ideal.map_map, Ideal.map_map, a, b, ← Ideal.map_map, ← Ideal.map_map, Ideal.radical_mul]
    exact Ideal.mul_le_inf.trans (inf_le_inf ((Ideal.map_mono h.le_irr).trans (Ideal.map_radical_le _))
      ((Ideal.map_mono h'.le_irr).trans (Ideal.map_radical_le _)))

theorem ker_prod [h : f.Onto] [h' : f'.Onto] :
    RingHom.ker (f.prod f').ring = (RingHom.ker f.ring).map (X.fst X').ring ⊔ (RingHom.ker f'.ring).map (X.snd X').ring := by
  rw [prod_ring]; exact Algebra.TensorProduct.map_ker f.alg f'.alg h.surjective h'.surjective

private theorem ker_id : RingHom.ker (Hom.id C).ring = ⊥ := rfl

variable {f f'}

theorem IsDivisor.prod_id [X.Projective] [f.Linear] {s} (h : f.IsDivisor s) : (f.prod (.id C')).IsDivisor ((X.fst X').form s) :=
  have := h.toOnto
  h.of_flat _ (flat_fst X X') (fun _ z => (mem_prod_Z.1 z).1) (by rw [ker_prod, ker_id, Ideal.map_bot, sup_bot_eq])

theorem IsDivisor.id_prod [X'.Projective] [f'.Linear] {s} (h : f'.IsDivisor s) : ((Hom.id C).prod f').IsDivisor ((X.snd X').form s) :=
  have := h.toOnto
  h.of_flat _ (flat_snd X X') (fun _ z => (mem_prod_Z.1 z).2) (by rw [ker_prod, ker_id, Ideal.map_bot, bot_sup_eq])

end Hom
end RamanujanBound.Variety.Covering
