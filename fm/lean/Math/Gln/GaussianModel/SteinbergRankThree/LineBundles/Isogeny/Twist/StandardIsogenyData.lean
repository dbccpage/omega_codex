import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.TwistSymbols
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.CopiesAlongMaps
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Half Equiv Isogeny.World
variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

def toOp : Bop K →+* Op K := asEnd.symm.toRingHom.comp Bop.val

theorem toOp_injective : Function.Injective (toOp (K := K)) := asEnd.symm.injective.comp Bop.val_injective
@[simp] theorem asEnd_toOp (a : Bop K) : asEnd (toOp a) = a.val := asEnd.apply_symm_apply _
@[simp] theorem graph_toOp (a : Bop K) : (toOp a).graph = a.val.graph := graph_asEnd_symm _

@[simp] theorem toOp_perm (g : Perm Site) (a : Bop K) : toOp (g • a) = g • toOp a :=
  Op.graph_inj.1 <| .trans (by simp [← Hom.map_graph]) (Op.graph_map ..).symm

variable [Datum] [AdicField σ K] [Tate]

structure TwistData₂.IsStandard (D : TwistData₂ K (Fin 2) Unit) : Prop where
  pencil : D.pencil () = ⟨true, 0, 1, 1, by decide, nofun⟩
  finite (k) : (D.sites k).Finite
  areCopies {I : Type} [Fintype I] [DecidableEq I] (g : I → Perm Site) (h) :
    AreCopies (toOp (algebraMap Cl _ Tate.t)) (toOp D.i) fun b => ((D.copies g h ()).u b).map toOp

theorem Over.exists_standard_of {F : Class K} (W : Over F Tate.t) (h : ∀ g : K.Map Unit Unit, F g.graph → Divisible 0 g)
    (k : ∀ S : Set Site, S.Countable → ∃ (t : Bop K) (U : Set Site), U.Finite ∧ Disjoint S U ∧ IsDiffuse t U) :
    ∃ D : TwistData₂ K (Fin 2) Unit, D.IsStandard := by
  choose! f e l using fun a m => show ∃ b, toOp b = a ∧ ‖b‖ ≤ 1 from
    have d := h (asEnd a) (by simpa using W.mem a m)
    ⟨.mk _ ⟨0, d⟩, asEnd.symm_apply_apply a, Bop.norm_le_one_iff.2 d⟩
  have u : (W.u.map f).map toOp = W.u := by
    obtain ⟨x, p⟩ := coeffs_surjective W.u
    rw [← p, map_coeffs, map_coeffs]; exact congrArg _ (funext fun v => e _ (by simp [← p]))
  have i := e W.i (by simp)
  have p : toOp (algebraMap Cl _ Tate.t) = W.param := by
    have := (toOp.comp (algebraMap Cl (Bop K))).isUnit_map (IsUnit.mk0 _ (Nat.cast_ne_zero.2 Tate.t.den_nz))
    refine this.mul_right_cancel ?_
    rw [← RingHom.comp_apply, ← map_mul, map_natCast, W.param_mul, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num]; simp
  let s : Fin 2 ↪ Site := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  obtain ⟨t, U, n, d, k⟩ := k _ (Set.countable_range s)
  classical
  refine ⟨⟨f W.i, fun b => (W.u.map f).map (swap W.site (s b) • ·), fun _ => t, fun _ => _, Sum.elim (fun b => {s b}) fun _ => U, by simp [n.countable],
    ?_, toOp_injective (by simpa [i] using (W.areCopies (ι := Unit) 1 fun _ _ _ => rfl).sq), ?_, l _ (by simp), fun b => ?_, fun b => ?_, ?_, fun _ => k⟩,
    rfl, by simp [n], fun g o => ?_⟩
  · rintro (a | a) (b | b) <;> simp [d.notMem_of_mem_left, eq_comm]
  · rw [Bop.On, ← graph_toOp, i]; exact W.on_i
  · refine Coeffs.IsIsogeny.of_map toOp_injective ?_
    have := (W.areCopies (fun _ : Unit => swap W.site (s b)) fun _ _ _ => rfl).isIsogeny ()
    rw [← u] at this; simpa only [p, coeffs_map_map, toOp_perm] using this
  · simp only [entries_map, Set.forall_mem_image]
    exact fun a m => by simpa using Bop.On.perm (by rw [Bop.On, ← graph_toOp, e a (.inr m)]; exact W.on_u a m : (f a).On {W.site}) (swap W.site (s b))
  · simp only [entries_map, Set.forall_mem_image]
    exact fun b a m => by simpa using l a (.inr m)
  · have := W.areCopies (fun b : _ × Fin 2 => g b.1 * swap W.site (s b.2)) fun ⟨a, b⟩ ⟨a', b'⟩ e => by
      simp only [Perm.mul_apply, swap_apply_left] at e
      obtain rfl : a = a' := o.eq (Set.not_disjoint_iff.2 ⟨_, ⟨_, by simp, e⟩, _, by simp, rfl⟩)
      simpa using e
    rw [← u] at this
    have m (g h : Perm Site) (a : Bop K) : (g * h) • toOp a = toOp (g • h • a) := by rw [← toOp_perm, mul_smul]
    simpa only [p, i, TwistData₂.copies_u, coeffs_map_map, m] using this

end SteinbergRankThree.Isogeny
