import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.TensorProducts
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function
variable {R : Type} [OpField R] {ι : Type} [Finite ι] {x a : R}

namespace Converse

def mulLeft (x : R) : Op (lin R) := ⟨AddMonoidHom.mulLeft x, line (Sum.elim 1 fun _ => x), fun v w =>
  Iff.trans (b := x * v () = w ()) (by simp [Lin.Sub.Rel, mem_line, Unique.forall_iff]) ⟨fun h => funext fun _ => h, (congrFun · ())⟩⟩

@[simp] theorem mulLeft_apply : DFunLike.coe (α := no_index _) (mulLeft x) a = x * a := rfl

theorem graph_mulLeft : (mulLeft x).graph = line (Sum.elim 1 fun _ => x) :=
  rel_ext fun v w => Op.rel_graph.trans (by simp [Lin.Sub.Rel, mem_line, Unique.forall_iff])

theorem mulLeft_one (y : Op (lin R)) : mulLeft (y 1) = y := Op.ext fun a => Eq.symm <| by
  simpa [mem_iff_rel] using mul_mem (X := y.graph) (v := Sum.elim 1 fun _ => y 1) (by simp [mem_iff_rel]) a

theorem exists_packing [Nonempty ι] : ∃ Φ : (lin R).Sub (ι ⊕ Unit), IsPacking Φ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨E, m, s, -⟩ := exists_matrix_units R ι
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨Φ, k⟩ : ∃ Φ : (lin R).Sub (ι ⊕ Unit), ∀ v w, Φ.Rel v w ↔ ∀ i, E o i * w () = v i :=
    ⟨line (Sum.elim (E o) 1), by simp [Lin.Sub.Rel, mem_line, Unique.forall_iff (α := Unit)]⟩
  refine ⟨Φ, ⟨line fun _ => E o o, Lin.Sub.ext fun v => ?_⟩, top_unique fun w _ => mem_map_snd.2 ⟨_, (k ..).2 fun _ => rfl⟩,
    bot_unique fun v => ?_, bot_unique fun v => ?_⟩
  · simp only [mem_map_fst, k, mem_pow, mem_line, forall_const]
    refine ⟨fun ⟨w, h⟩ i => ⟨v i, by simp [← h, ← mul_assoc, m]⟩, fun h => ?_⟩
    choose a h using h
    exact ⟨fun _ => ∑ j, E j o * a j, by simp [Finset.mul_sum, ← mul_assoc, m, h]⟩
  · rw [mem_inf, mem_iff_rel (R := Φ), k]
    rintro ⟨h, z⟩
    replace z i : v (.inl i) = 0 := by simpa using congrFun z i
    have q i : E i i * v (.inr ()) = 0 := by simpa [← mul_assoc, m, z] using congrArg (E i o * ·) (h i)
    ext (i | _)
    exacts [z i, by simpa [Finset.sum_mul, q] using congrArg (· * v (.inr ())) s.symm]
  · rw [mem_inf, mem_iff_rel (R := Φ), k]
    rintro ⟨h, z⟩
    replace z : v (.inr ()) = 0 := by simpa using congrFun z ()
    ext (i | _) <;> simp [← h, z]

instance : Products (lin R) := by
  refine ⟨fun _ _ _ => exists_packing.imp fun _ h => ⟨h, trivial⟩, fun g T ι _ X c f _ => ?_⟩
  choose s v e using fun n => exists_lines (X n)
  obtain ⟨x, r⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : Σ n, ι n × ι n => v p.1 p.2.1 p.2.2)
  obtain ⟨_, ⟨θ, rfl⟩, l, k⟩ := OpField.swaps g T x c f
  replace k n i j : θ * v n i j = g • v n i j * θ := by obtain ⟨m, h⟩ := r ⟨⟨n, i, j⟩, rfl⟩; simpa only [h] using k m
  have u : IsUnit (mulLeft θ.1) := Op.isUnit_iff_bijective.2 θ.mulLeft.bijective
  refine ⟨_, trivial, Lies.of (y := (mulLeft θ.1).graph) l fun g e => ?_, Op.isPacking_graph.2 u, fun n => ?_⟩
  · rw [graph_mulLeft, smul_line]; congr 1; ext (_ | _) <;> simp [e]
  rw [← Op.turnEmb_apply u, ← e, Hom.map_finsetSup, Hom.map_finsetSup]
  congr 1; ext1 i
  rw [Op.turnEmb_apply, Op.turn_eq_iff u, perm_eq, smul_line]
  intro w
  rw [mem_line, θ.mulLeft.surjective.exists]
  simp only [Units.mulLeft_apply, Pi.smul_apply, ← mul_assoc, ← k]; simp [mul_assoc, mem_line]

end Converse
open Converse

variable (R) in
def toOp : R →ₒ Op (lin R) where
  toRingHom := .mk' ⟨⟨mulLeft, Op.ext one_mul⟩, fun x y => Op.ext (mul_assoc x y)⟩ fun x y => Op.ext (add_mul x y)
  map_smul' g x := Op.graph_inj.1 <| show (mulLeft (g • x)).graph = (g • mulLeft x).graph by
    rw [Op.graph_smul, graph_mulLeft, graph_mulLeft, perm_eq, smul_line]; congr 1; ext (_ | _) <;> simp
  norm_map' x := (congrArg rk (show (mulLeft x).range = _ by ext; simp [mem_line, Unique.forall_iff])).trans (rk_line fun _ => x)

theorem toOp_apply : toOp R x a = x * a := rfl
theorem toOp_surjective : Surjective (toOp R) := fun y => ⟨_, mulLeft_one y⟩

variable (R) in
def ofOp : Op (lin R) →ₒ R :=
  let e := RingEquiv.ofBijective (toOp R) ⟨(toOp R).injective, toOp_surjective⟩
  have k y : toOp R (e.symm.toRingHom y) = y := e.apply_symm_apply y
  ⟨e.symm.toRingHom, fun _ _ => (toOp R).injective (by rw [map_smul (toOp R), k, k]), fun _ => by rw [← (toOp R).rank_map, k]⟩

@[simp] theorem toOp_ofOp (y : Op (lin R)) : toOp R (ofOp R y) = y :=
  (RingEquiv.ofBijective (toOp R) ⟨(toOp R).injective, toOp_surjective⟩).apply_symm_apply y

@[simp] theorem ofOp_toOp (x : R) : ofOp R (toOp R x) = x := (toOp R).injective (toOp_ofOp _)
@[simp] theorem toOp_comp_ofOp : (toOp R).comp (ofOp R) = .id _ := OpHom.ext toOp_ofOp
@[simp] theorem ofOp_comp_toOp : (ofOp R).comp (toOp R) = .id _ := OpHom.ext ofOp_toOp
theorem ofOp_surjective : Surjective (ofOp R) := fun x => ⟨_, ofOp_toOp x⟩

end GaussianFoundations.Laurent
