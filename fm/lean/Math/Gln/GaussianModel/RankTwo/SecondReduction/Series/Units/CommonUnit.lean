import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Generators
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.DiagonalSequence
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.OperatorLimits
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.SingleSiteAutomorphism
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Cells
open Gauss (each)

variable {ι κ : Type} [Finite ι] [Finite κ] {R S T : Set Site}

namespace Cells
variable {K : Lin} [Tensor K]

theorem exists_unit_of_isPacking {Ξ : K.Sub (Unit ⊕ Unit)} (p : IsPacking Ξ) : ∃ ξ : (K.Map Unit Unit)ˣ, ξ.1.graph = Ξ := by
  have a := rk_exact .fst Ξ; have b := rk_exact .snd Ξ
  rw [p.functional] at a; rw [p.injective, p.target] at b
  obtain ⟨f, rfl⟩ : ∃ f : K.Map Unit Unit, f.graph = Ξ :=
    ⟨_, Lin.Map.graph_ofGraph Ξ (eq_of_le_of_rk_le le_top (by linarith)) (rk_eq_zero.1 (by simp only [rk_bot] at a; linarith [rk_map_fst_add Ξ]))⟩
  have s := f.surjective_iff.2 ((relImage_top _).trans p.target)
  exact ⟨(Lin.Map.isUnit_iff.2 ⟨(f.injective_iff_surjective rfl).2 s, s⟩).unit, rfl⟩

omit [Tensor K] in
theorem turn_graph (ξ : (K.Map Unit Unit)ˣ) (a : K.Map ι κ) : turn ξ.1.graph a.graph = ((each κ ξ.1).comp (a.comp (each ι ξ⁻¹.1))).graph := by
  have l x : each ι ξ⁻¹.1 (each ι ξ.1 x) = x := by rw [← Lin.Map.mul_apply, ← map_mul]; simp
  have r x : each ι ξ.1 (each ι ξ⁻¹.1 x) = x := by rw [← Lin.Map.mul_apply, ← map_mul]; simp
  have e : turn ξ.1.graph a.graph = (each _ ξ.1).image a.graph := by
    ext y
    simp only [turn, mem_pack, mem_packAlong, Lin.Map.mem_image]
    exact ⟨fun ⟨x, m, e⟩ => ⟨_, mem_left.1 m (), funext fun i => by simpa [Gauss.each_apply] using congrFun (Lin.Map.rel_graph.1 (e i)) ()⟩,
      fun ⟨x, m, e⟩ => ⟨fun p => x p.1, mem_left.2 fun _ => m, fun i => Lin.Map.rel_graph.2 (by simp [← e, Gauss.each_apply])⟩⟩
  refine e.trans (le_antisymm (Lin.Map.image_le_iff.2 fun z m => Lin.Map.mem_preimage.2 (Lin.Map.mem_graph.2 ?_)) (rel_le_iff.2 fun x y h => ?_))
  · exact congrArg (each κ ξ.1) ((congrArg a (l _)).trans (Lin.Map.mem_graph.1 m))
  exact Lin.Map.mem_image.2 ⟨Sum.elim (each ι ξ⁻¹.1 x) _, Lin.Map.rel_graph.2 rfl, funext (Sum.forall.2 ⟨congrFun (r x), congrFun (Lin.Map.rel_graph.1 h)⟩)⟩

@[simps] def mapUnit {L : Lin} (φ : Hom L K) (u : (L.Map Unit Unit)ˣ) : (K.Map Unit Unit)ˣ :=
  ⟨φ.onMap u.1, φ.onMap u⁻¹.1, by rw [← Hom.onMap_mul]; simp, by rw [← Hom.onMap_mul]; simp⟩

variable [ValuedField K] {w w' : (K.Map Unit Unit)ˣ}

structure UnitOn (S : Set Site) (w : (K.Map Unit Unit)ˣ) : Prop where
  «on» : (On S).HasMap w.1
  act : w.1.act (ball 0) ≤ ball 0
  act_inv : w⁻¹.1.act (ball 0) ≤ ball 0

theorem UnitOn.mono (h : UnitOn S w) (l : S ⊆ T) : UnitOn T w := ⟨On.mono h.1 l, h.2, h.3⟩

theorem UnitOn.mul (h : UnitOn S w) (k : UnitOn S w') : UnitOn S (w * w') :=
  ⟨h.1.comp k.1, by grw [Units.val_mul, act_mul, k.2, h.2], by grw [mul_inv_rev, Units.val_mul, act_mul, h.3, k.3]⟩

end Cells

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  (Φ : HugePrime Q W) {p : RayPrime}

theorem exists_tends_pow (f : ℕ → Φ.K.Map ι κ) (h : ∀ n, (f n).act (ball 0) ≤ ball 0) : ∃ g, Tends Φ.pow f g ∧ g.act (ball 0) ≤ ball 0 :=
  exists_tends Φ.pow f inferInstance (.of_forall fun n _ t => le_test_graph (h n) (mul_pos t one_pos))

structure Tame (S : Set Site) (p : RayPrime) (g : ℕ → Φ.K.Map Unit Unit) : Prop where
  integral : ∃ G, Tends Φ.pow g G ∧ Φ.IntegralOn S p G
  bounded : (Φ.bounded.preimage Φ.diag).upow (hyperfilter ℕ) (ulim _ fun n => (g n).graph)

variable {Φ} {f g : ℕ → Φ.K.Map Unit Unit}

theorem Tame.mono (h : Φ.Tame S p g) (l : S ⊆ T) : Φ.Tame T p g := ⟨h.1.imp fun _ => .imp_right (·.mono l), h.2⟩

theorem Tame.one : Φ.Tame S p fun _ => 1 := ⟨⟨_, .one, .one⟩, _, inferInstance, fun _ => Class.HasMap.one, rfl⟩

theorem Tame.mul : Φ.Tame S p f → Φ.Tame S p g → Φ.Tame S p fun n => f n * g n := fun ⟨⟨_, a, b⟩, c⟩ ⟨⟨_, a', b'⟩, c'⟩ =>
  ⟨⟨_, a.mul a', b.comp b'⟩, by simpa only [Lin.Map.mul_eq_comp, Lin.Map.graph_comp, ultralimit_relComp] using Class.relComp _ c c'⟩

protected theorem Tame.sub : Φ.Tame S p f → Φ.Tame S p g → Φ.Tame S p fun n => f n - g n := fun ⟨⟨_, a, b⟩, c⟩ ⟨⟨_, a', b'⟩, c'⟩ =>
  ⟨⟨_, a.sub a', b.sub b'⟩, by rw [ultralimit_graph] at c c'; rw [ultralimitMap_sub]; exact Class.HasMap.sub c c'⟩

variable [Q.Saturated] [Q.Interpolation] [HasCopies L]

theorem divisor_neutral {ξ : (L.Map Unit Unit)ˣ} (n : Neutral ξ.1.graph) (o : On S ξ.1.graph) (c : S.Countable) : Φ.Divisor S p (mapUnit Φ.baseUltrapowerEmb.toHom ξ).1 :=
  .of_inverse (integralOn_baseUltrapowerEmb c o fun _ => .of_neutral n _) (integralOn_baseUltrapowerEmb c (hasMap_inv o) fun _ => .of_neutral (hasMap_inv n) _) (mapUnit Φ.baseUltrapowerEmb.toHom ξ).inv_mul

theorem turn_integral {Ξ : L.Sub (Unit ⊕ Unit)} (n : Neutral Ξ) (k : IsPacking Ξ) (o : On S Ξ) (c : S.Countable) {a b : Φ.Star.Map ι κ}
    (e : turn (Φ.diag (Φ.old Ξ)) a.graph = b.graph) : (Φ.IntegralOn S p a → Φ.IntegralOn S p b) ∧ (Φ.Divisor S p a → Φ.Divisor S p b) := by
  obtain ⟨ξ, rfl⟩ := exists_unit_of_isPacking k
  rw [← baseUltrapowerEmb_apply, Hom.map_graph] at e
  obtain rfl := Lin.Map.graph_injective ((turn_graph (mapUnit Φ.baseUltrapowerEmb.toHom ξ) a).symm.trans e)
  have x := divisor_neutral (Φ := Φ) (p := p) n o c; have y := divisor_neutral (Φ := Φ) (p := p) (hasMap_inv n) (hasMap_inv o) c
  exact ⟨fun h => x.each.1.comp (h.comp y.each.1), fun h => x.each.comp (h.comp y.each)⟩

theorem exists_conj {J : Type} [Countable J] (p : J → RayPrime) {g : J → ℕ → Φ.K.Map Unit Unit} {G : J → Φ.Star.Map Unit Unit} {w : ℕ → (Φ.K.Map Unit Unit)ˣ}
    (tends : ∀ j, Tends Φ.pow (g j) (G j)) (integral : ∀ j, (G j).act (ball 0) ≤ ball 0) (unit : ∀ n, UnitOn T (w n))
    (tame : ∀ j k, Φ.Tame S (p j) fun n => w n * g j k * (w n)⁻¹.1)
    (s : S.Countable) (t : T.Countable) (r : R.Countable) (d : Disjoint R T) : ∃ u S x, S.Countable ∧ UnitOn Rᶜ u ∧
      ∀ j, Φ.IntegralOn S (p j) (u.1 * G j * u⁻¹.1) ∧ (On (insert x R)).HasMap (u.1 * G j * u⁻¹.1) := by
  choose X _ bounded near using fun j k => (tame j k).2
  classical
  obtain ⟨e, all⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  have h (k : ℕ) : ∃ n, 0 < k → ∀ j ∈ e k, Φ.NearlyIntegral S (p j) k ((w n).1 * g j k * (w n)⁻¹.1).graph ∧
      dist (X j k n) ((w n).1 * g j k * (w n)⁻¹.1).graph ≤ (k : ℝ)⁻¹ :=
    Eventually.exists (f := hyperfilter ℕ) <| eventually_imp_distrib_left.2 fun z => (e k).eventually_all.2 fun j _ =>
      have ⟨_, a, b⟩ := (tame j k).1
      (b.nearly a.2 (by positivity)).and ((ultralimit_eq_iff.1 (near j k)).eventually_le_const (by positivity))
  choose ν h using h
  obtain ⟨u, u₁, u₂, act⟩ := exists_tends_unit Φ.pow t (w <| ν ·) (fun _ => (unit _).1) (.of_forall fun _ _ t => le_test_graph (unit _).2 (mul_pos t one_pos))
    (.of_forall fun _ _ t => le_test_graph (unit _).3 (mul_pos t one_pos))
  obtain ⟨x, off⟩ := (exists_infinite_off r).elim fun _ h => h.2.1.nonempty.imp fun _ m => h.2.2.notMem_of_mem_right m
  obtain ⟨Ξ, n, o, k, merge⟩ := Φ.exists_merge (X := fun j : J × ℕ => Φ.diag (X j.1 j.2 (ν j.2))) (fun j => bounded j.1 j.2 (ν j.2)) r off
  obtain ⟨S', s', o'⟩ := exists_on Ξ
  obtain ⟨ξ, rfl⟩ := exists_unit_of_isPacking k
  refine ⟨mapUnit Φ.baseUltrapowerEmb.toHom ξ * u, _, x, s.union s', .mul ⟨by simpa using! Φ.baseUltrapowerEmb.on o, act_baseUltrapowerEmb _, act_baseUltrapowerEmb _⟩
    ⟨On.mono (u₁.on fun _ => (unit _).1) d.subset_compl_left, act.1, act.2⟩, fun j => ?_⟩
  replace h := ((eventually_gt_atTop 0).and (all.eventually_ge_atTop {j})).mono fun k z => h k z.1 j (by simpa using z.2)
  have lim := ((u₁.mul (tends j)).mul u₂).2
  have eq : turn (Φ.diag (Φ.old ξ.1.graph)) (u.1 * G j * u⁻¹.1).graph = ((mapUnit Φ.baseUltrapowerEmb.toHom ξ * u).1 * G j * (mapUnit Φ.baseUltrapowerEmb.toHom ξ * u)⁻¹.1).graph := by
    rw [← baseUltrapowerEmb_apply, Hom.map_graph]; exact turn_graph (mapUnit Φ.baseUltrapowerEmb.toHom ξ) _
  refine ⟨(turn_integral n k (On.inr o') (s.union s') eq).1 (.mono (.of_nearly (h.mono fun _ => And.left) lim
    (by grw [act_mul, act_mul, act.2, integral j, act.1])) Set.subset_union_left), ?_⟩
  rw [Class.HasMap, ← eq, ← lim, ← Φ.pow.lim_eq_of_tendsto ((squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun _ => And.right)
    tendsto_inv_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop), Φ.pow.turn_lim (Ξ := Φ.old ξ.1.graph) (k.hom Φ.baseSubspaceEmb.toHom)]
  exact Φ.pow.on_lim (.of_forall fun k => Φ.diag.on_iff.1 (by rw [map_turn]; exact merge (j, k)))

end HugePrime
end RankTwoForms.Integers
