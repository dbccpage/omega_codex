import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Defs
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Depth
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.FactorExchange
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Chevalley

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lin.Sub
open GaussianFoundations.Laurent (Op Sym Lies Nominal exists_lies)
open scoped GaussianFoundations.Laurent
variable {F k : Lin} [Tensor F] [Tensor k] {A P : Type} [Ring A] [MulSemiringAction Sym A] [Ring P]

def Orbits (P : Type) := Sym → P

instance : Ring (Orbits P) := inferInstanceAs (Ring (Sym → P))

instance : MulSemiringAction Sym (Orbits P) where
  smul g f h := f (h * g)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

def orbit (f : A →+* P) : A →+* Orbits P := RingHom.pi fun g : Sym => f.comp (MulSemiringAction.toRingHom _ _ g)

theorem orbit_smul (f : A →+* P) (g : Sym) (a) : orbit f (g • a) = g • orbit f a := funext fun h => congrArg f (mul_smul h g a).symm

theorem exists_op {C : SubField F} (e : PartialFieldEmb C k) {a : Op F} (c : C a.graph) : ∃ b : Op k, b.graph = e a.graph :=
  Op.exists_graph.2 ⟨by simp [← e.map_map _ c], by simp [← e.map_comap _ c]⟩

variable (v : Prevaluation F) (e : PartialFieldEmb v.const k)

theorem const_mem {a : Op F} (c : v.const a.graph) : a ∈ integralOperators₄ v.val := mem_integralOperators_iff_graph.2 ((exists_op v.constants.emb c).imp fun _ => Eq.symm)

variable (P) in
structure Pair where
  old : integralOperators₄ v.val →+* P
  new : Op k →+* P
  const {a b} : v.const a.1.graph → b.graph = e a.1.graph → old a = new b
  commute {a b} : a.1 ⫫ b → Commute (old a) (new b)

variable {v e} [Complete F]

theorem exists_pair (h : AbsoluteOver e) {m : ℕ} (p : 0 < m) :
    ∃ (N : Lin) (_ : Ranked N) (f : Pair (Op N) v e), f.old (uniformiser v) ^ m = 0 ∧ m * (1 - ‖f.old (uniformiser v)‖) ≤ 1 := by
  obtain ⟨N, _, β, z, l⟩ := exists_reduction v p
  have : IsRich v.const.lin := ⟨(Laurent.rich_lin_of_rich v.constants.rich).out⟩
  let i := (Op.mapHom v.const.incl.toHom).codRestrict (integralOperators₄ v.val) fun _ => const_mem v (by simp)
  obtain ⟨y, g⟩ := hasBases_id.exists_spec ((β.comp i).comp (Subring.subtype _))
  replace g (b) : y (Op.graph b) = (β (i b)).graph := g ⟨b, mem_integralOperators_id b⟩
  obtain ⟨J⟩ := h ⟨N, β.comp i, fun b => by
    have : dist (y b.graph) (y (Op.graph 0)) = dist b.graph (Op.graph 0) := by
      simp only [dist_eq_excess_add_excess, exc, y.rk_eq, rk_sup_eq_of_forall_integral fun a => mem_integralOperators_iff_graph.2 ⟨_, g a⟩]
    simpa [g, Op.dist_graph] using this⟩
  refine ⟨J.N, J.ranked, ⟨J.old.comp β, J.act, fun {a b} c q => ?_, fun {a b} d => ?_⟩, by simp [← map_pow J.old, z], by simpa [J.norm_baseMap] using l⟩
  · obtain ⟨d, r⟩ := Op.exists_map v.const.incl (y := a.1) (by rwa [SubField.range_incl])
    obtain rfl : i d = a := Subtype.ext r
    exact (J.act_const (b := d) (by simp [q, ← r])).symm
  · obtain ⟨S, c, o, o'⟩ := d.symm.exists_countable
    exact J.commute c (fun b o => Commute.map (Subtype.ext (Op.tensor (y := (i b).1) ⟨S, o', Op.lies_iff.2 (by simpa [i])⟩).1) β) (Op.lies_iff.1 o)

theorem exists_place [Complete k] [IsRich k] (h : AbsoluteOver e) : ∃ (R : Type) (_ : Ring R) (_ : MulSemiringAction Sym R) (f : Pair R v e),
    (∀ (g : Sym) a, f.old (g • a) = g • f.old a) ∧ (∀ (g : Sym) b, f.new (g • b) = g • f.new b) ∧ Nonempty (Place (f.old (uniformiser v))) := by
  choose N _ f deep using fun m : ℕ+ => exists_pair h m.pos
  let β₀ := orbit (RingHom.pi fun m => (f m).old)
  let α₀ := orbit (RingHom.pi fun m => (f m).new)
  let R := Subring.closure (.range fun x : integralOperators₄ v.val × Op k => β₀ x.1 + α₀ x.2)
  have : IsInvariantSubring Sym R := ⟨fun g _ m => (Subring.closure_le (t := R.comap (MulSemiringAction.toRingHom _ _ g))).2
    (Set.range_subset_iff.2 fun x => Subring.subset_closure ⟨g • x, by simp [β₀, α₀, orbit_smul]⟩) m⟩
  let β := β₀.codRestrict R fun a => Subring.subset_closure ⟨(a, 0), by simp⟩
  let α := α₀.codRestrict R fun b => Subring.subset_closure ⟨(0, b), by simp⟩
  have eβ (g : Sym) a : β (g • a) = g • β a := Subtype.ext (orbit_smul ..)
  have eα (g : Sym) b : α (g • b) = g • α b := Subtype.ext (orbit_smul ..)
  let p : Pair R v e := ⟨β, α, fun {a b} c q => Subtype.ext (funext₂ fun g m => (f m).const (a := g • a) (b := g • b)
      (show v.const (g • a.1).graph by simpa) (show _ = e (g • a.1).graph by simp [q, e.map_perm g c])),
    fun {a b} d => Subtype.ext (funext₂ fun g m => (f m).commute (a := g • a) (d.smul g))⟩
  let γ (x : integralOperators₄ v.val × Op k) := β x.1 + α x.2
  have eγ (g : Sym) x : γ (g • x) = g • γ x := by simp [γ, eα, eβ]
  have gen (r : R) : r ∈ Subring.closure (.range γ) := by
    obtain ⟨_, m, q⟩ : r.1 ∈ (Subring.closure (.range γ)).map R.subtype := by rw [RingHom.map_closure, ← Set.range_comp]; exact r.2
    rwa [← Subtype.ext q]
  have : Nominal (integralOperators₄ v.val) := ⟨fun a => (Nominal.lies a.1).of fun _ h => Subtype.ext h⟩
  have : Nominal R := ⟨fun r => let ⟨_, _, l, _⟩ := exists_lies_of_generators eγ (gen r); l.mono (by simp)⟩
  have comm {a b : R} : a ⫫ b → Commute a b := commute_of_generators eγ gen fun {x y} d => by
    obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := y
    have val {X : Type} [MulAction Sym X] {a : integralOperators₄ v.val} {x : X} (d : a ⫫ x) : a.1 ⫫ x := d.of fun _ => congrArg Subtype.val
    simp only [Laurent.prod_apart, Laurent.apart_prod] at d
    exact .add_left (.add_right (.map (Subtype.ext (Op.tensor (val (val d.1.1.symm).symm)).1) β) (p.commute (val d.2.1)))
      (.add_right (p.commute (val d.1.2.symm)).symm (.map (Op.tensor d.2.2).1 α))
  have : Exchangeable R := .of_constants comm α eα fun r => Subring.closure_le.2 (Set.range_subset_iff.2 fun x =>
    add_mem (Subring.subset_closure fun U u ε z => by
      obtain ⟨g, -, l⟩ := (Lies.of_fixed (S := Uᶜ) (x := (1 : R)) smul_one).exists_copy u (Nominal.lies (β x.1))
      obtain ⟨θ, c, -, d⟩ := exists_swap v.constants.rich {x.1.1} (fun _ => v.constants.old _) g Set.countable_empty (by simp) z
      have c' : v.const θ⁻¹.1.graph := Op.graph_of_inverse θ.mul_inv θ.inv_mul ▸ v.const.comap c
      obtain ⟨a, q⟩ := exists_op e c'; obtain ⟨b, r⟩ := exists_op e c
      refine ⟨a, b, _, l, fun T => ?_⟩
      rw [← eβ, ← show β _ = α a from p.const (a := ⟨_, const_mem v c'⟩) c' q, ← show β _ = α b from p.const (a := ⟨_, const_mem v c⟩) c r,
        ← map_mul, ← map_mul, ← map_sub]
      exact ((hasBases v.constants).norm_le (T.act.comp β) _).trans (d x.1 (by simp)))
      (Subring.subset_closure fun U _ ε z => ⟨x.2, 1, 1, .of_fixed smul_one, by simp [← Op.rk_range, z.le]⟩)) (gen r)
  have fix (g : Sym) : g • β (uniformiser v) = β (uniformiser v) := (eβ ..).symm.trans <| congrArg β <| Subtype.ext <|
    (Op.lies_iff.2 (show (On ∅).HasMap (SteinbergRankThree.Bundles.DeFinettiTheory.toMap (uniformiser v).1) from toMap_uniformiser v ▸ (v 1).on_val)).fixed (by simp)
  obtain ⟨H⟩ := Tower.nonempty (ϖ := β (uniformiser v)) (fun _ => comm (.of_fixed fix)) fun m z =>
    ⟨⟨_, ((Pi.evalRingHom _ ⟨m, z⟩).comp (Pi.evalRingHom (fun _ : Sym => ∀ m, Op (N m)) 1)).comp R.subtype⟩, by
      have := deep ⟨m, z⟩; rwa [← one_smul Sym (uniformiser v)] at this⟩
  exact ⟨R, _, _, p, eβ, eα, H.place (.of_fixed fix)⟩

end SteinbergForms.Absolute.Valued
