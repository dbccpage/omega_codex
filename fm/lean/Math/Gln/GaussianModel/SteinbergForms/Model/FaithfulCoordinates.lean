import Gln.GaussianModel.SteinbergForms.Model.CentralTranslations
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Main

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {P I : Type}

theorem Variety.Var.eventually_eq_one {G : DimGroup} [MulAction G P] {S : Variety Ω G P} (v : S.Var) :
    ∀ᶠ g in 𝓝 (1 : G), (∀ X : Ω.Sub Unit, v.field X → v.act g X = X) → g = 1 := by
  filter_upwards [eventually_mem_nhds_iff.2 S.nhd_mem] with g m h
  by_contra d
  obtain ⟨U, V, a, b, d⟩ := t2_separation_nhds d
  obtain ⟨ψ, z, s⟩ := (Cell.thin_ne_zero.and (Cell.thin_support (inter_mem (inter_mem S.nhd_mem b)
    ((continuous_mul_const g).tendsto' 1 g (one_mul g) (inter_mem m a))))).exists
  have t : (ψ.about g).supp ⊆ S.nhd ∩ U := fun u k => by simpa using (s ((Cell.supp_about_eq ..).le k)).2
  obtain ⟨T, m, f, -⟩ := v.exists_fits_off Set.countable_empty (ψ := ψ.about g ⊔ ψ)
    ((Cell.supp_sup_eq ..).trans_subset (Set.union_subset (fun _ k => (t k).1) fun _ k => (s k).1.1)) 0
  have e := S.exc_K f v.pt
  rw [T.K_sup, ← T.K_smul, ← v.act_K g m, h _ (v.field_K m ψ), inf_idem, Cell.area_sup (Cell.disjoint_def.2 fun u _ x y =>
    d.ne_of_mem (t (Cell.mem_supp x)).2 (s (Cell.mem_supp y)).1.2 rfl), Cell.area_about] at e
  linarith [T.excess_space_le₂ v.pt ψ, mul_pos T.unit_pos (Cell.area_pos.2 z)]

variable [Datum]

def Gd.finite : Set Gd := LeafGroup.toTranslationGroup '' {c | realFactor.proj c = 1}

theorem Gd.proj_scalars {z} (h : z ∈ scalars) : proj z = 1 := proj_eq_iff.2 fun x => by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨g, e⟩ := mk_surjective (real x)
  simpa [e] using ((ExtendedGroup.scalar_comm a g).map mk).mul_inv_cancel

theorem Gd.rigid (N : Subgroup Gd) (le : scalars ≤ N) (normal : ∀ g ∈ LeafGroup.toTranslationGroup.range, ∀ x ∈ N, g * x * g⁻¹ ∈ N) (h : N ⊓ LeafGroup.toTranslationGroup.range ≤ scalars) :
    N ≤ scalars := mk_surjective.forall.2 fun z m => by
  have k (t) : mk z * LeafGroup.toTranslationGroup t * (mk z)⁻¹ * (LeafGroup.toTranslationGroup t)⁻¹ ∈ scalars :=
    h <| Subgroup.mem_inf.2 ⟨by simpa only [mul_assoc] using N.mul_mem m (normal _ ⟨t, rfl⟩ _ (inv_mem m)), LeafGroup.conj z t * t⁻¹, by simp [← conj_eq]⟩
  exact mem_scalars le (fun g m _ _ => isGlobal (g := G.toGt g) (h ⟨m, G.toGc g, rfl⟩)) m
    (real_eq_one (.of_forall fun x => mul_inv_eq_one.1 (by simpa using proj_scalars (k (realFactor.incl x))))) (isScalar (.of_forall fun t _ => k t))

variable [MulAction 𝔾 P] {S : Variety Ω 𝔾 P} (v : S.Var) (B : I → Ω.Sub Unit)

namespace Variety.Var

abbrev finiteField : SubField Ω := v.const.adjoin fun p : I × {c // realFactor.proj c = 1} => v.act (LeafGroup.toTranslationGroup p.2) (B p.1)

structure AreFaithful : Prop where
  forms : v.toGround.HasForms Gd.finite
  trivial {z} : z ∈ Gd.scalars → ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.field X → v.act z X = X
  mem (i) : v.field (B i)
  fixed {u} (i) : u ∈ realFactor.U → v.act (Gd.real u) (B i) = B i
  varies : v.Varies (v.finiteField B) Gd.finite
  moves : ∃ i g, v.act g (B i) ≠ B i
  global (g : G) : G.realPart g = 1 → Addr.IsScalar g.1.1 → (∀ i, v.act (LeafGroup.toTranslationGroup (G.toGc g)) (B i) = B i) → Addr.IsGlobal g.1.1

def functionStabiliser {J : Type} {A : J → Ω.Sub Unit} (a : ∀ j, v.field (A j)) : Subgroup Gd where
  carrier := {g | ∀ j, v.act g (A j) = A j}
  one_mem' j := v.act.one_apply (a j)
  mul_mem' p q j := by rw [v.act.mul_apply _ _ (a j), p, q]
  inv_mem' {g} p j := (congrArg _ (p j).symm).trans (by rw [← v.act.mul_apply _ _ (a j), mul_inv_cancel, v.act.one_apply (a j)])

namespace AreFaithful
variable [IsRich Ω] {v B} (h : v.AreFaithful B)
include h

theorem fixer_le {g} (f : ∀ p : I × {c // realFactor.proj c = 1}, v.act g (v.act (LeafGroup.toTranslationGroup p.2) (B p.1)) = v.act (LeafGroup.toTranslationGroup p.2) (B p.1)) :
    Gd.proj g ∈ realFactor.U ∧ g * (Gd.real (Gd.proj g))⁻¹ ∈ Gd.scalars := by
  let N := v.functionStabiliser fun p : I × {c // realFactor.proj c = 1} => v.act.mem (LeafGroup.toTranslationGroup p.2) (h.mem p.1)
  let K := v.functionStabiliser (Subtype.prop (p := fun X : Ω.Sub Unit => v.field X))
  obtain ⟨i, _, moves⟩ := h.moves
  obtain ⟨V, compact, comm, near⟩ := h.forms.exists_compact (h.mem i) moves
  have near {g} (m : g ∈ N) : ∃ g' ∈ V, ∃ k, k * g' = g ∧ ∀ᶠ t in 𝓝 (1 : LeafGroup), k * LeafGroup.toTranslationGroup t * k⁻¹ = LeafGroup.toTranslationGroup t := by
    obtain ⟨g', mem, e⟩ := near g (by rintro _ ⟨c, p, rfl⟩; exact m (i, ⟨c, p⟩))
    have m : g * g'⁻¹ ∈ K := fun X => by rw [v.act.mul_apply _ _ X.2, e X.2, ← v.act.mul_apply _ _ X.2, mul_inv_cancel, v.act.one_apply X.2]
    refine ⟨g', mem, _, inv_mul_cancel_right .., ?_⟩
    generalize g * g'⁻¹ = k at m
    refine ((Continuous.tendsto' (f := fun t => k * (LeafGroup.toTranslationGroup t * k⁻¹ * (LeafGroup.toTranslationGroup t)⁻¹)) (by fun_prop) 1 1 (by simp)).eventually v.eventually_eq_one).mono
      fun t e => mul_inv_eq_one.1 (Eq.trans (by group) (e fun X x => ?_))
    rw [v.act.mul_apply _ _ x, m ⟨X, x⟩, v.act.mul_apply _ _ x, v.act.mul_apply _ _ x, K.inv_mem m ⟨_, v.act.mem _ x⟩, ← v.act.mul_apply _ _ x,
      mul_inv_cancel, v.act.one_apply x]
  have rot {u} (m : u ∈ realFactor.U) : Gd.real u ∈ N := fun p => by
    rw [← v.act.mul_apply _ _ (h.mem _), Gd.real_apply, ((realFactor.commute p.2.2 u).map LeafGroup.toTranslationGroup).eq, v.act.mul_apply _ _ (h.mem _), ← Gd.real_apply, h.fixed _ m]
  have u : Gd.proj g ∈ realFactor.U := le_realFactor_U (H := N.map Gd.proj) (fun u m => ⟨_, rot m, Gd.proj_real u⟩) (compact.image Gd.continuous_proj) (by
    rintro _ ⟨_, m, rfl⟩
    obtain ⟨g, mem, k, rfl, e⟩ := near m
    exact ⟨g, mem, by
      rw [map_mul, Gd.real_eq_one (r := Gd.proj k) ((((map_continuous realFactor.incl).tendsto' 1 1 (map_one _)).eventually e).mono
        fun x e => by simpa using congrArg Gd.proj e), one_mul]⟩) ⟨g, f, rfl⟩
  obtain ⟨z, e⟩ := Gd.mk_surjective (g * (Gd.real (Gd.proj g))⁻¹)
  have m : Gd.mk z ∈ N := e ▸ N.mul_mem f (inv_mem (rot u))
  refine ⟨u, e ▸ Gd.mem_scalars (N := N) (fun _ m _ => h.trivial m (v.act.mem _ (h.mem _))) (fun g m r s => ?_) m (by simp [e]) (Gd.isScalar ?_)⟩
  · have e : G.toGc (G.real (G.realPart g)) = 1 := (congrArg realFactor.incl r).trans (map_one _)
    have fin (v k) : Addr.fin v k (g * G.real (G.realPart g)⁻¹).1.1 = Addr.fin v k g.1.1 := by simp [-map_inv]
    simpa only [Addr.IsGlobal, fin] using h.global (g * G.real (G.realPart g)⁻¹) (by simp) (by simpa only [Addr.IsScalar, fin] using s) fun i => by
      simpa [e, v.act.one_apply (h.mem i)] using m (i, ⟨1, map_one _⟩)
  · obtain ⟨g, m, k, e, t⟩ := near m
    refine t.mono fun t f p => ?_
    rw [← e, mul_assoc k, ← comm m _ ⟨t, p, rfl⟩, show k * (LeafGroup.toTranslationGroup t * g) * (k * g)⁻¹ = k * LeafGroup.toTranslationGroup t * k⁻¹ by group, f, mul_inv_cancel]
    exact one_mem _

theorem finiteField_le : v.finiteField B ≤ v.field := SubField.adjoin_le.2 ⟨v.const_le, fun _ => v.act.mem _ (h.mem _)⟩

theorem mem_of_fixed {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : v.field X) (f : ∀ u ∈ realFactor.U, v.act (Gd.real u) X = X) : v.finiteField B X :=
  h.forms.mem_of_fixed le_sup_left h.finiteField_le h.varies x fun g e => by
    obtain ⟨u, z⟩ := h.fixer_le fun p => e _ (SubField.adjoin_self _ (fun p : I × {c // realFactor.proj c = 1} => v.act (LeafGroup.toTranslationGroup p.2) (B p.1)) p)
    rw [← inv_mul_cancel_right g (Gd.real (Gd.proj g)), v.act.mul_apply _ _ x, h.trivial z x, f _ u]

theorem mem_scalars {g} (f : ∀ p : I × LeafGroup, v.act g (v.act (LeafGroup.toTranslationGroup p.2) (B p.1)) = v.act (LeafGroup.toTranslationGroup p.2) (B p.1)) : g ∈ Gd.scalars := by
  have e : Gd.proj g = 1 := realFactor_eq_one fun d => by
    simpa using And.left <| h.fixer_le (g := Gd.real d * g * (Gd.real d)⁻¹) fun p => by
      have m := v.act.mem (LeafGroup.toTranslationGroup p.2) (h.mem p.1)
      have e := f (p.1, p.2 * realFactor.incl d)
      rw [map_mul, v.act.mul_apply _ _ (h.mem _), ← Gd.real_apply] at e
      rw [v.act.mul_apply _ _ m, v.act.mul_apply _ _ m, e, ← v.act.mul_apply _ _ m, mul_inv_cancel, v.act.one_apply m]
  simpa [e] using (h.fixer_le fun p => f (p.1, p.2)).2

theorem generates : v.field ≤ v.const.adjoin fun p : I × LeafGroup => v.act (LeafGroup.toTranslationGroup p.2) (B p.1) := fun _ _ _ x =>
  have self := SubField.adjoin_self v.const fun p : I × LeafGroup => v.act (LeafGroup.toTranslationGroup p.2) (B p.1)
  h.forms.mem_of_fixed le_sup_left (SubField.adjoin_le.2 ⟨v.const_le, fun _ => v.act.mem _ (h.mem _)⟩)
    (let ⟨ι, _, c, p, k⟩ := h.varies
    ⟨ι, ‹_›, c, p, fun ε e => (k ε e).imp fun _ => .imp fun _ => .imp fun _ k => k.mono fun _ => .imp_right <| .imp fun _ => .imp_right <|
      .imp_left fun k u m => SubField.adjoin_le_adjoin (fun p : I × {c // realFactor.proj c = 1} => self (p.1, p.2)) (k u m)⟩)
    x fun _ e => h.trivial (h.mem_scalars fun p => e _ (self p)) x

end AreFaithful
end Variety.Var
end SteinbergForms
