import Gln.GaussianModel.Ramanujan.Cycles.Basic
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test
variable {k : Type} [Field k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M]
  [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ} {E : W.Covering Γ} {ρ : Representation ℂ Γ M} {c : X.Point → M} {V : X.Mod} {j : ℕ} {t : C.Test ρ}

namespace Covering

theorem of_mem_below (h : V.IsCoherentSupportedIn (C.dom ρ c)) (d : ∀ x ∈ X.supp V, x.dim < j) : C.of ρ c V ∈ C.below ρ j := Submodule.subset_span ⟨c, V, h, d, rfl⟩

theorem of_mem_below_of_notMem {x : X.Point} (h : V.IsCoherentSupportedIn (C.dom ρ c)) (s : X.supp V ⊆ .Ici x) (n : x ∉ X.supp V) : C.of ρ c V ∈ C.below ρ x.dim :=
  of_mem_below h fun _ m => Point.dim_lt (lt_of_le_of_ne (s m) fun e => n (e ▸ m))

theorem of_sub_of_mem {x : X.Point} {V' : X.Mod} (m : x ∈ C.dom ρ c) (o : V.IsCoherentSupportedIn (.Ici x)) (o' : V'.IsCoherentSupportedIn (.Ici x)) (f : V ⟶ V') (i : X.IsoOn {x} f.hom) :
    C.of ρ c V' - C.of ρ c V ∈ C.below ρ x.dim := by
  have s := isUpperSet_dom.Ici_subset m
  rw [sub_mem_comm_iff, ← (C.isAdditive_of ρ c).ker_sub_coker (o.mono s) (o'.mono s) f]
  exact sub_mem (of_mem_below_of_notMem ((o.sub _).mono s) (o.sub _).2 (Set.disjoint_singleton_left.1 (injOn_iff_disjoint.1 i.inj)))
    (of_mem_below_of_notMem ((o'.quot _).mono s) (o'.quot _).2 (Set.disjoint_singleton_left.1 (surjOn_iff_disjoint.1 i.surj)))

theorem gen_mem_below {x : X.Point} (h : x.dim < j) (m : M) : C.gen ρ x m ∈ C.below ρ j := by
  by_cases z : x ∈ C.Z
  · rw [gen_eq_of z]
    exact of_mem_below (x.over.on_dom (mem_dom_spread z m)) fun y s => (Point.dim_anti (x.over.on.2 s)).trans_lt h
  · rw [gen_of_notMem z]; exact zero_mem _

theorem below_mono : Monotone (C.below ρ) := fun _ _ l => Submodule.span_mono fun _ ⟨c, V, h, d, e⟩ => ⟨c, V, h, fun x m => (d x m).trans_le l, e⟩

@[simp] theorem below_zero : C.below ρ 0 = ⊥ := Submodule.span_eq_bot.2 <| by
  rintro _ ⟨c, V, h, d, rfl⟩
  exact of_null (Mod.IsCoherentSupportedIn.null ⟨h.1, fun x m => Nat.not_lt_zero _ (d x m)⟩)

theorem below_eq_top (h : X.dim < j) : C.below ρ j = ⊤ :=
  Submodule.eq_top_iff'.2 (Test.induction (zero_mem _) (fun _ _ => add_mem) fun _ _ _ _ _ o => of_mem_below o fun x _ => x.dim_le.trans_lt h)

end Covering

namespace Test
open Covering

theorem twist_of (h : V.IsCoherentSupportedIn (C.dom ρ c)) (g : X.G) : twist g (C.of ρ c V) = C.of ρ c (V.twist g) :=
  IsRule.extend_of ⟨fun c => (C.isAdditive_of ρ c).twist g, fun a b h h' => isRule_of.linear a b (h.twist g) (h'.twist g)⟩ h

@[simp] theorem twist_zero : (twist 0 : Module.End ℂ (C.Test ρ)) = 1 :=
  hom_ext fun c _ _ o => (twist_of o 0).trans ((C.isAdditive_of ρ c).twist_zero o)

theorem twist_add (g h : X.G) : (twist (g + h) : Module.End ℂ (C.Test ρ)) = twist g * twist h := hom_ext fun c _ _ o => by
  rw [Module.End.mul_apply, twist_of o, twist_of o, twist_of (o.twist h), (C.isAdditive_of ρ c).twist_twist o]

theorem twist_twist (g h : X.G) (t : C.Test ρ) : twist g (twist h t) = twist (g + h) t := by rw [twist_add]; rfl

theorem twist_nsmul (n : ℕ) (g : X.G) : (twist (n • g) : Module.End ℂ (C.Test ρ)) = twist g ^ n := by
  induction n <;> simp [succ_nsmul, twist_add, pow_succ, *]

theorem commute_twist (g h : X.G) : Commute (twist g : Module.End ℂ (C.Test ρ)) (twist h) := by
  rw [commute_iff_eq, ← twist_add, add_comm, twist_add]

theorem twist_mem_below (g : X.G) (h : t ∈ C.below ρ j) : twist g t ∈ C.below ρ j := by
  refine (Submodule.span_le (p := (C.below ρ j).comap (twist g))).2 ?_ h
  rintro _ ⟨c, V, h, d, rfl⟩
  simpa [twist_of h] using of_mem_below (h.twist g) d

theorem twist_sub_of (h : V.IsCoherentSupportedIn (C.dom ρ c)) (s : X.Form) :
    twist s.deg (C.of ρ c V) - C.of ρ c V = C.of ρ c (Mod.coker (V.mul s)) - C.of ρ c (Mod.ker (V.mul s)) := by
  rw [twist_of h, ← neg_sub, ← (C.isAdditive_of ρ c).ker_sub_coker h (h.twist _) (V.mul s), neg_sub]

theorem supp_ker_mul (V : X.Mod) (s : X.Form) {x : X.Point} (n : s.val ∉ x.ideal) : x ∉ X.supp (Mod.ker (V.mul s)) :=
  notMem_supp.2 fun v => ⟨_, n, Subtype.ext v.2⟩

theorem supp_coker_mul (V : X.Mod) (s : X.Form) {x : X.Point} (n : s.val ∉ x.ideal) : x ∉ X.supp (Mod.coker (V.mul s)) :=
  notMem_supp.2 <| (Submodule.mkQ_surjective _).forall.2 fun v => ⟨_, n, (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩⟩

theorem twist_of_eq (h : V.IsCoherentSupportedIn (C.dom ρ c)) (s : X.Form) (n : ∀ x ∈ X.supp V, s.val ∉ x.ideal) : twist s.deg (C.of ρ c V) = C.of ρ c V := by
  rw [← sub_eq_zero, twist_sub_of h, of_null, of_null, sub_self] <;> refine (Mod.null_iff _).2 (Set.eq_empty_of_forall_notMem fun x m => ?_)
  · exact supp_ker_mul V s (n x (supp_sub _ m)) m
  · exact supp_coker_mul V s (n x (supp_quot _ m)) m

theorem twist_eq_one (s : X.Form) (h : ∀ x ∈ C.Z, s.val ∉ x.ideal) : (twist s.deg : Module.End ℂ (C.Test ρ)) = 1 :=
  hom_ext fun _ _ _ o => twist_of_eq o s fun x m => h x (o.2 m).1

theorem twist_gen_sub (g : X.G) (x : X.Point) (m : M) : twist g (C.gen ρ x m) - C.gen ρ x m ∈ C.below ρ x.dim := by
  by_cases z : x ∈ C.Z; swap
  · simp [gen_of_notMem z]
  have key {g} (hg : g ∈ x.cone) : twist g (C.gen ρ x m) - C.gen ρ x m ∈ C.below ρ x.dim := by
    obtain ⟨a, d, n⟩ := hg
    have o := x.over.on_dom (mem_dom_spread (ρ := ρ) z m)
    rw [gen_eq_of z, twist_of o]
    exact of_sub_of_mem (mem_dom_spread z m) x.over.on (x.over.on.twist g) (x.sheaf.mul ⟨g, a, d⟩) fun y (e : y = x) =>
      ⟨Point.injective_iff.2 fun _ h => ⟨a, e ▸ n, h⟩, Point.surjective_iff.2 fun v => ⟨a, e ▸ n, v, rfl⟩⟩
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨a, b, -, ha, -, hb, rfl⟩ := hh.exists_sub g
  simpa [twist_twist, neg_add_eq_sub] using twist_mem_below (-b) (sub_mem (key (ha x)) (key (hb x)))

theorem _root_.RamanujanBound.Variety.Covering.below_le {H : Submodule ℂ (C.Test ρ)} (h : ∀ x ∈ C.Z, x.dim < j → ∀ m, C.gen ρ x m ∈ H) : C.below ρ j ≤ H := by
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, V, o, d, rfl⟩
  refine (C.isAdditive_of ρ c).mem o H.toAddSubgroup fun x s g => ?_
  rw [← twist_of (x.over.on_dom (o.2 s)), of_sheaf (o.2 s)]
  exact (H.sub_mem_iff_left (h x (o.2 s).1 (d x s) _)).1 (ih _ (d x s) (fun y z l => h y z (l.trans (d x s))) (twist_gen_sub g x _))

theorem twist_sub_mem (g : X.G) (h : t ∈ C.below ρ (j + 1)) : twist g t - t ∈ C.below ρ j :=
  have : C.below ρ (j + 1) ≤ (C.below ρ j).comap (twist g - 1 : Module.End ℂ (C.Test ρ)) :=
    below_le fun x _ l m => below_mono (Nat.le_of_lt_succ l) (twist_gen_sub g x m)
  this h

theorem mem_of_gen {H : Submodule ℂ (C.Test ρ)} (h : ∀ x ∈ C.Z, ∀ m, C.gen ρ x m ∈ H) (t : C.Test ρ) : t ∈ H :=
  below_le (j := X.dim + 1) (fun x z _ => h x z) (by simp [below_eq_top])

theorem gen_ext {B : Type*} [AddCommGroup B] [Module ℂ B] {φ ψ : C.Test ρ →ₗ[ℂ] B} (h : ∀ x ∈ C.Z, ∀ m, φ (C.gen ρ x m) = ψ (C.gen ρ x m)) : φ = ψ :=
  LinearMap.ext (mem_of_gen (H := φ.eqLocus ψ) h)

theorem exists_sum_gen (h : t ∈ C.below ρ j) : ∃ f : X.Point →₀ M, (∀ x ∈ f.support, x ∈ C.Z ∧ x.dim < j) ∧ (f.sum fun x => C.gen ρ x) = t :=
  below_le (H := (Finsupp.supported M ℂ {x | x ∈ C.Z ∧ x.dim < j}).map (Finsupp.lsum ℂ (C.gen ρ)))
    (fun x z l m => ⟨.single x m, Finsupp.single_mem_supported ℂ m ⟨z, l⟩, by simp⟩) h

theorem pow_eq_zero_of_lowers {u : Module.End ℂ (C.Test ρ)} (h : ∀ j, ∀ t ∈ C.below ρ (j + 1), u t ∈ C.below ρ j) {n : ℕ} (l : X.dim < n) :
    u ^ n = 0 := by
  have (n : ℕ) : ∀ t ∈ C.below ρ n, (u ^ n) t = 0 := by
    induction n with
    | zero => simp
    | succ n ih => exact fun t m => ih _ (h n t m)
  exact LinearMap.ext fun t => this n t (by simp [below_eq_top l])

theorem one_sub_twist_pow (g : X.G) {n : ℕ} (l : X.dim < n) : (1 - twist g : Module.End ℂ (C.Test ρ)) ^ n = 0 :=
  pow_eq_zero_of_lowers (fun _ _ h => sub_mem_comm_iff.1 (twist_sub_mem g h)) l

end Test
end RamanujanBound.Variety
