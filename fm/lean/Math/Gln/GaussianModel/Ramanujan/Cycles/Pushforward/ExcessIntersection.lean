import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.NormalBundle
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Pullback

noncomputable section
namespace RamanujanBound.Variety.Covering.Hom.IsDivisor
open Function Test Gysin Tor
variable {k : Type} [Field k] {X Y W : Variety k} [X.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ}
  {D : Y.Covering Γ} {E : W.Covering Γ} {ρ : Representation ℂ Γ M} {f : D.Hom C} {c : X.Point → M} {V : X.Mod} {s : X.Form} (h : f.IsDivisor s)
include h

theorem injOn_sub {F : X.Mod} (fl : Module.Flat X.A F) (u : V ⟶ F) (i : Injective u.hom) : X.InjOn C.Z (LinearMap.lsmul X.A V s.val) := by
  refine injOn_iff.2 fun x z v (m : s.val • v = 0) => ?_
  obtain ⟨t, n, d⟩ := h.exists_form z
  obtain ⟨_, b, w, e, r⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit => s.val) (x := fun _ => u v)
    (by simpa using congr(u $m))
  refine ⟨_, n, i ?_⟩
  rw [map_smul, map_zero, show u v = _ from e (), Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [smul_smul, d.regular (by simpa using r j), zero_smul]

theorem acyclic (r : X.InjOn C.Z (LinearMap.lsmul X.A V s.val)) : f.Acyclic D.Z V :=
  RightExact.acyclic_of_class (fun V => X.InjOn C.Z (LinearMap.lsmul X.A V s.val))
    (fun u _ e fl r => ⟨h.injOn_sub fl u e.inj, h.injOn_pull e.inj e.exact r⟩) r

omit h [X.Projective] in
private theorem null (z : X.supp V ⊆ C.Z) {i : ℕ} (d : Disjoint D.Z (Y.supp (f.tor V i))) : Y.Null (f.tor V i) :=
  (Mod.null_iff _).2 (d.eq_bot_of_ge fun _ m => f.mem_Z.2 (z (f.rightExact.supp_tor V i m)))

theorem null_tor (z : X.supp V ⊆ C.Z) : ∀ i ≥ 2, Y.Null (f.tor V i)
  | i + 2, _ => null z (h.acyclic (h.injOn_sub (inferInstanceAs (Module.Flat X.A (TensorProduct k X.A V))) _ (short_cover V).inj) i)

variable [Y.Projective]

theorem finOn_tor (o : V.IsCoherentSupportedIn (C.dom ρ c)) : FinOn (D.dom ρ (c ∘ f.pt)) (f.tor V) :=
  ⟨fun i => ⟨f.coherent_tor o.coherent i, fun _ m => f.preimage_dom (o.supp (f.rightExact.supp_tor V i m))⟩,
    Filter.eventually_atTop.2 ⟨2, h.null_tor fun _ m => (o.supp m).1⟩⟩

theorem pull_of (o : V.IsCoherentSupportedIn (C.dom ρ c)) : f.pull (C.of ρ c V) = altSum (D.of ρ (c ∘ f.pt)) (f.tor V) :=
  f.pull_of_finite (fun _ o => Filter.eventually_atTop.2 ⟨2, h.null_tor o.supp⟩) o

theorem pull_of_eq_sub (o : V.IsCoherentSupportedIn (C.dom ρ c)) :
    f.pull (C.of ρ c V) = D.of ρ (c ∘ f.pt) (f.toMap.pull V) - D.of ρ (c ∘ f.pt) (f.tor V 1) := by
  rw [h.pull_of o, altSum_eq_sum fun i l => of_null (h.null_tor (fun _ m => (o.supp m).1) i l)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]; rfl

theorem pull_of_regular (o : V.IsCoherentSupportedIn (C.dom ρ c)) (r : X.InjOn C.Z (LinearMap.lsmul X.A V s.val)) :
    f.pull (C.of ρ c V) = D.of ρ (c ∘ f.pt) (f.toMap.pull V) := by
  rw [h.pull_of_eq_sub o, of_null (null (fun _ m => (o.supp m).1) (h.acyclic r 0)), sub_zero]

omit h [X.Projective] in
theorem _root_.RamanujanBound.Variety.Covering.Hom.of_pull_sheaf (f : D.Hom C) [i : f.Onto] {c : Y.Point → M} {y : Y.Point} (m : y ∈ D.dom ρ c) :
    D.of ρ c (f.toMap.pull (f.pt y).sheaf) = D.of ρ c y.sheaf := by
  set p := (f.pt y).ideal
  let u : Y.O ⟶ f.toMap.pull (f.pt y).sheaf := ⟨.toSpanSingleton Y.A _ (f.toPull (X.A ⧸ p) (p.mkQ 1)), fun {g b} hb =>
    Submodule.subset_span ⟨g, 0, b, hb, _, ⟨1, X.one_mem, rfl⟩, by simp, rfl⟩⟩
  have e (a) : u (f.ring a) = f.toPull (X.A ⧸ p) (p.mkQ a) :=
    (map_smulₛₗ (f.toPull (X.A ⧸ p)) a (p.mkQ 1)).symm.trans (by rw [← map_smul, smul_eq_mul, mul_one])
  have z : u.hom.ker = y.ideal := Ideal.ext <| i.surjective.forall.2 fun a => by
    rw [← Map.Onto.mem_pt, LinearMap.mem_ker, e, ← Submodule.Quotient.mk_eq_zero]
    refine ⟨fun z => (Submodule.smul_le (P := ⊥)).2 ?_ (Map.Onto.mem_of_toPull _ z), fun z => (congrArg _ z).trans (map_zero _)⟩
    rintro r m ⟨b⟩ -
    exact (Submodule.Quotient.mk_eq_zero p (x := r * b)).2 (p.mul_mem_right _ (Map.Onto.ker_le _ y m))
  refine ((D.isAdditive_of ρ c).of_bijective (y.over.on_dom m) (Mod.desc u y.ideal z.ge)
    ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ z.le), fun v => ?_⟩).symm
  obtain ⟨⟨a⟩, rfl⟩ := Map.Onto.toPull_surjective (X.A ⧸ p) f.toMap v
  exact ⟨Submodule.Quotient.mk _, e a⟩

theorem pull_push (t : D.Test ρ) : f.pull (f.push t) = t - twist (-f.deg s.deg) t := by
  have := h.toOnto
  refine LinearMap.congr_fun (gen_ext (φ := f.pull ∘ₗ f.push) (ψ := 1 - twist (-f.deg s.deg)) fun y z m => ?_) t
  have z' := f.mem_Z.1 z
  have d := mem_dom_spread (ρ := ρ) z' m
  have d' := f.preimage_dom d
  have o := (f.pt y).over.on_dom d
  have e := of_sheaf d'
  rw [comp_apply, spread_self z'] at e
  show f.pull (f.push _) = D.gen ρ y m - twist _ (D.gen ρ y m)
  rw [push_gen, gen_eq_of z', h.pull_of_eq_sub o, f.of_pull_sheaf d', ← e, twist_of (y.over.on_dom d'), ← h.of_ker_pull d']
  obtain ⟨δ, a, b⟩ := f.rightExact.exists_connecting (u := X.O.incl (f.pt y).ideal) (v := X.O.toQuot _)
    ⟨Subtype.val_injective, LinearMap.exact_subtype_mkQ _, Submodule.mkQ_surjective _⟩ 0
  have key {U V W P : Y.Mod} (w : U ⟶ V) (δ : V ⟶ W) (u : W ⟶ P) (a : Exact w.hom δ.hom) (b : Exact δ.hom u.hom) {c} (o : V.IsCoherentSupportedIn (D.dom ρ c))
      (n : Disjoint .univ (Y.supp U)) : D.of ρ c V = D.of ρ c (Mod.ker u) :=
    (D.isAdditive_of ρ c).of_isoOn o (Mod.lift δ u.hom.ker b.apply_apply_eq_zero) <|
      .mk (.of_comp (g := u.hom.ker.subtype) ((ExactOn.of_exact a).inj n)) ((exactOn_iff_surjOn _).1 (.of_exact b))
  exact congrArg _ (key _ δ _ a b ((h.finOn_tor o).each 1) (RightExact.acyclic_of_flat (V := X.O) Module.Flat.self 0))

theorem pull_twist (g : X.G) (t : C.Test ρ) : f.pull (twist g t) = twist (f.deg g) (f.pull t) := by
  induction t using Test.induction with
  | of c _ V _ _ o =>
    have b := h.finOn_tor o
    rw [twist_of o, h.pull_of o, h.pull_of (o.twist g), map_altSum _ (b.zero (D.isAdditive_of ρ _)),
      (h.finOn_tor (o.twist g)).altSum_like (D.isAdditive_of ρ _) (f.like_tor_twist V g)]
    exact altSum_congr fun n => (twist_of (b.each n) _).symm
  | _ => simp [*]

theorem push_pull (t : C.Test ρ) : f.push (f.pull t) = t - twist (-s.deg) t := by
  have := h.toOnto
  refine LinearMap.congr_fun (gen_ext (φ := f.push ∘ₗ f.pull) (ψ := 1 - twist (-s.deg)) fun x z m => ?_) t
  show f.push (f.pull _) = C.gen ρ x m - twist _ (C.gen ρ x m)
  by_cases n : s.val ∈ x.ideal
  · obtain ⟨t, nt, d⟩ := h.exists_form z
    obtain ⟨y, rfl⟩ := Map.Onto.exists_pt f.toMap fun a e => (x.isPrime.mem_or_mem (x.ideal.mem_of_dvd (d.dvd e) n)).resolve_left nt
    rw [← push_gen, h.pull_push, map_sub, ← map_neg, push_twist]
  have o := x.over.on_dom (mem_dom_spread (ρ := ρ) z m)
  have r : X.InjOn C.Z (LinearMap.lsmul X.A x.sheaf s.val) :=
    .of_injective (mul_right_injective₀ (mt Ideal.Quotient.eq_zero_iff_mem.1 n))
  rw [gen_eq_of z, h.pull_of_regular o r, h.push_of_pull o r]

theorem gysin_pull (t : C.Test ρ) : f.gysin s.deg (f.pull t) = chern s.deg t := congrArg (todd _) (h.push_pull t)

theorem pull_gysin (t : D.Test ρ) : f.pull (f.gysin s.deg t) = chern (f.deg s.deg) t :=
  (map_todd _ (h.pull_twist _) _).trans (congrArg (todd _) (h.pull_push t))

theorem pull_chern (g : X.G) (t : C.Test ρ) : f.pull (chern g t) = chern (f.deg g) (f.pull t) := map_chern _ (h.pull_twist g) t

variable [W.Projective] [E.Smooth] (g : C.Hom E) (t : E.Test ρ)

theorem pull_comp : (g.comp f).pull t = f.pull (g.pull t) := by
  induction t using Test.induction with
  | of c _ V _ _ o =>
    have b := g.finOn_tor o
    rw [g.pull_of o, Hom.pull_of _ o, map_altSum _ (b.zero (C.isAdditive_of ρ _)), show c ∘ (g.comp f).pt = (c ∘ g.pt) ∘ f.pt by ext; simp]
    exact (g.altSum_tor_comp f.toMap b.null (fun n => h.finOn_tor (b.each n)) (D.isAdditive_of ρ _)).trans
      (altSum_congr fun n => (h.pull_of (b.each n)).symm)
  | _ => simp [*]

theorem gysin_pull_comp : f.gysin s.deg ((g.comp f).pull t) = chern s.deg (g.pull t) := by rw [h.pull_comp, h.gysin_pull]

end RamanujanBound.Variety.Covering.Hom.IsDivisor
