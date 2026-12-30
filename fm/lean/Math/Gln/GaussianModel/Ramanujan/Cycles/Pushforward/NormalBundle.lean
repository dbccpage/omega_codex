import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.DivisorRestriction
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.Pullback

noncomputable section
namespace RamanujanBound.Variety.Covering.Hom.IsDivisor
open Function Test Gysin
open scoped CategoryTheory
variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ}
  {D : Y.Covering Γ} {ρ : Representation ℂ Γ M} {f : D.Hom C} {c : X.Point → M} {V : X.Mod} {s s' : X.Form}

private theorem homog_ker {X : Variety k} {U V : X.Mod} (u : U ⟶ V) : U.Homog u.hom.ker := inferInstance

private theorem unit (h : f.IsDivisor s) (h' : f.IsDivisor s') {x : X.Point} (z : x ∈ C.Z) :
    ∃ r ∉ x.ideal, ∃ n, s.val * r = s'.val * n ∧ ∀ a b, s.val * a = s'.val * b → r * b = n * a := by
  obtain ⟨t, nt, d⟩ := h.exists_form z
  obtain ⟨u, nu, d'⟩ := h'.exists_form z
  obtain ⟨n, e⟩ := d'.dvd d.zero
  refine ⟨_, x.isPrime.mul_notMem nu (x.isPrime.mul_notMem nu nt), u.val * n, by linear_combination u.val * e, fun a b e' => ?_⟩
  linear_combination d'.regular (a := u.val * t.val * b - n * a) (by linear_combination a * e - u.val * t.val * e')

theorem twist_neg_congr (h : f.IsDivisor s) (h' : f.IsDivisor s') : (twist (-s.deg) : Module.End ℂ (C.Test ρ)) = twist (-s'.deg) := by
  refine gen_ext fun x z m => ?_
  have o := x.over.on_dom (mem_dom_spread (ρ := ρ) z m)
  rw [gen_eq_of z, twist_of o, twist_of o]
  let w := Mod.fst _ _ ≫ X.O.mulTwist s (-s.deg) 0 - Mod.snd _ _ ≫ X.O.mulTwist s' (-s'.deg) 0
  have := homog_ker w
  have e {a b : X.A} : (a, b) ∈ w.hom.ker ↔ s.val * a = s'.val * b := sub_eq_zero
  refine eq_of_quotients (C.isAdditive_of ρ _) (o.twist _) (o.twist _) (Mod.incl _ w.hom.ker ≫ Mod.fst _ _ ≫ Mod.twistMap (X.O.toQuot _) _)
    (Mod.incl _ w.hom.ker ≫ Mod.snd _ _ ≫ Mod.twistMap (X.O.toQuot _) _) (surjOn_iff.2 ?_) (surjOn_iff.2 ?_) ?_ ?_ <;> intro y ⟨z, _⟩ <;>
    obtain ⟨r, nr, n, a, b⟩ := unit h h' z <;> obtain ⟨r', nr', n', a', b'⟩ := unit h' h z
  · rintro ⟨v : X.A⟩; exact ⟨r, nr, ⟨(r * v, n * v), e.2 (by linear_combination v * a)⟩, rfl⟩
  · rintro ⟨v : X.A⟩; exact ⟨r', nr', ⟨(n' * v, r' * v), e.2 (by linear_combination -v * a')⟩, rfl⟩
  · exact fun ⟨(u, v), m⟩ z => ⟨r, nr, (Submodule.Quotient.mk_eq_zero x.ideal (x := r * v)).2
      (b u v (e.1 m) ▸ x.ideal.mul_mem_left _ ((Submodule.Quotient.mk_eq_zero _).1 z))⟩
  · exact fun ⟨(u, v), m⟩ z => ⟨r', nr', (Submodule.Quotient.mk_eq_zero x.ideal (x := r' * u)).2
      (b' v u (e.1 m).symm ▸ x.ideal.mul_mem_left _ ((Submodule.Quotient.mk_eq_zero _).1 z))⟩

theorem gysin_congr (h : f.IsDivisor s) (h' : f.IsDivisor s') : f.gysin (ρ := ρ) s.deg = f.gysin s'.deg := by
  simp only [gysin, todd, h.twist_neg_congr h']

theorem chern_congr (h : f.IsDivisor s) (h' : f.IsDivisor s') : (chern s.deg : Module.End ℂ (C.Test ρ)) = chern s'.deg := by
  simp only [chern, todd, h.twist_neg_congr h']

private theorem toPull_mem (f : Map Y X) {V : X.Mod} {g} {v : V} (h : v ∈ V.deg g) : f.toPull V v ∈ (f.pull V).deg (f.deg g) :=
  Submodule.subset_span ⟨0, g, 1, Y.one_mem, v, h, zero_add _, one_smul ..⟩

variable [Y.Projective]

theorem push_of_pull (h : f.IsDivisor s) (o : V.IsCoherentSupportedIn (C.dom ρ c)) (r : X.InjOn C.Z (LinearMap.lsmul X.A V s.val)) :
    f.push (D.of ρ (c ∘ f.pt) (f.toMap.pull V)) = C.of ρ c V - twist (-s.deg) (C.of ρ c V) := by
  have := h.toOnto
  have z : X.supp V ⊆ C.Z := fun _ m => (o.supp m).1
  rw [f.push_of ⟨o.coherent.pull _, fun _ m => f.pt_mem_dom_iff.1 (o.supp (f.supp_pull_subset V m))⟩, twist_of o, eq_sub_iff_add_eq']
  refine ((C.isAdditive_of ρ c).of_exactOn o (V.mulTwist s (-s.deg) 0 ≫ V.twistZero.hom) (f.toDirect (V := f.toMap.pull V) (f.toPull V) fun _ _ => toPull_mem _)
    (injOn_univ r z) (exactOn_univ (fun x z => ?_) z) (.of_surjective (Map.Onto.toPull_surjective V f.toMap))).symm
  obtain ⟨t, n, d⟩ := h.exists_form z
  exact Point.exact_iff.2 ⟨fun m => ⟨_, n, d.smul_toPull m⟩, fun m e => ⟨_, n, (d.exists_smul e).imp fun _ => .symm⟩⟩

theorem of_ker_pull (h : f.IsDivisor s) {c : Y.Point → M} {y : Y.Point} (m : y ∈ D.dom ρ c) :
    D.of ρ c (Mod.ker (f.pullMap (X.O.incl (f.pt y).ideal))) = D.of ρ c (y.sheaf.twist (-f.deg s.deg)) := by
  have i := h.toOnto
  set p := (f.pt y).ideal
  have sp : s.val ∈ p := by
    obtain ⟨t, n, d⟩ := h.exists_at m.1
    exact (Map.Onto.mem_pt _).2 ((y.isPrime.mem_or_mem_of_mul_eq_zero (by simpa using d.zero)).resolve_left n)
  let σ : p := ⟨_, sp⟩
  let w := (Y.O.twist (-f.deg s.deg)).mul (f.form s)
  have := homog_ker w
  have := homog_ker (f.pullMap (X.O.incl p))
  let b : Y.O.twist (-f.deg s.deg) ⟶ f.toMap.pull (X.O.sub p) :=
    ⟨.toSpanSingleton Y.A _ (f.toPull p σ), fun m => Mod.smul_mem' _ m (toPull_mem f.toMap (V := X.O.sub p) (v := σ) s.mem)⟩
  have o : (Mod.ker (f.pullMap (X.O.incl p))).IsCoherentSupportedIn (D.dom ρ c) := by
    refine ⟨(Coherent.pull f.toMap (M := p) .of_finite).sub _, fun z m' => isUpperSet_dom (supp_subset_zeros (I := y.ideal) ?_ m') m⟩
    refine i.surjective.forall.2 fun a ha => Module.mem_annihilator.2 fun ⟨v, e⟩ => Subtype.ext ?_
    obtain ⟨v, rfl⟩ := Map.Onto.toPull_surjective p f.toMap v
    let a' : p := ⟨a, (Map.Onto.mem_pt _).2 ha⟩
    have e : f.toPull p (v.1 • a') = 0 := (congrArg (f.pullLin (.toSpanSingleton X.A p a')) e).trans (map_zero _)
    rwa [show v.1 • a' = a • v from Subtype.ext (mul_comm ..), map_smulₛₗ] at e
  have e {t} (d : f.DivisorAt s.val t) (r : Y.A) : f.ring t * r ∈ w.hom.ker :=
    show f.ring s.val * _ = 0 by rw [← mul_assoc, ← map_mul, mul_comm s.val, d.zero, zero_mul]
  refine eq_of_quotients (D.isAdditive_of ρ c) o ((y.over.on_dom m).twist _) (Mod.lift (Mod.incl _ w.hom.ker ≫ b) _ fun r => ?_)
    (Mod.incl _ w.hom.ker ≫ Mod.twistMap (Y.O.toQuot _) _) (surjOn_iff.2 ?_) (surjOn_iff.2 ?_) ?_ ?_
  · show (show Y.A from r.1) • f.toPull X.A s.val = 0
    rw [← mul_one s.val, ← smul_eq_mul, map_smulₛₗ, smul_comm, smul_smul, show f.ring s.val * _ = 0 from r.2, zero_smul]
  all_goals intro z m; obtain ⟨t, n, d⟩ := h.exists_at m.1
  · rintro ⟨v, z'⟩
    obtain ⟨v, rfl⟩ := Map.Onto.toPull_surjective p f.toMap v
    obtain ⟨a, ha⟩ := d.exists_smul (m := v.1) z'
    refine ⟨_, z.isPrime.mul_notMem n n, ⟨_, e d (f.ring a)⟩, Subtype.ext ?_⟩
    show (f.ring t * f.ring a) • f.toPull p σ = (f.ring t * f.ring t) • f.toPull p v
    simp only [mul_smul, ← map_smulₛₗ, show t • v = a • σ from Subtype.ext (ha.trans (mul_comm ..))]
  · rintro ⟨r⟩; exact ⟨_, n, ⟨_, e d r⟩, rfl⟩
  · rintro ⟨r, _⟩ z'
    obtain ⟨r, rfl⟩ := i.surjective r
    obtain ⟨v, hv⟩ := d.exists_smul (m := r • σ) ((map_smulₛₗ ..).trans (congrArg Subtype.val z'))
    replace hv : t * (r * s.val) = s.val * v := congrArg Subtype.val hv
    have : t * t * r = t * v := by
      linear_combination d.regular (a := t * r - v) (by linear_combination hv)
    refine ⟨_, z.isPrime.mul_notMem n n, (Submodule.Quotient.mk_eq_zero y.ideal (x := f.ring t * f.ring t * f.ring r)).2 ?_⟩
    rw [← map_mul, ← map_mul, ← Map.Onto.mem_pt, this]
    exact p.mul_mem_left _ v.2
  · rintro ⟨r, _⟩ z'
    obtain ⟨r, rfl⟩ := i.surjective r
    let v : p := ⟨r, (Map.Onto.mem_pt _).2 ((Submodule.Quotient.mk_eq_zero _).1 z')⟩
    refine ⟨_, n, Subtype.ext (show f.ring t • f.ring r • f.toPull p σ = 0 from ?_)⟩
    rw [← map_smulₛₗ _ r, show r • σ = s.val • v from Subtype.ext (mul_comm ..), d.smul_toPull]

end RamanujanBound.Variety.Covering.Hom.IsDivisor
