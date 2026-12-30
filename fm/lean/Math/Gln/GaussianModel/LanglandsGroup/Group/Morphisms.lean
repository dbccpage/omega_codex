import Gln.GaussianModel.LanglandsGroup.IntermediateStatements
import Gln.GaussianModel.LanglandsGroup.Group.Chebotarev
import Gln.GaussianModel.Foundations.CompactLieGroups.SubgroupChains

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology Function
open Maass.Legs (Restricts)

variable {L L' L'' : Lin} [World L] [World L'] [World L''] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Θ'' : Integers.Theta L''}
  {Y Z Z' Z'' : Flow} {N : Cover Θ Z} {M : Cover Θ Y} {N' : Cover Θ' Z'} {N'' : Cover Θ'' Z''}

theorem IsMorphism.symm {e : Z ≃ₜ* Z'} (h : IsMorphism N N' e) : IsMorphism N' N e.symm where
  pos z := by simpa using (h.pos (e.symm z)).symm
  frobenius π lie := (h.frobenius (π.comp (e.symm : Z' →ₜ* Z)) lie).mono fun _ h z z' a b => (h z' z b a).elim fun g k =>
    ⟨(e.symm g)⁻¹, by simp [show π z = π (e.symm g) * π (e.symm z') * (π (e.symm g))⁻¹ by simpa using k, mul_assoc]⟩

theorem SameGroup.symm (h : SameGroup Θ Θ') : SameGroup Θ' Θ := fun _ _ _ _ a b => (h b a).elim fun _ k => ⟨_, k.symm⟩

variable [Integers.Large L]

namespace IsMorphism

theorem of_lie [Integers.Large L'] {f : Z' →ₜ* Z} (pos : ∀ z, Z.pos (f z) = Z'.pos z)
    (h : ∀ ⦃Y : Flow⦄ (M : Cover Θ Y) (q : Z.Hom Y), Y.Lie → Restricts N M q.1 →
      ∀ᶠ p in cofinite, ∃ z, IsFrobenius N' p z ∧ IsFrobenius M p (q (f z))) : IsMorphism N' N f := ⟨pos, fun π nss => by
  obtain ⟨Y, M, q, ρ, lie, r, e⟩ := exists_factor N π nss
  filter_upwards [h M q lie r, eventually_conj M ρ nss, eventually_conj N' (π.comp f) nss] with p ⟨u, a, b⟩ c c' z z' m m'
  obtain ⟨g, k⟩ := q.surjective.exists.1 (c (q z) _ (m.restrict r) b)
  obtain ⟨g', k'⟩ := c' u z' a m'
  simp only [map_mul, map_inv, e] at k
  exact ⟨f g' * g, k'.trans (by simp [k, mul_assoc])⟩⟩

theorem of_exists {f : Z' →ₜ* Z} (pos : ∀ z, Z.pos (f z) = Z'.pos z)
    (h : ∀ᶠ p in cofinite, ∃ z, IsFrobenius N' p z ∧ IsFrobenius N p (f z)) [Integers.Large L'] : IsMorphism N' N f :=
  of_lie pos fun _ _ _ _ r => h.mono fun _ => .imp fun _ h => ⟨h.1, h.2.restrict r⟩

theorem of_restricts {f} (r : Restricts N M f) : IsMorphism N M f :=
  of_exists r.pos_eq (.of_forall fun p => (exists_frobenius N p).imp fun _ h => ⟨h, h.restrict r⟩)

protected theorem id (N : Cover Θ Z) : IsMorphism N N (.id Z) := ⟨fun _ => rfl, fun π => eventually_conj N π⟩

theorem comp {f g} (h : IsMorphism N N' f) (k : IsMorphism N'' N g) : IsMorphism N'' N' (f.comp g) :=
  ⟨fun z => (h.pos _).trans (k.pos z), fun π lie => by
    filter_upwards [h.frobenius π lie, k.frobenius (π.comp f) lie] with p a b z z' m m'
    obtain ⟨c, e⟩ := a z _ m (isFrobenius_frob N p)
    obtain ⟨c', e'⟩ := b _ z' (isFrobenius_frob N p) m'
    exact ⟨f c' * c, e'.trans (by simp [e, mul_assoc])⟩⟩

theorem eq_one_iff [Integers.Large L'] {f f'} (h : IsMorphism N' N f) (h' : IsMorphism N' N f') (q : Z.Hom Y) (lie : Y.Lie) {g} (pos : Z'.pos g = 0) :
    q (f g) = 1 ↔ q (f' g) = 1 := by
  let φ : Z →ₜ* Y.ker := ⟨(Y.phase.comp q.toMonoidHom).codRestrict _ fun _ => Y.pos_phase _, (Y.continuous_phase.comp q.continuous).subtype_mk _⟩
  have e {f} (h : IsMorphism N' N f) : φ (f g) = 1 ↔ q (f g) = 1 :=
    Subtype.ext_iff.trans (show Y.phase (q (f g)) = 1 ↔ _ by simp [Flow.phase_apply, h.pos, pos])
  have conj (c x : Y.ker) : dist (c * x * c⁻¹) 1 = dist x 1 := Crossings.dist_conj c.1 x.1
  have : dist (φ (f g)) 1 = dist (φ (f' g)) 1 := by
    refine mem_of_frobenius N' ((φ.comp f).prod (φ.comp f')) (C := {x | dist x.1 1 = dist x.2 1}) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ g
    filter_upwards [h.frobenius φ (lie_iff.1 lie), h'.frobenius φ (lie_iff.1 lie)] with p a b u m
    obtain ⟨c, k⟩ := a _ u (isFrobenius_frob N p) m
    obtain ⟨c', k'⟩ := b _ u (isFrobenius_frob N p) m
    change dist (φ (f u)) 1 = dist (φ (f' u)) 1
    simp only [k, k', map_mul, map_inv, conj]
  rw [← e h, ← e h', ← dist_eq_zero, this, dist_eq_zero]

theorem bijective_self {f} (h : IsMorphism N N f) : Bijective f := by
  have ker {Y} (q : Z.Hom Y) (lie) {g} : Z.pos g = 0 → (q (f g) = 1 ↔ q g = 1) := h.eq_one_iff (.id N) q lie
  refine ⟨(injective_iff_map_eq_one f).2 fun g e => eq_of_forall_dist_le fun ε pos => ?_, fun z => ?_⟩
  · obtain ⟨Y, q, lie, k⟩ := exists_lie_hom (Metric.closedBall_mem_nhds (1 : Z) pos)
    exact k g ((ker q lie (by rw [← h.pos, e, Z.pos_one])).1 (by simp [e]))
  suffices k : ∀ g ∈ Z.ker, g ∈ f '' Z.ker by
    obtain ⟨u, -, e⟩ := k (z * (f (Z.real (Z.pos z)))⁻¹) (by simp [h.pos])
    exact ⟨u * Z.real (Z.pos z), by simp [e]⟩
  refine fun g m => (Z.isCompact_ker.image f.continuous).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨Y, q, lie, k⟩ := exists_lie_hom (Metric.ball_mem_nhds (1 : Z) pos)
  have : Lie.IsLie Y.ker := ⟨lie_iff.1 lie⟩
  let res (φ : Z →ₜ* Y) (e : ∀ z, Y.pos (φ z) = Z.pos z) : Z.ker →ₜ* Y.ker :=
    ⟨(φ.toMonoidHom.comp Z.ker.subtype).codRestrict _ fun z => (e z).trans z.2, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have onto : Surjective (res q.1 q.pos_map) := fun y => (q.surjective y).elim fun z e => ⟨⟨z, (q.pos_map z).symm.trans (e ▸ y.2)⟩, Subtype.ext e⟩
  obtain ⟨r, e⟩ := exists_comp_of_ker _ (.of_surjective_continuous onto (map_continuous _)) (res (q.1.comp f) fun z => (q.pos_map _).trans (h.pos z))
    fun g e => Subtype.ext ((ker q lie g.2).2 congr($e))
  have i : Injective r := (injective_iff_map_eq_one r).2 (onto.forall.2 fun g k => Subtype.ext ((ker q lie g.2).1 congr($((e g).symm.trans k))))
  obtain ⟨y, -, eq⟩ := onto.exists.1 ((Lie.map_eq_of_le r.toMonoidHom r.continuous i (S := ⊤) isClosed_univ le_top).ge
    (Subgroup.mem_top (res q.1 q.pos_map ⟨g, m⟩)))
  replace eq : q (f y) = q g := congr($((e y).symm.trans eq))
  refine ⟨f y, ⟨y, y.2, rfl⟩, ?_⟩
  rw [← dist_mul_right _ _ (f y)⁻¹, mul_inv_cancel]
  exact k _ (by simp [eq])

theorem bijective [Integers.Large L'] {f g} (h : IsMorphism N N' f) (k : IsMorphism N' N g) : Function.Bijective f :=
  ⟨.of_comp (f := g) (k.comp h).bijective_self.1, .of_comp (g := g) (h.comp k).bijective_self.2⟩

end IsMorphism

namespace SameGroup

theorem of_morphisms [Integers.Large L'] {f g} (a : IsAbsolute N) (a' : IsAbsolute N') (h : IsMorphism N N' f) (k : IsMorphism N' N g) :
    SameGroup Θ Θ' := fun _ _ M M' b b' => by
  obtain ⟨_, r⟩ := a.exists_restricts M
  obtain ⟨_, r'⟩ := a'.exists_restricts M'
  obtain ⟨_, s⟩ := b.exists_restricts N
  obtain ⟨_, s'⟩ := b'.exists_restricts N'
  have m := (IsMorphism.of_restricts r').comp (h.comp (.of_restricts s))
  obtain ⟨e, eq⟩ := exists_equiv _ m.pos (m.bijective ((IsMorphism.of_restricts r).comp (k.comp (.of_restricts s'))))
  exact ⟨e, eq ▸ m⟩

theorem of_bijective [Integers.Large L'] {f} (a : IsAbsolute N) (a' : IsAbsolute N') (h : IsMorphism N N' f) (b : Function.Bijective f) :
    SameGroup Θ Θ' := by
  obtain ⟨e, rfl⟩ := exists_equiv f h.pos b
  exact of_morphisms a a' h h.symm

theorem refl (Θ : Integers.Theta L) : SameGroup Θ Θ := fun _ _ N _ a => of_morphisms a a (.id N) (.id N) a

theorem trans [CountablyMany] (h : SameGroup Θ' Θ) (k : SameGroup Θ Θ'') : SameGroup Θ' Θ'' := fun _ _ _ _ a c =>
  have ⟨_, _, b⟩ := CountablyMany.exists_absolute Θ
  have ⟨e, m⟩ := h a b
  have ⟨e', m'⟩ := k b c
  ⟨e.trans e', m'.comp m⟩

end SameGroup
end LanglandsGroupTheory
