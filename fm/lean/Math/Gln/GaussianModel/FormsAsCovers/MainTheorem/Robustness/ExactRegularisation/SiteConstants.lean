import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedBaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Function

variable (e J : Site ↪ Site)

def inside : Site ↪ Site := ⟨extend e (e ∘ J) id, fun s t => by
  obtain ⟨s, rfl⟩ | a := em (∃ u, e u = s) <;> obtain ⟨t, rfl⟩ | b := em (∃ u, e u = t) <;> simp [e.injective.extend_apply, extend_apply', *] <;> grind⟩

@[simp] theorem inside_apply (s) : inside e J (e s) = e (J s) := e.injective.extend_apply ..

theorem inside_off {s} (n : s ∉ range e) : inside e J s = s := extend_apply' _ _ _ n

theorem exists_reindexSites {K F ι : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Countable ι] (x : ι → F) :
    ∃ θ : (lying K (range e))ˣ, ∀ i, move (inside e J) (x i) = emb K F θ.1.1 * x i * emb K F θ⁻¹.1.1 := by
  classical
  choose T _ count lies using fun i => (Nominal.lies (x i)).exists_countable
  obtain ⟨S, count, lies⟩ : ∃ S : Set Site, S.Countable ∧ ∀ i, Lies S (x i) := ⟨_, countable_iUnion count, fun i => (lies i).mono (subset_iUnion T i)⟩
  obtain ⟨g, a⟩ := Site.exists_extend count (inside e J).injective.injOn
  obtain ⟨y, sub⟩ := countable_iff_exists_subset_range.1 (countable_range x)
  obtain ⟨_, ⟨θ, rfl⟩, off, swap⟩ := Serves.out (K := K) g (S \ range e) y (count.mono fun _ => And.left) fun s m => (a s m.1).trans (inside_off e J m.2)
  obtain ⟨S', avoid, count', off⟩ := off.exists_countable
  let D := S ∪ inside e J '' S
  have small : D.Countable := count.union (count.image _)
  obtain ⟨f, fresh⟩ := exists_sites_embedding (small.preimage e.injective)
  obtain ⟨h, c⟩ := Site.exists_extend (small.union count') (f := fun s => if s ∈ D then s else e (f (0, s))) fun s _ t _ e => by
    have := fresh (0, s); have := fresh (0, t)
    dsimp only at e; split_ifs at e <;> simp_all
  have fix {z : F} (l : Lies D z) : h • z = z := l.fixed fun s m => (c s (.inl m)).trans (by simp [m])
  obtain ⟨u, eq⟩ := θ.isUnit.map (MulSemiringAction.toRingHom _ K h)
  have sited : Lies (range e) u.1 := eq ▸ (off.image h).mono (by
    rintro _ ⟨s, m, rfl⟩
    rw [c s (.inr m)]; split_ifs with k; swap; exact ⟨_, rfl⟩
    by_contra n
    refine avoid m ⟨k.elim id ?_, n⟩
    rintro ⟨t, m, rfl⟩
    rwa [inside_off e J fun ⟨_, k⟩ => n (by simp [← k])])
  refine ⟨⟨⟨u, sited⟩, ⟨u⁻¹.1, sited.of fun g k => u.eq_inv_of_mul_eq_one_left (by rw [← k, ← smul_mul', u.mul_inv, smul_one])⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, fun i => ?_⟩
  obtain ⟨n, k⟩ := sub ⟨i, rfl⟩
  have key := congrArg (h • ·) (show emb K F θ * y n = g • y n * emb K F θ from swap n)
  simp only [k, ← move_eq _ (lies i) a, smul_mul', fix ((lies i).mono subset_union_left), fix ((lies_move (inside e J) (lies i)).mono subset_union_right)] at key
  rw [show h • emb K F θ = emb K F u by simp [eq]] at key
  change _ = emb K F u * _ * emb K F u⁻¹.1
  rw [key, mul_assoc, ← map_mul]; simp

theorem hom_move {K F : Type} [OpField K] [OpField F] (f : K →ₒ F) (x) : f (move J x) = move J (f x) := by
  obtain ⟨S, -, count, l⟩ := (Nominal.lies x).exists_countable
  obtain ⟨g, a⟩ := Site.exists_extend count J.injective.injOn
  rw [move_eq _ l a, move_eq _ (f.lies_iff.2 l) a]; simp

theorem commute_inside {F : Type} [OpField F] {x : F} (l : Lies (inside e TestsBoundedBy.odd '' range e) x) (y : F) : Commute x (move (inside e TestsBoundedBy.even) y) := by
  refine (l.apart (lies_move (inside e TestsBoundedBy.even) (Nominal.lies y)) (disjoint_left.2 ?_)).commute
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨t, -, k⟩
  obtain ⟨t, rfl⟩ | n := em (t ∈ range e)
  · simp [TestsBoundedBy.even, TestsBoundedBy.odd] at k
  · exact n ⟨_, by rw [← inside_apply, ← k, inside_off e _ n]⟩

theorem exists_regroup : ∃ γ : 𝔖, ∀ {F : Type} [OpField F] (x : F), γ • ev (move J x) = ev x := by
  have big (f : Site → Site) : Cardinal.mk ↑(range (TestsBoundedBy.even <| f ·))ᶜ = .mk Site := (Cardinal.mk_set_le _).antisymm
    (Cardinal.mk_le_of_injective (f := fun s => ⟨TestsBoundedBy.odd s, by simp [TestsBoundedBy.even, TestsBoundedBy.odd]⟩) fun _ _ h => TestsBoundedBy.odd.injective (congrArg Subtype.val h))
  let i := (Equiv.ofInjective _ (J.trans TestsBoundedBy.even).injective).symm
  obtain ⟨γ, h⟩ := Cardinal.extend_function (i.toEmbedding.trans TestsBoundedBy.even)
    (Cardinal.eq.1 ((big J).trans ((big id).symm.trans (congrArg (fun s : Set Site => Cardinal.mk ↑sᶜ) (i.surjective.range_comp _).symm))))
  refine ⟨γ, fun x => ?_⟩
  obtain ⟨S, -, count, l⟩ := (Nominal.lies x).exists_countable
  obtain ⟨⟨g, a⟩, k, b⟩ := And.intro (Site.exists_extend count J.injective.injOn) (Site.exists_extend (count.image J) TestsBoundedBy.even.injective.injOn)
  change (γ : 𝔖) • move TestsBoundedBy.even _ = move TestsBoundedBy.even x
  rw [move_eq _ (lies_move J l) b, move_eq _ l a, ← mul_smul, ← mul_smul]
  exact (move_eq _ l fun s m => by simpa [a s m, b _ ⟨s, m, rfl⟩] using! (h (i.symm s)).trans (congrArg TestsBoundedBy.even (i.apply_symm_apply s))).symm

end FormsAsCovers.Summit.Robustness.Exact
