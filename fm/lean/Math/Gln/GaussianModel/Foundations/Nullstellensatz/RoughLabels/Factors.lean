import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Basic

namespace GaussianFoundations.Nullstellensatz.Rough
open Galois Set Equiv Function

variable {S S' S'' : Set Site} {g g' g'' h k π : Perm Site} {ε δ : ℝ}

def Maps (π : Perm Site) (S : Set Site) (g : Perm Site) (S' : Set Site) (g' : Perm Site) : Prop := ∀ s ∈ S, π s ∈ S' ∧ π (g s) = g' (π s)

theorem Maps.trans {π'} (a : Maps π S g S' g') (b : Maps π' S' g' S'' g'') : Maps (π' * π) S g S'' g'' := fun s m => by
  simpa [(a s m).2] using b _ (a s m).1

theorem Maps.subset (a : Maps π S g S' g') : π '' (S ∪ g '' S) ⊆ S' ∪ g' '' S' := by
  rintro _ ⟨s, m | ⟨s, m, rfl⟩, rfl⟩
  exacts [.inl (a s m).1, .inr ⟨_, (a s m).1, (a s m).2.symm⟩]

theorem Maps.third (a : Maps π S g S' g') (t : ∀ s ∈ S', h s = g' s ∧ k s = s ∧ h (g' s) = k (g' s)) :
    ∀ s ∈ S, (π⁻¹ * h * π) s = g s ∧ (π⁻¹ * k * π) s = s ∧ (π⁻¹ * h * π) (g s) = (π⁻¹ * k * π) (g s) := fun s m => by
  simpa [symm_apply_eq, (a s m).2] using t _ (a s m).1

theorem exists_third (c : S.Countable) (d : Disjoint S (g '' S)) : ∃ h k : Perm Site, ∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s) := by
  obtain ⟨p, q⟩ := Site.exists_disjoint (c.image g) (c.union (c.image g))
  obtain ⟨h, a, b⟩ := Site.exists_glue₂ c (c.image g) g p d (q.mono_left subset_union_right)
  obtain ⟨k, a', b'⟩ := Site.exists_glue₂ c (c.image g) 1 p d (q.mono_left (by simp))
  exact ⟨h, k, fun s m => ⟨a s m, a' s m, (b _ ⟨s, m, rfl⟩).trans (b' _ ⟨s, m, rfl⟩).symm⟩⟩

theorem exists_universal (c : S.Countable) (d : Disjoint S (g '' S)) : ∃ (S₁ : Set Site) (g₁ : Perm Site), S₁.Countable ∧ Disjoint S₁ (g₁ '' S₁) ∧
    Maps 1 S g S₁ g₁ ∧ ∀ S' (g' : Perm Site), S'.Countable → Disjoint S' (g' '' S') → Maps 1 S g S' g' →
      ∃ π : Perm Site, (∀ s ∈ S ∪ g '' S, π s = s) ∧ Maps π S' g' S₁ g₁ := by
  obtain ⟨A, a, da, room⟩ := Site.exists_new ℕ (c.union (c.image g)) |>.imp fun u h => And.intro (countable_range u) h
  have out {s} (m : s ∈ range A) : s ∉ S ∪ g '' S := m.elim fun n e => e ▸ room n
  obtain ⟨p, q⟩ := Site.exists_disjoint a ((c.union (c.image g)).union a)
  obtain ⟨g₁, e, e'⟩ := Site.exists_glue₂ c a g p (disjoint_right.2 fun _ m x => out m (.inl x))
    (q.mono_left (subset_union_right.trans subset_union_left))
  have d₁ : Disjoint (S ∪ range A) (g₁ '' (S ∪ range A)) := by
    rw [image_union, image_congr e, image_congr e']
    exact .union_right (d.union_left (disjoint_left.2 fun _ m x => out m (.inr x))) (q.mono_left (union_subset_union_left _ subset_union_left))
  refine ⟨_, g₁, c.union a, d₁, fun s m => ⟨.inl m, (e s m).symm⟩, fun S' g' c' d' l => ?_⟩
  classical
  obtain ⟨n, i⟩ := countable_iff_exists_injOn.1 c'
  obtain ⟨f, hf⟩ := Site.exists_extend c' (f := fun s => if s ∈ S then s else A (n s)) fun a x b y => by
    have := i x y; have := @da (n a) (n b); have := room (n a); have := room (n b); clear q d₁ d d' e e' out; grind
  have into s (m : s ∈ S') : f s ∈ S ∪ range A := by rw [hf s m]; split <;> simp [*]
  have im : (g₁ * f * g'⁻¹) '' (g' '' S') = g₁ '' (f '' S') := by simp [image_image]
  obtain ⟨π, x, y⟩ := Site.exists_glue₂ c' (c'.image g') f (g₁ * f * g'⁻¹) d'
    (im ▸ d₁.mono (image_subset_iff.2 into) (image_mono (image_subset_iff.2 into)))
  have maps : Maps π S' g' (S ∪ range A) g₁ := fun s m => ⟨x s m ▸ into s m, by simp [x s m, y _ ⟨s, m, rfl⟩]⟩
  have fix s (m : s ∈ S) : π s = s := by simp [x s (l s m).1, hf s (l s m).1, m]
  refine ⟨π, ?_, maps⟩
  rintro s (m | ⟨s, m, rfl⟩)
  · exact fix s m
  · exact (congrArg π (l s m).2).trans ((maps s (l s m).1).2.trans (by rw [fix s m, e s m]))

theorem exists_union {S : ℕ → Set Site} {g : ℕ → Perm Site} (c : ∀ n, (S n).Countable) (d : ∀ n, Disjoint (S n) (g n '' S n))
    (l : ∀ n, Maps 1 (S n) (g n) (S (n + 1)) (g (n + 1))) :
    ∃ (S' : Set Site) (g' : Perm Site), S'.Countable ∧ Disjoint S' (g' '' S') ∧ ∀ n, Maps 1 (S n) (g n) S' g' := by
  have le {m n} (h : m ≤ n) : ∀ s ∈ S m, s ∈ S n ∧ g m s = g n s := by
    induction h with
    | refl => simp
    | step _ ih => exact Maps.trans (π := 1) ih (l _)
  choose! N hN using fun s (m : s ∈ ⋃ n, S n) => mem_iUnion.1 m
  obtain ⟨g', e⟩ := Site.exists_extend (countable_iUnion c) (f := fun s => g (N s) s) fun a x b y e =>
    (g _).injective ((le (le_max_left _ (N b)) a (hN a x)).2.symm.trans (e.trans (le (le_max_right ..) b (hN b y)).2))
  refine ⟨_, g', countable_iUnion c, disjoint_left.2 fun a x ⟨b, y, k⟩ => ?_, fun n s m => ?_⟩
  · have := le (le_max_right (N a) _) b (hN b y)
    exact disjoint_left.1 (d _) (le (le_max_left _ (N b)) a (hN a x)).1 ⟨b, this.1, by rw [← this.2, ← e b y, k]⟩
  · have x := mem_iUnion_of_mem n m
    exact ⟨x, (le (le_max_left _ (N s)) s m).2.trans ((e s x).trans (le (le_max_right ..) s (hN s x)).2).symm⟩

variable {L Ω : Lin} {T U G : Type*}

def In (v : Rough L T) (P : Class L) : Prop := ∀ t ∈ v.values, P (v.part t)

theorem In.prod {v : Rough L T} {w : Rough L U} {P} (a : v.In P) (b : w.In P) : (v.prod w).In P :=
  fun _ m => P.inf (a _ (Finset.mem_product.1 m).1) (b _ (Finset.mem_product.1 m).2)

variable [Sited L] [Sited Ω] {v : Rough L T}

theorem In.copy (o : v.In (On S)) (g : Perm Site) : (v.image (perm g)).In (On (g '' S)) := fun t m => On.image (o t m) g

theorem In.subset (o : v.In (On S)) (l : S ⊆ S') : v.In (On S') := fun t m => On.mono (o t m) l

theorem perm_perm : (v.image (perm h)).image (perm g) = v.image (perm (g * h)) := by simp [image, perm_mul]

theorem _root_.GaussianFoundations.Galois.Label.IsCocycle.maps [MeasurableSpace G] [Mul G] [MeasurableMul₂ G] {c : Label L G} (x : c.IsCocycle S g)
    (m : Maps π S g S' g') (n : S'.Countable) (d : Disjoint S' (g' '' S')) : (c.image (perm π)).IsCocycle S' g' :=
  ⟨n, d, (x.on.copy π).subset m.subset, fun h k t => let ⟨w, a, b, c⟩ := x.mul _ _ (m.third t)
    ⟨w.image (perm π), by simp [← Label.image_map, a, b, c, mul_assoc]⟩⟩

namespace IsCocycle
variable [Group G] [Dist G] {c : Rough L G}

theorem mono (x : c.IsCocycle δ S g) (l : δ ≤ ε) : c.IsCocycle ε S g :=
  ⟨x.countable, x.disjoint, x.on, x.error.mono l, fun h k t =>
    le_trans (by linarith) ((x.mul h k t).trans (rk_mono (Rough.mono _ fun _ m => le_trans m l)))⟩

theorem image (x : c.IsCocycle δ S g) (σ : SitedFieldEmbedding L Ω) : (c.image σ.toEmb).IsCocycle δ S g :=
  ⟨x.countable, x.disjoint, fun t m => σ.on (x.on t m), by simp [x.error], fun h k t => (x.mul h k t).trans_eq (by
    rw [← σ.rk_eq, ← image_apply]; simp [Rough.image, prod])⟩

theorem maps (x : c.IsCocycle δ S g) (m : Maps π S g S' g') (n : S'.Countable) (d : Disjoint S' (g' '' S')) :
    (c.image (perm π)).IsCocycle δ S' g' :=
  ⟨n, d, (In.copy x.on π).subset m.subset, by simp [x.error], fun h k t => (x.mul _ _ (m.third t)).trans_eq (by
    rw [← (perm π).rk_eq, ← image_apply]; simp [image_prod, perm_perm, mul_assoc])⟩

theorem extend (x : c.IsCocycle δ S g) (m : Maps 1 S g S' g') (n : S'.Countable) (d : Disjoint S' (g' '' S')) : c.IsCocycle δ S' g' := by
  simpa [Rough.image] using x.maps m n d

theorem of_third (n : S.Countable) (d : Disjoint S (g '' S)) (o : c.In (On (S ∪ g '' S))) (e : c.ErrorLe δ)
    (t : ∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s))
    (l : 1 - δ ≤ rk ((c.prod (c.image (perm h))).prod (c.image (perm k)) {p | dist (p.1.1 * p.1.2) p.2 ≤ δ})) : c.IsCocycle δ S g := by
  refine ⟨n, d, o, e, fun h' k' t' => l.trans ?_⟩
  have off {h k : Perm Site} (t : ∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s)) : Disjoint (S ∪ g '' S) (h '' (g '' S)) := by
    rw [disjoint_right]; rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩ (x | ⟨a, x, e⟩) <;> refine disjoint_right.1 d ⟨s, m, rfl⟩ ?_
    · exact k.injective ((t _ x).2.1.trans (t s m).2.2) ▸ x
    · exact h.injective ((t a x).1.trans e) ▸ x
  obtain ⟨π, a, b⟩ := Site.exists_glue₂ (n.union (n.image g)) ((n.image g).image h) 1 (h' * h⁻¹) (off t) (by simpa [image_image] using off t')
  replace b s (m : s ∈ S) : π (h (g s)) = h' (g s) := by simpa using b _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  have p : ∀ s ∈ S ∪ g '' S, (π * h) s = h' s ∧ (π * k) s = k' s := by
    rintro s (m | ⟨s, m, rfl⟩)
    · simp [t s m, t' s m, a s (.inl m), a _ (.inr ⟨s, m, rfl⟩)]
    · simp [← (t s m).2.2, ← (t' s m).2.2, b s m]
  rw [← (perm π).rk_eq, ← image_apply]
  refine rk_mono ((le_iff _).2 fun x m y => le_trans ?_ (Rough.le _ (t := x) (by exact m) y))
  simp only [image_values, prod_values, Finset.mem_product] at m
  simp [← perm_mul, On.fixed (o _ m.1.1) a, On.congr (o _ m.1.2) fun s m => (p s m).1, On.congr (o _ m.2) fun s m => (p s m).2]

end IsCocycle
end GaussianFoundations.Nullstellensatz.Rough
