import Gln.GaussianModel.Foundations.Galois.Label.JointLabel
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L : Lin} {I T U : Type*} {X : I → Type*} [MeasurableSpace T] [MeasurableSpace U] [∀ i, MeasurableSpace (X i)]

theorem pi_generate : (inferInstance : MeasurableSpace (∀ i, X i)) = .generateFrom {W | ∃ i V, MeasurableSet V ∧ (· i) ⁻¹' V = W} :=
  le_antisymm (iSup_le fun i _ h => .basic _ ⟨i, h⟩) (MeasurableSpace.generateFrom_le fun _ ⟨i, _, m, e⟩ => e ▸ measurable_pi_apply i m)

section
variable [Ranked L] {P : Class L}

theorem in_pi {w : Label L (∀ i, X i)} (c : P.Closed) (h : ∀ i, (w.map (· i)).In P) : w.In P :=
  w.in_of_generators pi_generate c <| by
    rintro _ ⟨i, V, m, rfl⟩
    exact ⟨by simpa [m] using h i V, by simpa [m] using h i Vᶜ⟩

theorem ext_pi {u v : Label L (∀ i, X i)} (h : ∀ i, u.map (· i) = v.map (· i)) : u = v :=
  ext_of_generators pi_generate <| by
    rintro _ ⟨i, V, m, rfl⟩
    exact ⟨by simpa [m] using congr($(h i) V), by simpa [m] using congr($(h i) Vᶜ)⟩

theorem map_eq_of_ae {w : Label L T} {f g : T → U} {m k} (e : ∀ᵐ t ∂w.law, f t = g t) : w.map f m = w.map g k :=
  ext fun V v => by
    rw [map_apply _ v, map_apply _ v, ← dist_eq_zero, w.dist_eq (m v) (k v), measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff]
    exact EventuallyEq.preimage e V

theorem ae_of_map_eq [MeasurableSpace.CountablySeparated U] {w : Label L T} {f g : T → U} {m k} (e : w.map f m = w.map g k) :
    ∀ᵐ t ∂w.law, f t = g t :=
  EventuallyEq.of_forall_separating_preimage MeasurableSet fun V v => by
    have := congr($e V)
    rwa [map_apply _ v, map_apply _ v, ← dist_eq_zero, w.dist_eq (m v) (k v), measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff] at this

theorem ae_of_map {w : Label L T} {u : Label L U} {f : T → U} {m} (e : w.map f m = u) {p : U → Prop} (h : ∀ᵐ t ∂u.law, p t) :
    ∀ᵐ t ∂w.law, p (f t) := by subst e; exact ae_of_ae_map m.aemeasurable h

theorem in_map₂ {U' V : Type*} [MeasurableSpace U'] [MeasurableSpace V] {w : Label L T} {f : T → U} {g : T → U'} {m k} (c : P.Closed)
    (h : (w.map f m).In P) (h' : (w.map g k).In P) (F : U × U' → V) (l : Measurable F) :
    (w.map (fun t => F (f t, g t)) (l.comp (m.prodMk k))).In P := by
  simpa using (in_of_coordinates (w := w.map _ (m.prodMk k)) c (by simpa) (by simpa)).map (k := l)

variable [Complete L]

theorem exists_bits [Countable I] (b : I → Label L Bool) (c : ∀ i j, (b i).Commute (b j)) :
    ∃ w : Label L (I → Bool), ∀ i, w.map (· i) = b i := by
  classical
  have (s : Finset I) : ∃ w : Label L (I → Bool), (∀ i ∈ s, w.map (· i) = b i) ∧ ∀ i, (b i).Commute w := by
    induction s using Finset.induction with
    | empty =>
      obtain ⟨u, h⟩ := exists_of_finite (L := L) (T := Unit) (fun _ => ⊤) (by simp) (by simp)
      refine ⟨u.map fun _ _ => true, by simp, fun i => .map_right fun V => ?_⟩
      obtain rfl | n := V.eq_empty_or_nonempty
      exacts [by simp, by simp [n.eq_univ]]
    | insert a s _ h =>
      obtain ⟨w, e, k⟩ := h
      obtain ⟨v, p, rfl⟩ := (k a).exists_joint
      refine ⟨v.map fun t => Function.update t.2 a t.1, fun i m => ?_, fun i => (Commute.joint (p ▸ c i a) (k i)).map_right⟩
      obtain rfl | n := eq_or_ne i a
      exacts [by simpa, by simpa [n] using e i (by simpa [n] using m)]
  choose w hw _ using this
  let p V := ∃ Y, ∀ᶠ s in atTop, w s V = Y
  obtain ⟨e, he⟩ : ∃ e : _ → L.Sub Unit, ∀ V, p V → ∀ᶠ s in atTop, w s V = e V := ⟨fun V => Classical.epsilon _, fun V => Classical.epsilon_spec⟩
  let 𝒜 := {V | IsClopen V ∧ p V ∧ p Vᶜ}
  have m {V} (h : V ∈ 𝒜) : MeasurableSet V := h.1.1.measurableSet
  have eq {V Y} (h : ∀ᶠ s in atTop, w s V = Y) : e V = Y := ((he V ⟨Y, h⟩).and h).exists.elim fun _ h => h.1 ▸ h.2
  have union {V W} (h : V ∈ 𝒜) (k : W ∈ 𝒜) : ∀ᶠ s in atTop, w s (V ∪ W) = e V ⊔ e W := by
    filter_upwards [he V h.2.1, he W k.2.1] with s x y; rw [(w s).union (m h) (m k), x, y]
  have inter {V W} (h : V ∈ 𝒜) (k : W ∈ 𝒜) : ∀ᶠ s in atTop, w s (V ∩ W) = e V ⊓ e W := by
    filter_upwards [he V h.2.1, he W k.2.1] with s x y; rw [(w s).inter (m h) (m k), x, y]
  have compl {V} (h : V ∈ 𝒜) : Vᶜ ∈ 𝒜 := ⟨h.1.compl, h.2.2, by simpa using h.2.1⟩
  have base i V : ∀ᶠ s in atTop, w s ((· i) ⁻¹' V) = b i V := by
    filter_upwards [eventually_ge_atTop {i}] with s h; simp [← hw s i (h (by simp))]
  have mem i (V : Set Bool) : (· i) ⁻¹' V ∈ 𝒜 := ⟨(isClopen_discrete V).preimage (continuous_apply i), ⟨_, base i V⟩, _, base i Vᶜ⟩
  obtain ⟨u, h⟩ := exists_of_compact (𝒜 := 𝒜) ⟨⟨isClopen_empty, ⟨⊥, by simp⟩, ⊤, by simp⟩, @compl, fun _ _ h k =>
      ⟨h.1.union k.1, ⟨_, union h k⟩, _, compl_union .. ▸ inter (compl h) (compl k)⟩⟩
    (le_antisymm (pi_generate.le.trans (MeasurableSpace.generateFrom_mono fun _ ⟨i, V, _, e⟩ => e ▸ mem i V))
      (MeasurableSpace.generateFrom_le @m)) e
    (fun _ h _ k => eq (union h k)) (fun _ h _ k => eq (inter h k)) (eq (by simp)) (eq (by simp))
    fun V h ε q => ⟨V, h, h.1.1, le_rfl, by simp [q.le]⟩
  exact ⟨u, fun i => ext fun V v => by rw [map_apply _ v, h _ (mem i V), eq (base i V)]⟩

variable (T) in
theorem exists_code [StandardBorelSpace T] (n : Nonempty T) :
    ∃ (f : T → ℕ → Bool) (g : (ℕ → Bool) → T), Measurable f ∧ Measurable g ∧ ∀ t, g (f t) = t :=
  let ⟨f, m, i⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated T
  have e := m.measurableEmbedding i
  ⟨f, e.invFun, m, e.measurable_invFun, e.leftInverse_invFun⟩

theorem exists_pi [Countable I] [∀ i, StandardBorelSpace (X i)] (u : ∀ i, Label L (X i)) (c : ∀ i j, (u i).Commute (u j)) :
    ∃ w : Label L (∀ i, X i), ∀ i, w.map (· i) = u i := by
  choose f g mf mg e using fun i => exists_code (X i) (u i).nonempty
  obtain ⟨w, h⟩ := exists_bits (fun p : I × ℕ => (u p.1).map (f p.1 · p.2)) fun p q => (c p.1 q.1).map_left.map_right
  refine ⟨w.map fun t i => g i (t ⟨i, ·⟩), fun i => ?_⟩
  have : w.map (fun t => (t ⟨i, ·⟩)) = (u i).map (f i) := ext_pi fun n => by simpa using h (i, n)
  simpa [e] using congr(Label.map $this (g i) (mg i))

theorem Commute.exists_pair [StandardBorelSpace T] [StandardBorelSpace U] {u : Label L T} {v : Label L U} (c : u.Commute v) :
    ∃ w : Label L (T × U), w.map Prod.fst = u ∧ w.map Prod.snd = v := by
  obtain ⟨f, g, mf, mg, e⟩ := exists_code T u.nonempty
  obtain ⟨f', g', mf', mg', e'⟩ := exists_code U v.nonempty
  obtain ⟨w, h, k⟩ := ((c.map_left (m := mf)).map_right (m := mf')).exists_joint
  exact ⟨w.map fun t => (g t.1, g' t.2), by simpa [e] using congr(Label.map $h g mg), by simpa [e'] using congr(Label.map $k g' mg')⟩

end

variable [Tensor L] {S S' : Set Site}

theorem indepFun {U' : Type*} [MeasurableSpace U'] {w : Label L T} {f : T → U} {g : T → U'} {m k} (h : (w.map f m).In (On S))
    (h' : (w.map g k).In (On S')) (d : Disjoint S S') : ProbabilityTheory.IndepFun f g w.law := by
  refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.2 fun V W v u => ?_
  have := (On.indep (h V) (h' W) d).rk_inf
  rw [map_apply _ v, map_apply _ u, ← w.inter (m v) (k u), w.rk_eq (m v), w.rk_eq (k u), w.rk_eq ((m v).inter (k u))] at this
  exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 (by rwa [ENNReal.toReal_mul])

theorem isCocycle_of {G : Type*} [MeasurableSpace G] [Mul G] [MeasurableMul₂ G] {c : Label L G} {g h k : Equiv.Perm Site} (n : S.Countable)
    (d : Disjoint S (g '' S)) (o : c.In (On (S ∪ g '' S))) (e : ∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s))
    (m : IsMul c (c.image (perm h)) (c.image (perm k))) : c.IsCocycle S g := by
  refine ⟨n, d, o, fun h' k' e' => ?_⟩
  have new {h k : Equiv.Perm Site} (e : ∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s)) : Disjoint (S ∪ g '' S) (k '' (g '' S)) := by
    refine disjoint_right.2 ?_
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩ (x | ⟨t, x, q⟩)
    · exact disjoint_left.1 d x ⟨s, m, k.injective (e _ x).2.1.symm⟩
    · exact disjoint_left.1 d x ⟨s, m, h.injective (by rw [(e s m).2.2, (e t x).1, q])⟩
  obtain ⟨p, fix, mv⟩ := Site.exists_glue₂ (n.union (n.image g)) ((n.image g).image k) 1 (k' * k⁻¹) (new e) (by simpa [image_image] using new e')
  have key {h h' : Equiv.Perm Site} (a : ∀ s ∈ S, p (h s) = h' s) (b : ∀ s ∈ S, p (h (g s)) = h' (g s)) :
      (c.image (perm h)).image (perm p) = c.image (perm h') := by
    rw [perm_perm]; exact o.congr (by rintro _ (x | ⟨s, x, rfl⟩); exacts [a _ x, b s x])
  have third s (x : s ∈ S) : p (k (g s)) = k' (g s) := by simpa using mv _ ⟨_, ⟨s, x, rfl⟩, rfl⟩
  obtain ⟨w, x, y, z⟩ := m
  refine ⟨w.image (perm p), ?_, ?_, ?_⟩ <;> rw [← image_map]
  · rw [x, o.fixed fix]
  · rw [y]; exact key (fun s x => by rw [(e s x).1, (e' s x).1]; exact fix _ (.inr ⟨s, x, rfl⟩)) fun s x => by rw [(e s x).2.2, (e' s x).2.2, third s x]
  · rw [z]; exact key (fun s x => by rw [(e s x).2.1, (e' s x).2.1]; exact fix _ (.inl x)) third

end GaussianFoundations.Galois.Label
