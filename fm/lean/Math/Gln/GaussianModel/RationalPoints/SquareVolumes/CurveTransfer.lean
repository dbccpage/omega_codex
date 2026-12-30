import Gln.GaussianModel.RationalPoints.SquareVolumes.MixedVolumes
import Gln.GaussianModel.RationalPoints.Curves.Basic

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Topology Limit
variable {L L₁ L₂ K₁ K₂ : Lin} [World L] [World L₁] [World L₂] [World K₁] [World K₂] {ι κ : Type} [Finite ι] [Finite κ]

variable (K₁ K₂) in
structure Part where
  dom : Class K₂
  emb : PartialRankEmbedding dom K₁
  map_perm {ι : Type} [Finite ι] (g) (Y : K₂.Sub ι) : emb (perm g Y) = perm g (emb Y)

theorem Part.on (T : Part K₁ K₂) {S} {Y : K₂.Sub ι} : On S Y → On S (T.emb Y) := fun ⟨A, l, n, e⟩ => ⟨A, l, n, fun g h => by rw [← T.map_perm, e g h]⟩

theorem Part.indep (T : Part K₁ K₂) {X : K₂.Sub ι} {Y : K₂.Sub κ} : Indep X Y → Indep (T.emb X) (T.emb Y) := fun ⟨S, a, b⟩ => ⟨S, T.on a, T.on b⟩

theorem exists_part (Λ₁ : Power L₁ K₁) (Λ₂ : Power L₂ K₂) (φ : Ext L L₁) (c : Copy L₂ L) : ∃ T : Part K₁ K₂,
    ∀ {ι : Type} [Finite ι] {X : ℕ → L₂.Sub ι} {Y Y'}, (∀ n, c.dom (X n)) → Λ₂.To X Y → Λ₁.To (fun n => φ (c (X n))) Y' → T.dom Y ∧ T.emb Y = Y' := by
  let R {ι : Type} [Finite ι] (Y : K₂.Sub ι) (Y' : K₁.Sub ι) := ∃ X : ℕ → L₂.Sub ι, (∀ n, c.dom (X n)) ∧ Λ₂.To X Y ∧ Λ₁.To (fun n => φ (c (X n))) Y'
  have inf {ι : Type} [Finite ι] {Y Z : K₂.Sub ι} {Y' Z'} : R Y Y' → R Z Z' → R (Y ⊓ Z) (Y' ⊓ Z') :=
    fun ⟨_, d, s, t⟩ ⟨_, d', s', t'⟩ => ⟨_, fun n => c.dom.inf (d n) (d' n), s.inf s', by simpa [d, d'] using t.inf t'⟩
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y Y'} : R Y Y' → R (Y.map f) (Y'.map f) :=
    fun ⟨_, d, s, t⟩ => ⟨_, fun n => c.dom.map (d n), s.map f, by simpa [d] using t.map f⟩
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y Y'} : R Y Y' → R (Y.comap f) (Y'.comap f) :=
    fun ⟨_, d, s, t⟩ => ⟨_, fun n => c.dom.comap (d n), s.comap f, by simpa [d] using t.comap f⟩
  have move {ι : Type} [Finite ι] (g) {Y : K₂.Sub ι} {Y'} : R Y Y' → R (perm g Y) (perm g Y') :=
    fun ⟨_, d, s, t⟩ => ⟨_, fun n => c.dom_perm g (d n), Λ₂.to_perm g s, by simpa only [c.map_perm g (d _), φ.map_perm] using Λ₁.to_perm g t⟩
  have (ι : Type) [Finite ι] (Y : K₂.Sub ι) : ∃ Z, (∀ {Y'}, R Y Y' → Z = Y') ∧ (R Y Z ∨ Z = ⊥) := by
    by_cases h : ∃ Z, R Y Z
    · obtain ⟨Z, X, d, s, t⟩ := h
      exact ⟨Z, fun ⟨_, d', s', t'⟩ => (t.congr_dist (by simpa [d, d'] using s'.dist_zero s)).unique t', .inl ⟨X, d, s, t⟩⟩
    · exact ⟨⊥, fun r => (h ⟨_, r⟩).elim, .inr rfl⟩
  choose T e z using this
  let D : Class K₂ := ⟨fun Y => ∃ Y', R Y Y', ⟨⊤, _, fun _ => c.dom.top, Λ₂.to_top, by simpa using Λ₁.to_top⟩, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, inf a b⟩,
    fun ⟨_, a⟩ => ⟨_, map _ a⟩, fun ⟨_, a⟩ => ⟨_, comap _ a⟩⟩
  refine ⟨⟨D, ⟨⟨fun Y => T _ Y, ?_, ?_, ?_⟩, ?_⟩, fun g Y => ?_⟩, fun d s t => ⟨⟨_, _, d, s, t⟩, e _ _ ⟨_, d, s, t⟩⟩⟩
  · rintro _ _ _ _ ⟨_, a⟩ ⟨_, b⟩; rw [e _ _ a, e _ _ b, e _ _ (inf a b)]
  · rintro _ _ _ _ f _ ⟨_, a⟩; rw [e _ _ a, e _ _ (map f a)]
  · rintro _ _ _ _ f _ ⟨_, a⟩; rw [e _ _ a, e _ _ (comap f a)]
  · rintro ι _ Y ⟨Y', X, d, s, t⟩
    exact (congrArg rk (e _ _ ⟨X, d, s, t⟩)).trans (tendsto_nhds_unique t.tendsto_rk (by simpa [d] using s.tendsto_rk))
  · change T _ _ = perm g (T _ _)
    obtain a | a := z _ Y
    · exact e _ _ (move g a)
    obtain b | b := z _ (perm g Y)
    · simp [show T _ Y = perm g⁻¹ (T _ (perm g Y)) by simpa using e _ _ (move g⁻¹ b)]
    · simp [a, b]

variable [Sheaves L₁] [Places L₁] [Sheaves L₂] [Places L₂] {Z : Flow} {c₁ : Curve L₁ Z} {c₂ : Curve L₂ Z}

structure Transfer (Λ₁ : Flat c₁ K₁) (Λ₂ : Flat c₂ K₂) where
  J : Type
  filter : Filter J
  [neBot : filter.NeBot]
  part : J → Part K₁ K₂
  ht_le {ι : Type} [Finite ι] {Y : K₂.Sub ι} : Bdl Y → ∀ᶠ y in filter, (part y).dom Y ∧ Bdl ((part y).emb Y) ∧ ht ((part y).emb Y) ≤ ht Y
  const {ι : Type} [Finite ι] {Y : K₂.Sub ι} : Λ₂.C Y → ∀ᶠ y in filter, Λ₁.C ((part y).emb Y)

attribute [instance] Transfer.neBot

def Transfer.Takes {Λ₁ : Flat c₁ K₁} {Λ₂ : Flat c₂ K₂} (T : Transfer Λ₁ Λ₂) (Y : K₂.Sub ι) (Y' : K₁.Sub ι) : Prop :=
  ∀ᶠ y in T.filter, (T.part y).dom Y ∧ (T.part y).emb Y = Y'

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [Integers.Large L] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z} {C₁ C₂ : CurveOf k N}

theorem exists_transfer (Λ₁ : Flat C₁.c K₁) (Λ₂ : Flat C₂.c K₂) : ∃ T : Transfer Λ₁ Λ₂,
    ∀ {ι : Type} [Finite ι] {X : ℕ → L.Sub ι} {Y Y'}, Λ₂.To (fun n => C₂.φ (X n)) Y → Λ₁.To (fun n => C₁.φ (X n)) Y' → T.Takes Y Y' := by
  let J := Finset (Σ m, (ℕ → C₂.L'.Sub (Fin m)) × (ℕ → L.Sub (Fin m)))
  have (s : J) : ∃ c : Copy C₂.L' L, ∀ a ∈ s, ∀ n, c.dom (a.2.1 n) ∧ c (C₂.φ (a.2.2 n)) = a.2.2 n :=
    (s.eventually_all.2 fun a _ => eventually_countable_forall.2 fun n => (C₂.φ.exact_dom _).and (C₂.φ.exact_fix _)).exists
  choose c h using this
  choose T t using fun s => exists_part Λ₁.toPower Λ₂.toPower C₁.φ (c s)
  have mem (a) : ∀ᶠ s : J in atTop, a ∈ s := (eventually_ge_atTop {a}).mono (by simp [J])
  have dom {ι : Type} [Finite ι] (X : ℕ → C₂.L'.Sub ι) : ∀ᶠ s in atTop, ∀ n, (c s).dom (X n) :=
    (mem ⟨_, fun n => (X n).reindex (Finite.equivFin ι), ⊥⟩).mono fun s m n => by
      convert (c s).dom.reindex (e := (Finite.equivFin ι).symm) (h s _ m n).1; ext; simp
  refine ⟨⟨J, atTop, T, fun b => ?_, fun ⟨X, p, n⟩ => ?_⟩, fun {ι} _ X Y Y' p q => ?_⟩
  · obtain ⟨X, p⟩ := Λ₂.exists_best b
    filter_upwards [dom X] with s d
    have l (n) : Bdl (C₁.φ (c s (X n))) ∧ ht (C₁.φ (c s (X n))) ≤ ht (X n) :=
      let ⟨a, b⟩ := (c s).ht_le (d n) (p.bdl n); ⟨C₁.φ.bdl_iff.2 a, (C₁.φ.ht_eq a).trans_le b⟩
    have q := Λ₁.to_lim_of_ht ((p.tendsto_ht.eventually_le_const (lt_add_one _)).mono fun n h => (l n).imp_right (·.trans ((div_one _).ge.trans h)))
    obtain ⟨a, e⟩ := t s d p.lim q
    exact ⟨a, e ▸ q.ht_le_of_tendsto (.of_forall (by simpa using l)) p.tendsto_ht⟩
  · filter_upwards [dom X] with s d
    have l (i) : C₁.c.C (C₁.φ (c s (X i))) :=
      let ⟨a, b⟩ := C₂.c.C.neutral (n i); C₁.const (neutral_iff_le.2 (b ▸ (c s).ht_le (d i) a))
    have q := Λ₁.to_lim_of_neutral fun i => C₁.c.C.neutral (l i)
    exact ⟨_, (t s d p q).2 ▸ q, l⟩
  · filter_upwards [dom fun n => C₂.φ (X n), mem ⟨_, ⊥, fun n => (X n).reindex (Finite.equivFin ι)⟩] with s d m
    refine t s d p (q.congr (.of_forall fun n => congrArg _ (Lin.Sub.ext fun x => ?_)))
    simpa [d] using (SetLike.ext_iff.1 (h s _ m n).2 (x ∘ (Finite.equivFin ι).symm)).symm

end GaussianFoundations.Points.Square
