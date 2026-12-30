import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.SharedOperators

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {K K' : Lin} [Tensor K] {ι : Type} [Finite ι] {S : Set Site} {E F : SubField K} {X : K.Sub ι} {g : Equiv.Perm Site}

theorem on_perm_off (e : ∀ s ∈ S, g s = s) (h : On Sᶜ X) : On Sᶜ (perm g X) := by
  simpa [Set.image_compl_eq g.bijective, Site.image_of_fix e] using On.image h g

theorem off_perm (e : ∀ s ∈ S, g s = s) (h : off S F X) : off S F (perm g X) := ⟨F.perm_mem g h.1, on_perm_off e h.2⟩

theorem exists_perm_fix (c : S.Countable) (h : On Sᶜ X) (k : On Sᶜ (perm g X)) : ∃ u : Equiv.Perm Site, (∀ s ∈ S, u s = s) ∧ perm u X = perm g X := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable (On.inter h (on_perm.1 k))
  obtain ⟨u, a, b⟩ := Site.exists_glue₂ c t 1 g (Set.disjoint_right.2 fun _ m => (l m).1)
    (by simpa using Set.disjoint_right.2 (Set.forall_mem_image.2 fun _ m => (l m).2))
  exact ⟨u, a, On.congr o b⟩

theorem le_of_off (c : S.Countable) (h : off S E ≤ F.toClass) : E ≤ F := fun _ _ X x =>
  let ⟨g, o⟩ := exists_on_compl c X; (SubField.perm_iff g).1 (h ⟨E.perm_mem g x, o⟩)

theorem exists_subField (c : S.Countable) {P : Class K} (cl : P.Closed)
    (h : ∀ ⦃ι : Type⦄ [Finite ι] (g : Equiv.Perm Site) ⦃X : K.Sub ι⦄, (∀ s ∈ S, g s = s) → P X → P (perm g X)) :
    ∃ F : SubField K, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, On Sᶜ X → (F X ↔ P X) := by
  let M {ι : Type} [Finite ι] (X : K.Sub ι) := ∀ g, On Sᶜ (perm g X) → P (perm g X)
  have k {ι : Type} [Finite ι] {X : K.Sub ι} (g) (p : (P ⊓ On Sᶜ).preimage (perm g).toHom X) : M X := fun u o => by
    have e : perm u X = perm (u * g⁻¹) (perm g X) := by simp [perm_mul]
    obtain ⟨v, a, b⟩ := exists_perm_fix c p.2 (e ▸ o)
    exact e ▸ b ▸ h v a p.1
  have all {α ι : Type} [Countable α] [Finite ι] {X : α → K.Sub ι} (m : ∀ a, M (X a)) : ∃ g, ∀ a, (P ⊓ On Sᶜ).preimage (perm g).toHom (X a) := by
    obtain ⟨g, -, o⟩ := exists_perm_off_family c (X := fun _ : Unit => (⊤ : K.Sub Unit)) (fun _ => Class.top _) X
    exact ⟨g, fun a => ⟨m a g (o a), o a⟩⟩
  have two {ι : Type} [Finite ι] {X Y : K.Sub ι} (x : M X) (y : M Y) := all (X := (cond · X Y)) (Bool.rec y x)
  refine ⟨⟨⟨M, k 1 (Class.top _), fun x y => (two x y).elim fun g m => k g (Class.inf _ (m true) (m false)),
    fun x => (two x x).elim fun g m => k g (Class.map _ (m true)), fun x => (two x x).elim fun g m => k g (Class.comap _ (m true))⟩,
    fun ι _ => IsSeqClosed.isClosed fun X Y m t => (all m).elim fun g m => k g (((cl.inf (On.closed _)).preimage (perm g)).of_tendsto t (.of_forall m)),
    fun g X m u => by simpa only [perm_mul] using m (u * g)⟩, fun ι _ X o => ⟨fun m => ?_, fun p => k 1 (by simp [perm_one, p, o])⟩⟩
  simpa [perm_one, o] using m 1

variable [Tensor K']

theorem exists_equivariant [Complete K'] (m : Matching K K')
    (copy : ∀ ⦃ι : Type⦄ [Finite ι] (g : Equiv.Perm Site) ⦃X : K.Sub ι⦄ ⦃X'⦄, (∀ s ∈ S, g s = s) → m.Rel X X' → m.Rel (perm g X) (perm g X')) :
    ∃ φ : PartialRankEmbedding m.dom.closure K', (∀ {ι : Type} [Finite ι] {X : K.Sub ι} {X'}, m.Rel X X' → φ X = X') ∧
      (∀ {ι : Type} [Finite ι] {X : K.Sub ι}, m.dom.closure X → (X, φ X) ∈ closure {p | m.Rel p.1 p.2}) ∧
      ∀ {ι : Type} [Finite ι] {g : Equiv.Perm Site} {X : K.Sub ι}, (∀ s ∈ S, g s = s) → m.dom.closure X → m.dom.closure (perm g X) ∧ φ (perm g X) = perm g (φ X) := by
  obtain ⟨φ, e⟩ := m.exists_pEmb le_rfl
  replace e {ι : Type} [Finite ι] {X : K.Sub ι} {X'} (r : m.Rel X X') := (φ.closure_apply ⟨_, r⟩).trans (e r)
  have lim {ι : Type} [Finite ι] {X : ℕ → K.Sub ι} {X' : ℕ → _} {Y} (r : ∀ n, m.Rel (X n) (X' n)) (t : Tendsto X atTop (𝓝 Y)) :
      m.dom.closure Y ∧ Tendsto X' atTop (𝓝 (φ.closure Y)) :=
    have y := (Class.closure_iff_seq (P := m.dom)).2 ⟨X, fun n => ⟨_, r n⟩, t⟩
    ⟨y, ((φ.closure.tendsto_iff (.of_forall fun n => m.dom.le_closure ⟨_, r n⟩) y).2 t).congr fun n => e (r n)⟩
  refine ⟨φ.closure, e, fun x => ?_, fun {_ _ g _} f x => ?_⟩ <;> obtain ⟨Y, r, t⟩ := Class.closure_iff_seq.1 x <;> choose Z r using r
  · exact mem_closure_of_tendsto (t.prodMk_nhds (lim r t).2) (.of_forall r)
  exact (lim (fun n => copy g f (r n)) (((perm g).continuous.tendsto _).comp t)).imp_right
    (tendsto_nhds_unique · (((perm g).continuous.tendsto _).comp (lim r t).2))

theorem on_of_equivariant (c : S.Countable) {Y : K'.Sub ι} (h : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → perm g X = X → perm g Y = Y) {T} (o : On T X) :
    On (S ∪ T) Y :=
  let ⟨U, l, u, o⟩ := o; ⟨S ∪ U, by gcongr, c.union u, fun g e => h g (fun s m => e s (.inl m)) (o g fun s m => e s (.inr m))⟩

variable [ValuedField K] [ValuedField K']

namespace Shared

def restrict (φ : Shared K' S F) (l : E ≤ F) : Shared K' S E :=
  ⟨φ.toPartialRankEmbedding.restrict fun _ _ _ x => ⟨l x.1, x.2⟩, fun e x => φ.map_perm e ⟨l x.1, x.2⟩, fun f _ x => φ.test_eq f ⟨l x.1, x.2⟩⟩

theorem «on» (φ : Shared K' S F) (c : S.Countable) (x : off S F X) {T} (o : On T X) : On (S ∪ T) (φ X) :=
  on_of_equivariant c (fun g f e => by rw [← φ.map_perm f x, e]) o

theorem exists_of_matching (c : S.Countable) (m : Matching K K')
    (copy : ∀ ⦃ι : Type⦄ [Finite ι] (g : Equiv.Perm Site) ⦃X : K.Sub ι⦄ ⦃X'⦄, (∀ s ∈ S, g s = s) → m.Rel X X' → m.Rel (perm g X) (perm g X'))
    (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X X'⦄, m.Rel X X' → ∀ θ > 0, test θ f X' = test θ f X) :
    ∃ (F : SubField K) (φ : Shared K' S F), ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄ ⦃X'⦄, m.Rel X X' → On Sᶜ X → F X ∧ φ X = X' := by
  obtain ⟨φ, e, lim, k⟩ := exists_equivariant m copy
  obtain ⟨F, i⟩ := exists_subField c m.dom.closed_closure fun _ _ _ _ f x => (k f x).1
  have l : off S F ≤ m.dom.closure := fun _ _ _ x => (i x.2).1 x.1
  refine ⟨F, ⟨φ.restrict l, fun f x => (k f (l x)).2, fun {_ _ _ _ θ} f X x p => ?_⟩, fun _ _ _ _ r o => ⟨(i o).2 (m.dom.le_closure ⟨_, r⟩), e r⟩⟩
  have cl : IsClosed {X : K.Sub _ × K'.Sub _ | test θ f X.2 = test θ f X.1} := isClosed_eq (continuous_test f p continuous_snd) (continuous_test f p continuous_fst)
  have := closure_minimal (s := {X : K.Sub _ × K'.Sub _ | m.Rel X.1 X.2}) (fun _ r => h f r _ p) cl (lim (l x))
  exact this

theorem eq_self (φ : Shared K S F) (c : S.Countable) {I : Type} {σ : I → Type} [∀ i, Finite (σ i)] {A : ∀ i, K.Sub (σ i)}
    (h : ∀ i, off S F (A i) ∧ φ (A i) = A i) (x : off S (.gen A) X) : φ X = X := by
  have cl := F.closed.inf (On.closed Sᶜ)
  obtain ⟨G, i⟩ := exists_subField c (P := φ.equalizer (.id ⊤)) (fun ι _ => by simpa using (cl ι).isClosed_eq φ.continuousOn continuousOn_id)
    fun _ _ g _ e x => ⟨⟨off_perm e x.1.1, trivial⟩, (φ.map_perm e x.1.1).trans (congrArg _ x.2)⟩
  exact ((i x.2).1 (SubField.gen_le.2 (fun k => (i (h k).1.2).2 ⟨⟨(h k).1, trivial⟩, (h k).2⟩) x.1)).2

end Shared
end RankTwoForms.Integers.Gauss
