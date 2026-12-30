import Gln.GaussianModel.Foundations.Galois.Roots.Specialisation
import Gln.GaussianModel.Foundations.Galois.NormalBasis.Main
import Gln.GaussianModel.Foundations.Galois.Label.DirectIntegral

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Set
variable {L Ω : Lin} [Tensor L] [Complete L] [Tensor Ω] {K N : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

theorem SitedFieldEmbedding.exists_inverse (i : SitedFieldEmbedding L Ω) : ∃ r : PartialFieldEmb i.range L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), r (i X) = X :=
  let r : PartialRankEmbedding i.range.toClass L := (i.toPartialRankEmbedding ⊤).symm
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : r (i X) = X := (i.toPartialRankEmbedding ⊤).symm_apply_apply trivial
  ⟨⟨r, by rintro ι _ g _ ⟨X, -, rfl⟩; rw [← i.map_perm, e, e]⟩, e⟩

def PartialFieldEmb.total (σ : PartialFieldEmb (⊤ : SubField L) Ω) : SitedFieldEmbedding L Ω := ⟨σ.compEmb (.id L) fun _ _ _ => trivial, fun g _ => σ.map_perm g trivial⟩

omit [Complete L] in
@[simp] theorem PartialFieldEmb.total_apply (σ : PartialFieldEmb (⊤ : SubField L) Ω) {ι : Type} [Finite ι] (X : L.Sub ι) : σ.total X = σ X := rfl

theorem Action.Normal.extend [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {ρ : Action G L} {u} (n : ρ.Normal u) (σ : PartialFieldEmb ρ.fixed Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding L Ω'), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, ρ.fixed X → τ X = j (σ X) := by
  obtain ⟨R, c, o⟩ := u.exists_on
  have int {ι : Type} [Finite ι] {X : L.Sub ι} (x : On Rᶜ X) := Label.hasIntegral_of_continuous (ρ.continuous X) o fun g => (ρ g).on x
  have off {ι : Type} [Finite ι] {X : L.Sub ι} {g : Equiv.Perm Site} (x : On Rᶜ X) (f : ∀ s ∈ R, g s = s) : On Rᶜ (perm g X) := by
    simpa only [g.image_compl, Site.image_of_fix f] using On.image x g
  let d : PartialRankEmbedding (On Rᶜ : Class L) L := ⟨⟨fun X => u.integral (ρ · X), fun x y => (int ((On _).inf x y)).unique ((int x).inf (int y)) (by simp),
    fun f _ x => (int ((On _).map x)).unique ((int x).map f) (by simp), fun f _ x => (int ((On _).comap x)).unique ((int x).comap f) (by simp)⟩,
    fun x => (int x).rk_eq.trans (by simp)⟩
  let e := σ.toPartialRankEmbedding.comp d fun _ _ _ => n.fixed_integral o
  have hp {ι : Type} [Finite ι] {X : L.Sub ι} {g : Equiv.Perm Site} (x : On Rᶜ X) (f : ∀ s ∈ R, g s = s) : e (perm g X) = perm g (e X) := by
    have := (int x).copy g; rw [o.fixed f] at this
    exact (congrArg (σ ·) ((int (off x f)).unique this (by simp))).trans (σ.map_perm g (n.fixed_integral o x))
  have fix {ι : Type} [Finite ι] {X : L.Sub ι} (x : On Rᶜ X) (f : ρ.fixed X) : e X = σ X :=
    congrArg (σ ·) ((int x).unique (Label.hasIntegral_on o x) (ρ.fixed_apply.1 f))
  clear_value e
  have back {ι : Type} [Finite ι] {X : L.Sub ι} {S} (x : On Rᶜ X) : On (R ∪ S) (e X) → On S X := fun ⟨T, l, t, h⟩ =>
    On.mono (On.inter x ((on_iff (c.union t)).2 fun g f => (e.eq_iff (off x fun s m => f s (.inl m)) x).1
      ((hp x fun s m => f s (.inl m)).trans (h g fun s m => f s (.inr m))))) fun s m => (l (m.2.resolve_left m.1)).resolve_left m.1
  have k : IsCommutative R fun {ι} _ (A : Ω.Sub ι) => e.range A := by
    refine ⟨fun ⟨_, x, q⟩ f => ⟨_, off x f, q ▸ hp x f⟩, fun ⟨_, x, q⟩ => q ▸ .of_field c e x fun _ => hp x, ?_⟩
    rintro ι κ _ _ _ _ S ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩ a b
    rw [← e.map_tens x y, e.rk_eq x, e.rk_eq y, e.rk_eq ((On _).tens x y), Tensor.rk_tens (back x a) (back y b)]
  obtain ⟨Ω', _, _, j, φ, r, q⟩ := k.evaluate c
  obtain ⟨τ, q'⟩ := r.exists_fEmb c e (fun x => .inl ⟨_, x, rfl⟩) hp
  refine ⟨Ω', _, ‹_›, j, τ, fun {ι _ X} f => ?_⟩
  obtain ⟨g, x⟩ := exists_on_compl c X
  have f' := ρ.fixed.perm_mem g f
  rw [← (perm g).eq_iff, ← τ.map_perm, ← j.map_perm, ← σ.map_perm g f, q' x, q (σ.on f' x), fix x f']

theorem IsGaloisExt.extend (h : IsGaloisExt K N) (rich : K.Rich) (σ : PartialFieldEmb K Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (τ : PartialFieldEmb N Ω'), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, K X → τ X = j (σ X) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  have (s : Finset (Σ n, N.lin.Sub (Fin n))) : ∃ (Ω' : Lin) (_ : Tensor Ω') (j : SitedFieldEmbedding Ω Ω') (F : SubField N.lin) (τ : PartialFieldEmb F Ω'), (∀ p ∈ s, F p.2) ∧
      ∀ {ι : Type} [Finite ι] {X : N.lin.Sub ι}, E.action.fixed X → τ X = j (σ (N.incl X)) := by
    obtain ⟨F, H, _, _, _, _, _, _, π, ρ, x, l, -, -, f, fix, -⟩ := E.action.exists_small (.sigma fun p : s => p.1.2)
    borelize H
    obtain ⟨u, n⟩ := ρ.exists_normal f (fix ▸ (E.rich_action_fixed rich).preimage (l.trans F.range_incl.ge))
    obtain ⟨Ω', _, _, j, τ, e⟩ := n.extend (σ.comp ((N.incl.comp F.incl).toPartialFieldEmb _) fun _ _ _ x => E.fixed_action.le (fix.le x))
    exact ⟨Ω', _, j, F, τ.compPartialFieldEmb F.toLin, fun p m => (congrArg (F ·) (map_pull_sigma (fun p : s => p.1.2) ⟨p, m⟩)).mp (F.map x),
      fun {_ _ X} x => (e (X := F.toLin X) (by simpa [fix, l x] using x)).trans (congrArg (fun Y => j (σ (N.incl Y))) (F.incl_toLin (l x)))⟩
  choose W _ j F τ m e using this
  obtain ⟨Ω', _, _, lim, congr, emb⟩ := exists_limit atTop W
  obtain ⟨j', a⟩ := emb (fun s => (j s).toPartialFieldEmb ⊤) ⊤ (by simp)
  obtain ⟨τ', b⟩ := emb τ ⊤ fun {ι _ X} _ => (eventually_ge_atTop {⟨_, X.reindex (Finite.equivFin ι)⟩}).mono fun s l => by
    simpa using (F s).reindex (e := (Finite.equivFin ι).symm) (m s _ (Finset.singleton_subset_iff.1 l))
  exact ⟨Ω', _, ‹_›, j'.total, τ'.total.compPartialFieldEmb N.toLin, fun x => (b trivial).trans (.trans (congr (.of_forall fun s =>
    (e s (by simpa [E.fixed_action, E.le x])).trans (by simp [E.le x]))) (a trivial).symm)⟩

theorem SubField.IsGalois.top (h : K.IsGalois) : IsGaloisExt K ⊤ := by convert h.ext (.id L) <;> ext <;> simp

theorem amalgamate {I : Type} {K L : I → Lin} [∀ a, Tensor (K a)] [∀ a, Complete (K a)] [∀ a, Tensor (L a)] [∀ a, Complete (L a)]
    (i : ∀ a, SitedFieldEmbedding (K a) (L a)) (h : ∀ a, (i a).range.IsGalois) (rich : ∀ a, (⊤ : SubField (K a)).Rich) (σ : ∀ a, SitedFieldEmbedding (K a) Ω) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω'), ∀ a, ∃ τ : SitedFieldEmbedding (L a) Ω',
      ∀ {ι : Type} [Finite ι] (X : (K a).Sub ι), τ (i a X) = j (σ a X) := by
  choose r inv using fun a => (i a).exists_inverse
  have (s : Finset I) : ∃ (Ω' : Lin) (_ : Tensor Ω') (j : SitedFieldEmbedding Ω Ω'), ∀ a, ∃ (F : SubField (L a)) (τ : PartialFieldEmb F Ω'), (a ∈ s → F = ⊤) ∧
      ∀ {ι : Type} [Finite ι] (X : (K a).Sub ι), τ (i a X) = j (σ a X) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨Ω, _, .id Ω, fun a => ⟨_, (σ a).compPartialFieldEmb (r a), by simp, by simp [inv]⟩⟩
    | cons b s _ ih =>
      obtain ⟨W, _, j, old⟩ := ih
      obtain ⟨Ω', _, _, j', τ, e⟩ := (h b).top.extend ((rich b).image _) ((j.comp (σ b)).compPartialFieldEmb (r b))
      refine ⟨Ω', _, j'.comp j, fun a => ?_⟩
      obtain rfl | ne := eq_or_ne a b
      · exact ⟨_, τ, by simp, by simp [e, inv]⟩
      · obtain ⟨F, τ, m, e⟩ := old a; exact ⟨F, j'.compPartialFieldEmb τ, by simpa [ne], by simp [e]⟩
  choose W _ j F τ m e using this
  obtain ⟨Ω', _, _, lim, congr, emb⟩ := exists_limit atTop W
  obtain ⟨j', p⟩ := emb (fun s => (j s).toPartialFieldEmb ⊤) ⊤ (by simp)
  refine ⟨Ω', _, ‹_›, j'.total, fun a => ?_⟩
  obtain ⟨τ', q⟩ := emb (τ · a) ⊤ fun _ => (eventually_ge_atTop {a}).mono fun s l => by simp [m s a (by simpa using l)]
  exact ⟨τ'.total, fun X => (q trivial).trans (.trans (congr (.of_forall fun s => e s a X)) (p trivial).symm)⟩

end GaussianFoundations.Galois
