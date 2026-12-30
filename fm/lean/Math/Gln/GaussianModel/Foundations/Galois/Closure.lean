import Gln.GaussianModel.Foundations.Galois.Compositum
import Gln.GaussianModel.Foundations.Galois.EmbeddingExtension

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Set
variable {L Ω Ω' : Lin} [Tensor L] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {K N N' : SubField Ω} {F M : SubField L}

def Presents (P : L.Sub ι) (S : Set Site) (R : Set (L.Sub ι)) : Prop :=
  ∃ (p : FullSupportLabelSampler L) (A : p.T → L.Sub ι), Continuous A ∧ (∀ t, rk (A t) = rk P) ∧ p.label.In (On S) ∧ (∀ t, On Sᶜ (A t)) ∧
    p.label.HasIntegral A P ∧ range A = R

variable [Complete L]

theorem SubField.IsRoots.presents {R : Set (L.Sub ι)} (h : F.IsRoots R) : ∃ P S, F P ∧ S.Countable ∧ Presents P S R :=
  let ⟨p, A, c, r, h, e⟩ := h; let ⟨g, S, P, n, o, a, _, x, i⟩ := h.exists_copy (⊥ : L.Sub Unit)
  ⟨P, S, x, n, ⟨p.label.image (perm g), p.full⟩, A, c, fun t => by simp [i.rk_eq, r _ t], o, a, i, e⟩

@[simp] theorem SubField.image_le_image (j : SitedFieldEmbedding L Ω) : F.image j ≤ M.image j ↔ F ≤ M := by rw [gc, preimage_image]

theorem SitedFieldEmbedding.image_le_range (j : SitedFieldEmbedding L Ω) (F : SubField L) : F.image j ≤ j.range := (SubField.image_le_image j).2 le_top

variable [Complete Ω]

theorem SubField.image_image (i : SitedFieldEmbedding L Ω) (j : SitedFieldEmbedding Ω Ω') : (F.image i).image j = F.image (j.comp i) := by ext; simp

theorem exists_closure (rich : K.Rich) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (N : SubField Ω'), IsClosure (K.image j) N := by
  let I := {a : (Σ n, K.lin.Sub (Fin n)) × Set Site //
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K.lin L) (R : _), i.range.IsGalois ∧ Presents (i a.1.2) a.2 R}
  choose L _ _ i R gal pres using fun a : I => a.2
  have top : (⊤ : SubField K.lin).Rich := .of_image K.incl (by rwa [← SitedFieldEmbedding.range, K.range_incl])
  obtain ⟨Ω', _, _, j, h⟩ := amalgamate i gal (fun _ => top) fun _ => K.incl
  choose τ e using h
  refine ⟨Ω', _, ‹_›, j, _, isGaloisExt_iSup (rich.1.image j) fun a => (gal a).hasRoots (top.image _) (τ a) (by
    rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, K.incl_mem X, (e a X).symm⟩), fun W _ _ j' M h ι _ X x => ?_⟩
  rw [SubField.image_image, isGaloisExt_iff] at h
  obtain ⟨k, q⟩ := M.incl.exists_lift ((j'.comp j).comp K.incl) fun _ _ X => M.range_incl.ge (h.1 ⟨_, K.incl_mem X, rfl⟩)
  have g : k.range.IsGalois := by
    convert h.2; ext
    exact ⟨fun ⟨X, _, e⟩ => ⟨_, K.incl_mem X, e ▸ (q X).symm⟩, fun ⟨X, x, e⟩ => ⟨K.toLin X, trivial, M.incl.eq_iff.1 (by simpa [q, x] using e)⟩⟩
  obtain ⟨B, b⟩ := M.exists_incl (M.reindex (e := Finite.equivFin ι) x)
  obtain ⟨T, roots, m, -⟩ := g.top.hasRoots_self (top.image k) le_rfl (X := B) trivial
  obtain ⟨_, S, ⟨P, -, rfl⟩, n, t⟩ := roots.presents
  let a : I := ⟨(⟨_, P⟩, S), _, _, inferInstance, k, T, g, t⟩
  obtain ⟨p, A, c, r, o, off, int, rfl⟩ := t
  obtain ⟨p', A', c', r', o', off', int', -⟩ := pres a
  let σ := j'.comp (τ a)
  obtain ⟨t, root⟩ := root_of_root ((top.1.image k).mono le_top) (.id _) M.incl (P := k P) (B := B) (q := ⟨p'.label.image σ.toEmb, p'.full⟩) int
    (((congrArg (j' ·) (e a P)).trans (q P).symm : σ (i a P) = _) ▸ int'.image σ) n o (o'.emb σ) off (fun t => σ.on (off' t)) c (σ.continuous.comp c')
    (fun t => let ⟨s, e⟩ := m; by rw [σ.rk_eq, r', ← e, r, Emb.rk_eq, Emb.rk_eq]) m
  refine ⟨_, SubField.sup_right (SubField.mem_iSup a ((τ a).range_self ((A' t).reindex (Finite.equivFin ι).symm))), ?_⟩
  simpa [σ] using congrArg (reindex (Finite.equivFin ι).symm) (root.trans b)

theorem IsGaloisExt.le_range (h : IsGaloisExt K N) (j : PartialFieldEmb N Ω') {M : SubField Ω'} (τ : PartialFieldEmb M Ω) (l : j.range ≤ M) (into : M ≤ τ.preimage N)
    (f : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → τ (j X) = X) : M ≤ j.range := fun ι _ Y y => by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  obtain ⟨g, e⟩ := E.conjugate (τ.comp j fun _ _ X x => l ⟨X, x, rfl⟩) ((SitedFieldEmbedding.id Ω).toPartialFieldEmb N) fun ι _ X x => (f ι X x).symm
  have x := E.mem g (into y).2
  exact ⟨_, x, (τ.eq_iff (l ⟨_, x, rfl⟩) y).1 (e (into y).2).symm⟩

namespace IsClosure

theorem le (h : IsClosure K N) (k : IsGaloisExt K N') : N' ≤ N := (SubField.image_le_image _).1 (h.2 _ (.id Ω) _ (k.image _))

theorem embeds (h : IsClosure K N) (g : IsGaloisExt F M) (rich : F.Rich) (σ : PartialFieldEmb F Ω) (l : σ.range ≤ K) :
    ∃ τ : PartialFieldEmb M Ω, M ≤ τ.preimage N ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F X → τ X = σ X := by
  obtain ⟨W, _, _, j, τ, e⟩ := g.extend rich σ
  have pack : K.HasPackings := ((rich.preimage F.range_incl.ge).1.image σ.toSitedFieldEmbedding).mono fun _ _ _ ⟨X, x, e⟩ => l ⟨_, x, e⟩
  have le := le_sup_right.trans (h.2 W j _ ((g.hasRoots (F := K.image j) rich τ fun _ _ X x => ⟨_, l ⟨X, x, rfl⟩, (e x).symm⟩).isGaloisExt (pack.image j)))
  obtain ⟨r, inv⟩ := j.exists_inverse
  exact ⟨r.comp τ fun _ _ X x => let ⟨Y, _, e⟩ := le ⟨X, x, rfl⟩; ⟨Y, trivial, e⟩,
    fun _ _ X x => let ⟨Y, y, e⟩ := le ⟨X, x, rfl⟩; ⟨x, show N (r (τ X)) by rwa [← e, inv]⟩, fun x => by simp [e x, inv]⟩

variable [Complete Ω'] (j : SitedFieldEmbedding Ω Ω')

theorem image (h : IsClosure K N) : IsClosure (K.image j) (N.image j) :=
  ⟨h.1.image j, fun W _ _ k => by simpa only [SubField.image_image] using h.2 W (k.comp j)⟩

theorem of_image (h : IsClosure (K.image j) (N.image j)) (rich : K.Rich) : IsClosure K N := by
  have l := (SubField.image_le_image j).1 h.1.le
  have g : IsGaloisExt K N := by
    obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h.1
    simpa [l] using E.of_stable j (F := N) fun g _ _ X x => ⟨⟨X, x, rfl⟩, E.mem g ⟨X, x, rfl⟩⟩
  refine ⟨g, fun W _ _ k M m => ?_⟩
  obtain ⟨r, inv⟩ := k.exists_inverse; obtain ⟨r', inv'⟩ := j.exists_inverse
  obtain ⟨τ, into, e⟩ := h.embeds (m.sup (rich.image k) (g.image k)) (rich.image k) (j.compPartialFieldEmb (r.restrict (k.image_le_range _)))
    (by rintro _ _ _ ⟨_, ⟨X, x, rfl⟩, rfl⟩; simpa [inv] using x)
  exact le_sup_left.trans (g.le_range (k.toPartialFieldEmb N) (r'.comp τ fun _ _ _ x => let ⟨Y, _, e⟩ := (into x).2; ⟨Y, trivial, e⟩) le_sup_right
    (fun _ _ X x => let ⟨Y, y, e⟩ := (into x).2; ⟨x, show N (r' (τ X)) by rwa [← e, inv']⟩) fun _ _ X x => by simp [e ⟨X, x, rfl⟩, inv, inv'])

end IsClosure

theorem SubField.IsGalois.exists_closure (g : K.IsGalois) (rich : K.Rich) :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (k : SitedFieldEmbedding Ω L), IsClosure (K.image k) ⊤ := by
  obtain ⟨W, _, _, j, N, h⟩ := Galois.exists_closure rich
  obtain ⟨k, e⟩ := N.incl.exists_lift j fun _ _ X => N.range_incl.ge (h.le (g.ext j) (j.range_self X))
  exact ⟨_, _, inferInstance, k, .of_image N.incl (by
    rwa [image_image, SitedFieldEmbedding.ext (σ := N.incl.comp k) (τ := j) fun _ _ => e, ← SitedFieldEmbedding.range, N.range_incl]) (rich.image k)⟩

omit [Complete Ω] in
theorem isGalois_top : (⊤ : SubField Ω).IsGalois :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨fun _ => .id Ω, by simp, by simp, fun _ => continuous_const⟩,
    fun _ _ => rfl, by ext; simp⟩

end GaussianFoundations.Galois
