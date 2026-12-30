import Gln.GaussianModel.Foundations.Galois.Conjugate
import Gln.GaussianModel.Foundations.Galois.Label.IndependentProducts

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set MeasureTheory
variable {L Ω Ω' : Lin} [Tensor L] [Complete L] [Tensor Ω] [Tensor Ω'] [Complete Ω'] {ι κ : Type} [Finite ι] [Finite κ] {K N : SubField Ω}
  {S U : Set Site}

structure FullSupportLabelSampler (Ω : Lin) [Tensor Ω] where
  {T : Type}
  [topology : TopologicalSpace T]
  [compact : CompactSpace T]
  [countable : SecondCountableTopology T]
  [measurable : MeasurableSpace T]
  [borel : BorelSpace T]
  label : Label Ω T
  full : label.law.IsOpenPosMeasure

attribute [instance] FullSupportLabelSampler.topology FullSupportLabelSampler.compact FullSupportLabelSampler.countable FullSupportLabelSampler.measurable FullSupportLabelSampler.borel FullSupportLabelSampler.full

section
variable {T T' : Type*} [MeasurableSpace T] [MeasurableSpace T'] {v : Label Ω T} {A B : T → Ω.Sub ι} {X : Ω.Sub ι}

def Rational (K : SubField Ω) (v : Label Ω T) (A : T → Ω.Sub ι) : Prop :=
  ∃ S : Set Site, S.Countable ∧ (∀ t, On S (A t)) ∧ ∀ g, (v.image (perm g)).In (On Sᶜ) → ∃ X, K X ∧ (v.image (perm g)).HasIntegral A X

namespace Rational

theorem mono (l : K ≤ N) : Rational K v A → Rational N v A := fun ⟨S, c, a, h⟩ => ⟨S, c, a, fun g o => (h g o).imp fun _ m => ⟨l m.1, m.2⟩⟩

theorem copy (k) : Rational K v A → Rational K (v.image (perm k)) A := fun ⟨S, c, a, h⟩ => ⟨S, c, a, fun g => by simpa using h (g * k)⟩

theorem exists_copy [MeasurableSpace.CountablyGenerated T] (h : Rational K v A) (Y : Ω.Sub κ) : ∃ (g : _) (U : Set Site) (X : _),
    U.Countable ∧ (v.image (perm g)).In (On U) ∧ (∀ t, On Uᶜ (A t)) ∧ On Uᶜ Y ∧ K X ∧ (v.image (perm g)).HasIntegral A X := by
  obtain ⟨S, c, a, h⟩ := h; obtain ⟨U, u, o⟩ := v.exists_on; obtain ⟨V, n, y⟩ := exists_on Y
  obtain ⟨g, d⟩ := Site.exists_disjoint u (c.union n)
  rw [disjoint_union_left] at d
  obtain ⟨X, x⟩ := h g ((o.copy g).subset d.1.subset_compl_left)
  exact ⟨g, _, X, u.image g, o.copy g, fun t => On.compl (a t) d.1.symm, On.compl y d.2.symm, x⟩

variable [Complete Ω]

theorem of_hasIntegral [MeasurableSpace.CountablyGenerated T] (o : v.In (On U)) (a : ∀ t, On Uᶜ (A t)) (h : v.HasIntegral A X) (x : K X) :
    Rational K v A := by
  obtain ⟨S, c, s⟩ := exists_on_of_separable h.1.1.isSeparable_range
  rw [forall_mem_range] at s
  refine ⟨S, c, s, fun g o' => ?_⟩
  obtain ⟨V, l, n, o⟩ := Label.In.exists_countable (u := v) fun W => On.inter (o W) (on_perm.1 (o' W))
  obtain ⟨k, f, e⟩ := Site.exists_glue₂ (S := S ∩ Uᶜ) (c.mono inter_subset_left) n 1 g (disjoint_right.2 fun _ m k => k.2 (l m).1)
    (disjoint_right.2 (forall_mem_image.2 fun _ m => by simp [show g _ ∉ S from (l m).2]))
  exact ⟨_, K.perm_mem k x, o.congr e ▸ (h.copy k).congr fun t => On.fixed (On.inter (s t) (a t)) f⟩

theorem const (x : K X) : Rational K v fun _ => X :=
  let ⟨S, c, o⟩ := exists_on X; ⟨S, c, fun _ => o, fun _ h => ⟨X, x, Label.hasIntegral_on h (by simpa)⟩⟩

protected theorem map (f : Mat ι κ) : Rational K v A → Rational K v fun t => (A t).map f :=
  fun ⟨S, c, a, h⟩ => ⟨S, c, fun t => (On S).map (a t), fun g o => let ⟨_, x, i⟩ := h g o; ⟨_, K.map x, i.map f⟩⟩

protected theorem comap (f : Mat κ ι) : Rational K v A → Rational K v fun t => (A t).comap f :=
  fun ⟨S, c, a, h⟩ => ⟨S, c, fun t => (On S).comap (a t), fun g o => let ⟨_, x, i⟩ := h g o; ⟨_, K.comap x, i.comap f⟩⟩

protected theorem inf : Rational K v A → Rational K v B → Rational K v fun t => A t ⊓ B t :=
  fun ⟨_, c, a, h⟩ ⟨_, c', b, k⟩ => ⟨_, c.union c', fun t => (On _).inf (On.inl (a t)) (On.inr (b t)), fun g o =>
    let ⟨_, x, i⟩ := h g (o.subset (by simp)); let ⟨_, y, j⟩ := k g (o.subset (by simp)); ⟨_, K.inf x y, i.inf j⟩⟩

protected theorem prod {B : T → Ω.Sub κ} (h : Rational K v A) (k : Rational K v B) : Rational K v fun t => (A t).prod (B t) :=
  (h.comap _).inf (k.comap _)

protected theorem perm (k) : Rational K v A → Rational K v fun t => perm k (A t) :=
  fun ⟨S, c, a, h⟩ => ⟨_, c.image k, fun t => On.image (a t) k, fun g o =>
    let ⟨_, x, i⟩ := h (k⁻¹ * g) fun V => (on_image_perm (g := k)).1 (by simpa [perm_mul, k.image_compl] using o V)
    ⟨_, K.perm_mem k x, by simpa using i.copy k⟩⟩

theorem of_map {w : Label Ω T'} {f : T' → T} {m} : Rational K (w.map f m) A → Rational K w fun t => A (f t) :=
  fun ⟨S, c, a, h⟩ => ⟨S, c, fun _ => a _, fun g o => by
    specialize h g; rw [Label.image_map] at h
    exact (h o.map).imp fun X k => ⟨k.1, k.2.of_map fun t V => ⟨S, a t, o V⟩⟩⟩

variable [MeasurableSpace.CountablyGenerated T] (h : Rational K v A)
include h

protected theorem image (σ : SitedFieldEmbedding Ω Ω') : Rational (K.image σ) (v.image σ.toEmb) fun t => σ (A t) := by
  obtain ⟨g, U, X, -, o, a, -, x, i⟩ := h.exists_copy (⊥ : Ω.Sub Unit)
  simpa [Label.image_perm] using (of_hasIntegral (K := K.image σ) (o.emb σ) (fun t => σ.on (a t)) (i.image σ) ⟨X, x, rfl⟩).copy g⁻¹

theorem event (p : K.HasPackings) (s : ℝ) : K (v {t | s < rk (A t)}) :=
  let ⟨g, _, _, c, o, a, _, x, i⟩ := h.exists_copy (⊥ : Ω.Sub Unit); (K.perm_iff g).1 (i.event_mem p x c o a s)

theorem condition {O : Set T} {δ ε : ℝ} (m : MeasurableSet O) (k : K (v O)) (n : v.law O ≠ 0) (near : ∀ t ∈ O, dist (A t) X ≤ δ) (l : δ < ε) :
    ∃ D, K D ∧ dist X D < ε := by
  obtain ⟨g, U, Y, -, o, -, x, y, i⟩ := h.exists_copy X
  refine K.cancel (E := v.image (perm g) O) (.symm ⟨U, o O, x⟩) (K.inf y (K.pow (K.perm_mem g k)))
    ((i.dist_inf_event (Label.hasIntegral_on o x) m).trans_lt ((Real.le_norm_self _).trans_lt
      ((norm_setIntegral_le_of_norm_le_const (C := δ) (by simp) (by simpa using near)).trans_lt ?_)))
  rw [Label.rk_eq _ m]; exact mul_lt_mul_of_pos_right l (ENNReal.toReal_pos n (by simp))

end Rational
end

def SubField.IsRoots (K : SubField Ω) (R : Set (Ω.Sub ι)) : Prop :=
  ∃ (p : FullSupportLabelSampler Ω) (A : p.T → Ω.Sub ι), Continuous A ∧ (∀ t t', rk (A t) = rk (A t')) ∧ Rational K p.label A ∧ range A = R

theorem SubField.IsRoots.mono {R : Set (Ω.Sub ι)} (l : K ≤ N) : K.IsRoots R → N.IsRoots R := fun ⟨p, A, c, r, h, e⟩ => ⟨p, A, c, r, h.mono l, e⟩
theorem SubField.IsRoots.isCompact {R : Set (Ω.Sub ι)} : K.IsRoots R → IsCompact R := fun ⟨_, _, c, _, _, e⟩ => e ▸ isCompact_range c

variable [Complete Ω]

theorem SubField.IsRoots.image {R : Set (Ω.Sub ι)} (σ : SitedFieldEmbedding Ω Ω') : K.IsRoots R → (K.image σ).IsRoots ((σ ·) '' R) :=
  fun ⟨p, A, c, r, h, e⟩ => ⟨⟨p.label.image σ.toEmb, p.full⟩, fun t => σ (A t), σ.continuous.comp c, by simpa, h.image σ, e ▸ range_comp _ A⟩

theorem root_of_root (pack : (⊤ : SubField L).HasPackings) (σ : SitedFieldEmbedding L Ω) (τ : SitedFieldEmbedding L Ω') {P B : L.Sub ι} {p : FullSupportLabelSampler Ω} {q : FullSupportLabelSampler Ω'} {A A'}
    (h : p.label.HasIntegral A (σ P)) (h' : q.label.HasIntegral A' (τ P)) (n : S.Countable) (o : p.label.In (On S)) (o' : q.label.In (On S))
    (a : ∀ t, On Sᶜ (A t)) (a' : ∀ t, On Sᶜ (A' t)) (c : Continuous A) (c' : Continuous A') (r : ∀ t, rk (A' t) = rk B) :
    σ B ∈ range A → τ B ∈ range A' := by
  rintro ⟨t, e⟩
  have b := σ.on_iff.1 (e ▸ a t); have := q.label.nonempty
  obtain ⟨t', -, max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (f := fun t => rk (τ B ⊓ A' t)) (by fun_prop)
  obtain ⟨E, u, u'⟩ := Label.exists_event pack σ τ (σ.map_inf B P ▸ (Label.hasIntegral_on o (σ.on b)).inf h)
    (τ.map_inf B P ▸ (Label.hasIntegral_on o' (τ.on b)).inf h') n o o' (fun t => (On _).inf (σ.on b) (a t)) (fun t => (On _).inf (τ.on b) (a' t))
    (rk (τ B ⊓ A' t'))
  rw [eq_empty_of_forall_notMem (s := {t | rk (τ B ⊓ A' t') < rk (τ B ⊓ A' t)}) fun t => (isMaxOn_univ_iff.1 max t).not_gt] at u'
  obtain rfl : E = ⊥ := τ.eq_iff.1 (by simpa using u')
  have op : IsOpen {t | rk (τ B ⊓ A' t') < rk (σ B ⊓ A t)} := isOpen_lt continuous_const (by fun_prop)
  rw [σ.map_bot, eq_comm, Label.eq_bot_iff _ op.measurableSet, op.measure_eq_zero_iff p.label.law] at u
  have l : rk B ≤ rk (τ B ⊓ A' t') := by simpa [e] using eq_empty_iff_forall_notMem.1 u t
  exact ⟨t', (eq_of_le_of_rk_le inf_le_right ((r t').trans_le l)).symm.trans (eq_of_le_of_rk_le inf_le_left (by simpa))⟩

theorem SubField.IsRoots.apply_mem {R : Set (Ω.Sub ι)} {B} (h : K.IsRoots R) (pack : K.HasPackings) (l : K ≤ N) (σ : PartialFieldEmb N Ω)
    (f : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) (m : B ∈ R) (b : N B) : σ B ∈ R := by
  obtain ⟨p, A, c, r, h, rfl⟩ := h
  obtain ⟨g, U, P, n, o, a, -, x, i⟩ := h.exists_copy B
  let q : FullSupportLabelSampler Ω := ⟨p.label.image (perm g), p.full⟩
  simpa [b] using root_of_root (.of_image N.incl (pack.mono (l.trans N.range_incl.ge))) N.incl σ.toSitedFieldEmbedding (P := N.toLin P) (B := N.toLin B) (p := q) (q := q)
    (by simpa [l x]) (by simpa [l x, f _ _ x]) n o o a a c c (let ⟨t, e⟩ := m; fun _ => by rw [N.toLin.rk_eq b, ← e, r]) (by simpa [b] using m)

theorem FullSupportLabelSampler.exists_point (p : FullSupportLabelSampler Ω) (pack : K.HasPackings) (l : K ≤ N) (σ : PartialFieldEmb N Ω)
    (f : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → σ X = X) (t₀ : p.T) : ∃ t, ∀ {ι : Type} [Finite ι] {A : p.T → Ω.Sub ι},
      Continuous A → (∀ t t', rk (A t) = rk (A t')) → Rational K p.label A → N (A t₀) → σ (A t₀) = A t := by
  have := p.label.nonempty
  refine (exists_common (fun A B => Continuous A ∧ (∀ t t', rk (A t) = rk (A t')) ∧ Rational K p.label A ∧ N (A t₀) ∧ σ (A t₀) = B) ?_ ?_).imp
    fun t e _ _ _ c r h n => (e ⟨c, r, h, n, rfl⟩).symm
  · rintro _ _ _ _ _ _ _ _ ⟨c, r, h, n, rfl⟩ ⟨c', r', h', n', rfl⟩
    exact ⟨by fun_prop, fun t t' => by simp [r t t', r' t t'], h.prod h', N.prod n n', σ.map_prod n n'⟩
  · rintro _ _ A _ ⟨c, r, h, n, rfl⟩
    exact ⟨c, SubField.IsRoots.apply_mem ⟨p, A, c, r, h, rfl⟩ pack l σ f ⟨t₀, rfl⟩ n⟩

end GaussianFoundations.Galois
