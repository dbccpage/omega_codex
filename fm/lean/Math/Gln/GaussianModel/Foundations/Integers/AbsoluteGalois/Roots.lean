import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Descent
import Gln.GaussianModel.Foundations.Galois.Closure

noncomputable section
namespace GaussianFoundations.Integers.Absolute
open Filter Galois Set Twist
variable {M Ω Ω' : Lin} [Tensor M] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {K F : SubField M} {S : Set Site} {P B : M.Sub ι}
  {R R' : Set (M.Sub ι)} {α : Type*} {l : Filter α} [CountableInterFilter l]

def andThen {N : SubField Ω} (σ : PartialFieldEmb F Ω) (τ : PartialFieldEmb N Ω') : PartialFieldEmb (into σ N) Ω' :=
  τ.comp (σ.restrict fun _ _ _ h => h.1) fun _ _ _ h => h.2

@[simp] theorem andThen_apply {N : SubField Ω} (σ : PartialFieldEmb F Ω) (τ : PartialFieldEmb N Ω') : andThen σ τ B = τ (σ B) := rfl

variable (l) in
def eventual (F : α → SubField M) : SubField M where
  Mem X := ∀ᶠ a in l, F a X
  top := by simp
  inf h k := (h.and k).mono fun a h => (F a).inf h.1 h.2
  map h := h.mono fun a => (F a).map
  comap h := h.mono fun a => (F a).comap
  perm_mem g _ h := h.mono fun a => (F a).perm_mem g
  closed _ _ := IsSeqClosed.isClosed fun _ _ m t => (eventually_countable_forall.2 m).mono fun a m => (F a).closed.of_tendsto t (.of_forall m)

theorem eventually_forall_mem {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T] {F : α → SubField M} {A : T → M.Sub ι}
    (c : Continuous A) (h : ∀ t, ∀ᶠ a in l, F a (A t)) : ∀ᶠ a in l, ∀ t, F a (A t) :=
  let ⟨_, n, d⟩ := TopologicalSpace.exists_countable_dense T
  ((eventually_countable_ball n).2 fun t _ => h t).mono fun a m => d.induction m (((F a).closed ι).preimage c)

variable [Complete M] [Complete Ω]

theorem eventually_presents (h : Presents P S R) (F : α → SubField M) (m : ∀ (κ : Type) [Finite κ] (X : M.Sub κ), ∀ᶠ a in l, F a X) :
    ∀ᶠ a in l, ∀ σ : PartialFieldEmb (F a) Ω, Presents (σ P) S ((σ ·) '' R) := by
  obtain ⟨p, A, c, r, o, off, int, rfl⟩ := h
  filter_upwards [eventually_in p.label F fun _ => m _ _, eventually_forall_mem c fun _ => m _ _, m _ P] with a u x y σ
  have h := Label.hasIntegral_of_continuous (u := carry p.label (F a).toLin u) ((F a).toLin.continuous x c)
    (fun V => (F a).toLin.on (u V) (o V)) fun t => (F a).toLin.on (x t) (off t)
  have e := (h.image (F a).incl).eq
  rw [show (carry p.label (F a).toLin u).image (F a).incl.toEmb = p.label from Label.ext fun V _ => (F a).incl_toLin (u V)] at e
  simp only [(F a).incl_toLin (x _), int.eq] at e
  refine ⟨⟨(carry p.label (F a).toLin u).image σ.toSitedFieldEmbedding.toEmb, p.full⟩, fun t => σ (A t), σ.continuous x c, by simp [x, y, r],
    fun V => σ.toSitedFieldEmbedding.on ((F a).toLin.on (u V) (o V)), fun t => σ.on (x t) (off t), ?_, range_comp _ A⟩
  simpa [← e, x] using h.image σ.toSitedFieldEmbedding

theorem presents_image (σ : SitedFieldEmbedding M Ω) : Presents P S R → Presents (σ P) S ((σ ·) '' R) := fun ⟨p, A, c, r, o, a, i, e⟩ =>
  ⟨⟨p.label.image σ.toEmb, p.full⟩, fun t => σ (A t), σ.continuous.comp c, by simpa, o.emb σ, fun t => σ.on (a t), i.image σ, e ▸ range_comp _ A⟩

theorem root_mem (pack : F.HasPackings) (σ : PartialFieldEmb F M) (n : S.Countable) (p : F P) (b : F B) (h : Presents P S R) (k : Presents (σ P) S R')
    (m : B ∈ R) : σ B ∈ R' := by
  obtain ⟨q, A, c, r, o, a, i, rfl⟩ := h
  obtain ⟨q', A', c', r', o', a', i', rfl⟩ := k
  simpa [b] using root_of_root (.of_image F.incl (pack.mono F.range_incl.ge)) F.incl σ.toSitedFieldEmbedding (P := F.toLin P) (B := F.toLin B) (p := q) (q := q')
    (by simpa [p]) (by simpa [p]) n o o' a a' c c' (m.elim fun t e _ => by rw [F.toLin.rk_eq b, ← e, r, r', σ.rk_eq p]) (by simpa [b] using m)

theorem root_algebraic (cl : IsClosure K F) (pack : K.HasPackings) (p : K P) (h : Presents P S R) (m : B ∈ R) : F B := by
  obtain ⟨q, A, c, r, o, a, i, rfl⟩ := h
  obtain ⟨t, rfl⟩ := m
  exact cl.le (isGaloisExt_of_roots (.id M) pack (fun _ : Unit => A) fun _ => ⟨q, A, c, by simp [r], .of_hasIntegral o a i p, rfl⟩)
    (SubField.sup_right (SubField.mem_iSup () (SubField.mem_iSup t (SubField.single_self _))))

end GaussianFoundations.Integers.Absolute
