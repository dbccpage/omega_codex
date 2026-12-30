import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Equiv Set

variable {K L Ω Ω' : Lin} {ι : Type} [Finite ι] {u : Site ↪ Site} {R S : Set Site}

set_option linter.unusedVariables false in
def Hide (u : Site ↪ Site) (Ω : Lin) : Lin := Ω

section
variable [Sited K] [Sited L] [Sited Ω] [Sited Ω']

instance : Sited (Hide u Ω) := show Sited Ω from
  ⟨fun g => perm (Perm.viaEmbeddingHom u g), by simp, by simp [perm_mul], fun X => by
    obtain ⟨S, c, o⟩ := exists_on X
    refine ⟨_, c.preimage u.injective, fun g f => On.fixed o fun t m => ?_⟩
    obtain ⟨s, rfl⟩ | n := em (t ∈ range u)
    exacts [(g.viaEmbedding_apply u s).trans (congrArg u (f s m)), g.viaEmbedding_apply_of_notMem u t n]⟩

instance [Complete Ω] : Complete (Hide u Ω) := ‹Complete Ω›

namespace Hide

def out : Emb (Hide u Ω) Ω := Emb.id Ω

@[simp] theorem out_perm (g) (X : (Hide u Ω).Sub ι) : out (perm g X) = perm (g.viaEmbedding u) (out X) := rfl

def lift (a : Emb L Ω) (h : ∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), a (perm g X) = perm (g.viaEmbedding u) (a X)) : SitedFieldEmbedding L (Hide u Ω) := ⟨a, h⟩

@[simp] theorem out_lift (a : Emb L Ω) (h) (X : L.Sub ι) : out (lift (u := u) a @h X) = a X := rfl

attribute [irreducible] Hide

def map (σ : SitedFieldEmbedding Ω Ω') : SitedFieldEmbedding (Hide u Ω) (Hide u Ω') := lift (σ.toEmb.comp out) (by simp)

@[simp] theorem out_map (σ : SitedFieldEmbedding Ω Ω') (X : (Hide u Ω).Sub ι) : out (map σ X) = σ (out X) := out_lift ..

variable (u Ω) in
def scalar : SitedFieldEmbedding Ω (Hide u Ω) := lift (exists_shift Ω u.injective).choose fun g X =>
  have h := (exists_shift Ω u.injective).choose_spec
  (h.comp (isShift_perm g)).congr ((isShift_perm _).comp h) (on_univ X) (by simp [Perm.viaEmbedding_apply])

theorem out_scalar {X : Ω.Sub ι} {g : Perm Site} (o : On S X) (h : ∀ t ∈ S, g t = u t) : out (scalar Ω u X) = perm g X :=
  (out_lift ..).trans ((exists_shift Ω u.injective).choose_spec.eq o h)

@[simp] theorem map_scalar (σ : SitedFieldEmbedding Ω Ω') (X : Ω.Sub ι) : map σ (scalar Ω u X) = scalar Ω' u (σ X) := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, h⟩ := Site.exists_extend c u.injective.injOn
  exact out.eq_iff.1 (by simp [out_scalar o h, out_scalar (σ.on o) h])

end Hide
open Hide

structure Acts (R : Set Site) (α : SitedFieldEmbedding L (Hide u Ω)) : Prop where
  disjoint : Disjoint R (range u)
  «on» {ι : Type} [Finite ι] {X : L.Sub ι} {S} : On S X → On (R ∪ u '' S) (out (α X))

theorem acts_scalar : Acts ∅ (scalar Ω u) := ⟨by simp, fun o => by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, h⟩ := Site.exists_extend c u.injective.injOn
  exact out_scalar o h ▸ On.inr (On.mono (On.image o g) ((image_congr h).trans_subset (image_mono l)))⟩

theorem Acts.map {α : SitedFieldEmbedding L (Hide u Ω)} (h : Acts R α) (σ : SitedFieldEmbedding Ω Ω') : Acts R ((map σ).comp α) := ⟨h.1, fun o => by simpa using h.on o⟩

def actingOn (R : Set Site) : SubField (Hide u Ω) := ⟨(On (R ∪ range u)).preimage out.toHom, (On.closed _).preimage out, fun g _ o =>
  On.mono (On.image (L := Ω) o (g.viaEmbedding u)) (image_subset_iff.2 fun t m => by
    obtain ⟨s, rfl⟩ | n := em (t ∈ range u)
    exacts [.inr ⟨_, (g.viaEmbedding_apply u s).symm⟩, by rwa [mem_preimage, g.viaEmbedding_apply_of_notMem u t n]])⟩

theorem Acts.mem {α : SitedFieldEmbedding L (Hide u Ω)} (h : Acts S α) (l : S ⊆ R) (X : L.Sub ι) : actingOn R (α X) :=
  On.mono (h.on (on_univ X)) (union_subset_union l (by simp))

theorem on_space (d : Disjoint R (range u)) {X : (Hide u Ω).Sub ι} (a : actingOn R X) (o : On ∅ X) : On R (out X) := by
  obtain ⟨T, l, c, a⟩ := On.exists_countable (show On _ (out X) from a)
  obtain ⟨g, k⟩ := Site.exists_disjoint (c.preimage u.injective) (c.preimage u.injective)
  refine On.of_copy (T := u '' (u ⁻¹' T)) (g := g.viaEmbedding u) (On.mono a fun t m => (l m).imp_right fun ⟨s, e⟩ => ⟨s, by simpa [e], e⟩)
    (fun t m => g.viaEmbedding_apply_of_notMem u t (disjoint_left.1 d m)) ?_ (by rw [← out_perm, On.fixed o (by simp)])
  simpa only [image_image, Perm.viaEmbedding_apply] using (disjoint_image_iff u.injective).2 k

structure ImitationPair (j : SitedFieldEmbedding K L) (d : SitedFieldEmbedding K Ω) where
  u : Site ↪ Site
  R : Bool → Set Site
  α : Bool → SitedFieldEmbedding L (Hide u Ω)
  acts (b) : Acts (R b) (α b)
  disjoint : Disjoint (R true) (R false)
  const {ι : Type} [Finite ι] (b) (X : K.Sub ι) : α b (j X) = scalar Ω u (d X)

theorem exists_imitationPair : ∃ R : Set Site, R.Countable ∧ R.Infinite ∧
    ∀ {K L Ω : Lin} [Sited K] [Sited L] [Sited Ω] {j : SitedFieldEmbedding K L} {d : SitedFieldEmbedding K Ω}, Imitation j d R → Nonempty (ImitationPair j d) := by
  obtain ⟨w⟩ : Nonempty (Site ⊕ Bool × ℕ ≃ Site) := Cardinal.eq.1 (by
    rw [← Cardinal.add_def]; exact Cardinal.add_eq_left (Cardinal.aleph0_le_mk _) (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)))
  let R b := range fun n : ℕ => w (.inr (b, n))
  let u : Site ↪ Site := .trans .inl w.toEmbedding
  have dis b : Disjoint (R b) (range u) := disjoint_range_iff.2 (by simp [u])
  have fix (g : Perm Site) x : g.viaEmbedding u (w (.inr x)) = w (.inr x) := g.viaEmbedding_apply_of_notMem u _ (by simp [u])
  let π b : Perm Site := w.permCongr (.sumCongr 1 (.prodCongr (swap true b) (.refl _)))
  have πu b s : π b (u s) = u s := by simp [π, u]
  have comm b (g : Perm Site) : π b * g.viaEmbedding u = g.viaEmbedding u * π b := Equiv.ext (w.surjective.forall.2 (Sum.rec
    (fun s => show (π b * _) (u s) = (_ * π b) (u s) by simp [Perm.viaEmbedding_apply, πu]) fun x => by simp [π, fix]))
  refine ⟨R true, countable_range _, infinite_range_of_injective fun _ _ => by simp, fun {K L Ω _ _ _ j d} e => ?_⟩
  have on {L : Lin} [Sited L] {ι : Type} [Finite ι] {X : L.Sub ι} {S} (o : On S X) : On (u '' S) (out (scalar L u X)) := by simpa using acts_scalar.on o
  have off {L : Lin} [Sited L] {ι : Type} [Finite ι] (X : L.Sub ι) : On (R true)ᶜ (out (scalar L u X)) := On.compl (on (on_univ X)) (by simpa using dis true)
  refine ⟨u, R, fun b => lift ((perm (π b)).comp (e.compEmb (out.comp (scalar L u).toEmb) fun _ _ => off)) fun g X => ?_, fun b => ⟨dis b, fun {_ _ X S} o => ?_⟩,
    disjoint_range_iff.2 (by simp), fun b X => out.eq_iff.1 ?_⟩
  · have := e.map_perm (g := g.viaEmbedding u) (off X) (forall_mem_range.2 fun _ => fix g _)
    change perm (π b) (e (out (scalar L u (perm g X)))) = perm _ (perm (π b) (e (out (scalar L u X))))
    simp [this, ← perm_mul, comm]
  · refine On.mono (On.image (e.on (off X) (on o)) (π b)) ?_
    rintro _ ⟨_, ⟨n, rfl⟩ | ⟨s, m, rfl⟩, rfl⟩
    exacts [.inl ⟨n, by simp [π]⟩, .inr ⟨s, m, (πu b s).symm⟩]
  · change perm (π b) (e (out (scalar L u (j X)))) = _
    rw [← map_scalar, out_map, e.const (off X), ← out_map, map_scalar]
    exact On.fixed (on (on_univ _)) (by simp [πu])

end

namespace ImitationPair
open Hide
variable [Tensor K] [Tensor L] [Sited Ω] [Tensor Ω'] {j : SitedFieldEmbedding K L} {d : SitedFieldEmbedding K Ω} (t : ImitationPair j d) (m : SitedFieldEmbedding Ω Ω')

def Member {ι : Type} [Finite ι] (A : (Hide t.u Ω').Sub ι) : Prop := (∃ X, scalar Ω' t.u X = A) ∨ ∃ b X, map m (t.α b X) = A

theorem isModule [Complete L] [Complete Ω'] (p : (⊤ : SubField K).HasPackings) : IsModule ((map m).comp ((scalar Ω t.u).comp d)) (t.Member m) := by
  refine ⟨?_, p, fun X => .inl ⟨_, (map_scalar ..).symm⟩⟩
  let F (a : Option Bool) : Extension K := a.elim ⟨Ω', m.comp d⟩ fun _ => ⟨L, j⟩
  let α : ∀ a, SitedFieldEmbedding (F a).Ω (Hide t.u Ω') := Option.rec (scalar Ω' t.u) fun b => (map m).comp (t.α b)
  have acts : ∀ a : Option Bool, Acts (a.elim ∅ t.R) (α a) := Option.rec acts_scalar fun b => (t.acts b).map m
  convert isCommutative_membersOf α fun a b n ι κ _ _ S X Y x y => ?_
  · ext A; exact (Option.exists (p := fun a => ∃ X, α a X = A)).symm
  have := rk_tens (On.indep ((acts a).on x) ((acts b).on y) (by
    simp only [disjoint_union_left, disjoint_union_right]
    refine ⟨⟨?_, (acts b).1.symm.mono_left (by simp)⟩, (acts a).1.mono_right (by simp), (disjoint_image_iff t.u.injective).2 disjoint_compl_right⟩
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all only [ne_eq, not_true] <;> simp [t.disjoint, t.disjoint.symm]))
  rw [← out.rk_eq]; simpa only [Lin.Sub.tens, Hom.map_inf, Lax.map_left, Lax.map_right, Emb.rk_eq] using this

end ImitationPair
end GaussianFoundations.Nullstellensatz.Imaginaries
