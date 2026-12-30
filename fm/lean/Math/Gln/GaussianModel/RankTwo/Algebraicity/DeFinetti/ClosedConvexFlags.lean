import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Flags
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Set Lin.Sub Filter Topology Equiv MeasureTheory

variable {F L Ω M : Lin} [Tensor F] [Tensor L] [Tensor Ω] [Tensor M] {α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {S : Set Site}

def piFlag (y : α → GaussianFoundations.Flag (L.Sub ι)) : GaussianFoundations.Flag (L.Sub (α × ι)) :=
  have := Fintype.ofFinite α
  have e s : (∑ a, (y a).law).real s = ∑ a, (y a).law.real s := by simp [Measure.real, ENNReal.toReal_sum]
  ⟨fun t => .pi (y · t), fun _ _ l => Lin.Sub.pi_mono fun a => (y a).antitone l, ∑ a, (y a).law, inferInstance, by simp [e], by simp [e],
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_finsetSum_measure.2 fun a _ => (y a).integrable_sq)⟩

@[simp] theorem piFlag_apply (y : α → GaussianFoundations.Flag (L.Sub ι)) (t) : piFlag y t = .pi (y · t) := rfl

theorem piFlag_img (φ : Emb L M) (y : α → GaussianFoundations.Flag (L.Sub ι)) : (piFlag fun a => img φ (y a)) = img φ (piFlag y) := GaussianFoundations.Flag.ext (by simp)

@[fun_prop] theorem continuous_piFlag : Continuous (piFlag (L := L) (α := α) (ι := ι)) := by
  have := Fintype.ofFinite α
  refine (LipschitzWith.of_dist_le' (K := Fintype.card α) fun y z => ?_).continuous
  rw [(integrates_dist ..).unique (.sum .univ fun a => integrates_dist (y a) (z a)) (by simp)]
  simpa using Finset.sum_le_sum (s := .univ) fun a _ => dist_le_pi_dist y z a

@[fun_prop] theorem continuous_img (φ : Emb L M) : Continuous (img (ι := ι) φ) := (Isometry.of_dist_eq (Map.isEmb_ofEmb φ).dist).continuous

@[fun_prop] theorem continuous_meanOn_left (Z : L.Sub ι) : Continuous fun y : GaussianFoundations.Flag _ => y.meanOn Z :=
  (LipschitzWith.of_le_add fun y z => (integrates_meanOn y Z).le ((integrates_meanOn z Z).add (integrates_dist y z)) fun t => by
    linarith [le_of_abs_le ((abs_rk_sub_le (y t ⊓ Z) (z t ⊓ Z)).trans (dist_inf_inf ..)), dist_self Z]).continuous

theorem exists_sites {β : Type} [Countable β] (x : β → GaussianFoundations.Flag (L.Sub ι)) : ∃ S : Set Site, S.Countable ∧ ∀ a t, On S (x a t) := by
  choose S _ c o using fun a => Shadow.exists_countable fun t => on_univ (x a t)
  exact ⟨_, countable_iUnion c, fun a t => On.mono (o a t) (subset_iUnion S a)⟩

variable (j : SitedFieldEmbedding F Ω) (i : SitedFieldEmbedding F M) in
def Below (y : GaussianFoundations.Flag (Ω.Sub ι)) (x : GaussianFoundations.Flag (M.Sub ι)) : Prop := ∀ Z, y.meanOn (j Z) ≤ x.meanOn (i Z)

variable {j : SitedFieldEmbedding F Ω} {i : SitedFieldEmbedding F M}

theorem Below.perm {y : GaussianFoundations.Flag (Ω.Sub ι)} {x} (h : Below j i y x) (g) : Below j i (img (perm g) y) (img (perm g) x) := fun Z => by
  have := h (GaussianFoundations.perm g⁻¹ Z)
  rw [← (Map.isEmb_ofEmb (GaussianFoundations.perm g)).meanOn y, ← (Map.isEmb_ofEmb (GaussianFoundations.perm g)).meanOn x] at this
  simpa using this

variable [Complete L] [Complete Ω] [Complete M] {P : Spins}

theorem add_le_comap {f : Mat ι κ} {y z : GaussianFoundations.Flag (L.Sub ι)} {y' z' : GaussianFoundations.Flag (L.Sub κ)} (h : ∀ t, y t ≤ (y' t).comap f)
    (k : ∀ t, z t ≤ (z' t).comap f) (t) : (y + z) t ≤ ((y' + z') t).comap f :=
  map_le_iff.1 <| le_glb fun a => map_le_iff.2 <| (glb_le _ a).trans <|
    sup_le ((h _).trans (Lin.Sub.comap_mono _ le_sup_left)) ((k _).trans (Lin.Sub.comap_mono _ le_sup_right))

theorem mid_le_comap {f : Mat ι κ} {y z : GaussianFoundations.Flag (L.Sub ι)} {y' z' : GaussianFoundations.Flag (L.Sub κ)} (h : ∀ t, y t ≤ (y' t).comap f)
    (k : ∀ t, z t ≤ (z' t).comap f) (t) : mid y z t ≤ (mid y' z' t).comap f := by
  rw [mid, mid, Flag.smul_apply _ (by simp), Flag.smul_apply _ (by simp)]; exact add_le_comap h k _

@[fun_prop] theorem continuous_copySum (d) : Continuous fun x : RankOneConstantFlag L => copySum P x d := by
  induction d with
  | zero => exact continuous_const
  | succ d ih => exact ih.add (continuous_img _)

theorem copySum_mid {x y : RankOneConstantFlag L} (a : ∀ t, On (P.sites {0}) (x t)) (b : ∀ t, On (P.sites {0}) (y t)) (d) :
    copySum P (mid x y) d = mid (copySum P x d) (copySum P y d) := by
  induction d with
  | zero => simp [copySum]
  | succ d ih =>
    rw [copySum, ih, img, (Map.isEmb_ofEmb _).map_mid]
    exact ((factors_on (P.disjoint_sites (by simp))).mid_add (on_copySum a d) (fun t => P.on_copy (a t) d) (on_copySum b d) fun t => P.on_copy (b t) d).symm

theorem exists_perm_copySum (P P' : Spins) (g : Perm Site) : ∃ k : Perm Site, ∀ {L : Lin} [Tensor L] [Complete L] {x : RankOneConstantFlag L} (d),
    (∀ t, On (P.sites {0}) (x t)) → (∀ t, On (P'.sites {0}) (perm g (x t))) → copySum P' (img (perm g) x) d = img (perm k) (copySum P x d) := by
  let S := P.sites {0} ∩ g ⁻¹' P'.sites {0}
  have : Countable S := (P.countable_sites _).mono inter_subset_left
  have inj (P : Spins) {m n s t} : s ∈ P.sites {0} → t ∈ P.sites {0} → P.move (swap 0 m) s = P.move (swap 0 n) t → m = n ∧ s = t := by
    simp only [P.mem_sites]; rintro ⟨_, rfl, p, rfl⟩ ⟨_, rfl, q, rfl⟩; simp
  let f (p : ℕ × S) := P.move (swap 0 p.1) p.2
  have hf : f.Injective := fun p q e => (inj P p.2.2.1 q.2.2.1 e).elim fun a b => Prod.ext a (Subtype.ext b)
  obtain ⟨k, e⟩ := Site.exists_extend (countable_range f) (f := f.extend (fun p => P'.move (swap 0 p.1) (g p.2)) id) <| by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ e
    rw [hf.extend_apply, hf.extend_apply] at e
    obtain ⟨a, b⟩ := inj P' p.2.2.2 q.2.2.2 e
    simp only [f, a, g.injective b]
  refine ⟨k, fun d o o' => ?_⟩
  induction d with
  | zero => simp [copySum]
  | succ d ih =>
    rw [copySum, copySum, img_add, ih]; congr 1; ext1 t
    simp only [Flag.map_apply, Map.ofEmb_apply, ← perm_mul]
    exact On.congr (On.inter (o t) (on_perm.1 (o' t))) fun s m => ((e _ ⟨(d, ⟨s, m⟩), rfl⟩).trans (hf.extend_apply ..)).symm

variable (j i) in
def Passes (Y : α → Ω.Sub Unit) (x : α → RankOneConstantFlag M) : Prop := ∀ P : Spins, (∀ a, On (P.sites {0}) (Y a)) → (∀ a t, On (P.sites {0}) (x a t)) →
  ∀ d, Below j i (piFlag fun a => copySum P (ind (Y a)) d) (piFlag fun a => copySum P (x a) d)

variable {Y : α → Ω.Sub Unit} {x y : α → RankOneConstantFlag M}

omit [Complete Ω] [Complete M] in
theorem exists_spins_on {β : Type} [Countable β] (Y : α → Ω.Sub Unit) (x : β → α → RankOneConstantFlag M) :
    ∃ P : Spins, (∀ a, On (P.sites {0}) (Y a)) ∧ ∀ b a t, On (P.sites {0}) (x b a t) := by
  obtain ⟨S, s, o⟩ := HasLim.exists_on Y
  obtain ⟨T, t, o'⟩ := exists_sites x.uncurry
  obtain ⟨P, e, -⟩ := exists_spins (s.union t) countable_empty
  exact ⟨P, fun a => e ▸ On.inl (o a), fun b a t => e ▸ On.inr (o' (b, a) t)⟩

namespace Passes

theorem of_spins (o : ∀ a, On (P.sites {0}) (Y a)) (o' : ∀ a t, On (P.sites {0}) (x a t))
    (h : ∀ d, Below j i (piFlag fun a => copySum P (ind (Y a)) d) (piFlag fun a => copySum P (x a) d)) (g) :
    Passes j i (perm g <| Y ·) (img (perm g) <| x ·) := fun P' p p' d => by
  obtain ⟨k, e⟩ := exists_perm_copySum P P' g
  have q a := e d ((isLat_class _).ind (o a)) fun t => by rw [ind_apply]; split_ifs <;> simp only [p a, Lax.map_top, Lax.map_bot, Class.top, Class.bot]
  simp only [img, map_ind, Map.ofEmb_apply] at q
  simpa only [q, e d (o' _) (p' _), piFlag_img] using (h d).perm k

theorem intro (o : ∀ a, On (P.sites {0}) (Y a)) (o' : ∀ a t, On (P.sites {0}) (x a t))
    (h : ∀ d, Below j i (piFlag fun a => copySum P (ind (Y a)) d) (piFlag fun a => copySum P (x a) d)) : Passes j i Y x := by
  convert of_spins o o' h 1 using 2; exacts [by simp, GaussianFoundations.Flag.ext (by simp)]

protected theorem perm (h : Passes j i Y x) (g) : Passes j i (perm g <| Y ·) (img (perm g) <| x ·) :=
  let ⟨P, o, o'⟩ := exists_spins_on Y ![x]; of_spins o (o' 0) (h P o (o' 0)) g

protected theorem mid (h : Passes j i Y x) (k : Passes j i Y y) : Passes j i Y fun a => mid (x a) (y a) := by
  obtain ⟨P, o, o'⟩ := exists_spins_on Y ![x, y]
  refine intro o (fun a => In.mid (o' 0 a) (o' 1 a) (isLat_class _) (On.closed _ _)) fun d Z => ?_
  have := le_pair_mid (ind (i Z)) (piFlag fun a => copySum P (x a) d) (piFlag fun a => copySum P (y a) d)
  simp only [pair_ind] at this
  refine le_trans (by linarith [h P o (o' 0) d Z, k P o (o' 1) d Z]) (this.trans (meanOn_mono (fun t v m => Lin.Sub.mem_pi.2 fun a => ?_) _))
  dsimp only; rw [copySum_mid (x := x a) (y := y a) (o' 0 a) (o' 1 a)]
  have l (z : α → RankOneConstantFlag M) t : piFlag z t ≤ (z a t).comap (.pull (a, ·)) := fun v m => by simpa using Lin.Sub.mem_pi.1 m a
  simpa using mid_le_comap (l _) (l _) t m

end Passes

theorem isClosed_passes (Y : α → Ω.Sub Unit) : IsClosed {x | Passes j i Y x} := IsSeqClosed.isClosed fun x y h t => by
  obtain ⟨P, o, o'⟩ := exists_spins_on Y x
  exact .intro o (fun a => (isClosed_in (On.closed _ _)).mem_of_tendsto (t.apply_nhds a) (.of_forall (o' · a))) fun d Z =>
    ge_of_tendsto' ((Continuous.tendsto (f := fun x : α → RankOneConstantFlag M => (piFlag fun a => copySum P (x a) d).meanOn (i Z)) (by fun_prop) _).comp t)
      fun n => h n P o (o' n) d Z

end RankTwoForms.Algebraicity₂.DeFinettiTheory
