import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Set Function

variable {V : ℕ → Type} {K L N : Lin} [Sited K] [Sited L] [Sited N] {ι : Type} [Finite ι] {n : ℕ} {R S T : Set Site} {g : Perm Site}
  {u v : Site ↪ Site} {s t : Site}

namespace MatrixExtension

def shift (u : Site ↪ Site) : Emb K K := (exists_shift K u.injective).choose

theorem isShift (u : Site ↪ Site) : IsShift u (shift u : Emb K K) := (exists_shift K u.injective).choose_spec

theorem shift_eq (u : Site ↪ Site) {X : K.Sub ι} (o : On S X) : ∃ T ⊆ S, ∃ g : Perm Site, On T X ∧ (∀ s ∈ T, g s = u s) ∧ shift u X = perm g X :=
  let ⟨T, l, c, o⟩ := On.exists_countable o
  let ⟨g, e⟩ := Site.exists_extend c u.injective.injOn
  ⟨T, l, g, o, e, (isShift u).eq o e⟩

theorem on_shift (u : Site ↪ Site) {X : K.Sub ι} (o : On S X) : On (u '' S) (shift u X) := by
  obtain ⟨T, l, g, o, e, q⟩ := shift_eq u o
  exact q ▸ On.mono (On.image o g) ((image_congr e).le.trans (image_mono l))

@[simp] theorem map_shift (σ : SitedFieldEmbedding K L) (X : K.Sub ι) : σ (shift u X) = shift u (σ X) := by
  obtain ⟨T, -, g, o, e, q⟩ := shift_eq u (on_univ X)
  rw [q, σ.map_perm, (isShift u).eq (σ.on o) e]

theorem shift_perm {h : Perm Site} (e : ∀ s, u (g s) = h (u s)) (X : K.Sub ι) : shift u (perm g X) = perm h (shift u X) :=
  ((isShift u).comp (isShift_perm g)).congr ((isShift_perm h).comp (isShift u)) (on_univ X) fun s _ => e s

def halves : Site ⊕ Site ≃ Site := Classical.choice (Cardinal.eq.1 (by simp))

@[irreducible] def vis : Site ↪ Site := Embedding.inl.trans halves.toEmbedding

@[irreducible] def hid : Site ↪ Site := Embedding.inr.trans halves.toEmbedding

@[simp] theorem vis_apply_ne_hid_apply : vis s ≠ hid t := by simp [vis, hid]
@[simp] theorem hid_apply_ne_vis_apply : hid s ≠ vis t := vis_apply_ne_hid_apply.symm
theorem mem_range_vis_or_mem_range_hid (s) : (∃ t, vis t = s) ∨ ∃ t, hid t = s := by obtain ⟨t | t, rfl⟩ := halves.surjective s <;> simp [vis, hid]
@[simp] theorem via_self : g.viaEmbedding u (u s) = u (g s) := g.viaEmbedding_apply ..
theorem via_off (h : ¬∃ t, u t = s) : g.viaEmbedding u s = s := g.viaEmbedding_apply_of_notMem _ _ h
@[simp] theorem viaEmbedding_hid : g.viaEmbedding vis (hid s) = hid s := via_off (by simp)
@[simp] theorem viaEmbedding_hid_vis : g.viaEmbedding hid (vis s) = vis s := via_off (by simp)

theorem via_via : (g.viaEmbedding u).viaEmbedding v = g.viaEmbedding (u.trans v) := by
  ext s
  obtain ⟨s, rfl⟩ | h := em (∃ t, v t = s)
  · obtain ⟨s, rfl⟩ | h := em (∃ t, u t = s)
    · simpa using (via_self (u := u.trans v)).symm
    · rw [via_self, via_off h, via_off (by simpa using h)]
  · rw [via_off h, via_off (u := u.trans v) fun ⟨t, e⟩ => h ⟨_, e⟩]

theorem exists_hide (c : S.Countable) (c' : T.Countable) : ∃ k : Perm Site, (∀ s ∈ S, k s = s) ∧ vis ⁻¹' (k '' T) ⊆ vis ⁻¹' (S ∩ T) := by
  classical
  obtain ⟨p, d⟩ := Site.exists_disjoint c' (c.preimage hid.injective)
  have (s) (m : s ∈ T) : hid (p s) ∉ S := disjoint_right.1 d ⟨s, m, rfl⟩
  obtain ⟨k, e⟩ := Site.exists_extend (f := fun s => if s ∈ S then s else hid (p s)) (c.union c') fun a _ b _ => by
    have := (hid.injective.comp p.injective).eq_iff (a := a) (b := b); grind
  refine ⟨k, by grind, ?_⟩
  rintro s ⟨t, m, q⟩
  have := @vis_apply_ne_hid_apply s (p t); have := e t (.inr m); grind

variable (K) in
theorem «exists» : ∃ (N : Lin) (_ : Sited N) (a : Emb K N) (b : Emb N K), (∀ {ι : Type} [Finite ι] (X : K.Sub ι), b (a X) = X) ∧
    ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : N.Sub ι), b (perm g X) = perm (g.viaEmbedding vis) (b X) := by
  refine ⟨K, ⟨fun g => perm (Perm.viaEmbeddingHom vis g), by simp, by simp [← perm_mul], fun X => ?_⟩, Emb.id K, Emb.id K, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨S, c, o⟩ := exists_on X
  refine ⟨_, c.preimage vis.injective, fun g f => On.fixed o fun t m => ?_⟩
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := mem_range_vis_or_mem_range_hid t
  exacts [via_self.trans (congrArg _ (f s m)), viaEmbedding_hid]

end MatrixExtension

variable (K) in
def MatrixExtension : Lin := (MatrixExtension.exists K).choose

namespace MatrixExtension

instance : Sited (MatrixExtension K) := (MatrixExtension.exists K).choose_spec.choose
def up : Emb K (MatrixExtension K) := (MatrixExtension.exists K).choose_spec.choose_spec.choose
def down : Emb (MatrixExtension K) K := (MatrixExtension.exists K).choose_spec.choose_spec.choose_spec.choose

@[simp] theorem down_up (X : K.Sub ι) : down (up X) = X := (MatrixExtension.exists K).choose_spec.choose_spec.choose_spec.choose_spec.1 X
@[simp] theorem down_perm (g) (X : (MatrixExtension K).Sub ι) : down (perm g X) = perm (g.viaEmbedding vis) (down X) :=
  (MatrixExtension.exists K).choose_spec.choose_spec.choose_spec.choose_spec.2 g X
@[simp] theorem up_down (X : (MatrixExtension K).Sub ι) : up (down X) = X := down.eq_iff.1 (down_up _)
@[simp] theorem up_perm (g : Perm Site) (X : K.Sub ι) : up (perm (g.viaEmbedding vis) X) = perm g (up X) :=
  down.eq_iff.1 (by rw [down_perm, down_up, down_up])

instance [Complete K] : Complete (MatrixExtension K) :=
  ⟨(down (K := K)).isometry.isUniformInducing.completeSpace <| by rw [range_eq_univ.2 fun X => ⟨up X, down_up X⟩]; exact isComplete_univ⟩

theorem on_of_via {φ : Emb K N} {X : K.Sub ι} (h : ∀ g : Perm Site, φ (perm (g.viaEmbedding u) X) = perm g (φ X)) : On S X → On (u ⁻¹' S) (φ X) :=
  fun ⟨T, l, c, e⟩ => ⟨_, preimage_mono l, c.preimage u.injective, fun g f => by
    rw [← h, e]; intro s m
    obtain ⟨s, rfl⟩ | k := em (∃ t, u t = s)
    exacts [by simp [f s m], via_off k]⟩

theorem on_up {X : K.Sub ι} : On S X → On (vis ⁻¹' S) (up X) := on_of_via (up_perm · X)

theorem on_down {X : (MatrixExtension K).Sub ι} (o : On S X) : ∃ T : Set Site, T.Countable ∧ vis ⁻¹' T ⊆ S ∧ On T (down X) := by
  obtain ⟨S, l, c, o⟩ := On.exists_countable o
  obtain ⟨U, n, y⟩ := exists_on (down X)
  have n' := n.preimage vis.injective
  obtain ⟨g, f, d⟩ := Site.exists_move_off c n' (n'.mono (sdiff_subset (t := S))) disjoint_sdiff_right
  have z := On.image y (g.viaEmbedding vis)
  rw [← down_perm, On.fixed o f] at z
  refine ⟨_, n.mono inter_subset_left, ?_, On.inter y z⟩
  rintro s ⟨m, t, k, e⟩
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := mem_range_vis_or_mem_range_hid t
  · exact l (by_contra fun h => disjoint_left.1 d ⟨m, h⟩ ⟨t, k, by simpa using e⟩)
  · simp at e

theorem exists_dist_eq {X Y : (MatrixExtension K).Sub ι} (x : On S X) (y : On T Y) : ∃ Z, On (S ∩ T) Z ∧ dist X Z = dist X Y := by
  obtain ⟨A, c, l, x⟩ := on_down x
  obtain ⟨A', c', l', y⟩ := on_down y
  obtain ⟨k, f, h⟩ := exists_hide c c'
  refine ⟨_, On.mono (on_up (On.image y k)) (h.trans (inter_subset_inter l l')), ?_⟩
  rw [← down.dist_eq, down_up, ← On.fixed x f]; simp

variable (K) in
def scalar : SitedFieldEmbedding K (MatrixExtension K) := ⟨up.comp (shift vis), fun g X => by simp [shift_perm (g := g) (u := vis) (h := g.viaEmbedding vis)]⟩

theorem scalar_apply (X : K.Sub ι) : scalar K X = up (shift vis X) := rfl

def map (σ : SitedFieldEmbedding K L) : SitedFieldEmbedding (MatrixExtension K) (MatrixExtension L) := ⟨up.comp (σ.toEmb.comp down), by simp⟩

theorem map_apply (σ : SitedFieldEmbedding K L) (X : (MatrixExtension K).Sub ι) : map σ X = up (σ (down X)) := rfl
@[simp] theorem map_scalar (σ : SitedFieldEmbedding K L) (X : K.Sub ι) : map σ (scalar K X) = scalar L (σ X) := by simp [map_apply, scalar_apply]

def hiddenSitePerm (k : Perm Site) : SitedFieldEmbedding (MatrixExtension K) (MatrixExtension K) := ⟨up.comp ((perm (k.viaEmbedding hid)).comp down), fun g X => by
  have : k.viaEmbedding hid * g.viaEmbedding vis = g.viaEmbedding vis * k.viaEmbedding hid := by
    ext s; obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := mem_range_vis_or_mem_range_hid s <;> simp
  simp only [Emb.comp_apply, down_perm, ← perm_mul, this]; simp [perm_mul]⟩

theorem stir_eq_up_perm_down (k : Perm Site) (X : (MatrixExtension K).Sub ι) : hiddenSitePerm k X = up (perm (k.viaEmbedding hid) (down X)) := rfl
@[simp] theorem stir_scalar_eq_scalar (k : Perm Site) (X : K.Sub ι) : hiddenSitePerm k (scalar K X) = scalar K X := by
  rw [stir_eq_up_perm_down, scalar_apply, down_up, On.fixed (on_shift vis (on_univ X)) (by simp)]

variable (K) in
theorem exists_straighten (u : Site ↪ Site) : ∃ φ : Emb K (MatrixExtension K), (∀ {ι : Type} [Finite ι] (X : K.Sub ι), φ (shift u X) = scalar K X) ∧
    ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : K.Sub ι), φ (perm (g.viaEmbedding u) X) = perm g (φ X) := by
  obtain ⟨w, a, b⟩ : ∃ w : Site → Site, (∀ s, w (u s) = vis s) ∧ ∀ s, (¬∃ t, u t = s) → w s = hid s :=
    ⟨extend u vis hid, u.injective.extend_apply _ _, extend_apply' _ _⟩
  obtain ⟨w', rfl⟩ : ∃ w' : Site ↪ Site, w' = w := ⟨⟨w, fun s t => by
    obtain ⟨s, rfl⟩ | h := em (∃ r, u r = s) <;> obtain ⟨t, rfl⟩ | k := em (∃ r, u r = t) <;> simp [*]⟩, rfl⟩
  refine ⟨up.comp (shift w'), fun X => congrArg (up ·) (((isShift w').comp (isShift u)).congr (isShift vis) (on_univ X) fun s _ => a s),
    fun g X => (congrArg (up ·) (shift_perm (fun s => ?_) X)).trans (up_perm g _)⟩
  obtain ⟨s, rfl⟩ | h := em (∃ r, u r = s)
  · simp [a]
  · simp [via_off h, b s h]

variable (K) in
theorem exists_join : ∃ σ : SitedFieldEmbedding (MatrixExtension (MatrixExtension K)) (MatrixExtension K), σ.comp ((scalar _).comp (scalar K)) = scalar K := by
  obtain ⟨φ, a, b⟩ := exists_straighten K (vis.trans vis)
  refine ⟨⟨φ.comp (down.comp down), by simp [via_via, b]⟩, SitedFieldEmbedding.ext fun ι _ X => .trans ?_ (a X)⟩
  have := ((isShift vis).comp (isShift vis)).congr (isShift (vis.trans vis)) (on_univ X) fun _ _ => rfl
  rw [← this]
  change φ (down (down (up (shift vis (scalar K X))))) = _
  rw [← map_shift]; simp [scalar_apply]

open Classical in
def hidingSiteEmbedding (R : Set Site) : Site ↪ Site := ⟨fun s => if s ∈ R then hid s else vis s, fun s t => by dsimp only; split_ifs <;> simp⟩

open Classical in
theorem buryAt_apply : hidingSiteEmbedding R s = if s ∈ R then hid s else vis s := rfl

def toMatrixOnSites (R : Set Site) : Emb K (MatrixExtension K) := up.comp (shift (hidingSiteEmbedding R))

theorem bury_perm_comm (f : ∀ s ∈ R, g s = s) (X : K.Sub ι) : toMatrixOnSites R (perm g X) = perm g (toMatrixOnSites R X) :=
  (congrArg (up ·) (shift_perm (fun s => by
    by_cases m : s ∈ R
    · simp [buryAt_apply, m, f]
    · simp [buryAt_apply, m, show g s ∉ R from fun k => m (g.injective (f _ k) ▸ k)]) X)).trans (up_perm g _)

theorem bury_eq_scalar_of_on_compl {X : K.Sub ι} (o : On Rᶜ X) : toMatrixOnSites R X = scalar K X :=
  congrArg (up ·) ((isShift _).congr (isShift vis) o (by simp +contextual [buryAt_apply]))

theorem on_diff_bury {X : K.Sub ι} (o : On S X) : On (S \ R) (toMatrixOnSites R X) :=
  On.mono (on_up (on_shift _ o)) fun s ⟨t, m, e⟩ => by by_cases h : t ∈ R <;> simp_all [buryAt_apply]

theorem exists_bury_eq {X : (MatrixExtension K).Sub ι} (o : On Rᶜ X) (h : On (hid '' R ∪ range vis) (down X)) : ∃ Y, toMatrixOnSites R Y = X := by
  obtain ⟨T, -, l, o⟩ := on_down o
  refine ((isShift (hidingSiteEmbedding R)).exists_eq (On.mono (On.inter o h) ?_)).imp fun Y e => by simp [toMatrixOnSites, e]
  rintro _ ⟨m, ⟨s, k, rfl⟩ | ⟨s, rfl⟩⟩
  exacts [⟨s, by simp [buryAt_apply, k]⟩, ⟨s, by simp [buryAt_apply, show s ∉ R from l m]⟩]

theorem free_scalar {K : Lin} [Tensor K] (X : K.Sub ι) : Free (scalar K X) := by
  rintro κ _ Y ⟨S, x, y⟩
  obtain ⟨T, -, l, y⟩ := on_down y
  have := rk_tens (On.indep (on_shift vis ((SitedFieldEmbedding.on_iff _).1 x)) y (disjoint_left.2 (forall_mem_image.2 fun _ m k => l k m)))
  rw [← down.rk_eq]; simpa [Lin.Sub.tens, scalar_apply] using this

theorem eval_shift {φ : Emb K N} (h : ∀ {n} (g : Perm Site) (X : K.Sub (Fin n)), φ (perm (g.viaEmbedding u) X) = perm g (φ X)) (B : Family V K)
    (e : Term V n) : e.eval (fun n a => φ (B n a)) = φ ((e.shift u).eval B) := by induction e <;> simp [*]

theorem matrixTypes_eq : matrixTypes V K S = typeOver (scalar K) '' {B | ∀ n a, On S (B n a)} := by
  have key {u} (φ : Emb K (MatrixExtension K)) (s : Emb K K) (B : Family V K) (a : ∀ {n} (X : K.Sub (Fin n)), φ (s X) = scalar K X)
      (b : ∀ {n} (g : Perm Site) (X : K.Sub (Fin n)), φ (perm (g.viaEmbedding u) X) = perm g (φ X)) :
      typeOver (scalar K) (fun n a => φ (B n a)) = fun e => rk ((e.2.shift u).eval ((Family.ofEmb s).join B)) := by
    funext e; rw [← φ.rk_eq, ← eval_shift b, typeOver, Family.type]; congr 2; funext n x; cases x <;> simp [a]
  ext τ; constructor
  · rintro ⟨u, s, B, h, o, rfl⟩
    obtain ⟨φ, a, b⟩ := exists_straighten K u
    exact ⟨_, fun n x => On.mono (on_of_via (b · _) (o n x)) (by simp [preimage_image_eq _ u.injective]),
      key φ s B (fun X => h.congr (isShift u) (on_univ X) (by simp) ▸ a X) b⟩
  · rintro ⟨B, o, rfl⟩
    refine ⟨vis, _, fun n a => down (B n a), isShift _, fun n a => ?_, by simpa using key up (shift vis) (fun n a => down (B n a)) (fun _ => rfl) up_perm⟩
    obtain ⟨T, -, l, o⟩ := on_down (o n a)
    exact On.mono o fun s m => or_iff_not_imp_left.2 fun h => let ⟨t, e⟩ := not_not.1 h; ⟨t, l (by rwa [← e] at m), e⟩

def type (τ : TermValueList (SumIndex (ElementIndices K) V)) : TermValueList (SumIndex (ElementIndices K) V) := fun e => τ.rename (fun _ => Sum.map (shift vis ·) id) ⟨_, e.2.shift vis⟩

@[fun_prop] theorem continuous_type : Continuous (type (K := K) (V := V)) :=
  continuous_pi fun _ => (continuous_apply _).comp (TermValueList.continuous_rename _)

@[simp] theorem type_typeOver (j : SitedFieldEmbedding K L) (B : Family V L) : type (typeOver j B) = typeOver ((scalar L).comp j) fun n a => up (B n a) := by
  funext e
  rw [type, typeOver, Family.rename_type, Family.type, ← up.rk_eq, ← eval_shift up_perm, typeOver, Family.type]
  congr 2; funext n x; cases x <;> simp [scalar_apply]

end MatrixExtension
end GaussianFoundations.Nullstellensatz
