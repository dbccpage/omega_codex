import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.BoundedOperators

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Equiv DeFinettiTheory Filter Topology Curve
open scoped Pointwise Classical

namespace Curve

variable {B : Set Site} {I J : Finset (Curve B)} {c : Curve B}

theorem mem_sites (m : c ∈ I) (b) : c.emb b ∈ sites I := ⟨c, m, b, rfl⟩
theorem sites_mono (l : I ⊆ J) : sites I ⊆ sites J := fun _ ⟨c, m, e⟩ => ⟨c, l m, e⟩
@[simp] theorem sites_empty : sites (∅ : Finset (Curve B)) = ∅ := by simp [sites]
@[simp] theorem sites_union : sites (I ∪ J) = sites I ∪ sites J := by ext; simp [sites, or_and_right, exists_or]

@[simp] theorem sites_smul (g : Perm Site) : sites (g • I) = g '' sites I := by
  ext; simp [sites, Finset.mem_smul_finset, Equiv.eq_symm_apply]

theorem countable_sites (c : B.Countable) (I : Finset (Curve B)) : (sites I).Countable :=
  have := c.to_subtype
  (Set.countable_range fun p : I × B => p.1.1.emb p.2).mono fun _ ⟨c, m, b, e⟩ => Set.mem_range.2 ⟨(⟨c, m⟩, b), e⟩

theorem Apart.mono (h : Apart J) (l : I ⊆ J) : Apart I := fun c m d n => h c (l m) d (l n)

theorem Apart.subset (h : Apart J) (l : I ⊆ J) : sites I ⊆ (sites (J \ I))ᶜ := fun _ ⟨c, m, a, e⟩ ⟨d, n, b, f⟩ =>
  (Finset.mem_sdiff.1 n).2 (h c (l m) d (Finset.mem_sdiff.1 n).1 a b (e.trans f.symm) ▸ m)

theorem smul_eq {g : Perm Site} (f : ∀ s ∈ sites I, g s = s) : g • I = I :=
  (Finset.image_congr (f := (g • ·)) (g := id) (s := I) fun _ m => Curve.ext (DFunLike.ext _ _ fun b => f _ (mem_sites m b)) rfl).trans I.image_id

end Curve

namespace Tests

variable {K : Lin} [Tensor K] (𝒯 : Tests K) {I J : Finset (Curve 𝒯.B)} {P Q : K.Sub Unit} {U : Set Site} {g k π : Perm Site}

def key (c : Curve 𝒯.B) : Site := c.emb ⟨_, 𝒯.nonempty.choose_spec⟩

def share (I : Finset (Curve 𝒯.B)) (P : K.Sub Unit) : ℝ := 𝒯.ν I P / 𝒯.ν I (I.inf 𝒯.V)

theorem perm_V (g) (I : Finset (Curve 𝒯.B)) : perm g (I.inf 𝒯.V) = (g • I).inf 𝒯.V := by simp [Finset.smul_finset_def, Function.comp_def, V_smul]

theorem on_V (I : Finset (Curve 𝒯.B)) : On (sites I) (I.inf 𝒯.V) := (on_iff (countable_sites 𝒯.countable I)).2 fun _ f => by rw [perm_V, smul_eq f]

theorem V_sdiff (l : I ⊆ J) (p : P ≤ I.inf 𝒯.V) : P ⊓ J.inf 𝒯.V = P ⊓ (J \ I).inf 𝒯.V := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset l, Finset.inf_union, ← inf_assoc, inf_eq_left.2 p]

variable {𝒯}

namespace Pair

variable (h : 𝒯.Pair I P Q)
include h

theorem left : 𝒯.Mem I P := 𝒯.parts h _ (by simp)
theorem right : 𝒯.Mem I Q := 𝒯.parts h _ (by simp)
theorem inf : 𝒯.Mem I (P ⊓ Q) := 𝒯.parts h _ (by simp)
theorem sup : 𝒯.Mem I (P ⊔ Q) := 𝒯.parts h _ (by simp)

theorem share_copy (g : Perm Site) : 𝒯.share (g • I) (perm g P) = 𝒯.share I P := by
  rw [share, ← perm_V, (𝒯.copy g h).2, (𝒯.copy g (𝒯.frames (𝒯.apart h))).2, share]

theorem extend (l : I ⊆ J) (a : Apart J) (p : On (sites (J \ I))ᶜ P) (q : On (sites (J \ I))ᶜ Q) :
    𝒯.Pair J (P ⊓ J.inf 𝒯.V) (Q ⊓ J.inf 𝒯.V) ∧ 𝒯.share J (P ⊓ J.inf 𝒯.V) = 𝒯.share I P := by
  have b := a.mono (J.sdiff_subset (t := I))
  have x := 𝒯.mul h (𝒯.frames b) (a.subset l) (by simp) p q (by simpa using 𝒯.on_V _)
  have v := On.mono (𝒯.on_V I) (a.subset l)
  have y := (𝒯.mul (𝒯.frames (𝒯.apart h)) (𝒯.frames b) (a.subset l) (by simp) v v (by simpa using 𝒯.on_V _)).2.2
  rw [← Finset.inf_union] at y
  rw [Finset.union_sdiff_of_subset l] at x y
  rw [𝒯.V_sdiff l (𝒯.le h.left), 𝒯.V_sdiff l (𝒯.le h.right), share, x.2.2, y, mul_div_mul_right _ _ (𝒯.pos b).ne']; exact ⟨x.1, rfl⟩

end Pair

variable [Datum] [ValuedField K]

variable (𝒯) in
structure Stage where
  keys : Finset Site
  S : Set Site
  countable : S.Countable
  h : Site → ℤˣ → Curve 𝒯.B
  sign_h (s e) : (h s e).sign = e
  inj {s t e d a b} : s ∈ keys → t ∈ keys → (h s e).emb a = (h t d).emb b → s = t ∧ e = d
  off {s} (e b) : s ∈ keys → (h s e).emb b ∉ S
  has : 𝒯.HasModels

theorem HasModels.exists_stage (h : 𝒯.HasModels) (A : Finset Site) (c : U.Countable) : ∃ T : 𝒯.Stage, T.keys = A ∧ T.S = U := by
  have := 𝒯.countable.to_subtype
  obtain ⟨u, i, o⟩ := Site.exists_new (Option A × ℤˣ × 𝒯.B) c
  let f (s e) : Curve 𝒯.B := ⟨⟨fun b => u (if m : s ∈ A then some ⟨s, m⟩ else none, e, b), fun _ _ e => by simpa using i e⟩, e⟩
  have inj {s t e d a b} (m : s ∈ A) (n : t ∈ A) (q : (f s e).emb a = (f t d).emb b) : s = t ∧ e = d := by have := i q; simp_all
  exact ⟨⟨A, U, c, f, fun _ _ => rfl, inj, fun _ _ _ => o _, h⟩, rfl, rfl⟩

namespace Stage

variable (T : 𝒯.Stage)

abbrev curves : Finset (Curve 𝒯.B) := .image₂ T.h T.keys .univ

theorem apart : Apart T.curves := by
  simp only [Curve.Apart, Finset.forall_mem_image₂]
  exact fun _ m _ _ _ n _ _ _ _ e => by rw [(T.inj m n e).1, (T.inj m n e).2]

theorem disjoint : Disjoint (sites T.curves) T.S := Set.disjoint_left.2 <| by
  rintro _ ⟨_, m, b, rfl⟩; obtain ⟨_, n, _, -, rfl⟩ := Finset.mem_image₂.1 m; exact T.off _ _ n

@[irreducible] def model : 𝒯.Model T.curves T.S := (T.has T.apart T.countable T.disjoint).some

def group : Subgroup (Perm Site) := (Perm.ofSubtype (p := (· ∈ T.keys))).range

instance : Fintype T.group := MonoidHom.fintypeRange _

variable {T}

theorem mem_group : π ∈ T.group ↔ ∀ s ∉ T.keys, π s = s := ⟨fun ⟨_, e⟩ _ n => e ▸ Perm.ofSubtype_apply_of_not_mem _ n, fun h =>
  ⟨π.subtypePerm fun s => not_iff_not.1 ⟨fun n => π.injective (h _ n) ▸ n, fun n => (h s n).symm ▸ n⟩, Perm.ofSubtype_subtypePerm _ fun s => not_imp_comm.1 (h s)⟩⟩

theorem apply_mem (m : π ∈ T.group) {s} (k : s ∈ T.keys) : π s ∈ T.keys := by_contra fun n => n ((π.injective (mem_group.1 m _ n)).symm ▸ k)

variable (T)

structure Fits (I : Finset (Curve 𝒯.B)) (U : Set Site) : Prop where
  apart : Apart I
  key : ∀ c ∈ I, 𝒯.key c ∈ T.keys
  subset : U ⊆ T.S

def Hides (I : Finset (Curve 𝒯.B)) (U : Set Site) (π k : Perm Site) : Prop := (∀ c ∈ I, k • c = T.h (π (𝒯.key c)) c.sign) ∧ ∀ s ∈ U \ sites I, k s = s

def hide (I : Finset (Curve 𝒯.B)) (P : K.Sub Unit) (π : Perm Site) : K.Sub Unit := perm (Classical.epsilon (T.Hides I T.S π)) P ⊓ T.curves.inf 𝒯.V

theorem hide_congr (e : ∀ c ∈ I, π (𝒯.key c) = g (𝒯.key c)) : T.hide I P π = T.hide I P g := by
  unfold hide; congr 6; ext; simp +contextual [Hides, e]

theorem image_V {a : Bop K} (o : a.On T.S) (l : (Bop.val a).image P ≤ Q) : (Bop.val a).image (P ⊓ T.curves.inf 𝒯.V) ≤ Q ⊓ T.curves.inf 𝒯.V := by
  refine le_inf ((Lin.Map.image_mono _ inf_le_left).trans l) (Lin.Map.image_le_iff.2 fun x m => ?_)
  rw [show Bop.val a = toMap (asOp a) from Lin.Map.graph_injective (by simp)]
  exact Lin.Map.mem_preimage.2 (Laurent.Op.apply_mem (x := asOp a) ⟨_, 𝒯.on_V _, On.compl (graph_asOp a ▸ o) T.disjoint⟩ m.2)

namespace Fits

variable {T} (f : T.Fits I U) (m : π ∈ T.group)
include f m

theorem exists_hides : ∃ k, T.Hides I T.S π k := by
  have := 𝒯.countable.to_subtype
  have := (T.countable.mono (Set.sdiff_subset (t := sites I))).to_subtype
  have key (c : I) := apply_mem m (f.key c c.2)
  obtain ⟨k, e⟩ := Site.exists_perm (u := Sum.elim (fun p : I × 𝒯.B => p.1.1.emb p.2) fun s : ↥(T.S \ sites I) => s)
    (v := Sum.elim (fun p => (T.h (π (𝒯.key p.1)) p.1.1.sign).emb p.2) fun s => s) fun _ _ =>
      (Function.Injective.eq_iff <| .sumElim (fun ⟨c, a⟩ ⟨d, b⟩ e => by
          obtain rfl := Subtype.ext (f.apart _ c.2 _ d.2 _ _ e); simpa using e)
        Subtype.val_injective fun p s e => s.2.2 (e ▸ mem_sites p.1.2 _)).trans
      (Function.Injective.eq_iff <| .sumElim (fun ⟨c, a⟩ ⟨d, b⟩ e => by
          obtain rfl := Subtype.ext (f.apart _ c.2 _ d.2 _ _ (π.injective (T.inj (key c) (key d) e).1)); simpa using e)
        Subtype.val_injective fun p s e => T.off _ _ (key p.1) (e ▸ s.2.1)).symm
  exact ⟨k, fun c n => Curve.ext (DFunLike.ext _ _ fun b => e (.inl (⟨c, n⟩, b))) (T.sign_h ..).symm, fun s n => e (.inr ⟨s, n⟩)⟩

theorem hides : ∃ k, T.Hides I U π k := (f.exists_hides m).imp fun _ h => ⟨h.1, fun s n => h.2 s ⟨f.subset n.1, n.2⟩⟩

theorem smul_subset (h : T.Hides I U π k) : k • I ⊆ T.curves :=
  Finset.image_subset_iff.2 fun c n => h.1 c n ▸ Finset.mem_image₂_of_mem (apply_mem m (f.key c n)) (Finset.mem_univ _)

theorem hide_eq (h : T.Hides I U π k) (o : On U P) : T.hide I P π = perm k P ⊓ T.curves.inf 𝒯.V := by
  have e := Classical.epsilon_spec (f.exists_hides m)
  rw [hide, On.congr o (h := k) fun s u => ?_]
  by_cases n : s ∈ sites I
  · obtain ⟨c, n, b, rfl⟩ := n; exact congr($((e.1 c n).trans (h.1 c n).symm).emb b)
  · rw [e.2 s ⟨f.subset u, n⟩, h.2 s ⟨u, n⟩]

omit f m in
theorem _root_.SteinbergRankThree.Bundles.Tests.Stage.Hides.on (h : T.Hides I U π k) (o : On U P) : On (sites (k • I) ∪ U) (perm k P) :=
  On.mono (On.image o k) <| Set.image_subset_iff.2 fun s u => by
    by_cases n : s ∈ sites I
    · exact .inl (sites_smul k ▸ ⟨s, n, rfl⟩)
    · exact .inr ((h.2 s ⟨u, n⟩).symm ▸ u)

theorem on_hide (o : On U P) : On (sites T.curves ∪ U) (T.hide I P π) := by
  obtain ⟨k, h⟩ := f.hides m
  rw [f.hide_eq m h o]
  exact (On _).inf (On.mono (h.on o) (Set.union_subset_union_left _ (sites_mono (f.smul_subset m h)))) (On.inl (𝒯.on_V _))

theorem on_free (o : On U P) : On (sites T.curves ∪ T.S) (T.hide I P π) := On.mono (f.on_hide m o) (Set.union_subset_union_right _ f.subset)

theorem pair (t : 𝒯.Pair I P Q) (p : On U P) (q : On U Q) : 𝒯.Pair T.curves (T.hide I P π) (T.hide I Q π) ∧
    𝒯.share T.curves (T.hide I P π) = 𝒯.share I P ∧ T.hide I (P ⊔ Q) π = T.hide I P π ⊔ T.hide I Q π := by
  obtain ⟨k, h⟩ := f.hides m
  have l := f.smul_subset m h
  have o {P : K.Sub Unit} (p : On U P) : On (sites (T.curves \ k • I))ᶜ (perm k P) := On.mono (h.on p)
    (Set.union_subset (T.apart.subset l) (T.disjoint.mono (sites_mono Finset.sdiff_subset) f.subset).subset_compl_left)
  have c := (𝒯.copy k t).1
  rw [f.hide_eq m h p, f.hide_eq m h q, f.hide_eq m h ((On U).sup p q), ← t.share_copy k, ← and_assoc, Hom.map_sup]
  refine ⟨c.extend l T.apart (o p) (o q), ?_⟩
  rw [𝒯.V_sdiff l (𝒯.le c.left), 𝒯.V_sdiff l (𝒯.le c.right), 𝒯.V_sdiff l (𝒯.le c.sup)]
  exact Indep.sup_inf (Indep.symm ⟨_, 𝒯.on_V _, o p⟩) (Indep.symm ⟨_, 𝒯.on_V _, o q⟩)

theorem hide_extend (l : J ⊆ I) (o : On U P) (p : On (sites (I \ J))ᶜ P) : T.hide I (P ⊓ I.inf 𝒯.V) π = T.hide J P π := by
  obtain ⟨k, h⟩ := f.hides m
  have e := Classical.epsilon_spec (f.exists_hides m)
  have : T.hide I (P ⊓ I.inf 𝒯.V) π = T.hide I P π := by
    rw [hide, Hom.map_inf, perm_V, inf_assoc, inf_eq_right.2 (Finset.inf_mono (smul_subset ⟨f.1, f.2, le_rfl⟩ m e)), hide]
  rw [this, f.hide_eq m h o, hide_eq (I := J) (k := k) ⟨f.1.mono l, fun c n => f.2 c (l n), Set.inter_subset_left.trans f.3⟩ m
    ⟨fun c n => h.1 c (l n), fun s n => h.2 s ⟨n.1.1, ?_⟩⟩ (On.inter o p)]
  rw [← Finset.union_sdiff_of_subset l, sites_union]; exact not_or.2 ⟨n.2, n.1.2⟩

theorem hide_const (o : On U P) (p : On (sites I)ᶜ P) : T.hide I (P ⊓ I.inf 𝒯.V) π = P ⊓ T.curves.inf 𝒯.V := by
  rw [f.hide_extend m I.empty_subset o (by simpa), hide_eq (k := 1) ⟨f.1.mono I.empty_subset, by simp, f.3⟩ m (by simp [Hides]) o, perm_one]

theorem image_hide {θ e : Bop K} {ρ} (f' : T.Fits (g • I) (g '' U)) (r : ρ ∈ T.group) (q : ∀ c ∈ I, π (𝒯.key c) = ρ (g (𝒯.key c)))
    (x : Exchanges θ g e (sites I) (U \ sites I)) (t : θ.On T.S) (o : On U (Bop.val e).range) :
    (Bop.val θ).image (T.hide I (Bop.val e).range π) ≤ T.hide (g • I) (perm g (Bop.val e).range) ρ := by
  obtain ⟨k, h⟩ := f.hides m
  obtain ⟨k', h'⟩ := f'.hides r
  rw [f.hide_eq m h o, f'.hide_eq r h' (On.image o g), ← perm_mul]
  have := x k (k' * g) (fun s n => ⟨h.2 s n, h'.2 _ (by simpa using n)⟩)
    (by rintro _ ⟨c, n, b, rfl⟩; exact congrArg (·.emb b) (show k • c = k' • g • c by
      rw [h.1 c n, q c n, h'.1 _ (Finset.smul_mem_smul_finset n)]; rfl))
    (t.mono (sites_smul k ▸ T.disjoint.mono_left (sites_mono (f.smul_subset m h))).subset_compl_left)
  have r (k : Perm Site) : perm k (Bop.val e).range = (Bop.val (k • e)).range := by simp
  refine T.image_V t ?_
  rw [r, r, ← Bop.range_mul, this, Bop.range_mul]; exact Lin.Map.image_mono _ le_top

end Fits

end Stage

end Tests

end SteinbergRankThree.Bundles
