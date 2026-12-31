import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Basic
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.GenericMaps

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Lin.Sub

variable {K M N : Lin} {ι α β : Type} [Finite ι] [Finite α] [Finite β]

namespace Pieces

theorem rel_along {Ψ : M.Sub (β ⊕ Unit)} {x y} : (packAlong ι Ψ).Rel x y ↔ ∀ k, Ψ.Rel (fun b => x (k, b)) fun _ => y k := mem_packAlong
theorem mem_inl {R : M.Sub (ι ⊕ α)} {x} : x ∈ R.comap .inl ↔ R.Rel x 0 := by simp [Lin.Sub.Rel]
theorem mem_inr {R : M.Sub (ι ⊕ α)} {y} : y ∈ R.comap .inr ↔ R.Rel 0 y := by simp [Lin.Sub.Rel]

theorem dom_along (Ψ : M.Sub (β ⊕ Unit)) : (packAlong ι Ψ).map .fst = (Ψ.map .fst).right ι := by
  ext x; simp only [mem_right, mem_map_fst, rel_along]
  exact ⟨fun ⟨_, h⟩ k => ⟨_, h k⟩, fun h => by choose y h using h; exact ⟨(y · ()), h⟩⟩

theorem ker_along (Ψ : M.Sub (β ⊕ Unit)) : (packAlong ι Ψ).comap .inl = (Ψ.comap .inl).right ι := by
  ext x; simp only [mem_right, mem_inl, rel_along]; rfl

variable (β) in
def copies (Z : M.Sub (ι × α)) : M.Sub (ι × β × α) :=
  (Z.right β).reindex ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩

theorem mem_copies {Z : M.Sub (ι × α)} {x} : x ∈ copies β Z ↔ ∀ b, (fun p => x (p.1, b, p.2)) ∈ Z := by rw [copies, mem_reindex, mem_right]; rfl
theorem copies_inf (Z Z' : M.Sub (ι × α)) : copies β (Z ⊓ Z') = copies β Z ⊓ copies β Z' := by ext; simp [mem_copies, forall_and]

theorem exists_emb [Ranked N] [Tensor M] (τ : Emb N M) (S : Subquot N α) {Q : M.Sub Unit} (i : ∀ {ι : Type} [Finite ι] (Z : N.Sub ι), Indep (τ Z) Q)
    (r : Nat.card β * rk Q * S.size = 1) {Ψ : M.Sub (β × α ⊕ Unit)} (dom : Ψ.map .fst = (τ S.top ⊓ Q.pow α).right β)
    (ker : Ψ.comap .inl = (τ S.bot ⊓ Q.pow α).right β) (onto : Ψ.map .snd = ⊤) (func : Ψ.comap .inr = ⊥) :
    ∃ ψ : Emb S.lin M, (∀ {ι : Type} [Finite ι] (Y : S.lin.Sub ι), ψ Y = (packAlong ι Ψ).relImage (copies β (τ (S.lift Y)))) ∧
      ∀ {ι : Type} [Finite ι] (A : N.Sub ι), Indep (τ A) Ψ → τ A ≤ ψ (S.lax A) := by
  have e {ι : Type} [Finite ι] (X : N.Sub α) : ((τ X ⊓ Q.pow α).right β).right ι = copies β (τ (X.right ι) ⊓ Q.pow _) := by
    ext; simp only [mem_copies, Lax.map_right, mem_right, mem_inf, mem_pow, Prod.forall, ← forall_and]; exact forall_comm
  let f {ι : Type} [Finite ι] (Y : S.lin.Sub ι) := (packAlong ι Ψ).relImage (copies β (τ (S.lift Y)))
  have rank {ι : Type} [Finite ι] (Y : S.lin.Sub ι) : rk (f Y) = rk Y := by
    have z : (packAlong ι Ψ).comap .inr = ⊥ := bot_unique fun y h =>
      mem_bot.2 (funext fun k => congrFun (mem_bot.1 (func.le (mem_inr.2 (rel_along.1 (mem_inr.1 h) k)))) ())
    rw [rk_relImage, z, dom_along, ker_along, dom, ker, e, e]
    simp only [← copies_inf, ← inf_assoc, ← Hom.map_inf]
    simp only [copies, rk_reindex, rk_right, rk_inf_pow (i _), τ.rk_eq, inf_eq_left.2 (S.lift_le Y), inf_eq_right.2 (S.le_lift Y), S.rk_lift, rk_bot]
    linear_combination rk Y * r
  have le {ι κ : Type} [Finite ι] [Finite κ] {m : Mat ι κ} {Y : S.lin.Sub ι} {Z} (l : Y ≤ comap m Z) : f Y ≤ (f Z).comap m := fun y h => by
    obtain ⟨x, a, b⟩ := mem_relImage.1 h
    have k := S.lift_le_iff.2 (map_le_iff.2 l)
    rw [S.lift_map] at k
    replace k := τ.mono (map_le_iff.1 (le_sup_left.trans k)); rw [Hom.map_comap] at k
    exact mem_relImage.2 ⟨_, mem_copies.2 fun b => by simpa using k (mem_copies.1 a b), packAlong_natural m b⟩
  have mono {ι : Type} [Finite ι] {Y Z : S.lin.Sub ι} (l : Y ≤ Z) : f Y ≤ f Z := by simpa using le (m := 1) (Y := Y) (Z := Z) (by simpa)
  obtain ⟨ψ, q⟩ := exists_emb_of_sup @f rank le fun {ι} _ Y Z => by
    have : f Y ⊓ f Z ≤ f (Y ⊓ Z) := fun y h => by
      obtain ⟨x, a, b⟩ := mem_relImage.1 h.1
      obtain ⟨x', a', b'⟩ := mem_relImage.1 h.2
      have k := mem_inl.2 (sub_self y ▸ b.sub b')
      rw [ker_along, ker, e] at k
      have : x - x' ∈ copies β (τ (S.lift Z)) := mem_copies.2 fun b => τ.mono (S.le_lift Z) (mem_copies.1 k b).1
      exact mem_relImage.2 ⟨x, by simpa [copies_inf, a] using add_mem this a', b⟩
    refine (eq_of_le_of_rk_le (sup_le (mono le_sup_left) (mono le_sup_right)) ?_).symm
    linarith [rk_mono this, rk_sup_add_inf Y Z, rk_sup_add_inf (f Y) (f Z), rank Y, rank Z, rank (Y ⊔ Z), rank (Y ⊓ Z)]
  refine ⟨ψ, q, fun {ι} _ A d y a => ?_⟩
  obtain ⟨w, m, k⟩ := (tens_map d .snd).le (x := fun p => y p.1) (by simpa [onto])
  have b : (packAlong ι Ψ).Rel (fun p => w (p.1, .inl p.2)) y := rel_along.2 fun j => by
    refine (congrArg (· ∈ Ψ) (funext ?_)).mp ((mem_tens.1 m).2 j)
    rintro (_ | _); exacts [rfl, by simpa using congrFun k (j, ())]
  have t := mem_map_fst.2 ⟨_, b⟩
  rw [dom_along, dom, e] at t
  refine (q (S.lax A)).ge <| mem_relImage.2 ⟨_, mem_copies.2 fun b => ?_, b⟩
  rw [S.lax_apply, S.lift_induce, Hom.map_sup, Hom.map_inf, Lax.map_left]
  exact AddSubgroup.mem_sup_left (mem_inf.2 ⟨mem_left.2 fun c => (mem_tens.1 m).1 (.inl (b, c)), (mem_copies.1 t b).1⟩)

end Pieces

open MatrixExtension Set

theorem MatrixExtension.on_of_fixed_via [Sited M] {u : Site ↪ Site} {X : M.Sub ι} (h : ∀ g : Perm Site, perm (g.viaEmbedding u) X = X) : On (range u)ᶜ X := by
  obtain ⟨U, n, o⟩ := exists_on X
  obtain ⟨g, d⟩ := Site.exists_disjoint (n.preimage u.injective) (n.preimage u.injective)
  refine On.mono (On.inter o (on_perm.1 ((h g).symm ▸ o))) ?_
  rintro _ m ⟨s, rfl⟩
  exact disjoint_right.1 d ⟨s, m.1, rfl⟩ (by simpa using m.2)

theorem exists_fEmb_lift [Sited K] [Sited M] [Sited N] (σ : SitedFieldEmbedding N M) (τ : SitedFieldEmbedding K M) (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), ∃ Y, σ Y = τ X) :
    ∃ i : SitedFieldEmbedding K N, σ.comp i = τ :=
  have m ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι) : (σ.toPartialRankEmbedding ⊤).range (τ X) := (h X).imp fun _ e => ⟨trivial, e⟩
  let i := (σ.toPartialRankEmbedding ⊤).symm.compEmb τ.toEmb m
  have e {ι : Type} [Finite ι] (X : K.Sub ι) : σ (i X) = τ X := (σ.toPartialRankEmbedding ⊤).apply_symm_apply (m X)
  ⟨⟨i, fun g X => σ.eq_iff.1 (by rw [e, σ.map_perm, e, τ.map_perm])⟩, SitedFieldEmbedding.ext fun _ _ => e⟩

theorem FlatExt.exists_generic [Tensor K] [Complete K] [Sited N] {j : SitedFieldEmbedding K N} (h : FlatExt j) (rich : Rich K) :
    ∃ (E : Extension K) (τ : SitedFieldEmbedding N (MatrixExtension E.Ω)), FlatExt E.j ∧ Rich E.Ω ∧ HasGeneric E.Ω ∧ τ.comp j = (scalar _).comp E.j := by
  obtain ⟨R, c, r⟩ := exists_infinite_sites
  obtain ⟨_, _, _, K', _, _, Λ, _, ⟨e⟩⟩ := h.exists_imitation c r
  obtain ⟨τ, q, -⟩ := e.exists_fEmb
  exact ⟨⟨K', _⟩, τ, .diagonal Λ, Λ.rich fun _ => rich, Λ.hasGeneric fun _ => rich, q⟩

theorem FlatExt.subquot [Tensor K] [Complete K] [Sited N] {j : SitedFieldEmbedding K N} (h : FlatExt j) (rich : Rich K) (S : Subquot N α)
    (hb : On ∅ S.bot) (ht : On ∅ S.top) : letI := subquotSited S hb ht
    ∃ i : SitedFieldEmbedding K S.lin, FlatExt i ∧ ∀ {ι : Type} [Finite ι] (X : K.Sub ι), i X = S.lax (j X) := by
  let _ := subquotSited S hb ht
  obtain ⟨⟨M, d⟩, σ, flat, rich, gen, q⟩ := h.exists_generic rich
  obtain ⟨τ, o, hp, hs⟩ : ∃ τ : Emb N M, (∀ {ι : Type} [Finite ι] (X : N.Sub ι), On (range vis) (τ X)) ∧
      (∀ {ι : Type} [Finite ι] (g : Perm Site) (X : N.Sub ι), τ (perm g X) = perm (g.viaEmbedding (vis.trans vis)) (τ X)) ∧
      ∀ {ι : Type} [Finite ι] (X : K.Sub ι), τ (j X) = shift (vis.trans vis) (d X) := by
    refine ⟨(shift vis).comp (down.comp σ.toEmb), fun X => image_univ ▸ on_shift _ (on_univ _), fun g X => ?_, fun X => ?_⟩
    · simpa [← via_via] using shift_perm (by simp) _
    · simpa [show σ (j X) = _ from fEmb_congr q X, scalar_apply] using
        ((isShift vis).comp (isShift vis)).congr (isShift (vis.trans vis)) (on_univ (d X)) fun _ _ => rfl
  have s := S.size_pos
  obtain ⟨n, l⟩ := exists_nat_gt S.size⁻¹
  have n0 : (0 : ℝ) < n := (inv_pos.2 s).trans l
  obtain ⟨Q, oq, r⟩ : ∃ Q : M.Sub Unit, On (range vis)ᶜ Q ∧ Nat.card (Fin n) * rk Q * S.size = 1 := by
    obtain ⟨Q, -, -, e⟩ := Class.Ample.exists_rk (P := (⊤ : Class M)) (t := S.size⁻¹ / n) ⟨⟨Class.closed_top, fun _ _ => id⟩, rich.packings⟩
      countable_empty (by positivity) ((div_le_one n0).2 l.le)
    exact ⟨shift hid Q, On.mono (on_shift _ (on_univ Q)) (by simp [range_subset_iff]), by rw [Emb.rk_eq, e, Nat.card_fin]; field_simp⟩
  have i {ι : Type} [Finite ι] (X : N.Sub ι) := On.indep_compl (o X) oq
  have hidden {X : N.Sub α} (x : On ∅ X) : On (range (vis.trans vis))ᶜ ((τ X ⊓ Q.pow α).right (Fin n)) :=
    (On _).right ((On _).inf (on_of_fixed_via fun g => by rw [← hp, On.fixed x (by simp)])
      ((On _).pow (On.mono oq (compl_subset_compl.2 (range_comp_subset_range vis vis)))))
  obtain ⟨Ψ, oΨ, dom, ker, onto, func⟩ : ∃ Ψ : M.Sub (Fin n × α ⊕ Unit), On (range (vis.trans vis))ᶜ Ψ ∧ Ψ.map .fst = (τ S.top ⊓ Q.pow α).right _ ∧
      Ψ.comap .inl = (τ S.bot ⊓ Q.pow α).right _ ∧ Ψ.map .snd = ⊤ ∧ Ψ.comap .inr = ⊥ := by
    obtain ⟨Ψ, e⟩ := gen.basis (X' := (τ S.bot ⊓ Q.pow α).right (Fin n)) (X := (τ S.top ⊓ Q.pow α).right (Fin n)) (by gcongr; exact S.lt.le)
      (by simp only [rk_right, rk_inf_pow (i _), τ.rk_eq, ← r, Subquot.size]; ring)
    obtain ⟨A, la, a, x⟩ := On.exists_countable (hidden ht)
    obtain ⟨B, lb, b, y⟩ := On.exists_countable (hidden hb)
    obtain ⟨U, u, z⟩ := exists_on Ψ
    obtain ⟨k, f, m⟩ := exists_hide (a.union b) u
    refine ⟨perm k Ψ, On.mono (On.image z k) ?_, ?_⟩
    · rintro _ v ⟨s, rfl⟩; exact union_subset la lb (m v).1 ⟨s, rfl⟩
    · simp only [← Hom.map_map, ← Hom.map_comap, e, On.fixed (On.inl x) f, On.fixed (On.inr y) f]; simp
  obtain ⟨ψ, e, le⟩ := Pieces.exists_emb τ S i r dom ker onto func
  obtain ⟨φ, a, b⟩ := exists_straighten M (vis.trans vis)
  let χ : SitedFieldEmbedding S.lin (MatrixExtension M) := ⟨φ.comp ψ, fun g Y => by
    have : S.lift (perm g Y) = _ := lift_induce_perm S hb ht g Y
    simp only [Emb.comp_apply, ← b, φ.eq_iff, e, this, hp]
    simp [Pieces.copies, On.fixed (g := g.viaEmbedding _) oΨ fun _ => via_off]⟩
  have key {ι : Type} [Finite ι] (X : K.Sub ι) : χ (S.lax (j X)) = scalar M (d X) := by
    rw [← a, ← hs]
    refine congrArg (φ ·) (eq_of_le_of_rk_le (le _ (On.indep_compl (hs X ▸ image_univ ▸ on_shift _ (on_univ _)) oΨ)) (le_of_mul_le_mul_left ?_ s)).symm
    rw [ψ.rk_eq, τ.rk_eq, S.lax_apply, S.rk_induce, ← tens, ← tens, h.free X (On.indep (on_univ _) ht (by simp)),
      h.free X (On.indep (on_univ _) hb (by simp)), Subquot.size]; linarith
  obtain ⟨k, e⟩ := exists_fEmb_lift χ ((scalar M).comp d) fun _ _ X => ⟨_, key X⟩
  exact ⟨k, .of_comp χ (e ▸ flat.flatExt_scalar_comp), fun X => χ.eq_iff.1 ((fEmb_congr e X).trans (key X).symm)⟩

end GaussianFoundations.Nullstellensatz
