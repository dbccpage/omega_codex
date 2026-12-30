import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Points.Spectrum
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Limit
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps
import Gln.GaussianModel.MaassForms.RichFields.Specialisation

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz MatrixExtension Maass Lin.Sub Equiv Filter Set Points

variable {I α κ : Type} [Finite α] [Finite κ] {H T P : Set Site}

theorem Alike.sameType {K F : Lin} [Tensor K] [Complete K] [Tensor F] {e : SitedFieldEmbedding K F} {Z : K.Sub κ} {B : F.Sub κ} (alike : Alike e H 0 Z B)
    (h : H.Countable) (t : T.Countable) (d : Disjoint H T) (z : On T (toMatrixOnSites H Z)) (b : On T (toMatrixOnSites H B)) :
    SameType ((scalar K).transfer ((scalar F).comp e)) (fun _ : Unit => toMatrixOnSites H Z) fun _ => toMatrixOnSites H B := .of_pi <| by
  rintro n p - _ ⟨Y, -, rfl⟩
  obtain ⟨R, r, y⟩ := exists_on Y
  obtain ⟨q, off⟩ := Site.exists_disjoint (r.union (countable_iUnion fun a => t.image (p a))) h
  choose g fix eq using fun a => Site.exists_glue₂ h t 1 (q * p a) d <| by
    rw [Perm.coe_one, image_id, Perm.coe_mul, image_comp]; exact off.mono_right (image_mono (subset_union_of_subset_right (subset_iUnion (p · '' T) a) _))
  replace y : On Hᶜ (perm q Y) := On.compl (On.image (On.inl y) q) off
  have key {L : Lin} [Tensor L] {X : L.Sub κ} {Y} (x : On T (toMatrixOnSites H X)) (y : On Hᶜ (perm q Y)) :
      rk (.pi (fun a => perm (p a) (toMatrixOnSites H X)) ⊓ scalar L Y) = rk (copies g X ⊓ perm q Y) := by
    rw [← (perm q).rk_eq, ← (toMatrixOnSites H).rk_eq (_ ⊓ perm q Y)]
    simp [copies, bury_perm_comm (fix _), bury_eq_scalar_of_on_compl y, On.congr x (eq _), perm_mul]
  rw [SitedFieldEmbedding.transfer_apply, SitedFieldEmbedding.comp_apply, key z y, key b (by simpa using e.on y)]
  simpa [sub_eq_zero] using alike fix y

variable {K F : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, Tensor (F i)]

protected theorem Alike.ulim {𝒰 : Ultrafilter I} {e : ∀ i, SitedFieldEmbedding (K i) (F i)} {Z : ∀ i, (K i).Sub κ} {B : ∀ i, (F i).Sub κ} [HasLim Z] [HasLim B]
    (h : ∀ δ > 0, ∀ᶠ i in 𝒰, Alike (e i) H δ (Z i) (B i)) : Alike (.uprod 𝒰 e) H 0 (ulim 𝒰 Z) (ulim 𝒰 B) := fun α _ g Y f y => by
  obtain ⟨Y, _, o, rfl⟩ := exists_ultralimit_on y
  have t := ((tendsto_rk_ultralimit 𝒰 fun i => .pi (fun a => perm (g a) (B i)) ⊓ e i (Y i)).sub
    (tendsto_rk_ultralimit 𝒰 fun i => .pi (fun a => perm (g a) (Z i)) ⊓ Y i)).abs
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨δ, pos, l⟩ := exists_pos_mul_lt pos (Nat.card α)
  simpa [copies] using le_of_tendsto t ((h δ pos).mono fun i h => (h f (o i)).trans (mul_comm δ _ ▸ l.le))

variable [∀ i, IsRich (K i)]

theorem Points.exists_swap {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (X : (MatrixExtension (FieldUltraproduct 𝒰 K)).Sub κ) (g) :
    ∃ Θ, IsPacking Θ ∧ turn (scalar _ Θ) X = perm g X := by
  classical
  obtain ⟨S, c, x⟩ := exists_on (down X); obtain ⟨S', c', y⟩ := exists_on (down (perm g X))
  replace c := c.union c'
  obtain ⟨Θ, -, ⟨T, l, t, f⟩, p, e⟩ := SubField.Rich.exists_swap_countable (F := fun _ => ⊤) (by rw [SubField.uprod_top]; exact rich_top)
    (X := fun _ : Unit => down X) (by simp [SubField.uprod_top]) (g.viaEmbedding vis) (c.mono (sdiff_subset (t := range vis))) fun s m => via_off m.2
  obtain ⟨q, d⟩ := Site.exists_disjoint t (c.preimage vis.injective)
  have (s) (m : s ∈ T) : vis (q s) ∉ S ∪ S' := disjoint_right.1 d ⟨s, m, rfl⟩
  obtain ⟨k, h⟩ := Site.exists_extend (f := fun s => if s ∈ S ∪ S' then s else vis (q s)) (c.union t) fun a _ b _ => by
    have := (vis.injective.comp q.injective).eq_iff (a := a) (b := b); grind
  obtain ⟨Φ, s⟩ := (isShift vis).exists_eq (On.mono (On.image (X := Θ) ⟨T, subset_rfl, t, f⟩ k) (image_subset_iff.2 fun s m => by
    have := l m; rw [mem_preimage, h s (.inr m)]; split_ifs; exacts [by grind, ⟨_, rfl⟩]))
  refine ⟨Φ, ?_, down.eq_iff.1 ?_⟩
  · simpa only [isPacking_iff_rk, ← Hom.map_map, Emb.rk_eq] using (s ▸ p.hom (perm k).toHom : IsPacking (shift vis Φ))
  rw [← On.fixed y (g := k) (by grind), map_turn, ← On.fixed x (g := k) (by grind), down_perm, ← e ()]; simp [scalar_apply, s]

variable [∀ i, Complete (F i)] [∀ i, IsRich (F i)]

theorem exists_flat_point (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (e : ∀ i, SitedFieldEmbedding (K i) (F i)) {Z : ∀ i, (K i).Sub κ} {B : ∀ i, (F i).Sub κ}
    (h : H.Countable) (t : T.Countable) (d : Disjoint H T) (p : P ⊆ T) (z : ∀ i, On (H ∪ T) (Z i)) (b : ∀ i, On (H ∪ T) (B i))
    (alike : ∀ δ > 0, ∀ᶠ i in 𝒰, Alike (e i) H δ (Z i) (B i) ∧ Stable P (rk (ulim 𝒰 B)) δ (Z i))
    (comm : ∃ k : Perm Site, (∀ s ∈ H, k s = s) ∧ Disjoint T (k '' T) ∧ rk (ulim 𝒰 B) ^ 2 ≤ rk ((ulim 𝒰 B).tens (perm k (ulim 𝒰 B))))
    {g : α → Perm Site} (fix : ∀ a, ∀ s ∈ H, g a s = s) {Y} (y : On Hᶜ Y) {δ : ℝ} (pos : 0 < δ) :
    ∃ (c : FlatAmalgam (SitedFieldEmbedding.uprod 𝒰 e)) (X : c.N.Sub κ), On T X ∧ rk X = rk (ulim 𝒰 B) ∧ Stable P (rk X) 0 X ∧ Keeps H (ulim 𝒰 B) X ∧
      rk (copies g (ulim 𝒰 B) ⊓ Y) ≤ rk (copies g (c.left X) ⊓ c.right Y) + δ := by
  have := HasLim.of_on (h.union t) z; have := HasLim.of_on (h.union t) b
  have stable : Stable P (rk (ulim 𝒰 B)) 0 (ulim 𝒰 Z) := fun X o => le_of_forall_pos_le_add fun δ pos => by
    simpa using Stable.ulim ((alike δ pos).mono fun _ h => h.2) tendsto_const_nhds tendsto_const_nhds o
  replace alike := Alike.ulim fun δ pos => (alike δ pos).mono fun _ h => h.1
  replace z := on_ultralimit (𝒰 := 𝒰) (.of_forall z); replace b := on_ultralimit (𝒰 := 𝒰) (.of_forall b)
  generalize ulim 𝒰 Z = Z, ulim 𝒰 B = B, SitedFieldEmbedding.uprod 𝒰 e = e at *
  have z' : On T (toMatrixOnSites H Z) := On.mono (on_diff_bury z) (by simp)
  have b' : On T (toMatrixOnSites H B) := On.mono (on_diff_bury b) (by simp)
  have same := alike.sameType h t d z' b'
  have rank : rk B = rk Z := by simpa using same.rk_eq ()
  have u := (h.union t).mono (sdiff_subset (t := P))
  obtain ⟨W, w, compl⟩ := exists_compl u (t.mono p) disjoint_sdiff_left (On.mono z (subset_sdiff_union ..)) (rank ▸ stable)
  let V := (scalar (FieldUltraproduct 𝒰 K)).range.adjoin fun _ : Unit => toMatrixOnSites H Z
  have lift {ι : Type} [Finite ι] {X : Lin.Sub _ ι} (m : V X) : ∃ x, Spectrum.incl V x = X := ⟨V.toClass.toLin X m, V.toClass.incl_toLin ..⟩
  obtain ⟨j, hj⟩ := (Spectrum.incl V).exists_lift (scalar _) fun _ _ X => (SitedFieldEmbedding.range_apply _).2 (lift (SubField.adjoin_const (SitedFieldEmbedding.range_self _ X)))
  obtain ⟨x, hx⟩ := lift (SubField.adjoin_self _ _ ())
  obtain ⟨σ, hσ⟩ : ∃ σ : SitedFieldEmbedding _ _, ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), σ X = same.extend (Spectrum.incl V X) :=
    ⟨same.extend.after (Spectrum.incl V) fun _ _ => V.toClass.incl_mem, fun _ => rfl⟩
  have image : σ x = toMatrixOnSites H B := by rw [hσ, hx]; exact same.extend_gen ()
  obtain ⟨k, f, apart, comm⟩ := comm
  obtain ⟨c, X, on, compl', keeps, test⟩ := Points.exists_point (j := j) (i := scalar _) (e := e) (x := x) (Z := W)
    (.of_comp (Spectrum.incl V) (by convert (FlatExt.refl (FieldUltraproduct 𝒰 K)).flatExt_scalar_comp using 1; ext1; exact hj _)) ⟨rich_top.packings, free_scalar⟩ σ
    (by ext1; simp [hσ, hj, same.extend_const (SitedFieldEmbedding.range_self ..)])
    (by rwa [← isCompl_emb (Spectrum.incl V).toEmb, hx, hj, ← bury_eq_scalar_of_on_compl (R := H) (On.mono w (by grind)), isCompl_emb])
    ((commutes_emb σ).1 (image ▸ ⟨k, On.indep b' (On.image b' k) apart, by rw [← (toMatrixOnSites H).rk_eq (B.tens _)] at comm; simpa [tens, bury_perm_comm f] using comm⟩))
    (fun g => (Points.exists_swap (toMatrixOnSites H Z) g).imp fun Θ h => ⟨h.1, (Spectrum.incl V).eq_iff.1 (by simp [hj, hx, h.2])⟩) g Y
  replace on := on T ((SitedFieldEmbedding.on_iff _).1 (hx ▸ z'))
  refine ⟨c, X, on, ?_, stable_of_isCompl u (t.mono p) (On.mono on (by grind)) (c.base.on w) compl', fun f g e l => keeps f g ?_, ?_⟩
  · linarith [(isCompl_iff_rk.1 compl).1, (isCompl_iff_rk.1 compl').1, c.base.rk_eq W]
  · rw [image, ← bury_perm_comm e]; exact Lax.le_comap _ l
  refine le_add_of_le_of_nonneg (le_of_eq_of_le ?_ test) pos.le
  rw [← (toMatrixOnSites H).rk_eq]; simp [copies, image, bury_perm_comm (fix _), bury_eq_scalar_of_on_compl y]

end SteinbergRankThree.Descent.Matrices
