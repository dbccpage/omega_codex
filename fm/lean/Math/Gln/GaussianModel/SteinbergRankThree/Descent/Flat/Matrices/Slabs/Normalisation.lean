import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.HybridSuccessiveReplacement
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Pieces.Subquotients
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableExtensions

namespace SteinbergRankThree.Descent.Matrices.Slabs

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K F : Lin} [Tensor K] [Tensor F] [Complete F] [IsRich F] {U : Type} [Finite U] {S P : Set Site}

theorem exists_rank (i : P.Infinite) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) : ∃ C : F.Sub Unit, On P C ∧ rk C = t := by
  obtain ⟨C, -, -, -, r⟩ := (rich_top (Ω := F)).exists_between (ι := Unit) (N' := ⊥) (N := ⊤) (t := t) trivial trivial le_top
    (by rwa [rk_bot]) (by simpa)
  obtain ⟨T, c, o⟩ := exists_on C
  obtain ⟨g, -, l⟩ := Pieces.exists_perm_into (H := P) Set.countable_empty c (by simpa) (by simp)
  exact ⟨perm g C, On.mono (On.image o g) (l.trans Set.sdiff_subset), by simpa⟩

theorem exists_normal (e : SitedFieldEmbedding K F) {M : F.Sub Unit} (X : U → K.Sub Unit) (s : S.Countable) (i : S.Infinite) (p : P.Countable) (d : Disjoint S P)
    (n : M ≠ ⊥) (m : On Pᶜ M) : ∃ G : U → F.Sub Unit, (∀ u R, On (P \ R)ᶜ (X u) → On (S ∪ R) (G u)) ∧
      (∀ ⦃ι : Type⦄ [Finite ι] (k : ι → U) a, Stable P a 0 (pi (X ∘ k)) → Inside e S P a (pi (G ∘ k))) ∧
      ∃ H ⊆ Pᶜ, H.Countable ∧ ∀ ⦃ι : Type⦄ [Finite ι] (k : ι → U) ⦃Y⦄, On Hᶜ Y →
        rk M * rk (pi (G ∘ k) ⊓ Y) = rk (e (pi (X ∘ k)) ⊓ Y ⊓ M.pow _) := by
  obtain ⟨T, t, o, x⟩ := Site.exists_large ((eventually_on M).and (Filter.eventually_all.2 fun u => eventually_on (X u)))
  obtain ⟨c, new⟩ := exists_cancel (S := T \ P) n.bot_lt (t.mono Set.sdiff_subset) (Class.bot _) (On.inter o m) (p.union t)
  obtain ⟨H, def_H⟩ : ∃ H, H = T \ P ∪ c.new := ⟨_, rfl⟩
  have h : H.Countable := def_H ▸ (t.mono Set.sdiff_subset).union c.countable
  have off : Disjoint H P := by subst H; sites
  obtain ⟨g, f, l⟩ := Pieces.exists_perm_into (H := S) p h (by rwa [d.sdiff_eq_left]) off.symm
  replace l := l.trans Set.sdiff_subset
  have move {R} (r : R ⊆ P) : g '' (H ∪ R) ⊆ S ∪ R := by rw [Set.image_union, Site.image_of_fix fun s m => f s (r m)]; gcongr
  have sum {ι : Type} [Finite ι] (k : ι → U) : pi ((fun u => perm g (c.down (e (X u)))) ∘ k) = perm g (c.down (e (pi (X ∘ k)))) := by
    rw [Function.comp_def, ← Lax.map_pi]; congr 1; ext; simpa [Cancel.mem_down] using forall_comm
  have on {ι : Type} [Finite ι] (k : ι → U) : On T (pi (X ∘ k)) := Class.pi _ fun _ => x _
  refine ⟨fun u => perm g (c.down (e (X u))), fun u R r => ?_, fun ι _ k a b => ?_, H ∪ S, by sites, h.union s, fun ι _ k Y y => ?_⟩
  · refine On.mono (On.image (S := H ∪ P ∩ R) ?_ g) ((move (by simp)).trans (by gcongr; simp))
    exact On.mono (c.on_down (e.on (On.inter r (x u)))) (by grind)
  · refine ⟨perm g M, perm g (pi (X ∘ k)), fun h => n (by simpa using congr(rk $h)), On.mono (On.image (def_H ▸ On.inl c.on_top) g) l,
      On.mono (On.image (On.mono (on k) (by grind)) g) (move le_rfl), b.perm f, fun α _ q Y fix y => le_of_eq ?_⟩
    have keep (a) : ∀ s ∈ H, (g⁻¹ * q a * g) s = s := fun s m => by simp [fix a _ (l ⟨s, m, rfl⟩)]
    have conj (Z : F.Sub (ι × Unit)) : copies q (perm g Z) = perm g (copies (g⁻¹ * q · * g) Z) := by simp [copies, perm_mul]
    have down (Z : F.Sub (ι × Unit)) : copies (g⁻¹ * q · * g) (c.down Z) = c.down (copies (g⁻¹ * q · * g) Z) := by
      simp only [copies, fun a => c.perm_down (def_H ▸ keep a) Z]; ext; simpa [Cancel.mem_down] using forall_comm
    rw [sum, e.map_perm, conj, conj, down, ← perm_perm_inv g Y, ← Lax.map_pow]
    simp only [← Hom.map_inf, Emb.rk_eq]
    refine rk_down_inf c (Class.pi _ fun a => ?_) (def_H ▸ ?_)
    · rw [← Site.image_of_fix (S := c.new) fun s m => keep a s (def_H ▸ .inr m), ← Set.image_compl_eq (Equiv.bijective _)]
      exact On.image (e.on (On.compl (on k) (new.mono_right le_sup_right))) _
    · rw [← on_image_perm (g := g), perm_perm_inv, Set.image_compl_eq g.bijective]; exact On.mono y (by gcongr)
  · have := e.on (on k)
    rw [sum, rk_perm_inf h p off f (On.mono (c.on_down this) (by grind)) (by sites) (by sites)]
    exact rk_down_inf c (by sites) (def_H ▸ by sites)

end SteinbergRankThree.Descent.Matrices.Slabs
