import Gln.GaussianModel.MaassForms.Curve.Frames

namespace Maass.GenericPoints

open GaussianFoundations GaussianFoundations.Galois

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P]

def Obeys (c : ℝ) (V : Set G) (T T' : Frame k G P) (ψ : Profile G) (D : k.Sub Unit) : Prop :=
  ∀ E E' : Divisor G P, E.mass < T.width → E'.mass < T'.width → Frame.Rules c V (T.sub E) (T'.sub E') ψ D

variable {c : ℝ} {V : Set G} {T T' : Frame k G P} {U U' : Frame k' G P} {ψ : Profile G} {D : k.Sub Unit}

theorem Obeys.sub (h : Obeys c V T T' ψ D) (E E') : Obeys c V (T.sub E) (T'.sub E') ψ D := fun F F' l l' => by
  rw [Frame.sub_sub, Frame.sub_sub]; exact h _ _ (by simpa [lt_sub_iff_add_lt'] using l) (by simpa [lt_sub_iff_add_lt'] using l')

theorem obeys_emb (j : Emb k k') (e : ∀ E, U.K E = j (T.K E)) (e' : ∀ E, U'.K E = j (T'.K E))
    (n : U.width = T.width ∧ U'.width = T'.width ∧ U.unit = T.unit ∧ U'.unit = T'.unit) : Obeys c V U U' ψ (j D) ↔ Obeys c V T T' ψ D := by
  simp only [Obeys, n]
  refine forall₄_congr fun E E' _ _ => ?_
  constructor <;> rintro ⟨a, b, c⟩ <;> constructor <;>
    simp only [Frame.box, Frame.sub_K, Frame.sub_width, Frame.sub_unit, e, e', n, ← j.map_inf, ← j.map_sup, j.le_iff, j.excess_hom_eq] at a b c ⊢
  exacts [a, b, c, a, b, c]

theorem obeys_map (j : SitedFieldEmbedding k k') : Obeys c V (T.map j) (T'.map j) ψ (j D) ↔ Obeys c V T T' ψ D :=
  obeys_emb j.toEmb (fun _ => rfl) (fun _ => rfl) (by simp)

theorem map_injective (j : SitedFieldEmbedding k k') : Function.Injective fun T : Frame k G P => T.map j := fun T T' h => by
  simpa [Frame.ext_iff, funext_iff] using h

theorem exists_room {S : Set Site} (s : S.Countable) : ∃ R : Set Site, R.Countable ∧
    ∀ {k : Lin} [Tensor k] (D : k.Sub Unit), ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ On R (perm g D) := by
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ s
  refine ⟨S ∪ .range u, s.union (Set.countable_range u), fun D => ?_⟩
  obtain ⟨A, a, d, o⟩ := exists_on_union S D
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 a
  obtain ⟨h, e⟩ := Site.exists_extend a (inj.comp_injOn i)
  obtain ⟨g, fix, e'⟩ := Site.exists_glue₂ s a 1 h d (Set.disjoint_right.2 (by rintro _ ⟨x, m, rfl⟩; simpa [e x m] using new _))
  exact ⟨g, fix, On.mono (On.copy o fix) (Set.union_subset_union_right _ (by rintro _ ⟨x, m, rfl⟩; simp [e' x m, e x m]))⟩

end Maass.GenericPoints
