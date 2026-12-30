import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.IdealModule
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.GeneralSection
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Defs

namespace RankTwoForms.Exact
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Set

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {ι : Type} [Finite ι] {R T : Set Site} {ξ : S.SystemClass₂} {Y : (Fun k).Sub ι} {C N A B : (Fun k).Sub Unit}

theorem exists_tendsto (y : S.V.field Y) (r : R.Countable) (o : On Rᶜ Y) : ∃ X : ℕ → _, (∀ n, S.V.Subsheaf (X n) ∧ On Rᶜ (X n)) ∧ Tendsto X atTop (𝓝 Y) := by
  obtain ⟨X, x, t⟩ := mem_closure_iff_seq_limit.1 (S.dense y)
  choose g f h using fun n => exists_perm_off r o (X n)
  refine ⟨_, fun n => ⟨(subsheaf_perm _).2 (x n), h n⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at t ⊢
  exact t.congr fun n => by nth_rw 2 [← f n]; simp

namespace Model
variable (m : Model T ξ C N A)

theorem stable {Z} (s : S.V.Subsheaf B) (r : R.Countable) (o : On (m.sites ∪ R)ᶜ B) (z : On R Z) : rk (Z ⊓ m.value B) ≤ rk Z * rk B := by
  have ⟨kc, kn, sa, c, n, a, le, ge, p⟩ := m.toMeets
  have := m.subset
  have top : exc ⊤ B = 1 - rk B := by simp [exc]
  obtain q | q := (rk_le_one B).eq_or_lt
  · rw [q, mul_one]; exact rk_mono inf_le_left
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨G, g, off, rank, h⟩ := exists_section kc kn sa s (m.countable.union r) (by sites) (by sites) (by sites) o le
    (by rw [exc, exc, show N ⊔ A = C ⊔ A by order]) ((exc_nonneg ..).lt_of_ne' fun h => by
      rw [excess_eq_zero₂] at h; simp [length, h, le.trans h, poles_const kn, poles_const kc] at p) (by linarith) m.nef (mul_pos e p)
  have v := m.excess_sub_mul_length_eq_length g (Class.top _) s (by sites) (by sites) (by sites) le_top le_top
  rw [inf_top_eq, inf_top_eq] at v
  have v := le_of_mul_le_mul_right (v.trans_le h) p
  have w := rk_sup_add_inf (Z ⊓ udiag _ _ G) (Z ⊓ m.value B)
  rw [excess_eq_rank_sub_rank_inf₂ (udiag _ _ G), Emb.rk_eq] at v
  rw [Indep.rk_inf (R := Z) (Q := udiag _ _ G) (by sites [(udiag m.𝒰 _).on off]), Emb.rk_eq, rank, top] at w
  linarith [rk_mono (show Z ⊓ udiag _ _ G ⊔ Z ⊓ m.value B ≤ Z by order), rk_mono (show Z ⊓ udiag _ _ G ⊓ (Z ⊓ m.value B) ≤ udiag _ _ G ⊓ m.value B by order)]

theorem exists_spot : ∃ ψ : Spot S.V.const S.V.field (FieldUltrapower m.𝒰 (Fun k)), ψ.sites = m.sites ∧ ψ.base = (udiag _ _).toPartialFieldEmb _ ∧
    ∀ B : (Fun k).Sub Unit, S.V.Subsheaf B → On m.sitesᶜ B → ψ B = m.value B := by
  obtain ⟨y, t⟩ := exists_extend (P := S.V.Subsheaf ⊓ On m.sitesᶜ) (Q := S.V.field.toClass ⊓ On m.sitesᶜ) ⟨m.value, fun h => m.rk_value h.1 h.2, fun _ _ => m.value_le⟩
    fun h => mem_closure_iff_seq_limit.2 (exists_tendsto h.1 m.countable h.2)
  have e {ι : Type} [Finite ι] (Y : (Fun k).Sub ι) (s : S.V.Subsheaf Y) (o : On m.sitesᶜ Y) : y Y = m.value Y :=
    tendsto_nhds_unique (t (fun _ => ⟨s, o⟩) tendsto_const_nhds) tendsto_const_nhds
  have p {ι : Type} [Finite ι] {Y : (Fun k).Sub ι} {g : Equiv.Perm Site} (h : ∀ s ∈ m.sites, g s = s) (f : S.V.field Y) (o : On m.sitesᶜ Y) :
      y (perm g Y) = perm g (y Y) := by
    obtain ⟨X, x, l⟩ := exists_tendsto f m.countable o
    exact tendsto_nhds_unique (t (fun n => ⟨(subsheaf_perm g).2 (x n).1, On.mono (On.image (x n).2 g) (by rw [g.image_compl, Site.image_of_fix h])⟩) (((perm g).continuous.tendsto _).comp l))
      ((((perm g).continuous.tendsto _).comp (t x l)).congr fun n => (m.value_perm h _).symm)
  refine ⟨⟨m.sites, m.countable, _, y, S.V.le, fun c o => (e _ (subsheaf_const c) o).trans (m.value_const c o), fun f o u => ?_, p, fun {Y Z U} f d o z => ?_⟩, rfl, rfl, e⟩
  · obtain ⟨U, s, c, u⟩ := On.exists_countable u
    refine On.mono ((on_iff (c.union m.countable)).2 fun g h => ?_) (union_subset_union_left _ s)
    rw [← p (fun s i => h s (.inr i)) f o, On.fixed u fun s i => h s (.inl i)]
  · obtain ⟨R, s, r, z⟩ := On.exists_countable z
    obtain ⟨X, x, l⟩ := exists_tendsto f (m.countable.union r) (by sites)
    exact le_of_tendsto_of_tendsto' ((Continuous.tendsto (f := fun X => rk (Z ⊓ X)) (by fun_prop) _).comp (t (fun n => ⟨(x n).1, by sites [(x n).2]⟩) l))
      (((continuous_rk.tendsto _).comp l).const_mul _) fun n => m.stable (x n).1 r (x n).2 z

end Model
end RankTwoForms.Exact
