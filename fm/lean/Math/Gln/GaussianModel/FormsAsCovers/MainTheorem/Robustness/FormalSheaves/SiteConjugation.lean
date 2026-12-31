import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.SheafRelations

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R ι : Type} [Sections R] {Z : Set Site}

theorem lies_inv {θ : (consts R)ˣ} (l : Lies Z θ.1.1) : Lies Z θ⁻¹.1.1 := l.of fun g e => left_inv_eq_right_inv (a := θ.1.1)
  (by rw [← e, ← smul_mul', show θ⁻¹.1.1 * θ.1.1 = 1 from congrArg Subtype.val θ.inv_mul, smul_one]) (congrArg Subtype.val θ.mul_inv)

theorem exists_reindexSites [Countable ι] (j J J' : Site ↪ Site) (big : ∀ s, j s ∈ Z) (same : ∀ s, J s = J' s ∨ J s ∈ Z ∧ J' s ∈ Z) (x : ι → R) :
    ∃ θ : (consts R)ˣ, Lies Z θ.1.1 ∧ ∀ i, θ.1.1 * moveHom J (x i) = moveHom J' (x i) * θ.1.1 := by
  obtain ⟨S, count, lies⟩ := exists_lies x
  obtain ⟨g, a⟩ := GaussianFoundations.Site.exists_extend count J.injective.injOn
  obtain ⟨g', b⟩ := GaussianFoundations.Site.exists_extend count J'.injective.injOn
  obtain ⟨y, sub⟩ := countable_iff_exists_subset_range.1 (countable_range fun i => move J (x i))
  obtain ⟨θ, m, u, off, e⟩ := QuaternionForms.CField.swaps_const (g' * g⁻¹) (J '' S \ Z) y ((count.image _).mono fun _ => And.left) (by
    rintro _ ⟨⟨s, m, rfl⟩, n⟩
    nth_rw 1 [← a s m]; simp [b s m, (same s).resolve_right (n ·.1)])
  obtain ⟨S', avoid, count', off⟩ := off.exists_countable
  let D := J '' S ∪ J' '' S
  have small : D.Countable := (count.image _).union (count.image _)
  obtain ⟨f, fresh⟩ := QuaternionForms.exists_sites_embedding (small.preimage j.injective)
  classical
  obtain ⟨h, c⟩ := GaussianFoundations.Site.exists_extend (small.union count') (f := fun s => if s ∈ D then s else j (f (0, s))) fun s _ t _ e => by
    have := fresh (0, s); have := fresh (0, t)
    dsimp only at e; split_ifs at e <;> simp_all
  have fix {z : R} (l : Lies D z) : h • z = z := l.fixed fun s m => (c s (.inl m)).trans (by simp [m])
  obtain ⟨θ', inv⟩ := (QuaternionForms.Const.isUnit_coe (c := .mk (h • θ) (QuaternionForms.CField.smul_const h m)) |>.1 (u.map (MulSemiringAction.toRingHom _ R h))).exists_right_inv
  have inv : h • θ * θ' = 1 := congrArg QuaternionForms.Const.val inv
  refine ⟨⟨⟨_, QuaternionForms.CField.smul_const h m⟩, ⟨θ', θ'.mem⟩, Subtype.ext inv, Subtype.ext (mul_eq_one_symm inv)⟩, (off.image h).mono ?_, fun i => ?_⟩
  · rintro _ ⟨s, m, rfl⟩
    rw [c s (.inr m)]; split_ifs with k; swap; exact big _
    by_contra n
    exact avoid m ⟨k.elim id fun ⟨t, m, e⟩ => ⟨t, m, ((same t).resolve_right fun k => n (e ▸ k.2)).trans e⟩, n⟩
  obtain ⟨n, k⟩ := sub ⟨i, rfl⟩
  have : (g' * g⁻¹) • move J (x i) = move J' (x i) := by rw [QuaternionForms.move_eq J (lies.apply i) a, QuaternionForms.move_eq J' (lies.apply i) b, mul_smul, inv_smul_smul]
  simpa only [k, this, smul_mul', fix ((QuaternionForms.lies_move J (lies.apply i)).mono subset_union_left), fix ((QuaternionForms.lies_move J' (lies.apply i)).mono subset_union_right)]
    using! congrArg (h • ·) (e n)

end FormsAsCovers.Summit.Robustness
