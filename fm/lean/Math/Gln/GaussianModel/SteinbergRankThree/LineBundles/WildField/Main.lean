import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.LimitSystem

namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms DeFinettiTheory
open GaussianFoundations.Laurent (Op)
open scoped Pointwise Classical

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] [SaturatedField K] {𝒯 : Tests K}

theorem Tests.HasModels.exists_values (h : 𝒯.HasModels) :
    ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (j : SitedFieldEmbedding K F), Picard.Adic j ∧ Nonempty (𝒯.Values j) := by
  obtain ⟨Z⟩ := h.tower
  obtain ⟨M, _, i, e⟩ := Z.symmetric.isOrbits.exists_sited
  replace e : Z.symmetric.Onto i := @e
  choose k q using fun a : Bop K => a.exists_on.elim fun _ o => e.gen o.1 (Z.κ_mem o.2)
  have r (a : Bop K) : (k a).1.map i.toHom = Z.κ a := by simpa using q a 1
  have inj {x y : (Z.symmetric.system i).ring} (h : Op.mapHom i.toHom x = Op.mapHom i.toHom y) : x = y := Subtype.ext (map_injective i h)
  let κ : Bop K →+* _ := .mk' ⟨⟨k, inj (by rw [OneMemClass.coe_one, map_one]; simp [r])⟩, fun _ _ => inj (by rw [Subring.coe_mul, map_mul]; simp [r])⟩
    fun _ _ => inj (by rw [Subring.coe_add, RingHom.map_add]; simp [r])
  have copy (g : Equiv.Perm Site) (a : Bop K) : (κ (g • a)).1 = g • (κ a).1 := map_injective i ((r _).trans (q a g).symm)
  obtain ⟨F, _, _, _, j, Φ, adic, H⟩ := System.exists_field e.inner κ copy (Z.torsion e fun a => by rw [← r, Op.graph_map]; rfl)
  have (I P) (p : 𝒯.Mem I P) := (exists_on P).elim fun _ o =>
    e.test ((Curve.countable_sites 𝒯.countable I).union o.1) ⟨I, P, p, le_sup_left, On.inr o.2, rfl⟩
  choose! X x s using this
  have t {I P} (p : 𝒯.Mem I P) : i (X I P) = Z.pr I P := by simpa using s I P p 1
  have pair {I P Q} (p : 𝒯.Pair I P Q) : Φ (X I (P ⊓ Q)) = Φ (X I P) ⊓ Φ (X I Q) ∧ Φ (X I (P ⊔ Q)) = Φ (X I P) ⊔ Φ (X I Q) := by
    have a : X I (P ⊓ Q) = X I P ⊓ X I Q := i.eq_iff.1 (by rw [i.map_inf, t p.inf, t p.left, t p.right, (Z.pr_inf_and_pr_sup p).1])
    have b : X I (P ⊔ Q) = X I P ⊔ X I Q := i.eq_iff.1 (by rw [i.map_sup, t p.sup, t p.left, t p.right, (Z.pr_inf_and_pr_sup p).2])
    rw [a, b]; exact (H _ (x I P p.left)).2.2.2 _ (x I Q p.right) (a ▸ x I _ p.inf) (b ▸ x I _ p.sup)
  refine ⟨F, ‹_›, ‹_›, ‹_›, j, adic, ⟨fun I P => Φ (X I P), fun p => ?_, fun g p => ?_, (pair · |>.1), (pair · |>.2), fun p l a o => ?_, fun p o => ?_⟩⟩
  · rw [(H _ (x _ _ p)).1, ← i.rk_eq, t p, Z.rank_auxSub_eq p, share]
  · rw [← (H _ (x _ _ p)).2.1, i.eq_iff.1 ((s _ _ p g).trans (t (𝒯.copy g p).1).symm)]
  · exact congrArg Φ (i.eq_iff.1 (by rw [t p, t (p.extend l a o o).1, Z.pr_inf_eq_of_subset l a o]))
  · obtain ⟨a, u, n, idem, rfl⟩ := Bop.exists_proj_off (Curve.countable_sites 𝒯.countable _) o
    exact (H _ (x _ _ p)).2.2.1 a idem (i.eq_iff.1 (by rw [t p, Z.pr_range_inf p ⟨n, u⟩ idem, ← r, Op.range_map]; rfl))

end SteinbergRankThree.Bundles
