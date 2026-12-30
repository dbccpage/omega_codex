import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.OpenLattices
import Gln.GaussianModel.SteinbergRankThree.Adic.SaturatedComplete
import Mathlib.RingTheory.Jacobson.Ideal

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Lam MulOpposite

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] [SaturatedField K] {M : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {A N : Submodule (UnitBallSubring₆ K) M}

theorem UnitBallSubring₆.mem_jacobson {c : UnitBallSubring₆ K} (h : ‖c.1.unop‖ < 1) : c ∈ Ring.jacobson (UnitBallSubring₆ K) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have l : ‖-(c.1.unop * y.1.unop)‖ < 1 := by grw [norm_neg, norm_mul_le, mem_unitBallSubring_iff.1 y.2, mul_one]; exact h
  obtain ⟨z, e⟩ := (isUnit_one_sub_of_norm_lt_one l).exists_right_inv
  have b := IsUltrametricDist.norm_add_le_max 1 (-(c.1.unop * y.1.unop) * z)
  rw [one_sub_mul] at e
  grw [← eq_add_of_sub_eq e, norm_mul_le, le_max_iff] at b
  exact ⟨⟨op z, show ‖z‖ ≤ 1 from b.elim (by simp) fun _ => by nlinarith⟩,
    Subtype.ext (unop_injective (show c.1.unop * (y.1.unop * z) + z - 1 = 0 by rw [← e]; noncomm_ring))⟩

theorem le_of_le_sup_deep (f : A.FG) (l : A ≤ N ⊔ deep 1 A) : A ≤ N := by
  rw [← N.ker_mkQ, LinearMap.le_ker_iff_map]
  refine (f.map _).eq_bot_of_le_jacobson_smul ((Submodule.map_mono l).trans ?_)
  rw [Submodule.map_sup, N.mkQ_map_self, bot_sup_eq]
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨c, l, x, k, rfl⟩ := mem_deep.1 m
  replace l := l.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast (Fact.out : ℓ.Prime).one_lt) neg_one_lt_zero)
  exact Submodule.smul_mem_smul (UnitBallSubring₆.mem_jacobson (c := ⟨op c, l.le⟩) l) (Submodule.mem_map_of_mem (f := N.mkQ) k)

theorem IsLat.full [Nonsingular K M] (a : IsLat A) (n : IsLat N) (l : N ≤ A) (f : Full (.span (Bop K)ᵐᵒᵖ (A : Set M)))
    (s : ∀ t, deep t N ⊓ A ≤ N) : Full (.span (Bop K)ᵐᵒᵖ (N : Set M)) := by
  have b := a.inf_full (full_fullHull (.span (Bop K)ᵐᵒᵖ N))
  set B := A ⊓ (fullHull (.span (Bop K)ᵐᵒᵖ (N : Set M))).restrictScalars (UnitBallSubring₆ K) with e
  replace l : N ≤ B := le_inf l fun x m => almost_iff_le.1 (.of_le le_rfl) (Submodule.subset_span m)
  have d : dim (.span (Bop K)ᵐᵒᵖ (B : Set M)) = dim (.span (Bop K)ᵐᵒᵖ (N : Set M)) :=
    (almost_iff_le.2 (Submodule.span_le.2 fun _ m => m.2)).dim_le.antisymm (Almost.of_le (Submodule.span_mono l)).dim_le
  have i : N ⊓ deep 2 B = deep 2 N := (le_inf (deep_le zero_le_two) (deep_mono le_rfl l)).antisymm' <| le_deep_iff.2 <| by
    simpa [deep_inf] using (inf_le_inf_left _ (inf_le_left : B ≤ A)).trans (s (-2))
  have w : relLength B (deep 2 B) ≠ ⊤ := b.relLength_ne_top ⟨2, le_rfl⟩
  have z := realRelLength_sup_eq (A := B) (B := N) (C := deep 2 B) (by rwa [sup_eq_left.2 l])
  rw [sup_eq_left.2 l, ← realRelLength_inf N, i, b.rlen_deep_eq_mul_rdim zero_le_two, n.rlen_deep_eq_mul_rdim zero_le_two, realModuleDim₂, d, realModuleDim₂, right_eq_add] at z
  replace z := b.le_of_relLength (n.sup (b.deep 2)) (by rw [← ofReal_realRelLength (Bundles.relLength_ne_top w le_rfl le_sup_right), z, ENNReal.ofReal_zero])
  obtain ⟨C, g, c⟩ := b
  have k : deep 1 C ≤ N := le_of_le_sup_deep (g.map _) <| ((deep_le_latticeInterior one_pos).trans (c.trans_le z)).trans <| by
    grw [deep_deep, one_add_one_eq_two, ← c, submoduleInterior_le]
  intro F h x m
  obtain ⟨t, o⟩ := mem_span_iff_deep.1 (f (h.trans (.of_le (Submodule.span_mono (l.trans inf_le_left)))) m)
  have : x ∈ deep t B := by rw [e, deep_inf, deep_restrict]; exact ⟨o, almost_iff_le.1 h m⟩
  exact mem_span_iff_deep.2 ⟨t - 1, deep_mono le_rfl k (by simpa using deep_mono le_rfl (c ▸ submoduleInterior_le C) this)⟩

end SteinbergRankThree.Bundles
