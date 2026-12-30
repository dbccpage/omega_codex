import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Saturation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.StructureModule
namespace FormsAsCovers.Blur.True.Tower
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety
open scoped Pointwise ENNReal
open Grand.Volume (vol)
open Grand.Toric (points)

variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [AddCommGroup E] [Module ℚ E] {D d : ℕ} [NeZero d] {Q : Val E → ℝ} {Y : Numbers E D}
  {X : Tower K F late Unit d} {H : Polar Unit d Y} {x : AddChar E F} {t : Unit → ℚ} {S : Set E}

variable (X x t S) in
noncomputable def monomials : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions := ⨆ s ∈ S, X.im (UltraPower.diag late (x s)) (real t)

theorem monomials_add (χ) : X.monomials x t ((χ + ·) '' S) = (X.monomials x t S).map (X.act (UltraPower.diag late (x χ))) := by
  simp only [monomials, iSup_image, Submodule.map_iSup, x.map_add_eq_mul, map_mul, im_mul]

theorem Rk_monomials_add (χ) : Rk (X.monomials x t ((χ + ·) '' S)) ⊥ = Rk (X.monomials x t S) ⊥ := by rw [monomials_add, X.Rk_map ((x.val_isUnit χ).map _)]

namespace IsToric
variable (h : X.IsToric H x)
include h

theorem row_eq (i) : X.row (fun s : S => x s) (fun _ => t) i = od '' (x '' S * X.pad t i) := by
  have e (s p) : ev (x s) * od p = od (x s * p) := by rw [map_mul, (h.scalar s).odd_eq_self, (h.scalar s).ev_eq]
  refine subset_antisymm (iUnion_subset fun s => tens_subset.2 ?_) ?_
  · rintro _ rfl p m; exact ⟨_, mul_mem_mul (mem_image_of_mem x s.2) m, (e ..).symm⟩
  rintro _ ⟨_, ⟨_, ⟨s, i, rfl⟩, p, m, rfl⟩, rfl⟩
  exact mem_iUnion.2 ⟨⟨s, i⟩, mem_tens.2 ⟨_, rfl, p, m, e ..⟩⟩

theorem Rk_le_iff (f : S.Finite) {w : ℝ} (z : 0 ≤ w) : Rk (X.monomials x t S) ⊥ ≤ .ofReal w ↔ DimLe K late X.κ (fun i => x '' S * X.pad t i) (fun _ => ∅) w := by
  have := f.fintype
  have e := X.image_mk (fun (s : S) _ => x s) fun _ => real t
  obtain ⟨r, bound⟩ := X.exists_dimLe (fun (s : S) _ => x s) fun _ => real t
  simp only [approx_rat, h.row_eq] at e bound
  have fin (i) := (f.image x).mul (X.finite t i)
  have same (Λ i) : excess K Λ (od '' (x '' S * X.pad t i)) ∅ = excess K Λ (x '' S * X.pad t i) ∅ := by rw [← excess_image_oddEmbedding (fin i) finite_empty, image_empty]
  rw [show X.monomials x t S = _ from iSup_subtype'.trans e]
  nth_rw 1 [← Ambient.of_empty]
  refine ⟨fun l Λ p ε q => ?_, fun l => ?_⟩
  · simpa only [same] using (eventually_pair_iff_eventually_eventually.1 (Ambient.dimLe_of_Rk (fun _ => X.κ_pos _) (fun _ => (fin _).image _) (by simp) bound z l Λ p ε q)).exists.choose_spec
  have k : DimLe K iteratedPairUltrafilter (X.κ ·.2) (fun q => od '' (x '' S * X.pad t q.2)) (fun _ => ∅) w := fun Λ p ε q => by simpa only [same] using tendsto_snd_pairFilter.eventually (l Λ p ε q)
  exact Ambient.Rk_of_le k

theorem vol_le (p : IsPolytope Q) (z : 0 ≤ Q) (pos : Pos t) {χ : E} {a : Unit → ℚ} {k : ℕ} (sub : ∀ G : Val E, G χ + Q G ≤ H.body k a G) {v : ℝ} (pv : 0 ≤ v)
    (le : ∀ S ⊆ points Q, S.Finite → Rk (X.monomials x t S) ⊥ ≤ .ofReal v) : vol Y (Q + H.body k t) ≤ v := by
  have body (t G) : H.body k t G = t () * H.P k () G := by simp [Polar.body]
  have b := H.isPolytope pos.le k
  have step {r : ℚ} (r₀ : 0 < r) (r₁ : r < 1) : r ^ D * vol Y (Q + H.body k t) ≤ v := by
    have b' := b.ratCast_smul r₀.le
    refine le_trans (le_of_eq_of_le (by simp only [vol, Chow.of_ratCast_smul (p.add b).toric, smul_pow, map_smul, smul_eq_mul, mul_div_assoc])
      (Lower.vol_mono Y ((p.add b).ratCast_smul r₀.le) (p.add b') fun G => (mul_add ..).trans_le (add_le_add (mul_le_of_le_one_left (z G) (show (r : ℝ) ≤ 1 from mod_cast r₁.le)) le_rfl))) ?_
    obtain ⟨j, big⟩ := pow_unbounded_of_one_lt (a () / ((1 - r) * t ())) (one_lt_two (α := ℚ))
    rw [div_lt_iff₀ (mul_pos (sub_pos.2 r₁) (pos ()))] at big
    obtain ⟨C, f, eq⟩ := exists_tiles (p.ratCast_smul (by positivity : (0 : ℚ) ≤ (2 ^ j)⁻¹)) (smul_nonneg (by positivity) z) j
    have pN : (0 : ℚ) < 2 ^ j := by positivity
    generalize (2 ^ j : ℚ) = N at big eq pN
    rw [smul_smul, ← Rat.cast_mul, mul_inv_cancel₀ pN.ne', Rat.cast_one, one_smul] at eq
    have up := le C (fun c m => eq.le ⟨c, m, 0, fun G => (map_zero G).trans_le (mul_nonneg (by positivity) (z G)), add_zero c⟩) f
    rw [← Rk_monomials_add (-(N⁻¹ • χ)), h.Rk_le_iff (f.image _) pv, ← (f.image _).coe_toFinset] at up
    refine le_of_forall_lt_imp_le_of_dense fun u lt => not_lt.1 fun gt => ?_
    have u0 := pv.trans_lt gt
    obtain ⟨w, w1, w2⟩ := exists_between gt
    obtain ⟨w', w3, w4⟩ := exists_between w2
    obtain ⟨i, up, low⟩ := ((up u u0 _ (sub_pos.2 w1)).and (h.lower (n := k) (S := (f.image (-(N⁻¹ • χ) + ·)).toFinset) (p.add b') (by
      rw [Toric.points_add p b', ← eq, Finite.coe_toFinset]
      rintro _ ⟨_, ⟨c, i, s, j, rfl⟩, y, m, rfl⟩
      refine ⟨_, mem_image_of_mem _ i, N⁻¹ • χ + s + y, fun G => ?_, by dsimp only; abel⟩
      have j : G s ≤ ((N⁻¹ : ℚ) : ℝ) * Q G := j G
      have m : G y ≤ r * H.body k t G := m G
      have l := mul_le_mul_of_nonneg_left (sub G) (show (0 : ℝ) ≤ (N⁻¹ : ℚ) by positivity)
      have room := mul_le_mul_of_nonneg_right (Rat.cast_le (K := ℝ).2 ((inv_mul_le_iff₀ pN).2 big.le)) (H.nonneg k () G)
      rw [Toric.lin_apply, map_add, map_add, Val.map_rat]
      simp only [body] at m l ⊢; push_cast at room j l ⊢; linarith) pos u0 lt ((div_lt_one u0).2 w4))).exists
    rw [div_le_iff₀' u0] at low
    linarith
  refine le_of_tendsto (f := fun m : ℕ => ((1 - 1 / (m + 1) : ℚ) : ℝ) ^ D * vol Y (Q + H.body k t)) (x := atTop)
    (by simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1).pow D).mul_const (vol Y (Q + H.body k t)))
    ((eventually_gt_atTop 0).mono fun m l => step (sub_pos.2 ((div_lt_one (by positivity)).2 (by simpa))) (sub_lt_self _ (by positivity)))

theorem Rk_monomials (p : IsPolytope Q) (z : 0 ≤ Q) (pos : Pos t) {χ ψ : E} {a : Unit → ℚ} (pa : 0 ≤ a) {k : ℕ} (sub : ∀ G : Val E, G χ + Q G ≤ H.body k a G)
    (le : ∀ k, vol Y ((Toric.lin ψ ⊔ Q) + H.body k t) ≤ vol Y (Q + H.body k t)) : Rk (X.im (UltraPower.diag late (x ψ)) (real t)) (X.monomials x t (points Q)) = 0 := by
  obtain ⟨c, mem⟩ := h.origin pa
  have C : IsScalar c := by simpa using X.scalar (mem 0 0 fun G => (map_zero G).trans_le (H.body_nonneg pa 0 G))
  obtain ⟨v, ev⟩ : ∃ v, ⨆ S : {S | S ⊆ points Q ∧ S.Finite}, Rk (X.monomials x t S) ⊥ = v := ⟨_, rfl⟩
  have fin : v ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top (X.fg_Γ (real a + real t)) ⊥) <| ev ▸ iSup_le fun S => by
    rw [← Rk_monomials_add χ, ← X.Rk_map (C.1.map (UltraPower.diag late))]
    refine Rk.mono_left ?_
    simp only [monomials, iSup_image, Submodule.map_iSup, ← im_mul, ← map_mul (UltraPower.diag late)]
    exact iSup₂_le fun s m => X.mem_𝒜.1 (X.scalar_mem (c := fun _ => c * x (χ + s)) (.of_forall fun n => (approx_rat a n).symm ▸ mem k _ fun G => by
      rw [Toric.lin_apply, map_add]; linarith [sub G, show G s ≤ Q G from S.2.1 m G])) _
  have top (k') (l : k ≤ k') := (le k').trans (h.vol_le p z pos (fun G => (sub G).trans (H.body_mono pa l G)) v.toReal_nonneg fun S a b => by
    rw [ENNReal.ofReal_toReal fin, ← ev]; exact le_iSup_of_le ⟨S, a, b⟩ le_rfl)
  have : Nonempty {S | S ⊆ points Q ∧ S.Finite} := ⟨∅, by simp⟩
  refine bot_unique (ENNReal.le_of_add_le_add_left fin ?_)
  nth_rw 1 [← ev]
  rw [ENNReal.iSup_add]
  refine iSup_le fun ⟨S, i, f⟩ => ?_
  have up := (h.Rk_le_iff (f.insert ψ) v.toReal_nonneg).2 ((f.insert ψ).coe_toFinset ▸ h.upper (S := (f.insert ψ).toFinset)
    (IsPolytope.sup (P := Toric.lin ψ) (isPolytope_iff.2 ⟨{ψ}, by simp, by simp⟩) p)
    (by rw [Finite.coe_toFinset]; exact insert_subset (fun G => le_sup_left) fun s m G => le_sup_of_le_right (i m G)) pos (eventually_atTop.2 ⟨k, top⟩))
  rw [ENNReal.ofReal_toReal fin, monomials, iSup_insert, sup_comm, Rk.sup_left, sup_bot_eq] at up
  exact ((add_le_add le_rfl (Rk.anti_right (biSup_mono i))).trans up).trans le_self_add

end IsToric
end FormsAsCovers.Blur.True.Tower
