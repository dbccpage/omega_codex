import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.NegligibleDivisor

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open CategoryTheory RamanujanBound Generic QuaternionForms Finset
open Transport.Frame (gauge_eq)
open scoped ENNReal

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n A : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U X Y X' Y' : Generic.Part V} {a b c e g h q v w x : Deg H} {s t : 𝕐.all.Alg H} {u ξ ζ : Subring.center (𝕐.all.Alg H)}
  {𝓡 : Set (Deg H)} {𝔸 : Axes (𝕐.all.deg H) d} {η : ℝ≥0∞}
open Tests.Filtration (of_mem of_mul exists_of)

variable (X Y c q x η) in
def Vanishes : Prop := ∀ ⦃g : Deg H⦄, Nef (c + g - q) → ∀ ρ ∈ 𝕐.all.sec g, 𝕐.IsBroad (g - x).1 ρ → Rk ((Y.row c).map (V.act c (c + g) (𝕐.all.of g ρ)).hom) (X.row _) ≤ η

theorem Vanishes.denominator_nearly_annihilates {t} (k : Vanishes X Y c q x η) (cv : Nef c ∧ Nef e) (room : Nef (q - (c + e))) (mem : t ∈ 𝕐.all.sec e) (broad : 𝕐.IsBroad (e - x).1 t) :
    Rk (Y.row c) (((nefHull X ((d + 1) • q)).row (c + e)).comap (V.act c _ (𝕐.all.of e t)).hom) ≤ (d + 1) * η := by
  obtain ⟨g, rfl⟩ : ∃ g, c + g = q := ⟨_, add_sub_cancel ..⟩
  obtain ⟨s, deg, le⟩ := clean_nefHull (U := X) (top := c + g) (cv.1.add cv.2) room Nef.zero.of
  grw [Rk.anti_right (Submodule.comap_mono le), Submodule.comap_iInf, Rk.iInf_le_sum]
  refine (sum_le_card_nsmul _ _ η fun j _ => ?_).trans_eq (by simp)
  obtain ⟨r, lies, same⟩ := exists_of (deg j)
  have sum : g = c + g - (c + e) + e := by abel
  rw [← Submodule.comap_comp, ← act_mul (of_mem ..) rfl, ← same, ← of_mul lies mem sum.symm, ← Rk.map_left]
  exact (Rk.anti_right (le_nefHull (U := X) _)).trans <| k Nef.zero.of _ (𝕐.sec_le (congrArg Subtype.val sum).ge (𝕐.all.mul lies mem)) (((Summit.Model.Over.IsBroad.of_mem room lies).mul broad).mono (le_of_eq (by push_cast; abel)))

variable [NeZero d] [Algebra ℚ Kᵐᵒᵖ]

set_option maxHeartbeats 800000 in
theorem vanishes {σ y} (short : IsShort n X q η) (le : ∀ a, Nef a → X.row a ≤ Y.row a) (tiny : IsTiny c ((d + 1) * (n + 1)) g) (cv : Nef e) (room : Nef (q - (c + e)))
    (mem : σ ∈ 𝕐.all.sec e ∧ y ∈ 𝕐.all.sec (x + g - e).1 ∧ y * σ ∈ 𝕐.all.sec g) (onto : cokernelRank X (c - g) c (𝕐.all.of g (y * σ)) ≤ η)
    (tors : Rk ((nefHull Y ((d + 1) • q)).row c) (Y.row c) ≤ η) (dies : Rk ((Y.row c).map (V.act c (c + e) (𝕐.all.of e σ)).hom) (X.row _) ≤ η) :
    Vanishes X Y c ((d + 1) • q) x ((3 * d + 5) * η) := fun b late ρ lies ⟨A, B, cA, _, less, broad⟩ => by
  have low : Nef (c - g) := (tiny.gap 1 (Nat.succ_le_of_lt (by positivity))).of
  have more : IsShort n Y q η := { short with size := (mul_le_mul_right (Rk.anti_right (le _ short.nef)) _).trans short.size }
  have mono : (nefHull X ((d + 1) • q)).row c ≤ (nefHull Y ((d + 1) • q)).row c := fun _ k => mem_hull.2 fun a i s m => le a (Nef.add i (short.nef.times (d + 1))).of (mem_hull.1 k a i s m)
  obtain ⟨_, chart, axes, _⟩ := 𝕐.all.params cA
  have rest : ρ * y ∈ 𝕐.all.sec (b + g - e).1 := Summit.Model.Over.cancel chart cA (show Nef (b + g - e) from (((late.add room).add tiny.1).add (short.nef.times d)).of) fun i =>
    mul_assoc _ ρ y ▸ 𝕐.sec_le (by grw [less]; exact le_of_eq (by push_cast; abel)) (𝕐.all.mul (broad _ (axes i)) mem.2.1)
  obtain ⟨s, deg, clean⟩ := clean_nefHull (U := X) (b := c + e) (low.add cv) tiny.1.of room
  have early : Rk ((nefHull Y ((d + 1) • q)).row (c - g)) (((nefHull X ((d + 1) • q)).row (c - g + e)).comap (V.act _ _ (𝕐.all.of e σ)).hom) ≤ (d + 1) * (η + η) := by
    rw [show c + e - (c - g + e) = g by abel] at deg
    refine ((rk_inf (T := (X.row (c + e)).comap (V.act c _ (𝕐.all.of e σ)).hom)
      fun j => keeps _ (deg j) (sub_add_cancel c g)).trans (mul_le_mul_right ((Rk.triangle ..).trans (add_le_add tors ((Rk.map_left ..).ge.trans dies))) _)).trans'
        (Rk.anti_right fun v i => Submodule.mem_comap.2 (clean ((Submodule.mem_iInf _).2 fun j => ?_)))
    exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (act_central (s j) (deg j) (by rw [add_sub_cancel_left]; exact of_mem e σ) (sub_add_cancel c g) v) (le_nefHull _ ((Submodule.mem_iInf _).1 i j)))
  grw [Rk.map_left, Rk.mono_left (le_nefHull (U := Y) (q := (d + 1) • q) c), through (a := c - g) (s := 𝕐.all.of g (y * σ)) (nefHull Y ((d + 1) • q)) mono
      ((keeps _ (of_mem b ρ) rfl).trans (Submodule.comap_mono (nefHull_le late))),
    more.kern_le low ((room.add cv).add tiny.1).of tiny.1 ((room.add cv).add tiny.2).of (of_mem g (y * σ)) (sub_add_cancel c g), cokernelRank_mono mono, cokernelRank_mono (le_nefHull (U := X) c), onto,
    ← Submodule.comap_comp, ← act_mul (of_mem ..) (sub_add_cancel c g), ← of_mul lies mem.2.2 rfl, ← mul_assoc ρ, of_mul rest mem.1 (sub_add_cancel ..), act_mul (of_mem e σ) rfl,
    Submodule.comap_comp, Rk.anti_right (Submodule.comap_mono ((keeps (nefHull X ((d + 1) • q)) (a := c - g + e) (b := c + b) (of_mem (b + g - e) (ρ * y)) (by abel)).trans
      (Submodule.comap_mono (nefHull_le late)))), early]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Prime.Rays.Edge
