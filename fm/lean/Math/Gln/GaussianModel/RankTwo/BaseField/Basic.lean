import Gln.GaussianModel.RankTwo.BaseField.Defs
import Gln.GaussianModel.RankTwo.BaseField.Equidistribution
import Gln.GaussianModel.RankTwo.Square.Boxes

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois MeasureTheory Set
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z Z' : Flow} {X : L.Sub ι} {Θ : Integers.Theta L} {ℓ : ℝ}

namespace Above
variable (N : Above Θ Z)

theorem apply_eq (N' : Above Θ Z') {u u'} (e : N.posn u = N'.posn u') (h : Θ.field X) : N.act u X = N'.act u' X :=
  fieldOf_ext _ _ N.le N'.le (fun n => by rw [Acts.const _ _ n, Acts.const _ _ n]) (by simp [Above.act_theta, e]) h

theorem apply_eq_tr (u) (h : Θ.field X) : N.act u X = Θ.tr (N.posn u) X := N.apply_eq Θ.cover.toAbove rfl h
theorem apply_mem (u) (h : Θ.field X) : Θ.field (N.act u X) := N.apply_eq_tr u h ▸ Θ.cover.act.mem _ h

@[simp] theorem toLogPosition_mul (u w) : N.posn (u * w) = N.posn u + N.posn w := Θ.injective <| by
  simpa [N.act_theta] using N.act.mul_apply u w (N.le (Θ.mem 0))

def positionHom : Z →* posFlow := .mk' (fun u => posFlow.of (N.posn u)) N.toLogPosition_mul

@[simp] theorem positionHom_apply (u) : N.positionHom u = posFlow.of (N.posn u) := rfl
@[simp] theorem toLogPosition_one : N.posn 1 = 0 := N.positionHom.map_one
@[simp] theorem toLogPosition_inv (u) : N.posn u⁻¹ = -N.posn u := N.positionHom.map_inv u
@[simp] theorem position_div (u w) : N.posn (u / w) = N.posn u - N.posn w := N.positionHom.map_div u w
@[simp] theorem position_pow (u) (n : ℕ) : N.posn (u ^ n) = n • N.posn u := N.positionHom.map_pow u n
@[simp] theorem position_zpow (u) (n : ℤ) : N.posn (u ^ n) = n • N.posn u := N.positionHom.map_zpow u n

def ker : Subgroup Z := N.positionHom.ker

@[simp] theorem mem_ker {u} : u ∈ N.ker ↔ N.posn u = 0 := .rfl
theorem ker_le : N.ker ≤ Z.ker := fun u h => (N.toLogPosition_fst u).symm.trans (congrArg Prod.fst (N.mem_ker.1 h))
instance : N.ker.Normal := N.positionHom.normal_ker
theorem isCompact_ker : IsCompact (N.ker : Set Z) := Z.isCompact_ker.of_isClosed_subset ((isClosed_singleton (x := (0 : Posn))).preimage N.continuous_toLogPosition) N.ker_le
instance : CompactSpace N.ker := isCompact_iff_compactSpace.1 N.isCompact_ker

end Above

def Cover.galExt (N : Cover Θ Z) : GalExt Θ.field N.field N.ker :=
  ⟨fun g => N.act g, fun _ => N.act.mem _, N.act.one_apply, fun _ _ => N.act.mul_apply _ _, fun h => (N.act.continuous h).comp continuous_subtype_val,
    fun g h => Subtype.ext (N.faithful g g.2 h), ⟨fun h => ⟨N.le h, fun g => (N.apply_eq N.toAbove (g.2.trans N.toLogPosition_one.symm) h).trans (N.act.one_apply (N.le h))⟩,
      fun h => N.fixed h.1 fun g z => h.2 ⟨g, z⟩⟩⟩

@[simp] theorem Cover.galExt_apply (N : Cover Θ Z) (g) : N.galExt g = N.act g := rfl

def primesInBox (t : Posn) (ℓ : ℝ) : Finset RayPrime := (finite_frob (Metric.isBounded_closedBall.subset (boxAt_subset_closedBall (ξ := 0) (ℓ := ℓ))) t).toFinset

@[simp] theorem mem_primesInBox {p t} : p ∈ primesInBox t ℓ ↔ p.frob ∈ boxAt t ℓ := by simp [primesInBox, sub_mem_boxAt]

namespace Motives.PrimeWeights

theorem tendsto_box (l : 0 ≤ ℓ) : Tendsto (fun t => ∑ p ∈ primesInBox t ℓ, Real.log p / p) Posn.atTop (𝓝 ℓ) := by
  simpa only [real_boxAt l] using! tendsto_frob_set (O := boxAt 0 ℓ) (s := (primesInBox · ℓ)) (Metric.isBounded_closedBall.subset boxAt_subset_closedBall)
    null_frontier_boxAt (by simp [sub_mem_boxAt])

theorem tendsto_sum (l : 0 ≤ ℓ) : Tendsto (fun P => ∑ p ∈ primesIn ℓ P, Real.log p / p) atTop (𝓝 ℓ) := by
  simpa [Measure.volume_eq_prod, l, Function.comp_def] using (tendsto_frob_set (O := Ico 0 ℓ ×ˢ univ) (s := (primesIn ℓ ·.1))
    ((Metric.isBounded_Ico ..).prod isCompact_univ.isBounded) (by simp [Measure.volume_eq_prod, (convex_Ico 0 ℓ).addHaar_frontier volume])
    (by simp [sub_lt_iff_lt_add'])).comp (Posn.tendsto_mk_atTop 0)

variable [Sheaves L] [Places L] (D : PrimeDivisors L RayPrime)

theorem window_univ (ℓ P : ℝ) : window D ℓ P univ = .ofReal (∑ p ∈ primesIn ℓ P, Real.log p / p) := by
  simp [window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le]

theorem tendsto_window (l : 0 ≤ ℓ) : Tendsto (fun P => window D ℓ P univ) atTop (𝓝 (.ofReal ℓ)) := by
  simpa only [window_univ] using ENNReal.tendsto_ofReal (tendsto_sum l)

theorem neBot_most : (most D).NeBot := ⟨fun e => by
  exact (ENNReal.ofReal_pos.2 one_pos).ne' <| tendsto_nhds_unique (tendsto_window D zero_le_one) (by simpa using most_iff (Q := fun _ => False) |>.2 (e ▸ eventually_bot) 1)⟩

end Motives.PrimeWeights

theorem exists_pos_eventually_le_window_univ₂ [Sheaves L] [Places L] (D : PrimeDivisors L RayPrime) (l : 0 < ℓ) : ∃ c > 0, ∀ᶠ P in atTop, c ≤ window D ℓ P univ :=
  (exists_between (ENNReal.ofReal_pos.2 l)).imp fun _ h => ⟨h.1, (Motives.PrimeWeights.tendsto_window D l.le).eventually_const_le h.2⟩

end RankTwoForms
