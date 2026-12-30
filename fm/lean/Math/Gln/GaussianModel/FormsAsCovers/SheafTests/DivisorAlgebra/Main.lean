import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Fibre
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Finite

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.Variety Grand.Limit FormsAsCovers.Graph Filter Topology

abbrev Filtration.sheaves {P A : Type} [Ring A] {Y : Space P} {d : ℕ} [NeZero d] (F : Filtration Y d A) (H : Y.Convex) (R : Type) [Ring R] [Algebra ℚ R]
    [RamanujanBound.BigLength R] : Sheaves P := (F.cox H).sheaves (F.regular H) R

theorem Filtration.nef_of_dom {P A : Type} [Ring A] {Y : Space P} {d : ℕ} [NeZero d] (F : Filtration Y d A) {H : Y.Convex} (R : Type) [Ring R] [Algebra ℚ R]
    [RamanujanBound.BigLength R] {u} {c : ℝ} (p : 0 ≤ c) (m : u ∈ Y.Convex) (h : c • H.1 - u ∈ Y.Convex) : u ∈ (F.sheaves H R).Nef :=
  (F.mem_nef H).2 ⟨m, c, add_mem (Y.Convex.smul_mem p H.2) m, h⟩

theorem Space.exists_countable_of_eventually_rich {P : Type} {Y : Space P} {Q : Sheaves P → Prop} (h : ∀ᶠ T in Y.rich, Q T) :
    ∃ s ⊆ (Y.Convex : Set (P → ℝ)), s.Countable ∧ ∀ T : Sheaves P, s ⊆ T.Nef → Q T := by
  obtain ⟨S, l, c, k⟩ := mem_countableGenerate_iff.1 h
  choose! u m e using l
  exact ⟨u '' S, Set.image_subset_iff.2 m, c.image u, fun T h => k fun s m => e m ▸ h ⟨s, m, rfl⟩⟩

theorem exists_dominates {P : Type} [Divisors P] {s : Set (P → ℝ)} (c : s.Countable) (h : ∀ u ∈ s, IsConvex u) :
    ∃ H : P → ℝ, IsConvex H ∧ ∀ u ∈ s, ∃ c > (0 : ℝ), IsConvex (c • H - u) := by
  classical
  have := c.to_subtype
  obtain ⟨ε, pos, _, sum, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero s
  replace sum := (NNReal.hasSum_coe.2 sum).summable
  have series (f : s → P → ℝ) (c : ∀ i, IsConvex (f i)) (l : ∀ p i, ‖f i p‖ ≤ ε i * majorant p) : IsConvex fun p => ∑' i, f i p := Divisors.limit_mem fun δ q => by
    obtain ⟨t, k⟩ := ((tendsto_tsum_compl_atTop_zero fun i => (ε i : ℝ)).eventually_le_const q).exists
    refine ⟨∑ i ∈ t, f i, Finset.sum_induction _ IsConvex (fun _ _ => Divisors.add_mem) (.of_unit (zero_mem _)) fun i _ => c i, fun p => ?_⟩
    rw [Finset.sum_apply, ← ((sum.mul_right _).of_norm_bounded (l p)).sum_add_tsum_subtype_compl t, add_sub_cancel_left]
    exact (tsum_of_norm_bounded ((sum.subtype (· ∉ t)).hasSum.mul_right _) fun i => l p i).trans (mul_le_mul_of_nonneg_right k (majorant_pos p).le)
  have (u : s) : ∃ a > (0 : ℝ), ∀ p, ‖(a • u.1) p‖ ≤ ε u * majorant p := by
    obtain ⟨M, l⟩ := Divisors.exists_le (h u u.2)
    obtain ⟨a, z, k⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 (pos u)) M
    exact ⟨a, z, fun p => by rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg z.le, Real.norm_eq_abs]; nlinarith [l p, majorant_pos p]⟩
  choose a z l using this
  have cv (u : s) : IsConvex (a u • u.1) := Divisors.smul_mem (z u).le (h u u.2)
  refine ⟨_, series _ cv fun p u => l u p, fun u m => ⟨(a ⟨u, m⟩)⁻¹, inv_pos.2 (z _), ?_⟩⟩
  refine IsConvex.congr (Divisors.smul_mem (inv_pos.2 (z ⟨u, m⟩)).le (series (fun v => if v = ⟨u, m⟩ then 0 else a v • v.1)
    (fun v => by split; exacts [.of_unit (zero_mem _), cv v]) fun p v => by split; exacts [norm_zero.trans_le ((norm_nonneg _).trans (l v p)), l v p])) fun p => ?_
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, ((sum.mul_right _).of_norm_bounded (l · p)).tsum_eq_add_tsum_ite ⟨u, m⟩]
  simp [ite_apply, mul_add, (z _).ne']

variable {K P : Type} [GaussianFoundations.Laurent.OpField K] {d : ℕ} [Meets d P] {u U V : P → ℝ}

theorem tendsto_volume_sup (m : u ∈ units P) (a : IsConvex U) (b : IsConvex V) (l : ∀ p, u p ≤ 0 → V p ≤ U p) :
    Tendsto (fun k : ℕ => volume (V ⊔ (U + k • (u ⊔ 0))) - volume (U + k • (u ⊔ 0))) atTop (𝓝 0) := by
  have cv {u} (m : u ∈ units P) : IsConvex (u ⊔ 0) := Divisors.sup_mem (Divisors.unit_mem m) (Divisors.unit_mem (zero_mem _))
  have null {f : P → ℝ} (h : IsDivisor f) (z : ∀ p, u p ≤ 0 → f p = 0) : cl f * cl (u ⊔ 0) = 0 := by
    rw [show cl (u ⊔ 0) = cl (-u ⊔ 0) from sub_eq_zero.1 ((cl_parts u).symm.trans (Meets.cl_unit m))]
    exact cl_mul_cl h (cv (neg_mem m)).isDivisor fun p => (le_total (u p) 0).imp (z p) fun _ => by simpa
  let D p := max (V p - U p) 0
  have div : IsDivisor D := (b.isDivisor.sub a.isDivisor).max .zero
  have v : IsVertical (u ⊔ 0) D := ⟨cv m, le_sup_right, div, fun _ => le_max_right .., fun x => by rw [null div (by simpa [D]), zero_mul, map_zero]⟩
  obtain ⟨B, h⟩ := exists_parts (cv m) le_sup_right
  replace h := h D div v.nonneg
  have t := h (∑ i ∈ .range (d + 1), cl V ^ i * cl U ^ (d + 1 - 1 - i))
  rw [h.eq_zero v (.of_forall (by simpa [D]))] at t
  refine Tendsto.congr (fun k => ?_) (zero_div ((d + 1).factorial : ℝ) ▸ (t.comp tendsto_natCast_atTop_atTop).div_const (d + 1).factorial)
  rw [volume, volume, ← sub_div, ← map_sub, ← geom_sum₂_mul, ← map_sub, mul_comm, Function.comp]
  set W := U + k • (u ⊔ 0)
  have w : IsDivisor W := (a.isDivisor.add ((cv m).isDivisor.const_mul k)).congr fun _ => by simp [W]
  have sup : IsDivisor (V ⊔ W) := b.isDivisor.max w
  have e : Graph.cut (u ⊔ 0) k D = V ⊔ W - W := funext fun p => by
    have : 0 ≤ k * max (u p) 0 := by positivity
    simp [Graph.cut, W, D]; grind
  have x : cl (V ⊔ W - W) * cl (V ⊔ W - V) = 0 := cl_mul_cl (sup.sub w) (sup.sub b.isDivisor) fun p => by dsimp only [Pi.sub_apply, Pi.sup_apply]; grind
  have y := null (f := V ⊔ W - W) (sup.sub w) fun p h => by simp [W, h, l p h]
  have pow {c s t : Graph.Cycle P} (h : c * (s - t) = 0) (n : ℕ) : c * s ^ n = c * t ^ n := by
    obtain ⟨q, e⟩ := sub_dvd_pow_sub_pow s t n; linear_combination q * h + c * e
  rw [map_sub cl _ V] at x
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine congrArg (deg · / _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_assoc, ← pow x, mul_right_comm, ← pow (s := cl W) (t := cl U) (by rw [← map_sub, add_sub_cancel_left, map_nsmul, mul_smul_comm, y, smul_zero])]
  ring

section
variable {E : Type} [AddCommGroup E] [Module ℚ E] {k : ℕ} (X : Variety K E k) {R : Val E → ℝ} {φ : E}

theorem Γ_le_sup (p : IsPolytope (R - fun G => max (G φ) 0)) : X.Γ (R + fun G => max (G φ) 0) ≤ X.Γ R ⊔ (X.Γ R).map (X.act (X.unit φ)) := by
  have q : IsPolytope fun G : Val E => G φ := ⟨{φ}, by simp, rfl⟩
  rw [X.map_Γ]
  refine .trans (X.Γ_mono ?_) ((X.Γ_exact (p.add q) φ).2.ge.trans ((sup_comm ..).trans_le (sup_le_sup (X.Γ_mono ?_) (X.Γ_mono ?_)))) <;> intro G <;> dsimp <;> grind

theorem mem_Γ_of_unit (p : IsPolytope R) {v} (a : v ∈ X.Γ (R + fun G => max (G φ) 0)) (b : X.unit φ • v ∈ X.Γ (R + fun G => max (G φ) 0)) : v ∈ X.Γ R := by
  have := X.unit_mem (φ := -φ) (fun _ => le_rfl) _ _ b
  rw [smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_smul] at this
  exact (X.Γ_exact p φ).1.le ⟨a, X.Γ_mono (fun G => by simp; grind) this⟩

end

namespace Stage
variable {S : ℕ → Stage K P}

theorem isFibre (big) (m : u ∈ units P) {φ : ∀ n, (S n).E} (e : ∀ᶠ n in late, ((S n).val · (φ n)) = u) {A : Set P} (h : ∀ p, p ∈ A ↔ u p ≤ 0) :
    (tower S big).IsFibre A (u ⊔ 0) (fun n G => max (G (φ n)) 0) (Tower.scalar fun n => Sec.cenUnit (S n).X (φ n)) :=
  { near := Near.sup (Q := fun n G => G (φ n)) ⟨.of_unit m, fun n => ⟨{φ n}, by simp, rfl⟩, .of_eq e⟩ .zero
    nonneg _ _ := le_max_right ..
    zero p := max_eq_right ((h p).1 p.2)
    mem n := (S n).X.unit_mem fun _ => le_max_left ..
    unit := Pi.isUnit_iff.2 fun n => (S n).X.unit.val_isUnit (φ n)
    sup {n _} := Γ_le_sup (S n).X
    inf {n _ _} p := mem_Γ_of_unit (S n).X p
    small := fun ⟨_, a⟩ ⟨_, b⟩ l _ p => ((tendsto_volume_sup m a.1 b.1 fun p k => l ⟨p, (h p).2 k⟩).eventually_lt_const p).exists }

variable (K P) in
def Exist : Prop := ∀ s : Set (P → ℝ), s.Finite → s ⊆ units P → ∃ S : Stage K P, ∀ u ∈ s, S.Has u

theorem Exist.stages (h : Exist K P) {s : Set (P → ℝ)} (c : s.Countable) (l : s ⊆ units P) : ∃ S : ℕ → Stage K P, ∀ u ∈ s, ∀ᶠ n in late, (S n).Has u := by
  obtain ⟨f, k⟩ := Set.countable_iff_exists_subset_range.1 c
  choose S e using fun n => h (f '' .Iic n ∩ s) (Set.toFinite _) fun _ m => l m.2
  exact ⟨S, fun u m => let ⟨i, q⟩ := k m; Nat.hyperfilter_le_atTop ((eventually_ge_atTop i).mono fun n l => e n u ⟨⟨i, l, q⟩, m⟩)⟩

theorem exists_polar {s : Set (P → ℝ)} (c : s.Countable) (h : ∀ u ∈ s, IsConvex u) (m : U ∈ s) (pos : 0 < volume (U ⊔ 0)) :
    ∃ (H : P → ℝ) (t : Set (P → ℝ)), t.Countable ∧ t ⊆ units P ∧ ∀ S : ℕ → Stage K P, (∀ u ∈ t, ∀ᶠ n in late, (S n).Has u) →
      ∃ big, H ∈ (tower S big).space.Convex ∧ ∀ u ∈ s, u ∈ (tower S big).space.Convex ∧ ∃ c > (0 : ℝ), c • H - u ∈ (tower S big).space.Convex := by
  obtain ⟨H, cv, dom⟩ := exists_dominates c h
  choose! a p dom using dom
  let s' := insert H (s ∪ (fun u => a u • H - u) '' s)
  choose! t l count near using fun u (m : u ∈ s') => exists_near (K := K) (u := u) (by grind)
  refine ⟨H, ⋃ u ∈ s', t u, ((c.union (c.image _)).insert H).biUnion count, Set.iUnion₂_subset l, fun S k => ?_⟩
  replace near u m := near u m S fun v n => k v (Set.mem_biUnion m n)
  exact ⟨⟨U, (near U (.inr (.inl m))).imp fun _ h => ⟨h, pos⟩⟩, near H (.inl rfl), fun u m => ⟨near u (.inr (.inl m)), a u, p u m, near _ (.inr (.inr ⟨u, m, rfl⟩))⟩⟩

theorem exists_algebra_convex_divisors_act {A : Set P} {Y : Space A} (lift : ∀ v ∈ Y.Convex, ∃ u : P → ℝ, IsConvex u ∧ v = u ∘ (↑)) {Q : Sheaves A → Prop} (h : ∀ᶠ T in Y.rich, Q T)
    (cv : IsConvex U) (pos : 0 < volume (U ⊔ 0)) :
    ∃ (H : P → ℝ) (t : Set (P → ℝ)), t.Countable ∧ t ⊆ units P ∧ ∀ S : ℕ → Stage K P, (∀ u ∈ t, ∀ᶠ n in late, (S n).Has u) →
      ∃ big, H ∈ (tower S big).space.Convex ∧ ∀ H' : ((tower S big).space.onSet A).Convex, H'.1 - H ∘ (↑) ∈ ((tower S big).space.onSet A).Convex →
        ∀ {B : Type} [Ring B] (F : Filtration _ (d + 1) B) (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R], Q (F.sheaves H' R) := by
  obtain ⟨s, l, c, q⟩ := Space.exists_countable_of_eventually_rich h
  choose! f a e using fun v (m : v ∈ s) => lift v (l m)
  obtain ⟨H, t, c, l, k⟩ := exists_polar (K := K) ((c.image f).insert U) (by grind) (.inl rfl) pos
  refine ⟨H, t, c, l, fun S m => (k S m).imp fun big => And.imp_right fun k H' b _ _ F R _ _ _ => q _ fun v m => ?_⟩
  obtain ⟨n, c, p, k⟩ := k _ (.inr ⟨v, m, rfl⟩)
  rw [e v m]
  refine F.nef_of_dom R p.le ⟨_, n, rfl⟩ ?_
  convert add_mem (PointedCone.smul_mem _ p.le b) ⟨_, k, rfl⟩ using 1
  ext; simp; ring

end Stage
end FormsAsCovers.Tests
