import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomClasses
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.MobiusCoordinate
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.KernelLattice

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Lattices Finset

variable {τ : Scale} {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {p : RayPrime} {n m : ℕ} {s t e ε v ϱ b η ρ : ℝ} {g : G} {φ : G → ℝ}
  (μ : Weight (Fin n → ℕ)) [μ.IsMean] (uniform : ∀ j (f : ℕ → ℝ), (μ fun x => f (x j % p)) = (p : ℝ)⁻¹ * ∑ x ∈ range p, f x)
  (hη : η ∈ Set.Ioc 0 1) (hφ : ∀ h, φ h ∈ Set.Icc 0 1)
include uniform hη hφ

theorem exists_inner (𝒜 : Polys τ K p) (𝒱 : Ultrafilter Q) {I : G × Q → K.Sub Unit} {H : ℕ → K.Sub Unit} (oI : ∀ z, On 𝒜.sitesᶜ (I z))
    (oH : ∀ x, On 𝒜.sitesᶜ (H x)) (rH : ∀ x, rk (H x) = 1 - v) (finite : coord g 1 1 ∉ p.asIdeal)
    (share : ∀ c, p.abv c ≤ 1 → (disc p 2 ρ g c).Nonempty ∧ #(disc p 2 ρ g c) ≤ 2 * (#(row p ρ g) / p : ℝ))
    (near : ∑ h ∈ row p ρ g, (ultrafilterLimitMean 𝒱 fun q => excMod e (H (residue p h)) (I (h, q))) / (η * v) ≤ #(row p ρ g) * (η / 2))
    (most : ∀ y, μ.prob {x | (x · % p).Injective ∧ (∀ j, x j % p ≠ y) ∧
      n * ((ϱ + (e + ϱ)) * v) < 𝒜.rankOn e s ε (x · % p) (fun j => H (x j % p)) + m * b}ᶜ ≤ η / 8)
    (hv : 0 < v) (hε : 0 < ε) (thin : ε ≤ e) (hϱ : 0 < ϱ) (fit : ϱ + (e + ϱ) ≤ 1) (hs : 0 ≤ s) (mass : s + m * ϱ ≤ t) (ht : t ≤ 1)
    (error : ϱ * ϱ + e * b ≤ η * e * v * ϱ) (large : 2 * (n + m) / p ≤ η) :
    ∃ J : Inner p 𝒱 I 𝒜.sites (fun a => 𝒜.kernel Unit 1 (datum.emb a) ϱ) t e (η * e * v * ϱ) (row p ρ g), #J.F = n ∧ (1 - η) * #(row p ρ g) ≤ #J.outside ∧
      n / p * ∑ h ∈ row p ρ g, (φ h - η) ≤ ∑ h ∈ J.inside, φ h := by
  have ultra u w : p.abv (u - w) ≤ max (p.abv u) (p.abv w) := by simpa [sub_eq_add_neg] using p.isNonarchimedean_abv u (-w)
  have he := hε.trans_le thin; have η0 := hη.1
  have t0 : 0 ≤ t := le_trans (by positivity) mass
  obtain ⟨M, name, pole, det, lt, same, onto, res⟩ := exists_name (ρ := ρ) finite
  choose! u int named eqn using onto
  have ha : p.abv (slope g) ≤ 1 := norm_frac (p.mem_ideal.not.1 finite)
  have hw {h} (k : h ∈ row p ρ g) := (norm_along finite k).2
  have cls {x} (l : x < p.1) : (∃ h ∈ row p ρ g, name (along p g h) = x) ∧ #{h ∈ row p ρ g | name (along p g h) = x} ≤ 2 * (#(row p ρ g) / p : ℝ) := by
    rw [← filter_nonempty_iff, show {h ∈ row p ρ g | name (along p g h) = x} = disc p 2 ρ g (slope g + p.gen * u x) by
      ext h; rw [mem_disc finite (int x l), mem_filter]; exact and_congr_right fun k => by rw [← same _ _ (hw k) (int x l), named x l]]
    exact share _ ((p.isNonarchimedean_abv ..).trans (max_le ha (by grw [_root_.map_mul, int x l, mul_one]; exact p.norm_int_le _)))
  have card x : #{h ∈ row p ρ g | name (along p g h) = x} ≤ 2 * (#(row p ρ g) / p : ℝ) :=
    if l : x < p.1 then (cls l).2 else by rw [filter_false_of_mem (by grind), card_empty, Nat.cast_zero]; positivity
  replace same u w (k : p.abv u ≤ 1) (l : p.abv w ≤ 1) :
      if name u = name w then p.abv (u - w) < 1 else p.abv (u - w) = 1 := by
    have := (ultra ..).trans (max_le k l); have := same u w k l; grind
  have close {h h'} (k : h ∈ row p ρ g) (l : h' ∈ row p ρ g) : close p (slope h) (slope h') = if name (along p g h) = name (along p g h') then 2 else 1 := by
    have e := same _ _ (hw k) (hw l); have a := (ultra ..).trans (max_le (hw k) (hw l))
    rw [show along p g h - along p g h' = (slope h - slope h') / p.gen by simp only [along]; ring] at e a
    rw [norm_div_prime] at e
    simp only [Rows.close, ite_eq_left (norm_lt_one_iff.2 a), lt_div_iff₀ (Nat.cast_pos (α := ℝ).2 p.2.pos)]; grind
  let err h := (ultrafilterLimitMean 𝒱 fun q => excMod e (H (residue p h)) (I (h, q))) / (η * v)
  have bdd h : Bdd fun q => excMod e (H (residue p h)) (I (h, q)) := ⟨_, fun _ => (abs_of_nonneg (excMod_nonneg ..)).trans_le (excMod_le_rk ..)⟩
  obtain ⟨x, ⟨inj, out, rank⟩, mean⟩ := exists_inside card (fun _ => lt _) μ uniform hη (most pole) hφ (fun _ => And.left)
    (fun h => div_nonneg (Weight.nonneg _ (fun _ => excMod_nonneg ..) (bdd h)) (mul_pos η0 hv).le) near
  have mod j : x j % p < p := Nat.mod_lt _ p.2.pos
  obtain ⟨Y, le, S, few, key⟩ := 𝒜.exists_kernel (fun _ => oH _) (fun _ => rH _) (name := name) det ha (by simpa only [norm_lt_one] using same)
    (fun j => int _ (mod j)) (fun j => eqn _ (mod j) (out j)) hε thin hϱ fit hs mass ht rank
  replace key {h} (k : h ∈ row p ρ g) := key _ (hw k)
  simp only [add_along, named _ (mod _)] at key
  choose c mem eq using fun j => (cls (mod j)).1
  obtain ⟨N, hN⟩ : ∃ N : K.Mod Unit, N = ball 0 ⊓ (row p ρ g).inf fun h => ball t ⊔ sub (𝒜.kernel Unit 1 (datum.emb (slope h)) ϱ) := ⟨_, rfl⟩
  have lo : ball t ≤ N := hN ▸ le_inf (ball_le_ball t0) (Finset.le_inf fun _ _ => le_sup_left)
  have hi : N ≤ ball 0 := hN ▸ inf_le_left
  have val {h} (k : h ∈ row p ρ g) : N ≤ ball t ⊔ sub (𝒜.kernel Unit 1 (datum.emb (slope h)) ϱ) := hN ▸ inf_le_of_right_le (inf_le k)
  have deep : ball (e + t) ≤ twist e N := by grw [← lo, twist_ball]
  have w := within_ball le (e + t)
  refine ⟨⟨univ.image (slope <| c ·), {h ∈ row p ρ g | name (along p g h) ∈ univ.image (x · % p) ∧ err h ≤ 1},
    {h ∈ row p ρ g | name (along p g h) ∉ univ.image (x · % p) ∪ S}, N, Y, fun h k => (norm_along finite k).1,
    image_subset_iff.2 fun j _ => mem_image_of_mem _ (mem j), filter_subset .., filter_subset .., fun h k => ?_, fun h k => ?_,
    by have := 𝒜.on_kernel; rw [hN]; exact Class.inf _ (by simp) (Class.finsetInf _ fun _ _ => Class.sup _ (by simp) (by simp [this])), hi, lo,
    hN ▸ le_inf le (Finset.le_inf fun h k => (key k).1),
    fun h k => le_antisymm (sup_le (val k) le_sup_right) (sup_le_sup_right lo _), fun h k => ?_, fun h k => ?_⟩, ?_, le_card_outside card ?_, mean⟩
  any_goals simp only [mem_filter, mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at k
  · obtain ⟨j, l⟩ := k.2.1
    exact ⟨_, mem_image_of_mem _ (mem_univ j), by rw [close k.1 (mem j), eq, ite_eq_left l.symm]⟩
  · exact forall_mem_image.2 fun j _ => by rw [close k.1 (mem j), eq, ite_eq_right (Ne.symm (k.2.1 j))]
  · obtain ⟨j, l⟩ := k.2.1
    have r : residue p h = x j % p := (res h k.1 (l ▸ out j)).trans l.symm
    refine (Weight.mono _ (g := fun q => e * ϱ * excMod e (H (residue p h)) (I (h, q))) (fun q => ?_)
      ⟨len Y (twist e N), fun _ => (abs_of_nonneg (len_nonneg ..)).trans_le (len_mono_right _ le_sup_left (w.trans_le deep))⟩ (by have := bdd h; fun_prop)).trans ?_
    · rw [r]; exact (len_mono_right _ (sup_le_sup_right deep _) (w.trans_le le_sup_left)).trans ((key k.1).2.2 j _ (oI _) l.symm)
    · rw [Weight.const_mul]; linear_combination e * ϱ * (div_le_one (mul_pos η0 hv)).1 k.2.2
  · grw [← error, ← (key k.1).2.1 k.2.1 k.2.2, ← len_sup_of_le (Y := ball t) le_sup_right]
    exact len_mono (val k.1) (sup_le_sup_right (sup_le_sup_left deep _) _) (.sup_sup ((ball_within_ball ..).trans_le le_sup_right) .rfl)
  · refine (card_image_of_injective _ fun j k e => inj ?_).trans (card_fin n)
    simp only [← eq, along, show slope (c j) = slope (c k) from e]
  · grw [card_union_le, card_image_le, few, card_fin, Nat.cast_add, large]

end RankTwoForms.Congruence.Rows.Block
