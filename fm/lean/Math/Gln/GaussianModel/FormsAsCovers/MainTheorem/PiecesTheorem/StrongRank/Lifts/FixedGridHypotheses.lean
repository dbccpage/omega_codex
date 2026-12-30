import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.PolesAndSocle

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport GenericFibreTheory.Rational Generic QuaternionForms Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows len_toSpaces)
open Transport.Frame (rowModuleFunctor gauge_eq)
open Robustness.Values (Bed Hall)

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
open Products.Rough (HasLengths Finite' ex dm convex_of convex_add convex_smul)
open Robustness.Values (convex_nsmul)

variable {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] {d : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  {a b c g π π' : Deg H} {η δ m : ℝ} {𝔸 : Axes (𝕐.all.deg H) d} [NeZero d]

variable (Q) in
def IsGrid (k : ℕ) (R : ℕ × ℕ) (v e o : Deg H) (η m : ℝ) : Prop := ∀ q ∈ [(k + (d + 2), 1), (k + (d + 2), 0), (1, 1), ((0 : ℕ), k + (2 * d + 3))], ∃ 𝔸 : Axes (𝕐.all.deg H) d, 𝔸.h = q.1 • v + q.2 • e ∧
  ∀ (y z : ℕ) ⦃a⦄, k + (d + 2) ≤ y ∧ y ≤ R.1 ∧ z ≤ R.2 → y • v + z • e + o = a → koszul 𝔸 Q a ≤ .ofReal η ∧ elen (Q.obj a) ≤ .ofReal m

omit [NeZero d] in
theorem routes_eq {k q} {v e : Deg H} (m : q ∈ routes d k ((k + (d + 2)) • v) e) : ∃ s ∈ [(k + (d + 2), 1), (k + (d + 2), 0), (1, 1), ((0 : ℕ), k + (2 * d + 3))], ∃ y z : ℕ,
    q = (s.1 • v + s.2 • e, y • v + z • e) ∧ (1 ≤ s.1 ∧ s.1 ≤ k + (d + 2) ∧ s.2 ≤ 1) ∧ k + (d + 2) ≤ s.1 + y ∧ y ≤ d * (k + (d + 1)) + (k + (d + 1)) ∧ z ≤ k + (2 * d + 3) := by
  simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at m
  obtain rfl | rfl | rfl := m
  · exact ⟨(k + (d + 2), 1), by simp, 0, 0, by simp, by dsimp only; omega⟩
  · exact ⟨(k + (d + 2), 0), by simp, 0, k + (2 * d + 3), by simp, by dsimp only; omega⟩
  exact ⟨(1, 1), by simp, d * (k + (d + 1)) + (k + (d + 1)), 0, by refine congrArg₂ Prod.mk ?_ ?_ <;> match_scalars <;> field_simp <;> ring, by dsimp only; omega⟩

theorem IsGrid.poles {k} {R : ℕ × ℕ} {v e o : Deg H} (l : IsGrid Q k (R.1 + IsPole.stepCount d * (k + (2 * d + 3)), R.2 + IsPole.stepCount d * (k + (2 * d + 3)))
    v e o η m) (p : IsPole Q π) (q : IsPole Q π') (am : IsAmple (𝕐.all.rich H) v) (ce : IsConvex e.1)
    (co : IsConvex o.1) {s} (mem : s ∈ [(k + (d + 2), 1), (k + (d + 2), 0), (1, 1), ((0 : ℕ), k + (2 * d + 3))]) (size : 1 ≤ s.1 ∧ s.1 ≤ k + (d + 2) ∧ s.2 ≤ 1) :
    ∃ 𝔸 : Axes (𝕐.all.deg H) d, 𝔸.h = s.1 • (v + π) + s.2 • (e + π') ∧ ∀ (y z : ℕ) ⦃a⦄, k + (d + 2) ≤ y ∧ y ≤ R.1 ∧ z ≤ R.2 → y • (v + π) + z • (e + π') + o = a →
      koszul 𝔸 Q a ≤ .ofReal (((d + 2) * 2 ^ IsPole.stepCount d : ℕ) * η) ∧ elen (Q.obj a) ≤ .ofReal m := by
  obtain ⟨𝔸, deg, l⟩ := l s mem
  have cone (y z : ℕ) : IsConvex (y • v + z • e).1 := convex_add (convex_nsmul (show IsConvex v.1 from am.nef) y) (convex_nsmul ce z) rfl
  have pole (y z : ℕ) := (p.nsmul y).add (q.nsmul z)
  have big : IsAmple (𝕐.all.rich H) (s.1 • (v + π) + s.2 • (e + π')) :=
    (Weak.ample H).add (Robustness.Values.ample_nsmul (am.add (show π ∈ (𝕐.all.rich H).nef from p.cv)) size.1) (convex_nsmul (convex_add ce q.cv rfl) _)
  refine ⟨big.axes, rfl, fun y z a b eq => ⟨(pole y z).koszul_le (𝔸 := 𝔸) (pole s.1 s.2) (convex_add (cone y z) co rfl) (deg ▸ cone ..) big (by rw [deg]; module) (by rw [← eq]; module) fun n le => ?_,
    ((pole y z).length_obj_eq_of_isPole (convex_add (cone y z) co rfl) (by rw [← eq]; module)).trans_le (l y z (by omega) rfl).2⟩⟩
  have := Nat.mul_le_mul le (show s.1 ≤ k + (2 * d + 3) by omega); have := Nat.mul_le_mul le (show s.2 ≤ k + (2 * d + 3) by omega)
  exact (l (y + n * s.1) (z + n * s.2) (by omega) (by rw [deg]; module)).1

variable (Q) in
structure IsMapped (k N J : ℕ) (h e o : Deg H) (η δ m : ℝ) : Prop where
  runs : ∀ q ∈ routes d k h e, ∃ 𝔸 : Axes (𝕐.all.deg H) d, 𝔸.h = q.1 ∧ ∀ n ∈ Set.Icc 1 N, koszul 𝔸 Q (n • q.1 + q.2 + o) ≤ .ofReal η ∧ elen (Q.obj (n • q.1 + q.2 + o)) ≤ .ofReal m
  clear : ∃ n > (0 : ℕ), letI t := n • (h + e); Clear Q (t + o) (height d • t + o) η ∧ ∀ b ∈ stops (routes d k h e) N, IsConvex (b - h).1 ∧ IsConvex (t - b).1 ∧ Clear Q (b + o) (t + o) η
  loss : letI u := (k + (2 * d + 3)) • e; ∃ z : Subring.center (𝕐.all.Alg H), z.1 ∈ 𝕐.all.deg H u ∧ ∀ n ∈ Set.Icc 1 J,
    Rk (Q.act (n • h + o) (n • h + u + o) z).hom.ker ⊥ ≤ .ofReal δ ∧ (elen (Q.obj (n • h + u + o))).toReal - (elen (Q.obj (n • h + o))).toReal ≤ δ

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_mapped (k N J : ℕ) : ∃ C > (0 : ℕ), ∃ S : ℕ, ∀ m ≥ 0, ∀ δ > 0, ∃ R : ℕ, ∀ᶠ η in nhdsWithin 0 (.Ioi 0), ∀ {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝕏 : Summit.Model P d}
    {𝕐 : 𝕏.Over} {H} {Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {v e o π π' : Deg H}, IsGrid Q k (S, R) v e o η m → IsPole Q π → IsPole Q π' → IsAmple (𝕐.all.rich H) v → IsConvex e.1 →
    IsConvex o.1 → (∀ a : Deg H, IsConvex a.1 → elen (Q.obj a) ≠ ⊤) → IsMapped Q k N J ((k + (d + 2)) • (v + π)) (e + π') o (C * η) δ m := by
  obtain ⟨A, hA⟩ : ∃ A, N * (k + (d + 2)) + N + (d * (k + (d + 1)) + (k + (2 * d + 3))) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, height d * A + A = B := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, A * (k + (d + 2)) + A + ((d + 1) * B * (k + (d + 2)) + (d + 1) * B) + (J + 1) * (k + (d + 2)) = S := ⟨_, rfl⟩
  refine ⟨(d + 2) ^ ((d + 1) * B) * ((d + 2) * 2 ^ IsPole.stepCount d), by positivity, S + IsPole.stepCount d * (k + (2 * d + 3)), fun m m0 δ pos => ?_⟩
  obtain ⟨T, lose⟩ := exists_loss d J 1 m0 pos
  obtain ⟨R, hR⟩ : ∃ R, S + T * (k + (2 * d + 3)) = R := ⟨_, rfl⟩
  refine ⟨R + IsPole.stepCount d * (k + (2 * d + 3)), ?_⟩
  filter_upwards [lose, self_mem_nhdsWithin] with η lose (η0 : 0 < η) P K _ _ _ 𝕏 𝕐 H Q v e o π π' grid p q am ce co fin
  have cv : IsConvex v.1 := am.nef
  have cone (y z : ℕ) {a} (eq : a = y • (v + π) + z • (e + π')) : a ∈ (𝕐.all.rich H).nef :=
    show IsConvex a.1 from convex_add (convex_nsmul (convex_add cv p.cv rfl) y) (convex_nsmul (convex_add ce q.cv rfl) z) (by rw [eq])
  refine ⟨fun r mem => ?_, ⟨A, by omega, ?_⟩, ?_⟩
  · obtain ⟨s, mem, y, z, rfl, size, _⟩ := routes_eq mem
    refine (grid.poles (R := (S, R)) p q am ce co ‹_› size).imp fun 𝔸 => .imp_right fun l n ⟨one, le⟩ => ?_
    have := Nat.mul_le_mul le size.2.1; have := Nat.mul_le_mul le size.2.2; have := Nat.le_mul_of_pos_left s.1 one
    refine (l (n * s.1 + y) (n * s.2 + z) (by omega) (by dsimp only; module)).imp_left (·.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by positivity))) η0.le
  · obtain ⟨𝔸, deg, l⟩ := grid.poles (R := (S, R)) p q am ce co (.head _) (by dsimp only; omega)
    dsimp only at deg
    have key (y z : ℕ) {a b} (size : k + (d + 2) ≤ y ∧ y ≤ A * (k + (d + 2)) ∧ z ≤ A) (eq : y • (v + π) + z • (e + π') = a) (low : b - a ∈ (𝕐.all.rich H).nef)
        (high : B • 𝔸.h - b ∈ (𝕐.all.rich H).nef) : Clear Q (a + o) (b + o) (((d + 2) ^ ((d + 1) * B) * ((d + 2) * 2 ^ IsPole.stepCount d) : ℕ) * η) := by
      rw [Nat.cast_mul, mul_assoc]
      refine clear_of_koszul_le (𝔸 := 𝔸) B (by rwa [add_sub_add_right_eq_sub]) (by convert add_mem high (cone y z eq.symm) using 1; abel) fun j lt => ?_
      have := Nat.mul_le_mul_right (k + (d + 2)) lt.le
      exact (l (y + j * (k + (d + 2))) (z + j) (by omega) (by rw [← eq, deg]; module)).1
    have := Nat.le_mul_of_pos_left (k + (d + 2)) (show 0 < A by omega); have := Nat.le_mul_of_pos_right A (show 0 < k + (d + 2) by omega)
    obtain ⟨t, tall⟩ := Nat.exists_eq_add_one.2 (height_pos d)
    refine ⟨key (A * (k + (d + 2))) A (by omega) (by module) (cone (t * A * (k + (d + 2))) (t * A) (by rw [tall]; module)) (cone (A * (k + (d + 2))) A (by rw [← hB, deg]; module)), ?_⟩
    rintro _ ⟨r, mem, n, ⟨one, le⟩, rfl⟩
    obtain ⟨s, -, y, z, rfl, size, _⟩ := routes_eq mem
    have := Nat.mul_le_mul le size.2.1; have := Nat.mul_le_mul le size.2.2; have := Nat.le_mul_of_pos_left s.1 one
    have below := cone (a := A • ((k + (d + 2)) • (v + π) + (e + π')) - (n • (s.1 • (v + π) + s.2 • (e + π')) + (y • (v + π) + z • (e + π'))))
      (A * (k + (d + 2)) - (n * s.1 + y)) (A - (n * s.2 + z)) (by rw [sub_nsmul _ (by omega), sub_nsmul _ (by omega)]; module)
    exact ⟨cone (a := n • (s.1 • (v + π) + s.2 • (e + π')) + (y • (v + π) + z • (e + π')) - (k + (d + 2)) • (v + π)) (n * s.1 + y - (k + (d + 2))) (n * s.2 + z)
      (by rw [sub_nsmul _ (by omega)]; module), below,
      key (n * s.1 + y) (n * s.2 + z) (by omega) (by dsimp only; module) below (cone (height d * A * (k + (d + 2))) (height d * A) (by rw [← hB, deg]; module))⟩
  obtain ⟨𝔸, da, la⟩ := grid (k + (d + 2), 0) (by simp); obtain ⟨ℭ, dc, lc⟩ := grid (0, k + (2 * d + 3)) (by simp)
  simp only [zero_smul, add_zero, zero_add] at da dc
  have cc : IsConvex ℭ.h.1 := dc ▸ convex_nsmul ce _
  have row (n : ℕ) : IsConvex (n • 𝔸.h + o).1 := convex_add (convex_nsmul (da ▸ convex_nsmul cv _) n) co rfl
  obtain ⟨z, mem, small⟩ := lose (Q := Q) 𝔸 ℭ ℭ (o := o) cc (by simp)
    (fun n j => fin _ (convex_add (row n) (convex_nsmul cc j) rfl)) fun n ⟨one, le⟩ => by
      have := Nat.mul_le_mul_right (k + (d + 2)) le; have := Nat.le_mul_of_pos_left (k + (d + 2)) one
      refine ⟨(la (n * (k + (d + 2))) 0 (by omega) (by rw [da]; module)).1, fun j l => ?_⟩
      have := Nat.mul_le_mul_right (k + (2 * d + 3)) l
      have k := lc (n * (k + (d + 2))) (j * (k + (2 * d + 3))) (a := n • 𝔸.h + o + j • ℭ.h) (by omega) (by rw [da, dc]; module)
      exact ⟨k.1, k⟩
  refine ⟨(q.nsmul (k + (2 * d + 3))).s * z, by rw [smul_add, ← dc, add_comm]; exact SetLike.mul_mem_graded (q.nsmul _).mem mem, fun n i => ?_⟩
  replace p := p.nsmul (n * (k + (d + 2))); generalize q.nsmul (k + (2 * d + 3)) = q
  rw [(p.add q).length_obj_eq_of_isPole (convex_add (row n) cc rfl) (by rw [da, dc]; module), p.length_obj_eq_of_isPole (b := n • (k + (d + 2)) • (v + π) + o) (row n) (by rw [da]; module)]
  exact (small n i).imp_left (p.ker_le q z mem (row n) cc (by rw [da]; module) (by rw [dc]; module)).trans

end FormsAsCovers.Summit.Prime.Rays
