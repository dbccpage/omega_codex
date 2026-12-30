import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.UnitValue

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over NearSectionPair
open Grand.Limit (Divisors)
open Products.Lat (Divides unit unit_mem divides_units)

local notation "I" => ℕ × ℕ × ℕ

variable {F P : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b e f o Z : Deg H} {B : Ground} {A : B.Tame tripleUltrafilter}
  (c : B.Cell tripleUltrafilter) (m : ℕ) {φ ζ : X.E n₀} {x : Up F}

local notation "𝐡" => Tests.Space.polar H

def IsPoles (f : Deg H) (φ : X.E n₀) : Prop := f.1 = (X.val n₀ · φ) ⊔ 0

namespace IsPoles
variable (h : IsPoles f φ)
include h

theorem isConvex : Grand.Limit.IsConvex f.1 := h ▸ Divisors.sup_mem (Divisors.unit_mem (X.unit n₀ φ)) (Divisors.unit_mem (zero_mem _))

variable (Y) in
theorem joins (k : Grand.Limit.IsConvex a.1) : Joins a (a + f) (1 : I → Y.Ring) ∧ Joins a (a + f) fun _ : I => (unit Y φ).1 := by
  constructor <;> refine ⟨k, k.add h.isConvex, fun _ => ?_⟩ <;> rw [add_sub_cancel_left, h]
  exacts [Y.all.one le_sup_right, unit_mem Y fun _ => le_max_left ..]

variable (Y) in
theorem divides : Divides Y (unit Y <| ![0, φ] ·) f ↑((d + 1 : ℝ) ^ 2 • f) :=
  divides_units Y fun p => by
    rw [h]; exact ⟨Fin.exists_fin_two.2 (by simpa using le_total (X.val n₀ p φ) 0), Set.forall_mem_range.2 (Fin.forall_fin_two.2 (by simp))⟩

variable (Y) in
theorem divides_add (k : IsPoles Z ζ) (miss : ∀ p, X.val n₀ p φ ≤ 0 ∨ X.val n₀ p ζ ≤ 0) : Divides Y (unit Y <| ![0, φ, ζ] ·) ↑(f + Z) ↑((d + 1 : ℝ) ^ 3 • (f + Z)) :=
  divides_units Y fun p => by
    rw [Submodule.coe_add, h, k]; specialize miss p
    exact ⟨Fin.exists_fin_succ.2 (by simp [Fin.exists_fin_two]; grind), Set.forall_mem_range.2 fun i => by fin_cases i <;> simp <;> grind⟩

end IsPoles

variable [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A} {n : Deg H → ℕ}
  (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))

namespace Sites

local notation "𝐬" => size c m R

theorem rk_trans {s t : I → Y.Ring} (p : Joins a b s) (q : Joins b e t) : letI r (a b s) := Mx.rk ((inner R).on c m a b s)
    r a e (t * s) ≤ r a b s ∧ r a e (t * s) ≤ r b e t ∧ r b e t + r a b s ≤ 𝐬 b b + r a e (t * s) := by
  have k := rk_frobenius ((inner R).on c m b e t) ((inner R).on c m b b 1) ((inner R).on c m a b s)
  rw [Inner.on_mul _ N.splits c m (.one p.2) q, Inner.on_mul _ N.splits c m p (.one p.2), mul_one, one_mul] at k
  simp only [← Inner.on_mul _ N.splits c m p q]; exact ⟨Mx.rk_mul_le_right .., Mx.rk_mul_le_left .., k⟩

theorem size_trans (p : Joins a b (1 : I → Y.Ring)) (q : Joins b e (1 : I → Y.Ring)) : 𝐬 a e ≤ 𝐬 a b ∧ 𝐬 a e ≤ 𝐬 b e ∧ 𝐬 b e + 𝐬 a b ≤ 𝐬 b b + 𝐬 a e := by
  simpa only [mul_one] using! rk_trans c m R p q

variable [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (reg : IsRegular M) (base : Grand.Limit.IsConvex o.1)
include reg base

theorem size_mono (h : IsPoles f φ) (p : Grand.Limit.IsConvex a.1) : 𝐬 a a ≤ 𝐬 (a + f) (a + f) := not_lt.1 fun l => by
  have k (k : ℕ) : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → k * (𝐬 a a - 𝐬 (a + f) (a + f)) ≤ 𝐬 a a := by
    induction k with
    | zero => exact fun _ _ => by rw [Nat.cast_zero, zero_mul]; exact Mx.rk_nonneg _
    | succ k ih => intro a p; push_cast; linear_combination ih (a + f) (p.add h.isConvex) + k * size_pencil c m R reg base (h.divides Y) h.isConvex p
  obtain ⟨j, lt⟩ := exists_lt_nsmul (sub_pos.2 l) (𝐬 a a)
  exact (k j a p).not_gt (by rwa [nsmul_eq_mul] at lt)

variable (big : X.IsBig H) (thick : (inner R).IsThick) (band : IsPoles Z ζ) (kills : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → (inner R).on c m a (a + Z) 1 = 0)
include big thick band kills

set_option maxHeartbeats 400000 in
theorem size_step (h : IsPoles f φ) (miss : ∀ p, X.val n₀ p φ ≤ 0 ∨ X.val n₀ p ζ ≤ 0) (mono : T.IsMonomial φ x) (k : Grand.Limit.IsConvex (a - f).1) : 𝐬 (a + f) (a + f) ≤ 𝐬 a (a + f) := by
  have p : Grand.Limit.IsConvex a.1 := sub_add_cancel a f ▸ k.add h.isConvex
  obtain ⟨j, jx⟩ := h.joins Y p
  obtain zero | pos := le_or_gt (𝐬 (a + f) (a + f)) 0
  · exact zero.trans (Mx.rk_nonneg _)
  obtain ⟨u, val⟩ : ∃ u, HasValue c m R x u := by
    have up {a : Deg H} (p : Grand.Limit.IsConvex a.1) := (size_mono c m R reg base h p).trans (size_mono c m R reg base band (h.joins Y p).1.2)
    have both : Grand.Limit.IsConvex (f + Z).1 := h.isConvex.add band.isConvex
    obtain ⟨e, q, high, le⟩ : ∃ e : Deg H, Grand.Limit.IsConvex e.1 ∧ e + o - 2 • (f + Z) = a + f + o ∧ 𝐬 (a + f) (a + f) ≤ 𝐬 e e :=
      have k := (band.joins Y (h.joins Y j.2).1.2).1.2
      ⟨_, (band.joins Y (h.joins Y k).1.2).1.2, by abel, (up j.2).trans (up k)⟩
    obtain ⟨w, l⟩ := size_le c m R (a := e) (f := f + Z) (b := e + Z + f) reg (h.divides_add Y band miss) (by rw [high]; exact j.2.add base) both (by abel) q
    obtain ⟨⟨z, zx⟩, y, yx⟩ := And.intro (band.joins Y q) (h.joins Y q)
    obtain ⟨i, ix⟩ := h.joins Y z.2
    have each : ∀ k, ∃ y : Matrix (Fin ((inner R).n (e + Z))) (Fin ((inner R).n e)) (Op (c.Λ m).L),
        (inner R).on c m (e + Z) (e + Z + f) 1 * y = (inner R).on c m e (e + Z + f) fun _ => unit Y (![0, φ, ζ] k) := Fin.forall_fin_succ.2
      ⟨⟨_, (Inner.on_mul _ N.splits c m z i).trans (by simp; rfl)⟩, Fin.forall_fin_two.2 ⟨⟨0, by
        have := Inner.on_mul (inner R) N.splits c m yx (band.joins Y y.2).1
        rw [kills _ y.2, Matrix.zero_mul, one_mul, add_right_comm] at this; rwa [Matrix.mul_zero]⟩, _, (Inner.on_mul _ N.splits c m zx i).trans (by rw [one_mul]; rfl)⟩⟩
    choose y each using each
    simp only [← each, Matrix.mul_assoc, ← Matrix.mul_sum] at l
    exact exists_hasValue c m R mono big thick i ix (by simpa using h.isConvex) (pos.trans_le (le.trans (size_mono c m R reg base band q))).ne'
      ((size_mono c m R reg base h z.2).trans (l.trans (Mx.rk_mul_le_left ..)))
  obtain ⟨w, l⟩ := size_le c m R reg (h.divides Y) (by rw [one_smul, add_sub_right_comm]; exact k.add base) h.isConvex rfl p
  refine le_of_forall_pos_le_add fun ε z => ?_
  obtain ⟨θ, q, low, high⟩ := (eventually_mem_nhdsWithin.and ((eventually_thick c m R thick p (half_pos z)).and (eventually_thick c m R thick j.2 (half_pos z)))).exists
  obtain ⟨σ, β, s, t, eq⟩ := mono.exists_ratio big q
  obtain ⟨⟨s, -, onto⟩, ⟨s', inj, -⟩, t, -⟩ := And.intro (low s.1 s.2) (And.intro (high s.1 s.2) (low t.1 t.2))
  have i := (h.joins Y s.2).1
  rw [add_right_comm] at i
  have each : ∀ k, ∃ y : Matrix (Fin ((inner R).n (a + θ • 𝐡))) (Fin ((inner R).n a)) (Op (c.Λ m).L),
      (inner R).on c m (a + θ • 𝐡) (a + f + θ • 𝐡) 1 * y = (inner R).on c m (a + f) (a + f + θ • 𝐡) σ * (inner R).on c m a (a + f) fun _ => unit Y (![0, φ] k) :=
    Fin.forall_fin_two.2 ⟨⟨_, (Inner.on_mul _ N.splits c m s i).trans (.trans (by simp) ((Inner.on_mul _ N.splits c m j s').symm.trans (by simp; rfl)))⟩,
      (inner R).on c m a (a + θ • 𝐡) β * Matrix.diagonal fun _ : Fin ((inner R).n a) => u, by
        rw [← Matrix.mul_assoc, Inner.on_mul _ N.splits c m t i, val (by
          rw [add_assoc, add_sub_cancel_left]; exact h.isConvex.add ((convex P).Convex.smul_mem (le_of_lt q) H.2)) (i.mul t) (s'.mul jx) (by simpa only [mul_one, one_mul] using eq)]
        exact (Inner.on_mul _ N.splits c m jx s').symm⟩
  choose y each using each
  have last := rk_frobenius ((inner R).on c m (a + f) (a + f + θ • 𝐡) σ) ((inner R).on c m (a + f) (a + f) 1) (∑ j, (inner R).on c m a (a + f) (fun _ => unit Y (![0, φ] j)) * w j)
  rw [Inner.on_mul _ N.splits c m (.one j.2) s', mul_one] at last
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, ← each, fun k => Inner.on_mul (inner R) N.splits c m (s := fun _ => unit Y (![0, φ] k))
    ⟨p, j.2, fun _ => (add_sub_cancel_left a f).symm ▸ (h.divides Y).mem k⟩ (.one j.2), one_mul] at last
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum] at last
  grw [Mx.rk_mul_le_left] at last
  have x := (rk_trans c m R s i).2.2; have y := (rk_trans c m R j s').1
  simp only [one_mul, mul_one] at x y; unfold size at *; linarith

theorem exists_inverse_of_miss (h : IsPoles f φ) (miss : ∀ p, X.val n₀ p φ ≤ 0 ∨ X.val n₀ p ζ ≤ 0) (mono : ∀ t : ℚ, ∃ x, T.IsMonomial (t • φ) x) (p : Grand.Limit.IsConvex a.1) :
    ∃ w : Matrix (Fin ((inner R).n a)) (Fin ((inner R).n (a + f))) (Op (c.Λ m).L),
      w * (inner R).on c m a (a + f) 1 = (inner R).on c m a a 1 ∧ (inner R).on c m a (a + f) 1 * w = (inner R).on c m (a + f) (a + f) 1 := by
  have j := (h.joins Y p).1
  suffices k : ∀ ε > 0, 𝐬 (a + f) (a + f) = 𝐬 a a ∧ 𝐬 a a ≤ 𝐬 a (a + f) + ε from
    have l := le_of_forall_pos_le_add (k · · |>.2)
    exists_inverse_of_rk (by rw [Inner.on_mul _ N.splits c m (.one p) j, mul_one]) (by rw [Inner.on_mul _ N.splits c m j (.one j.2), mul_one]) l ((k 1 one_pos).1.trans_le l)
  intro ε z
  obtain ⟨⟨θ, pos, near⟩, r, -, dom⟩ := And.intro (eventually_mem_nhdsWithin.and (eventually_thick c m R thick p z)).exists f.2
  obtain ⟨k, many⟩ := exists_lt_nsmul (show 0 < θ from pos) r
  obtain ⟨g, root, rfl, small⟩ : ∃ g, IsPoles g ((k + 1 : ℚ)⁻¹ • φ) ∧ (k + 1) • g = f ∧ Grand.Limit.IsConvex (θ • 𝐡 - g).1 :=
    ⟨(k + 1 : ℝ)⁻¹ • f, funext fun p => by rw [Submodule.coe_smul, h]; simp [Val.map_rat, mul_max_of_nonneg _ _ (show 0 ≤ (k + 1 : ℝ)⁻¹ by positivity)],
      by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, smul_inv_smul₀ (by positivity)], by
        rw [show θ • 𝐡 - (k + 1 : ℝ)⁻¹ • f = (k + 1 : ℝ)⁻¹ • (r • 𝐡 - f + ((k + 1) * θ - r) • 𝐡) by match_scalars <;> field_simp; ring]
        exact (convex P).Convex.smul_mem (by positivity) (add_mem dom ((convex P).Convex.smul_mem (by rw [nsmul_eq_mul] at many; linarith [show 0 < θ from pos]) H.2))⟩
  obtain ⟨x, mono⟩ := mono (k + 1)⁻¹
  have step {a : Deg H} (p : Grand.Limit.IsConvex a.1) := size_step (a := a + g) c m R reg base big thick band kills root
    (fun p => (miss p).imp_left fun l => by rw [Val.map_rat]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) l) mono (by rwa [add_sub_cancel_right])
  have same {a : Deg H} (p : Grand.Limit.IsConvex a.1) : 𝐬 (a + g) (a + g) = 𝐬 a a := by
    have q := (root.joins Y p).1.2
    linarith [step p, (size_trans c m R (.one q) (root.joins Y q).1).1, size_pencil c m R reg base (root.divides Y) root.isConvex p, size_mono c m R reg base root p]
  have all (k : ℕ) : Joins a (a + k • g) (1 : I → Y.Ring) ∧ 𝐬 (a + k • g + g) (a + k • g + g) = 𝐬 a a ∧ 𝐬 a a ≤ 𝐬 a (a + k • g + g) + ε := by
    induction k with
    | zero =>
      obtain ⟨s, mem, u, -⟩ := Free.exists_scalar Y small
      have i := (root.joins Y p).1
      have t : Joins (a + g) (a + θ • 𝐡) fun _ : I => s := ⟨i.2, p.add ((convex P).Convex.smul_mem (le_of_lt pos) H.2), fun _ => by rwa [add_sub_add_left_eq_sub]⟩
      rw [zero_smul, add_zero]
      exact ⟨.one p, same p, (near (add_sub_cancel_left a (θ • 𝐡) ▸ (t.mul i).mem) (by rw [mul_one, ← steady_apply]; exact u.map _)).2.1.trans (add_le_add (rk_trans c m R i t).1 le_rfl)⟩
    | succ k ih =>
      have i := mul_one (1 : I → Y.Ring) ▸ (root.joins Y ih.1.2).1.mul ih.1
      rw [succ_nsmul, ← add_assoc]
      exact ⟨i, (same i.2).trans ih.2.1, by linarith [step ih.1.2, same i.2, (size_trans c m R i (root.joins Y i.2).1).2.2, ih.2.2]⟩
  rw [succ_nsmul, ← add_assoc]; exact (all k).2

end FormsAsCovers.Summit.Prime.Yoneda.Sites
