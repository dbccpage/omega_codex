import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open scoped UpperHalfPlane Nat
variable {τ : Bool → ℍ} {m ν : ℕ}

theorem apart_aux (T : Test τ) (hν : 0 < ν) (f) : Apart (τ f) ((T.probe ν).grid f) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ n ⟨w, hw⟩
  have : (ν : ℂ) ≠ 0 := mod_cast hν.ne'
  have key : period (τ f) ((ν : ℤ) • w - ((p.1.1 : ℤ), (p.2.1 : ℤ)) + ((q.1.1 : ℤ), (q.2.1 : ℤ))) = T.grid f i - T.grid f j := by
    rw [map_add, map_sub, map_zsmul, hw]
    simp only [smallPeriod, zsmul_eq_mul, Int.cast_natCast]; field_simp; ring
  obtain rfl : i = j := by_contra fun h => T.apart f h ⟨_, key⟩
  rw [sub_self, map_eq_zero_iff _ (period_injective _)] at key
  have eq {a b : Fin ν} {z : ℤ} (h : ν * z - a.1 + b.1 = 0) : a = b :=
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 ⟨-z, by linarith⟩) a.2 b.2)
  exact n (Prod.ext rfl (Prod.ext (eq congr($key.1)) (eq congr($key.2))))

@[ext] structure Entries (m : ℕ) where
  (a b c e : Bool → ℕ)
  det (f) : a f * c f = a f * e f + 4 * b f ^ 2
  pos (f) : 0 < a f ∧ 0 < b f ∧ 0 < e f
  lt_side (f) : a f + 4 * b f < 8 * m ∧ c f + b f < 8 * m

instance : Finite (Entries m) := by
  refine .of_injective (β := Set.Iic fun _ : Bool => (8 * m, 8 * m, 8 * m, 8 * m)) (fun E => ⟨fun f => (E.a f, E.b f, E.c f, E.e f), fun f => ?_⟩) fun E F h => ?_
  · have : E.e f ≤ E.c f := Nat.le_of_mul_le_mul_left (by rw [E.det]; omega) (E.pos f).1
    have := E.lt_side f
    simp only [Prod.mk_le_mk]; omega
  · replace h := congrArg Subtype.val h
    simp only [funext_iff, Prod.mk.injEq] at h
    ext f <;> simp [h f]

@[reducible] def Entries.test (E : Entries m) {z : Bool → Fin (8 * m) → ℂ} (ap : ∀ f, Apart (τ f) (z f)) : Test τ := { E with side := 8 * m, grid := z, apart := ap }

theorem exists_multiple {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) : ∃ n : ℕ, x ≤ u * n ∧ u * n ≤ x + u :=
  ⟨⌈x / u⌉₊, (div_le_iff₀' hu).1 (Nat.le_ceil _), by
    calc _ ≤ u * (x / u + 1) := by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
      _ = _ := by field_simp⟩

theorem exists_entries {k : ℕ} {u T : ℝ} (hk : 1000 ≤ k) (hν : 0 < ν) (hu : u = (2 * k)! * ν ^ 2) (hT : T = k * u) {a h c : Bool → ℝ}
    (ha : ∀ f, |a f| ≤ T / 100) (hh : ∀ f, |h f| ≤ T / 100) (hc : ∀ f, |c f| ≤ T / 100) : ∃ E : Entries ((2 * k)! * k), ∀ f,
      ν ^ 2 * E.a f - T - a f ∈ Set.Icc (6 * u) (7 * u) ∧ 2 * (ν ^ 2 * E.b f) - 2 * T - h f ∈ Set.Icc (2 * u) (4 * u) ∧
        ν ^ 2 * E.c f - 5 * T - c f ∈ Set.Icc (6 * u) (7 * u) := by
  have p : 0 < u := by rw [hu]; positivity
  have l : 1000 * u ≤ T := by rw [hT]; gcongr; exact_mod_cast hk
  simp only [abs_le] at ha hh hc
  choose α hα using fun f => exists_multiple (x := T + a f + 6 * u) p (by linarith [ha f])
  choose β hβ using fun f => exists_multiple (x := T + h f / 2 + u) p (by linarith [hh f])
  choose γ hγ using fun f => exists_multiple (x := 5 * T + c f + 6 * u) p (by linarith [hc f])
  have lt {x y : ℕ} (h : u * x < u * y) : x < y := by exact_mod_cast lt_of_mul_lt_mul_left h p.le
  have sizes (f) : 0 < α f ∧ α f < 2 * k ∧ 0 < β f ∧ α f + 4 * β f < 8 * k ∧ γ f + β f < 8 * k := by
    refine ⟨lt ?_, lt ?_, lt ?_, lt ?_, lt ?_⟩ <;> push_cast <;> linarith [hα f, hβ f, hγ f, ha f, hh f, hc f]
  have det (f) : 4 * β f ^ 2 < α f * γ f := by
    refine lt (lt_of_mul_lt_mul_left ?_ p.le)
    have : 0 < T := by linarith
    calc _ = 4 * (u * β f) ^ 2 := by push_cast; ring
      _ ≤ 4 * (51 / 50 * T) ^ 2 := by gcongr 4 * ?_ ^ 2; linarith [hβ f, hh f]
      _ < 99 / 100 * T * (49 / 10 * T) := by nlinarith
      _ ≤ u * α f * (u * γ f) := by gcongr ?_ * ?_ <;> linarith [hα f, hγ f, ha f, hc f]
      _ = _ := by push_cast; ring
  choose q hq using fun f => Nat.dvd_factorial (sizes f).1 (sizes f).2.1.le
  choose d hd using fun f => Nat.exists_eq_add_of_lt (det f)
  have hK := (2 * k).factorial_pos
  generalize (2 * k)! = K at *
  refine ⟨⟨fun f => K * α f, fun f => K * β f, fun f => K * γ f, fun f => q f * (d f + 1), fun f => ?_, fun f => ?_, fun f => ?_⟩, fun f => ?_⟩
  · linear_combination K ^ 2 * hd f + K * (d f + 1) * hq f
  · exact ⟨mul_pos hK (sizes f).1, mul_pos hK (sizes f).2.2.1, mul_pos (Nat.pos_of_mul_pos_left (hq f ▸ hK)) (by omega)⟩
  · constructor <;> nlinarith only [hK, (sizes f).2.2.2.1, (sizes f).2.2.2.2]
  · subst hu
    push_cast
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [hα f, hβ f, hγ f]
