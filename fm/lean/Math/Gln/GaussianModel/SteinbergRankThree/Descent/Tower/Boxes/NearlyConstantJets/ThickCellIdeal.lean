import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.CellIdeals
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.BallMass.HammingIdealPowers

namespace SteinbergRankThree.Descent.Tower.Steady
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology
open RankTwoForms (Fun Surf SubsystemClass subsystemClassMk)
open RankTwoForms.Surf

theorem exists_close (f : ℝ → ℝ) {d ε : ℝ} (p : 0 < d) (e : 0 < ε) : ∃ a b, 0 < a ∧ a < b ∧ b < d ∧ f a < f b + ε := by
  by_contra! no
  refine p.not_ge (Cardinal.Real.Ioo_countable_iff.1 ((Set.mapsTo_univ (fun a => ⌊f a / ε⌋) _).countable_of_injOn (StrictAntiOn.injOn ?_) Set.countable_univ))
  intro a m b n l
  rw [Int.lt_iff_add_one_le, ← Int.floor_add_one, div_add_one e.ne']
  exact Int.floor_mono (by grw [no a b m.1 l n.2])

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {M : Surf k} (z : Frozen M.V.const M.V.field v)

def Frozen.Linear (ζ : Profile G) (e : M.SystemClass₂) : Prop := ∀ T ∈ v.frames, ∀ t ≥ (0 : ℝ), S.Fits T (t • ζ) →
  (∀ᶠ α in thin G, M.Ideal (z.cell T (t • ζ) α)) ∧ Tendsto (fun α => M.div (z.cell T (t • ζ) α)) (thin G) (𝓝 (t • e))

variable [IsRich k] {ξ : M.SystemClass₂} {I : ℕ → SubsystemClass (Fun k)} {u : ℕ → ℕ} {l : Filter ℕ} {c : ℝ} {T : Frame Ω G P} {ζ ζ' β γ δ : Profile G}

theorem Frozen.eventually_share_lt (linear : ∀ B ≤ ζ, ∃ e, z.Linear B e) (nef : Nef ξ) (ideal : ∀ n, M.Ideal (I n)) (c0 : 0 < c)
    (mass : ∀ᶠ n in l, 0 < u n ∧ c * u n ≤ dot ξ (M.div (I n))) (m : T ∈ v.frames) (f : S.Fits T ζ) (inside : ζ'.Inside ζ) (z0 : 0 < ζ' 1)
    (thin : ∀ B, ζ' ≤ B → B ≤ ζ → ∀ᶠ α in thin G, Tendsto (fun n => (M.exact ξ (I n)).share (z.cell T B α ^ u n)) l (𝓝 0))
    (room : Room γ β ζ δ) (b0 : 0 < β 1) (g0 : γ ≠ 0) (gd : γ ≤ δ) (zd : ζ ≤ δ) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ n in l, ∀ T' ∈ v.frames, S.Fits T' ((u n : ℝ) • δ) → (M.exact ξ (I n)).share (z.cell T' ((u n : ℝ) • δ) ((u n : ℝ) • γ)) < ε := by
  obtain ⟨d, d0, low⟩ := inside
  choose e lin using fun a => linear _ (ζ.lower_le_self a)
  obtain ⟨η, n0, eq⟩ : ∃ η > 0, 4 * η = ε / 2 * c := ⟨ε / 8 * c, by positivity, by ring⟩
  obtain ⟨a, b, a0, ab, bd, close⟩ := exists_close (fun a => dot ξ (e a)) d0 n0
  replace low : ζ' ≤ ζ.lower a := low.trans (lower_le_lower le_rfl (by linarith))
  have nested : (ζ.lower b).Inside (ζ.lower a) := ⟨b - a, by linarith, fun g => by simp; grind⟩
  obtain ⟨i, t⟩ := lin a T m 1 zero_le_one (by simpa using f.lower a)
  simp only [real_one_smul, one_smul] at i t
  obtain ⟨α, i, upper, lim, r⟩ := (i.and <| ((tendsto_const_nhds.dot t).eventually_le_const (lt_add_of_pos_right (dot ξ (e a)) n0)).and <|
    (thin _ low (ζ.lower_le_self a)).and (thin_thin_room nested (z0.trans_le (low 1)))).exists
  filter_upwards [mass, lim.eventually_lt_const (half_pos e0)] with n ⟨u0, mass⟩ small T' m' f'
  have u1 : (1 : ℝ) ≤ u n := by simpa
  have fit {B} (l : B ≤ δ) : S.Fits T' ((u n : ℝ) • B) := f'.mono fun g => by simpa [u0] using l g
  have fz : S.Fits T' ζ := (fit zd).mono fun g => by simpa using le_mul_of_one_le_left (ζ.nonneg g) u1
  have fb := fit ((ζ.lower_le_self b).trans zd)
  obtain ⟨j, t⟩ := lin b T' m' _ (Nat.cast_nonneg _) fb
  obtain ⟨β', j, lower, r, under⟩ := (j.and <| ((tendsto_const_nhds.dot t).eventually_const_le (sub_lt_self (dot ξ _) n0)).and <|
    r.and (thin_le (B := (u n : ℝ) • β) (by simpa [u0]))).exists
  have big := room.app ⟨u n, .refl _, by simpa, .id _⟩
  have app (B : Profile G) : Scaling.app ⟨u n, .refl _, by simpa, .id _⟩ B = (u n : ℝ) • B := by ext; simp; exact .inl rfl
  simp only [app] at big
  replace big := big.mono (γ' := (u n : ℝ) • ζ.lower b) le_rfl under (by rw [← app, ← app, Scaling.app_le_app]; exact ζ.lower_le_self b) le_rfl
  have first := (z.lies m' T'.countable le_rfl big m' f' f' fb).share_pow_le (M.exact ξ (I n)) T'.countable (z.on_value m' _) (z.on_space m') (z.on_lift m' _)
    (z.over_cell m' (fit gd) (area_pos.1 (by simp [area_pos.2 g0, u0])) _) j.isOver 1
  rw [pow_one, pow_one] at first
  refine first.trans_lt ?_
  have p := i.pow (u n)
  have within : M.localShare (z.cell T' ((u n : ℝ) • ζ.lower b) β') (z.cell T (ζ.lower a) α ^ u n) ≼ 0 := by
    obtain ⟨V, Z, N, A, R, e, -, ⟨d, oz, on, oa, -⟩, kr, l, h⟩ := z.lies_pow m' r m (fz.lower a) (f.lower a) fb
    rw [← e] at p ⊢
    have s := d.subset_compl_right
    exact Mass.localShare_nonpos p.toFixedSub j ⟨oz, on, oa, On.mono (z.on_value m' _) s, On.mono (z.on_space m') s, On.mono (z.on_lift m' _) s⟩ kr l h
  have triangle := (localShare_triangle (ideal n) p j.toFixedSub).2 nef
  replace within := within.2 nef
  rw [localShare_swap (_ ^ _), div_pow i] at triangle
  simp only [dot_add_right, dot_sub_right, dot_smul_right, dot_zero_right, (ideal n).isExact nef p.toFixedSub, (ideal n).isExact nef j.toFixedSub] at triangle within lower
  have pos : 0 < dot ξ (M.div (I n)) := lt_of_lt_of_le (by positivity) mass
  refine lt_of_mul_lt_mul_right (triangle.trans_lt ?_) pos.le
  linear_combination small * dot ξ (M.div (I n)) + within + lower + (u n : ℝ) * (upper + close.le) + ε / 2 * mass + (u n : ℝ) * eq + 2 * η * u1 + n0.le

end SteinbergRankThree.Descent.Tower.Steady
