import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Line.DiagonalMultiples
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Line.Tripod

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Moduli Maass Planes Lin.Sub Filter Topology Set Real
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {κ κ' : Type} [Finite κ] [Finite κ'] {M M' : Width τ} {c c' ε η ρ : ℝ}

theorem line_move (F : Frame W M) (g) : line κ (F.move g) c = (line κ F c).map (perm g ·) := by simp [line, Rough.map, Planes.Frame.move, Acts.map_kernel]

variable [M.Linear] [M'.Linear]

theorem on_line (F : Frame W M) : (line κ F c).In (On F.sites) := ⟨Class.bot _, fun _ => ⟨F.on_kernel, F.on_kernel, F.on_kernel⟩⟩

theorem near_line (F : Frame W M) (p : 0 < ε) (m : c ∈ Ioc 0 (ε * Nat.card κ)) : (line κ F c).Near ε :=
  near_of_rk F (Emb.id L).toSpec p m fun _ _ _ => rfl

theorem Pair.exists_graph (P : Pair W M M') [Nonempty κ] [Nonempty κ'] {d} {T : ℕ} (p : 0 < c) (p' : 0 < c') (q : 0 < η) (r : M.Ratio d (c * η))
    (r' : M'.Ratio d (c' * (ρ * η))) (l : T * (c * η) < Nat.card κ) (l' : T * (c' * (ρ * η)) < Nat.card κ') (big : ε⁻¹ / η + 2 < T) (near : T * |ρ - 1| ≤ 1)
    (small : ∀ x ∈ Icc (-ε⁻¹) ε⁻¹, ∀ y, |y - x| ≤ 4 * η → |ρ * max y 0 ^ 2 / 2 - max x 0 ^ 2 / 2| ≤ ε) : ∃ G, (line κ P.F c).IsGraph ε (line κ' P.F' c') G := by
  obtain ⟨G, anti, h⟩ := P.exists_diagonal r r' l l'
  have skew {k} (l : k ≤ T) : |k * (ρ * η) - k * η| ≤ η := by
    rw [show k * (ρ * η) - k * η = k * (ρ - 1) * η by ring, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos q]; grw [l, near, one_mul]
  have le {k} (m : k ≤ T) : k * (c * η) ∈ Icc (0 : ℝ) (Nat.card κ) := ⟨by positivity, by grw [m, l]⟩
  have le' {k} (m : k ≤ T) : k * (c' * (ρ * η)) ∈ Icc (0 : ℝ) (Nat.card κ') := have := (IsMonic.X_pow (R := Adm) r').nonneg; ⟨by positivity, by grw [m, l']⟩
  refine ⟨fun a => G ⌊a / η⌋₊, fun _ _ _ => anti (by gcongr), fun t m a n => ?_⟩
  have floor {t} (n : 0 ≤ t) := And.intro ((le_div_iff₀ q).1 (Nat.floor_le (div_nonneg n q.le))) ((div_lt_iff₀ q).1 (Nat.lt_floor_add_one (t / η)))
  have area {w : ℕ} (x : t - 3 * η ≤ w * η) (y : w * η ≤ t + 3 * η) :
      |(w - ⌊a / η⌋₊ : ℕ) ^ 2 * (c * η) * (c' * (ρ * η)) / 2 / (c * c') - max (t - a) 0 ^ 2 / 2| ≤ ε := by
    convert small (t - a) (by grind) ((w - ⌊a / η⌋₊) * η) (abs_le.2 (by constructor <;> linarith [floor n.1])) using 3
    rw [← zero_mul η, ← max_mul_of_nonneg _ _ q.le]
    rcases le_total w ⌊a / η⌋₊ with l | l <;> simp [l]; field_simp
  have b := floor m.1
  have lt : ⌊t / η⌋₊ + 2 < T := by rify; grw [Nat.floor_le (div_nonneg m.1 q.le), m.2]; exact big
  generalize ⌊t / η⌋₊ = w at b lt
  have box {y : ℝ → L.Sub κ} {z : ℝ → L.Sub κ'} {Y Z} (s) (m : s ∈ Icc 0 t) (a : Y ≤ y s) (b : Z ≤ z (t - s)) : Y.tens Z ≤ total y z t :=
    (tens_mono a b).trans (Flag.le_lub (fun a : Icc 0 t => (y a).tens (z (t - a))) ⟨s, m⟩)
  have order (y) : exc (G ⌊a / η⌋₊) (total (fun s => P.F.kernel κ (Nat.card κ) y (clamp κ (c * s))) (fun s => P.F'.kernel κ' (Nat.card κ') y (clamp κ' (c' * s))) t) /
      (c * c') ≤ max (t - a) 0 ^ 2 / 2 + ε := by
    refine (div_le_div_of_nonneg_right ((h _ _ _ lt).2 y fun k o => ?_) (by positivity)).trans
      (sub_le_iff_le_add'.1 (le_of_abs_le (area (by push_cast; linarith) (by push_cast; linarith))))
    have u := le (o.trans lt.le); have v := le' (k := w + 2 - k) (by omega); have z := abs_le.1 (skew (k := w + 2 - k) (by omega))
    refine box (min (k * η) t) ⟨le_min (by positivity) m.1, by simp⟩ (kernel_mono _ (.adm _) l.le ((clamp_mono ?_).trans_eq (clamp_eq u.1 u.2)))
      (kernel_mono _ (.adm _) l'.le ((clamp_mono ?_).trans_eq (clamp_eq v.1 v.2)))
    · grw [min_le_left]; linarith
    rcases min_choice (k * η) t with e | e <;> rw [e]
    · rw [mul_left_comm]; gcongr; push_cast [o] at z ⊢; linarith
    · simpa using v.1
  refine ⟨?_, by simpa [line] using order 0, by simpa [line] using order 1⟩
  suffices max (t - a) 0 ^ 2 / 2 - ε ≤ rk (G ⌊a / η⌋₊ ⊓ total (line κ P.F c).A (line κ' P.F' c').A t) / (c * c') by simpa [line] using this
  refine le_trans ?_ (div_le_div_of_nonneg_right ((h _ _ (w - 2) (by omega)).1 fun k o => ?_) (by positivity))
  · have : (w - 2 : ℕ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (w - 2 : ℕ) + 2 := mod_cast by omega
    exact sub_le_of_abs_sub_le_left (area (w := w - 2) (by nlinarith) (by nlinarith))
  have u := le (k := k + 1) (by omega); have v := le' (k := w - 2 - k) (by omega); have z := abs_le.1 (skew (k := w - 2 - k) (by omega))
  have : (k + 1 : ℝ) ≤ w := mod_cast by omega
  refine box ((k + 1) * η) ⟨by positivity, by grw [this, b.1]⟩ (kernel_mono _ (.adm _) ((clamp_eq u.1 u.2).ge.trans (clamp_mono ?_)) le_rfl)
    (kernel_mono _ (.adm _) ((clamp_eq v.1 v.2).ge.trans (clamp_mono ?_)) le_rfl)
  · push_cast; linarith
  · rw [mul_left_comm]; gcongr; push_cast [o.le, show 2 ≤ w by omega] at z ⊢; linarith

private theorem exists_block (e : 0 < ε) : ∃ η > 0, ∀ᶠ ρ in 𝓝 1, ∀ x ∈ Icc (-ε⁻¹) ε⁻¹, ∀ y, |y - x| ≤ 4 * η → |ρ * max y 0 ^ 2 / 2 - max x 0 ^ 2 / 2| ≤ ε := by
  have := (isCompact_Icc (a := -ε⁻¹) (b := ε⁻¹)).eventually_forall_of_forall_eventually (x₀ := ((0, 1) : ℝ × ℝ))
    (P := fun u x => |u.2 * max (x + u.1) 0 ^ 2 / 2 - max x 0 ^ 2 / 2| ≤ ε) fun x _ => (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_le_const e
  obtain ⟨⟨η, s⟩, ⟨q, m⟩, h⟩ := (Metric.nhds_basis_closedBall.prod_nhds (𝓝 1).basis_sets).eventually_iff.1 this
  exact ⟨η / 4, by positivity, mem_of_superset m fun ρ m x n y l => by simpa using @h (y - x, ρ) ⟨by simp; linarith, m⟩ x n⟩

theorem isLine [Sheaves L] [Places L] (D : PrimeDivisors L RayPrime) (same : ∀ p, D.div p = W.primes.div p) : IsLine W D where
  near F _ _ _ _ o _ q _ := near_val F o same q
  period Λ _ p q := (placeLaw D p).ae_ord_pos.mono fun _ o => val_line o same Λ q
  starts F _ _ _ := starts_line F
  close ε e := by
    obtain ⟨η, q, small⟩ := exists_block e
    obtain ⟨T, big⟩ := exists_nat_gt (ε⁻¹ / η + 2)
    have ev {f : ℝ → ℝ} {x b} (c : Continuous f) (l : f x < b) := (c.tendsto x).eventually_lt_const l
    obtain ⟨δ, pos, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <| ((continuous_exp.tendsto' 0 1 exp_zero).eventually (small.and <|
      (ev (f := (T * |· - 1|)) (b := 1) (by fun_prop) (by simp)).and (ge_mem_nhds one_lt_two))).and <|
        (ev (f := (T * · * (2 * η))) (b := 1) (by fun_prop) (by simp)).and (ge_mem_nhds e)
    obtain ⟨-, lt, le⟩ := @h δ (by simp [abs_of_pos pos])
    refine ⟨δ, pos, fun M M' _ _ F F' κ κ' _ _ c c' s s' m m' near => ?_⟩
    have p := m.1; have p' := m'.1
    obtain ⟨⟨small, near, two⟩, -⟩ := h (mem_closedBall_zero_iff.2 near)
    rw [exp_sub, exp_log (by positivity), exp_log (by positivity)] at small near two
    have room {κ : Type} {c ρ} (m : c ∈ Ioc 0 (δ * Nat.card κ)) (l : ρ ≤ 2) : Nonempty κ ∧ T * (c * (ρ * η)) < Nat.card κ := by
      have k := pos_of_mul_pos_right (m.1.trans_le m.2) pos.le; have := m.1
      exact ⟨(Nat.card_pos_iff.1 (mod_cast k)).1, by grw [l, m.2]; nlinarith⟩
    obtain ⟨_, l⟩ := room m one_le_two; obtain ⟨_, l'⟩ := room m' two
    obtain ⟨g, d⟩ := Site.exists_disjoint F'.finite.countable F.finite.countable
    rw [← F'.sites_move] at d
    obtain ⟨H, -, act⟩ := F.exists_kronecker _ d
    obtain ⟨G, k⟩ := Pair.exists_graph ⟨_, _, H, d, act⟩ p p' q (M.ratio_len (by positivity)) (by
      convert (M.ratio_N (M.ratio_len (mul_pos p q).le)).div M'.ratio_scale s'.ne' using 0
      congr! 2 with i
      · have := τ.N_pos i; simp; field_simp
      · field_simp) (one_mul η ▸ l) l' big near.le small
    rw [← Rough.close_perm_right (g := g), ← line_move]
    exact k.close ⟨_, on_line F, (on_line _).on d.subset_compl_left⟩ ((near_line F pos m).of_le pos le) ((near_line _ pos m').of_le pos le)

end RankTwoForms.Integers.Pascal.Matching
