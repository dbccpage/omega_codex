import Gln.GaussianModel.RankTwo.Points.Balance.Frames.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.FlatBoxes
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.EvenPowers
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.WeightedSize

namespace RankTwoForms.GenericSurface
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set

variable {Ω : Lin} [Tensor Ω] (S : GenericSurface Ω) {η σ : ℝ}

def AreSmallAndSkew (θ : ℝ) (m m' : Member) : Prop := ∀ i, (![m, m'] i).scale i ≤ θ ∧ (![m, m'] i).scale i.rev ≤ θ * (![m, m'] i).scale i

private theorem small {f : ℝ → ℝ} {c : ℝ} (h : f 0 < c) (k : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, f x ≤ c :=
  ((k.tendsto 0).eventually_le_const h).filter_mono nhdsWithin_le_nhds

theorem eventually_isBox {a : ℝ} (e : 0 < η) (p : 0 < a) (R : ℝ) : ∀ᶠ θ in 𝓝[>] 0, ∀ m m', AreSmallAndSkew θ m m' → ∀ n : Fin 2 → ℕ,
    (∀ i, n i * (![m, m'] i).scale i ∈ Icc a R) → Height.IsBox S.height (fun i => S.sys (![m, m'] i) ^ n i) (fun i => n i * (![m, m'] i).scale i) η η := by
  obtain ⟨ξ, ⟨⟨x1, xe⟩, xr⟩, (x0 : 0 < ξ)⟩ := ((((small (f := fun x => x) one_pos).and (small (f := fun x => x) e)).and
    (small (f := (· * R)) (c := η) (by simpa))).and self_mem_nhdsWithin).exists
  obtain ⟨N, h⟩ := eventually_atTop.1 (S.even_member x0)
  filter_upwards [small (f := (N * ·)) (c := a) (by simpa), small (f := (3 * · * R)) (c := η) (by simpa), self_mem_nhdsWithin]
  intro θ l l' (t : 0 < θ) m m' late n d
  unfold AreSmallAndSkew at late
  generalize ![m, m'] = m at *
  have p (i j) : 0 ≤ n i * (m i).scale j := mul_nonneg (n i).cast_nonneg ((m i).pos j).le
  have h (i) := h (n i) (Nat.cast_le.1 (le_of_mul_le_mul_right (l.trans ((d i).1.trans (by grw [(late i).1]))) t))
  refine ⟨fun i => (S.over_sys _).pow _, fun i => (h i i _).mono (by grw [(d i).2, xr]) xe, fun {i j} ne => ?_⟩
  have : 3 * (n i * (m i).scale j) ≤ η := by
    obtain rfl : j = i.rev := by revert i j; decide
    grw [(late i).2, ← l', ← (d i).2]; linarith
  refine (((h i j (m i)).block ((S.over_sys _).pow _)).shift 0).even ?_ ?_ xe
  · rw [sub_zero, abs_of_nonneg (p i j)]; nlinarith [p i j]
  · nlinarith [p i j]

variable [Complete Ω]

theorem eventually_completes (e : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ σ > 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ m m', AreSmallAndSkew θ m m' → ∀ᶠ t in atTop,
    ∀ O κ s, S.variety.IsBaseAt t y z ε O κ → IsPieceOf S.const O (S.prod s) → σ * (S.prod s).rank ≤ O.rank → Member.total s ≤ z →
      S.Completes m m' σ η O κ := by
  classical
  have L := inv_pos.2 e
  obtain ⟨u, lu, (u0 : 0 < u)⟩ := ((small (f := fun u => 4 * u * (η⁻¹ + u)) (c := η / 2) (by simpa)).and self_mem_nhdsWithin).exists
  filter_upwards [small (f := (2 * · * η⁻¹)) (c := η / 2) (by simpa), small (f := fun x => x) one_pos, self_mem_nhdsWithin] with ε le e1 (e0 : 0 < ε) σ s0
  filter_upwards [small (f := (5 / ε * ·)) (c := u) (by simpa), small (f := fun x => x) (mul_pos s0 e), self_mem_nhdsWithin] with z lz lz' (z0 : 0 < z) y y0
  obtain ⟨ξ, x0, near⟩ := Variety.IsBaseAt.near_box S.variety e0 e1 (lt_min y0 z0) (min_le_right y z) (η⁻¹ + 2 * u)
  filter_upwards [S.eventually_isBox x0 u0 (η⁻¹ + 2 * u), small (f := fun x => x) u0] with θ box lθ m m' late
  have p := m.pos 0; have q := m'.pos 1
  filter_upwards [eventually_ge_atTop <| Finset.image₂ (S.sys m ^ · * S.sys m' ^ ·) (.Iic ⌊(η⁻¹ + 2 * u) / m.scale 0⌋₊) (.Iic ⌊(η⁻¹ + 2 * u) / m'.scale 1⌋₊)]
  intro t sub O κ s base piece share total
  have o : O.Over S.const ⊤ := base.over
  have k0 := base.pos
  refine ⟨o, k0, ⟨s, piece, share, fun i => (Member.degree_le_total s i).trans (total.trans lz')⟩, fun j k lj lk Λ ⟨l0, l1⟩ => ?_⟩
  have main (j k : ℕ) (a : j * m.scale 0 ∈ Icc u (η⁻¹ + 2 * u)) (b : k * m'.scale 1 ∈ Icc u (η⁻¹ + 2 * u)) :
      |(O * (S.sys m ^ j * S.sys m' ^ k)).hull S.const (Λ * κ) / κ - min (j * m.scale 0 * (k * m'.scale 1)) Λ| ≤ η / 2 := by
    have d : ∀ i, (![j, k] i : ℕ) * (![m, m'] i).scale i ∈ Icc u (η⁻¹ + 2 * u) := Fin.forall_fin_two.2 ⟨a, b⟩
    have := near { base with lower := fun x a => base.lower x fun i => ⟨(a i).1, (a i).2.trans (min_le_left ..)⟩ } (box m m' late ![j, k] d)
      (sub (Finset.mem_image₂.2 ⟨j, Finset.mem_Iic.2 (Nat.le_floor ((le_div_iff₀ p).2 a.2)), k, Finset.mem_Iic.2 (Nat.le_floor ((le_div_iff₀ q).2 b.2)), by simp⟩))
      (fun i => ⟨lz.trans (d i).1, (d i).2⟩) Λ l0
    simpa using this.trans (le.trans' (by gcongr))
  rw [S.prod_add, S.prod_replicate, S.prod_replicate, abs_le]
  have x := o.mul (((S.over_sys m).pow j).mul ((S.over_sys m').pow k))
  have a0 : 0 ≤ j * m.scale 0 := by positivity
  have b0 : 0 ≤ k * m'.scale 1 := by positivity
  constructor
  · by_cases! h : u ≤ j * m.scale 0 ∧ u ≤ k * m'.scale 1
    · linarith [(abs_le.1 (main j k ⟨h.1, by linarith⟩ ⟨h.2, by linarith⟩)).1]
    have : j * m.scale 0 * (k * m'.scale 1) ≤ u * η⁻¹ := by obtain c | c := le_total u (j * m.scale 0); nlinarith [h c]; nlinarith
    have n : 0 ≤ (O * (S.sys m ^ j * S.sys m' ^ k)).hull S.const (Λ * κ) / κ := div_nonneg (Sys.hull_nonneg (by positivity)) k0.le
    nlinarith [min_le_left (j * m.scale 0 * (k * m'.scale 1)) Λ]
  have more {δ : ℝ} (p : 0 < δ) (l : δ ≤ u) : ∃ n : ℕ, u ≤ n * δ ∧ n * δ ≤ 2 * u :=
    ⟨⌈u / δ⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), by grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; linarith⟩
  obtain ⟨j', a1, a2⟩ := more p ((late 0).1.trans lθ)
  obtain ⟨k', b1, b2⟩ := more q ((late 1).1.trans lθ)
  have big := (abs_le.1 (main (j + j') (k + k') (by push_cast; constructor <;> linarith) (by push_cast; constructor <;> linarith))).2
  grw [Sys.hull_le_mul S.rich x.source (((S.over_sys m).pow j').mul ((S.over_sys m').pow k')) (mul_nonneg l0 k0.le)]
  rw [mul_assoc O, mul_mul_mul_comm (S.sys m ^ j), ← pow_add, ← pow_add]
  have : (j + j' : ℕ) * m.scale 0 * ((k + k' : ℕ) * m'.scale 1) ≤ j * m.scale 0 * (k * m'.scale 1) + η / 2 := by
    push_cast; rw [add_mul (j : ℝ), add_mul (k : ℝ)]; grw [a2, b2]; nlinarith
  linarith only [big, (min_le_min this (le_add_of_nonneg_right (a := Λ) (half_pos e).le)).trans_eq (min_add_add_right ..)]

theorem isPieceOf_layer (s s' : Multiset Member) {ν ν' : ℝ} (p : 0 < ν) (l : ν ≤ ν') :
    IsPieceOf S.const (layerOf S.const (S.prod s) ν ν' * S.prod s') (S.prod (s + s')) := by
  have x := S.over_prod s
  obtain ⟨T, c, n, a⟩ := Sys.exists_sites (S.prod s).source (S.prod s).kernel
  obtain ⟨N, B, U, -, d, n', b, e⟩ := (S.prod s').exists_off c
  have p' := p.le.trans l
  have j := isMinimiser x.source p.le (S.prod s).kernel
  have o := on_minimiser (k := S.const) p.le n a
  have o' := on_minimiser (k := S.const) p' n a
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by rw [← Sys.size_sys N B, e]; simp)
  refine ⟨_, _, _, (S.prod s).kernel ⊔ B, (isMinimiser x.source p' _).mem, j.mem, minimiser_mono x.source x.source p.le l le_rfl le_rfl, j.le, ?_, ?_⟩
  · rw [S.prod_add, ← e]; simpa using (sys_mul_of_disjoint d n a n' b).symm
  · rw [← e, layerOf, sys_mul_of_disjoint d o (Class.sup _ a o') n' b, inf_top_eq, sup_right_comm]

theorem HasBases.completes {S : GenericSurface Ω} (h : S.HasBases) (e : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∃ σ > 0, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ θ in 𝓝[>] 0,
    ∀ m m', AreSmallAndSkew θ m m' → ∀ t, ∃ O κ, S.variety.IsBaseAt t (σ * z) z ε O κ ∧ S.Completes m m' σ η O κ := by
  filter_upwards [S.eventually_completes e, self_mem_nhdsWithin] with ε H e0
  obtain ⟨σ, s0, h⟩ := h ε e0
  refine ⟨σ, s0, ?_⟩
  filter_upwards [H σ s0, self_mem_nhdsWithin] with z H z0
  filter_upwards [H _ (mul_pos s0 z0)] with θ H m m' late t
  obtain ⟨t', H, i⟩ := ((H m m' late).and (eventually_ge_atTop t)).exists
  obtain ⟨s, s', ν, ν', κ, w, p, l, -, r, b⟩ := h z z0 t'
  refine ⟨_, κ, { b with upper := fun m => b.upper (i m) }, H _ κ _ b (S.isPieceOf_layer s s' p l.le) ?_ ((Member.total_le_weight _).trans w)⟩
  rw [S.prod_add, Sys.rank_mul, Sys.rank_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right r (Sys.rank_nonneg _)

end RankTwoForms.GenericSurface
