import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.SectionBoundWitness
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.WermerCount
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergForms.Leaf (Pt Setting Rim Roots Shrinks)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}

set_option maxHeartbeats 2400000 in
theorem Uniform.exists_inside {𝒬} {c' : Rim} (two : 2 ≤ m) (s : Stock L b.home) (same : c'.centre = c.centre) (lt : c'.depth < c.depth) (off : Roots.log c.centre ≠ 0) (e : 0 < ε) :
    ∃ tiny : Rim, tiny.centre = c.centre ∧ c.depth < tiny.depth ∧ (∃ A : Leaf.Annulus, ∀ y, ‖y - c.centre‖₊ ≤ Leaf.pw tiny.depth → y ∈ A.set 0) ∧
      ∃ ρ > 0, ∀ {𝒟} {r : ℝ}, Uniform L.toG L.toSL 𝒟 𝒬 → r ∈ Ioo 0 (c'.depth : ℝ) →
      (∀ z : Pt (m + 1), ‖z.base - c.centre‖₊ ≤ Leaf.pw r → z ∈ 𝒟) → ∀ δ > 0, ∃ N > 0, ∃ w₀ > 0, ∀ {τ κ w : ℝ} (Φ), 0 < τ → 0 ≤ κ → w₀ * τ ≤ w →
      ∀ η > 0, ∃ A : Leaf.Annulus,
      (∃ (A₀ : _) (ν : NNRat), (0 : ℝ) < ν ∧ A = shrink A₀ ν) ∧
      (∃ μ > 0, A.Holds μ tiny ∧ ∀ y, ‖y - c.centre‖₊ ∈ Icc η (Leaf.pw c'.depth) → η ≤ ‖Roots.log y‖₊ → y ∈ A.set μ) ∧ ∀ j : ℕ, ∀ᶠ θ in atTop,
      ∃ T : Finset ((Rim →₀ ℝ) × ℝ), (∀ p ∈ T, 0 ≤ p.1 c' ∧ ∀ r ≠ c', p.1 r ≠ 0 → A.Misses r) ∧
      ∀ {Q : Problem K (m + 1) G} {α}, Q.Member 𝒬 𝒟 Φ τ α κ → HoldsForStageData b A Q fun {R Y} t => ∀ᶠ X' in stocked Y s tiny, ∀ᶠ X in stocked Y s c,
      ∀ D : Bop K, D.IsProj → D.On (Q.free ∪ R.all ∪ R.far)ᶜ → Q.new * D = D → D * Q.new = D → D.rank ≤ α + ρ → ∃ p ∈ T, ∃ S, Solution t Q (level w p.1 p.2) S ∧
        JetColengthLeCost t Q (level w p.1 p.2) S {z ∈ region A (coords m) j | ‖z.base - c.centre‖₊ ≤ Leaf.pw c'.depth} j N θ (((N + 1) * κ + δ) * θ) ∧
        ((∀ᶠ y in generic c, baseWeightValuation y p.1 + p.2 = 0) ∧ (D.rank - ε) * θ ≤ mean t X.1 X.2 S θ ∨ (∀ᶠ y in generic tiny, baseWeightValuation y p.1 + p.2 = 0) ∧ ρ * θ ≤ mean t X'.1 X'.2 S θ ∧
          (L.left D S).IsBoundedByPow univ {z ∈ region A (coords m) t.quality | ‖z.base - c.centre‖₊ = Leaf.pw tiny.depth} fun z => Leaf.pw (level w p.1 p.2 z + θ)) := by
  classical
  have near {x y : ℝ} (p : 0 < y) : ∀ᶠ t in 𝓝 0, x * t < y := ((continuous_const_mul x).tendsto' 0 0 (mul_zero _)).eventually_lt_const p
  have large {x : ℝ} (p : 0 < x) (y) : ∀ᶠ θ in atTop, y ≤ x * θ := (tendsto_id.const_mul_atTop p).eventually_ge_atTop y
  have room {r : ℝ} (l : r < c'.depth) : ∃ (q : ℚ) (γ : NNRat), r < q ∧ (0 : ℝ) < γ ∧ (q + 5 * γ : ℝ) ≤ c'.depth := by
    obtain ⟨q, a, b⟩ := exists_rat_btwn l
    obtain ⟨γ, p, k⟩ := exists_margin (show (0 : ℝ) < (c'.depth - q) / 5 by linarith)
    exact ⟨q, γ, a, p, by linarith⟩
  obtain ⟨f, f0, f₁, f₂⟩ := ((near (x := 16) e).and (near (x := 16) one_pos)).exists_gt
  obtain ⟨g, g0, eg⟩ : ∃ g > 0, (c.depth - c'.depth : ℝ) = g := ⟨_, sub_pos.2 (mod_cast lt), rfl⟩
  obtain ⟨disc, clean⟩ := exists_clean off
  obtain ⟨tiny, g', centre, eg', far, deep⟩ : ∃ (t : Rim) (g' : ℝ), t.centre = c.centre ∧ (t.depth - c'.depth : ℝ) = g' ∧ g < f * g' ∧ disc.depth ≤ t.depth := by
    obtain ⟨n, l, k⟩ := ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (g / f)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop disc.depth)).exists
    exact ⟨⟨c.centre, c'.depth + n, by have := c'.pos; positivity⟩, n, rfl, by simp, (div_lt_iff₀' f0).1 l, le_add_of_nonneg_of_le c'.pos.le k⟩
  have g1 : 0 < g' := pos_of_mul_pos_right (g0.trans far) f0.le
  have lg : g < g' := by nlinarith
  have nest {D : ℝ} (l : tiny.depth ≤ D) : Nested c c' D ∧ Nested tiny c' D ∧ Nested c' c' D :=
    ⟨⟨same.symm, by linarith, by linarith⟩, ⟨centre.trans same.symm, by linarith, l⟩, rfl, le_rfl, by linarith⟩
  obtain ⟨A₀, μ, η₀, μ0, n0, holds, holds', inside, clear₀⟩ : ∃ (A : Leaf.Annulus) (μ : ℝ) (η : NNReal), 0 < μ ∧ 0 < η ∧ A.Holds (2 * μ) c ∧ A.Holds (2 * μ) tiny ∧
      (∀ y ∈ A.set 0, ‖y - c'.centre‖₊ ≤ Leaf.pw c'.depth) ∧ ∀ y ∈ A.set 0, η ≤ ‖y - c'.centre‖₊ ∧ η ≤ ‖Roots.log y‖₊ := by
    obtain ⟨q, γ, q0, γ0, l⟩ := room (r := 0) (mod_cast c'.pos)
    obtain ⟨A, -, ⟨W⟩⟩ := exists_well γ0 (mod_cast q0) l (nest le_rfl).2.2.hi one_pos
    obtain ⟨⟨η, p, h⟩, μ, μ0, a, b⟩ := And.intro W.exists_le ((near (x := 2) γ0).and (near (x := 2) g0)).exists_gt
    exact ⟨_, μ, η, μ0, p, W.inner_holds (nest le_rfl).1 (by linarith) (by linarith), W.inner_holds (nest le_rfl).2.1 (by linarith) (by linarith),
      fun _ i => by simpa using (W.mem_inner.1 i).1, fun y i => h y (set_anti _ γ0.le (W.inner_subset i))⟩
  obtain ⟨_, -, M₁, m₁, narrow⟩ := exists_frame two s μ0 holds f0
  obtain ⟨o, o0, o₁, o₂⟩ := ((near (x := M₁ * g) f0).and (gt_mem_nhds f0)).exists_gt
  have p0 : 0 < (1 - f) * f := mul_pos (by linarith) f0
  obtain ⟨d, d0, d₁, d₂⟩ := ((near (x := 20) (mul_pos p0 (mul_pos f0 o0))).and (gt_mem_nhds f0)).exists_gt
  obtain ⟨J, ⟨ρ, ρ0, raise⟩, J0⟩ := (((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const g0)).eventually
    (exists_raise two s μ0 holds' inside (by linarith) d0)).and (eventually_gt_atTop 0)).exists
  refine ⟨tiny, centre, mod_cast (by linarith : (c.depth : ℝ) < tiny.depth), ⟨disc, fun y h => clean y (h.trans (by simpa))⟩, _, lt_min ρ0 d0, fun {𝒟 r} h hr dom δ δ0 => ?_⟩
  obtain ⟨r₁, γ, lr, γ0, lγ⟩ := room hr.2
  have well {D ω : ℝ} (l : tiny.depth ≤ D) (p : 0 < ω) : ∃ A, (∃ A₀, A = shrink A₀ γ) ∧ A.depth = r₁ + γ ∧ (∀ z : Pt (m + 1), z.base ∈ A.set 0 → z ∈ 𝒟) ∧ Nonempty (Well A c' γ D ω) := by
    obtain ⟨A, rfl, ⟨W⟩⟩ := exists_well γ0 (mod_cast hr.1.trans lr) lγ (nest l).2.2.hi p
    exact ⟨_, ⟨A, rfl⟩, rfl, fun z i => dom z (same ▸ W.centre ▸ i.1.trans (by simp [shrink]; linarith)), ⟨W⟩⟩
  obtain ⟨A₁, -, depth₁, dom₁, ⟨W₁⟩⟩ := well le_rfl one_pos
  have holds₁ := W₁.holds (nest le_rfl).2.2
  obtain ⟨η₁, n₁, clear₁⟩ := W₁.exists_le
  obtain ⟨_, -, M₂, m₂, wide⟩ := exists_frame two s γ0 (holds_shrink (γ := γ) holds₁ (by linarith)) d0
  obtain ⟨U, gen, N, N1, -, w₀, w0, M₃, m₃, cheap⟩ := h.exists_large_part_colength_le dom₁ s (by positivity) holds₁ d0 (half_pos δ0)
  have N0 := one_pos.trans_le N1
  obtain ⟨n, n4, n₄, n₂, n₃⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (4 : ℝ)).and <| (large d0 (2 ^ (2 * m + 1) * (4 + g / γ))).and
    ((eventually_ge_atTop (M₂ * g)).and (eventually_ge_atTop (M₃ * g))))).exists
  obtain ⟨ω, ω0, small⟩ := (near (x := 3 * (n * J) + 2) d0).exists_gt
  refine ⟨N, N0, w₀, w0, fun {τ κ w} Φ s0 k0 lw η pη => ?_⟩
  obtain ⟨E, lE, in₀, in₁, in₂⟩ := ((eventually_ge_atTop (tiny.depth : ℝ)).and ((eventually_well n0 c').and ((eventually_well n₁ c').and (eventually_well pη c')))).exists
  obtain ⟨A, ⟨A', eA⟩, depth, dom, ⟨W⟩⟩ := well lE ω0
  obtain ⟨i₁, i₂, i₃⟩ := nest lE
  have outer : Leaf.pw c'.depth ≤ Leaf.pw (A.depth + γ) := Leaf.negPower_anti (by linarith only [W.outer, γ0])
  have sub₀ : A₀.set 0 ⊆ A.set γ := fun y i => in₀ W (clear₀ y i) le_rfl ((inside y i).trans outer)
  have sub₁ {ν : ℝ} (p : 0 < ν) : A₁.set ν ⊆ A.set (min ν γ) := fun y i => in₁ W (clear₁ y (set_anti _ p.le i)) inf_le_right (W₁.centre ▸ i.1.trans (by simp [depth, depth₁]))
  have hold {c} (i : Nested c c' E) : A.Holds γ c := holds_mono (W.holds i) (by linarith only [γ0])
  refine ⟨A, ⟨A', γ, γ0, eA⟩, ⟨γ, γ0, hold i₂, fun y i l => in₂ W ⟨same ▸ i.1, l⟩ le_rfl (same ▸ i.2.trans outer)⟩, fun j => ?_⟩
  obtain ⟨Z, subZ, bZ, C, F, witness⟩ := W.exists_witness h dom b i₂ (inter_mem gen (generic_holds holds₁)) Φ s0 k0 N0 j
  obtain ⟨j', inZ, lC⟩ := ((show Interior A₁ (coords m) Z from ⟨4 * γ, by positivity, bZ, 1, one_pos, fun _ i => ⟨(subZ i).2.2, (subZ i).1.2⟩⟩).eventually.and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop C)).exists
  obtain ⟨F', cheap⟩ := cheap Φ s0 k0 lw
  obtain ⟨⟨p₁, hp₁, height₁⟩, ⟨p₂, hp₂, height₂⟩, p₃, hp₃, height₃⟩ := And.intro (W.exists_height i₁) (And.intro (W.exists_height i₂) (W.exists_height i₃))
  simp only [eg, eg', sub_self] at height₁ height₂ height₃
  have pw : 0 < w := lw.trans_lt' (mul_pos w0 s0)
  filter_upwards [eventually_gt_atTop 0, large (half_pos δ0) (F' j' + F), large (half_pos δ0) (-F' j'), large d0 (5 * (n * J) + 2), large (mul_pos f0 o0) 1, eventually_ge_atTop (w * g)]
    with θ t0 t₁ t₂ t₃ t₄ t₅
  obtain ⟨u, u0, rfl⟩ : ∃ u > 0, θ = u * g := ⟨θ / g, by positivity, by field_simp⟩
  have J1 : (0 : ℝ) < J := mod_cast J0
  obtain ⟨β, eβ⟩ := exists_eq (a' := (n + 4) * u)
  have b0 : 0 < β := by rw [eβ]; positivity
  have fu := mul_pos f0 u0; have fu' := mul_lt_mul_of_pos_right f₂ u0
  have order {k : ℕ} (l : k ≤ n * J) : k / J * u ∈ Icc 0 (n * u) := ⟨by positivity, mul_le_mul_of_nonneg_right ((div_le_iff₀ J1).2 (mod_cast l)) u0.le⟩
  have index {i : ℕ} (l : i < n) : i * u ∈ Icc 0 (n * u) := ⟨by positivity, by gcongr⟩
  have tax {k : ℕ} {p} (l : k ≤ n * J) (i : p ∈ Icc 0 ω) : 5 * k + 2 + (3 * k + 2) * (u * g) * p ≤ 2 * d * (u * g) := by
    have a : (k : ℝ) ≤ n * J := mod_cast l
    grw [i.2, a]; linarith only [t₃, mul_lt_mul_of_pos_right small t0]
  let top (p g' : ℝ) (k : ℕ) : ℝ := -(5 * k) - 1 - (3 * k * (u * g) + u * g) * p + k / J * u * g'
  let test (p g' k) := (W.mass tiny (β + u * g / γ) ((k : ℕ) / J * u) (3 * k * (u * g) + u * g) 0, -(5 * k) - 1 - top p g' k - (β + u * g / γ) * c'.depth)
  refine ⟨(Finset.Iic (n * J)).image (test p₁ g) ∪ (Finset.Iic (n * J)).image (test p₂ g'), ?_, fun {Q α} member => ?_⟩
  · refine Finset.forall_mem_union.2 ⟨?_, ?_⟩ <;> refine Finset.forall_mem_image.2 fun k l => ?_ <;> simp only [test, W.mass_zero tiny c'] <;> exact
      ⟨by simp [W.mass_apply (·.2.not_ge W.le)]; linarith only [(order (Finset.mem_Iic.1 l)).2, eβ, u0, div_pos t0 γ0],
        fun e n => W.misses n n⟩
  have pd := girth_pos two_pos pw (show 0 < 4 * u + u * g / γ by positivity)
  refine (((cheap member j' _ t0 β (by nlinarith only [le_of_mul_le_mul_right t₅ g0, eβ, n4, u0]) (by nlinarith only [n₃, eβ, u0]) A fun ν p => ⟨_, lt_min p γ0, sub₁ p⟩).and
    (HoldsForStageData.all (finite_Iic (n * J)) fun k l =>
      have h' (x) := witness member (M := δ / 2 * (u * g) + F' j') (β := β) (l := k / J * u) (r := 3 * k * (u * g)) (a := -(5 * k))
        x t0 (by linarith only [t₂]) pw.le (by linarith only [(order l).2, eβ, u0]) (by positivity) (by simp)
      (h' (top p₁ g k)).and (h' (top p₂ g' k)))).and <|
    (HoldsForStageData.all (finite_Iic (n * J)) fun k l => raise W Q i₂ sub₀ pw t0 (by
      grw [eg', (order l).2, ← lg, eβ]; field_simp; linarith only) (height₂ β (k / J * u) (3 * k * (u * g) + u * g) 0 (-(5 * k) - 1) i₂)).and <|
    (HoldsForStageData.all (finite_Iio n) fun i l => narrow γ0 (hold i₁) sub₀ Q (θ := o * (u * g)) (x := f * u) pw (by positivity)
      (by simp [W.mass_apply (·.2.not_ge i₁.hi), show c' ≠ c from fun e => (e ▸ lt).false]) (by nlinarith only [o₁, u0]) (W.nef fu.le (by linarith only [(index l).2, eβ, fu', u0]))
      (W.flat sub₀ inside) (height₁ β (i * u + f * u) 0 (f * u) 0 i₁)).and <|
    (wide γ0 (hold i₃) (by simpa using sub₁ γ0) Q pw t0 Finsupp.single_eq_same (by nlinarith only [n₂, eβ, u0]) (fun x l => (l.not_ge (Finsupp.single_nonneg.2 b0.le x)).elim)
      (by simp +contextual) (generic_single c' β)).and <| (exists_rack (c := c') s pd).and <|
    (exists_stocked s γ0 (hold i₃) (r := (s.unit * w ^ (2 * m) * β)⁻¹) (by have := s.pos; positivity)).and <| .of fun Y k _ _ => (eventually_region k 0).and <| (finite_Iio n).eventually_all.2 fun i _ =>
      (eventually_read (ψ := W.val c w β (i * u + f * u) 0 (f * u) 0) k level_mild one_pos).and (eventually_read (ψ := W.val tiny w β ((i + 1) * u) 0 0 0) k level_mild one_pos)).mono
    fun {R Y} t dZ ⟨⟨cheap, witness⟩, raise, narrow, wide, rack, ⟨stock, cut⟩, ⟨reg, _⟩, read⟩ => ?_
  clear near room well nest large in₀ in₁ in₂ clear₀ clear₁
  obtain ⟨v, v0, ev⟩ : ∃ v > 0, R.cut.rank * s.unit * w ^ (2 * m) = v := ⟨_, by have := R.pos; have := s.pos; positivity, rfl⟩
  replace cut : v * β ≤ 1 := by have := s.pos; grw [← ev, cut]; exact le_of_eq (by field_simp)
  simp only [← mul_assoc _ (w ^ _), ev, min_self, eg, zero_mul, add_zero, sub_zero, zero_add] at raise narrow wide
  obtain ⟨q₀, lq, witness⟩ := ((eventually_ge_atTop t.quality).and ((finite_Iic _).eventually_all.2 fun k l => (witness k l).1.and (witness k l).2)).exists
  obtain ⟨X₃, ⟨J₃, rack⟩, level₃, kill⟩ := (rack.and ((eventually_level (w := w) (hold i₃) (height₃ β (n * u) (3 * (n * J) * (u * g)) 0 (-(5 * (n * J))) i₃)).and
    (eventually_lists (eventually_kill (A := A) (A₀ := shrink A γ) (C := u * g) (ψ := W.val c' w β (n * u) (3 * (n * J) * (u * g)) 0 (-(5 * (n * J)))) two γ0
      (holds_shrink (W.holds i₃) (by linarith only [γ0])) γ0 (by simp) pw.le
      (fun e n k => .inl fun y i => W.misses n n k y (set_anti A γ0.le (by simpa using i))) pd (fun _ => lt_two_mul_self pw)
      (by simp [W.mass_apply (·.2.not_ge W.le), girth]; linarith only [eβ, u0, div_pos t0 γ0]) (height₃ (β + u * g / γ) (n * u) (3 * (n * J) * (u * g) + u * g) 0 (-(5 * (n * J)) + u * g) i₃)
      (fun z _ => ⟨(W.val_le (β' := β) (r' := 3 * (n * J) * (u * g)) (x' := 0) i₃ z (by linarith only [div_pos t0 γ0]) le_rfl (by linarith only [t0]) le_rfl le_rfl).trans_eq
        (by simp only [Well.val, level]; ring), fun k => W.steep i₃ t0 (by simpa using k)⟩) one_pos)))).exists
  obtain ⟨q₁, lq₁, kill⟩ := ((eventually_ge_atTop q₀).and (kill t.quality)).exists
  filter_upwards [(finite_Iic _).eventually_all.2 raise] with X' raise
  obtain ⟨q, hq, raise⟩ := exists_chain (fun k (l : k < n * J) => raise k l.le) q₁
  obtain ⟨q₂, lq₂, narrow, wide⟩ := ((eventually_ge_atTop (q 0)).and (((finite_Iio n).eventually_all.2 narrow).and wide)).exists
  obtain ⟨X₂, ⟨J₂, -, wide⟩, level₂⟩ := (wide.and (eventually_level (w := w) (hold i₃) (height₃ (β + u * g / γ) 0 (3 * (n * J) * (u * g) + u * g) 0 (-(5 * (n * J)) + u * g - 1) i₃))).exists
  filter_upwards [(finite_Iio n).eventually_all.2 narrow, (finite_Iio n).eventually_all.2 fun i _ =>
    (eventually_level (w := w) (hold i₁) (height₁ β (i * u + f * u) 0 (f * u) 0 i₁)).and (eventually_level (w := w) (hold i₁) (height₁ β ((i + 1) * u) 0 0 0 i₂))] with X narrow level₁ D pD offD nD Dn rD
  obtain ⟨V, lV, cV, oV⟩ := exists_sites (a := ![D, Q.new]) (Fin.forall_fin_two.2 ⟨offD, Q.on_new.mono (union_assoc Q.free .. ▸ fun _ i => Or.rec i.2 (dZ.notMem_of_mem_left i.1))⟩)
  have oD : D.On V := oV 0
  have oN : Q.new.On V := oV 1
  have lR := R.sites.trans R.subset; have oC := oN.sub oD; have l₂ := lq₁.trans ((hq 0).trans lq₂); have cV := cV.union ((Q.countable.mono Q.subset).union R.isSwap.right)
  have dV : Disjoint R.all (V ∪ (Q.free ∪ R.far)) :=
    .union_right (disjoint_left.2 fun _ a b => lV b (.inl (.inr a))) (.union_right (dZ.symm.mono subset_union_left Q.subset) R.isSwap.disjoint)
  have pC : IsProj (Q.new - D) := ⟨Q.isProj.deep.sub pD.deep, by simp [mul_sub, sub_mul, nD, Dn, pD.idem, Q.isProj.idem]⟩
  have DC : D * (Q.new - D) = 0 := by simp [mul_sub, Dn, pD.idem]
  have CD : (Q.new - D) * D = 0 := by simp [sub_mul, nD, pD.idem]
  have vu := mul_pos v0 u0
  obtain ⟨π, blocks, rπ⟩ := Limit.exists_blocks_le (K := K) (T := R.all) (R.infinite.mono (sdiff_subset.trans R.subset)) (m := fun _ : Fin n => (1 - f) * f * (v * u)) (fun _ => by positivity)
    (cut.trans' (by grw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, show (1 - f) * f ≤ 1 by nlinarith only [sq_nonneg (f - 1), f0], eβ]; linarith only [vu]))
  obtain ⟨e, proj, re⟩ := Limit.exists_blocks_le (K := K) (T := R.all) (R.infinite.mono (sdiff_subset.trans R.subset)) (m := fun _ : Unit => (1 - d) * (v * β))
    (fun _ => mul_nonneg (by linarith only [d₂, f₂]) (by positivity)) (by simp; linarith only [cut, mul_pos d0 (mul_pos v0 b0)])
  obtain ⟨T₂, z, ob₂, on₂, -, dz, ez⟩ := wide cV dV _ (proj.proj ()) (proj.on ()) (re ()).le
  choose J₁ lower frame using fun i : Fin n => narrow i i.2
  choose T y ob on src dy ey using fun i => frame i cV dV _ (blocks.proj i) (blocks.on i) ((rπ i).trans (by ring)).le
  have left {T : L.Fun} (o : T.On (V ∪ (Q.free ∪ R.far))ᶜ) {a : Bop K} (k : a.On V) (x : Bop K) : L.left a (op x • T) = op (a * x) • T := by
    rw [map_smul, o.left_eq (k.mono fun _ i => Or.rec (· (.inl i)) fun j => lV i (.inl (.inr (lR j)))), op_mul, mul_smul]
  have oA {a : Bop K} (k : a.On V) : a.On R.allᶜ := k.mono fun _ i j => lV i (.inl (.inr j))
  have twice {a b : Bop K} (h : a.On V) (k : b.On V) (S) : L.left a (L.left b S) = L.left (a * b) S := by
    rw [Setting.left_mul ((oA h).mono (compl_subset_compl.2 lR)) ((oA k).mono (compl_subset_compl.2 lR))]; rfl
  have base : level w (.single c' β) (-(β * c'.depth)) = W.val (m := m) tiny w β 0 0 0 0 := by simp [Well.val, Well.mass]
  have weaken {q q' l r a l' r' a'} {S : L.Fun} (o : Obeys A R.cut q' (W.val tiny w β l' r' 0 a') S) (h : q ≤ q') (x : l ≤ l') (y : r' ≤ r) (z : a ≤ a') :
      Obeys A R.cut q (W.val tiny w β l r 0 a) S := o.mono h fun p _ => W.val_le i₂ p le_rfl x y z (by rw [eg']; gcongr)
  have flat (i : Fin n) : Obeys A R.cut q₂ (W.val tiny w β (i * u + f * u) 0 0 0) (T i) := by
    rw [Well.val, W.mass_zero tiny c]; exact (ob i).mono le_rfl fun p _ => W.val_le i₁ p le_rfl le_rfl le_rfl le_rfl (by rw [eg]; gcongr)
  have nrm {a : Bop K} (p : IsProj a) := Bop.deep_zero_iff.1 p.deep
  rw [base] at ob₂ cheap witness
  have oF {a : Bop K} (k : a.On V) {T : L.Fun} (o : T.On (V ∪ (Q.free ∪ R.far))ᶜ) : (op a • T).On (Q.free ∪ R.far)ᶜ :=
    (o.mono ((compl_subset_compl.2 subset_union_right).trans subset_union_left)).smul (k.mono fun _ i => .inl fun j => lV i (j.imp_left .inl))
  have sol : Solution t Q (W.val tiny w β 0 0 0 0) (∑ i, op D • T i + op (Q.new - D) • T₂) :=
    have := (Obeys.sum (s := .univ) fun i _ => (weaken (flat i) (lq.trans l₂) (l := 0) (by positivity) le_rfl le_rfl).smul (nrm pD)).add ((ob₂.mono (lq.trans l₂)).smul (nrm pC))
    ⟨this.1, (Finset.sum_induction (op D • T ·) (Setting.Fun.On (Q.free ∪ R.far)ᶜ) (fun _ _ => .add) .zero fun i _ => oF oD (on i)).add (oF oC on₂), this.2, by
      simp only [map_add, map_sum, left (on _) oN, left on₂ oN, nD, mul_sub, Q.isProj.idem]⟩
  obtain ⟨k₀, pk, ok, corank, costs⟩ := cheap _ sol
  replace sol := sol.smul pk.deep ok
  replace costs : JetColengthLeCost t Q (W.val tiny w β 0 0 0 0) (op k₀ • (∑ i, op D • T i + op (Q.new - D) • T₂)) Z C N (u * g) (κ * ((N + 1) * (u * g)) + (δ / 2 * (u * g) + F' j')) :=
    fun x home i Λ inst => (costs j' le_rfl _ ⟨t0, le_rfl⟩ x home ⟨inZ i, (subZ i).2.1⟩ Λ (Q.mono lC inst)).trans_eq (by ring)
  by_contra none
  let State (k i : ℕ) (x : Bop K) (S : L.Fun) := (∀ j : Fin n, j < i → Deep (u * g) (π j * D * (k₀ * x))) ∧ L.left (Q.new - D) S = S ∧
    Obeys A R.cut (q k) (W.val tiny w β (k / J * u) (3 * k * (u * g)) 0 (-(5 * k))) S ∧
    Obeys A R.cut q₀ (W.val tiny w β 0 (3 * k * (u * g)) 0 (-(5 * k) + u * g)) (op ((Q.new - D) * (k₀ * x)) • T₂ - S)
  let P (i : ℕ) (x : Bop K) := ∑ j : Fin n with i ≤ j.1, op (D * (k₀ * x)) • T j
  have int {x : Bop K} (d : ‖x‖ ≤ 1) : ‖D * (k₀ * x)‖ ≤ 1 := Bop.deep_zero_iff.1 (pD.deep.mul (pk.deep.mul (Bop.deep_zero_iff.2 d) le_rfl) (by simp))
  have tail {i : ℕ} {x l r a} (d : ‖x‖ ≤ 1) (h : l ≤ i * u + f * u) (k : 0 ≤ r) (n : a ≤ 0) : Obeys A R.cut q₀ (W.val tiny w β l r 0 a) (P i x) :=
    .sum fun j m => (weaken (flat j) l₂ (h.trans (by gcongr; simpa using m)) k n).smul (int d)
  have parts {i x S} (h : L.left (Q.new - D) S = S) : L.left D (P i x + S) = P i x ∧ L.left (Q.new - D) (P i x + S) = S ∧ L.left Q.new (P i x + S) = P i x + S := by
    rw [← h]
    simp only [P, map_add, map_sum, left (on _) oD, left (on _) oC, left (on _) oN, twice oD oC, twice oC oC, twice oN oC, ← mul_assoc _ D, pD.idem, pC.idem, DC, CD, nD]
    simp [mul_sub, nD, Q.isProj.idem]
  have short {k i x S} (lk : k ≤ i * J) (li : i ≤ n) (dx : ‖x‖ ≤ 1) (st : State k i x S) :
      mean t X.1 X.2 (P i x + S) (top p₁ g k + u * g) < (D.rank - ε) * (u * g) ∧ mean t X'.1 X'.2 (P i x + S) (top p₂ g' k + u * g) < ρ * (u * g) := by
    have l : k ≤ n * J := lk.trans (by gcongr)
    have ki : k / J * u ≤ i * u := mul_le_mul_of_nonneg_right ((div_le_iff₀ J1).2 (mod_cast lk)) u0.le
    have r0 : 0 ≤ 3 * k * (u * g) := by positivity
    have obeys := (tail (i := i) (l := k / J * u) (a := -(5 * k)) dx (by linarith only [ki, fu]) r0 (by simp)).add (st.2.2.1.mono (lq₁.trans (hq _)))
    have close : Obeys A R.cut q₀ (W.val tiny w β 0 (3 * k * (u * g)) 0 (-(5 * k) + u * g)) (op x • op k₀ • (∑ i, op D • T i + op (Q.new - D) • T₂) - (P i x + S)) := by
      convert (Obeys.sum (s := {j : Fin n | ¬i ≤ j}) fun j m => (weaken (flat j) l₂ (l := 0) (a := -(5 * k)) (by positivity) r0 (by simp)).scale (st.1 j (by simpa using m))
        (by simp [t0.le]) (fun _ => by simp only [Well.val, level]; linarith only) le_rfl).add st.2.2.2 using 1
      simp only [P, op_mul, mul_smul, src, smul_add, Finset.smul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not _ fun j : Fin n => i ≤ j]; abel
    obtain ⟨S₁, sol₁, costs₁, mean₁, -⟩ := (witness k l).1 offD sol costs dx obeys (parts st.2.1).2.2 close
    obtain ⟨S₂, sol₂, costs₂, mean₂, low⟩ := (witness k l).2 offD sol costs dx obeys (parts st.2.1).2.2 close
    have less {ψ S} (h : JetColengthLeCost t Q ψ S (region A (coords m) j) j N (u * g) (κ * ((N + 1) * (u * g)) + (δ / 2 * (u * g) + F' j') + F)) :
        JetColengthLeCost t Q ψ S {z ∈ region A (coords m) j | ‖z.base - c.centre‖₊ ≤ Leaf.pw c'.depth} j N (u * g) (((N + 1) * κ + δ) * (u * g)) :=
      fun x a i Λ k => (h x a i.1 Λ k).trans (mul_le_mul_of_nonneg_left (by linarith only [t₁]) (mul_pos R.pos t.fractionData.rank_pos).le)
    refine ⟨lt_of_not_ge fun long => none ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 l)), S₁, sol₁, less costs₁, .inl
        ⟨(height₁ _ _ _ 0 _ i₂).mono fun _ e => e.trans (by simp only [top]; ring), long.trans (mean₁ X.1 X.2).ge⟩⟩,
      lt_of_not_ge fun long => none ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 l)), S₂, sol₂, less costs₂, .inr
        ⟨(height₂ _ _ _ 0 _ i₂).mono fun _ e => e.trans (by simp only [top]; ring), by grw [mean₂, min_le_left, long], low ?_⟩⟩⟩
    rw [(parts st.2.1).1]
    refine (((tail dx le_rfl le_rfl le_rfl).mono lq).le.onto (sep_subset ..)).weaken fun z i => Leaf.negPower_anti ?_
    have dp : dip W.auxiliary_fact₅ z.base = tiny.depth := by simp [dip, Rim.size, W.hole_centre, same, i.2, lE.trans W.hole_deep.2.le]
    simp only [test, Well.val, level, add_assoc (Stokes.low z _), W.depthSum_eq_piecewise i₂, dp, eg', show ¬(tiny.depth : ℝ) ≤ c'.depth by linarith only [eg', g1], ↓reduceIte]
    linarith only [mul_nonneg (add_nonneg r0 t0.le) (W.nonneg z.base), mul_le_mul_of_nonneg_right ki g1.le, mul_lt_mul_of_pos_left far u0, k.cast_nonneg (α := ℝ)]
  have step {k i x S cost} (lk : k < i * J) (li : i ≤ n) (sx : Shrinks x cost) (st : State k i x S) : ∃ x S, Shrinks x (cost + d / J * (v * u * (u * g))) ∧ State (k + 1) i x S := by
    obtain ⟨y, S', sy, a, b⟩ := raise k (lk.trans_le (by gcongr)) S (weaken st.2.2.1 le_rfl le_rfl (by simp [t0.le]) (by simp)) <| le_trans (by
      simpa only [one_mul] using mean_le (t := t) (i := X'.2) (S := S) (T := P i x + S) (θ := top p₂ g' k + u * g) (θ' := top p₂ g' k + u * g) (u := 1) (v := 1) fun _ => .inl (by
        nth_rw 1 [← (parts (i := i) (x := x) st.2.1).2.1]
        rw [one_mul, one_mul, Cells.Cell.read_left _ _ ((oA oC).mono (compl_subset_compl.2 t.fractionData.subset.2))]; exact pC.deep.len_mul_left _ (by simp))) (short lk.le li sx.norm_le st).2.le
    refine ⟨_, L.left (Q.new - D) S', (sx.mul sy).mono (le_of_eq (by simp only [Function.comp]; field_simp)), fun j l => ?_, by rw [twice oC oC, pC.idem],
      (weaken a le_rfl (le_of_eq (by simp only [Function.comp]; push_cast; field_simp)) (by push_cast; linarith only) (by push_cast; linarith only)).left pC.deep (oA oC), ?_⟩
    · simpa only [mul_assoc] using (st.1 j l).mul (θ := u * g) (Bop.deep_zero_iff.2 sy.norm_le) (by simp)
    convert ((weaken (r := 3 * ↑(k + 1) * (u * g)) (a := -(5 * ↑(k + 1)) + u * g) (st.2.2.2.smul sy.norm_le) le_rfl le_rfl (by push_cast; linarith only [t0]) (by push_cast; linarith only)).add
      (weaken b (lq₁.trans (hq _)) (by positivity) (by push_cast; linarith only) (by push_cast; linarith only))).left pC.deep (oA oC) using 1
    rw [smul_sub, sub_add_sub_cancel, map_sub (L.left _), smul_smul, ← op_mul, left on₂ oC]; simp only [← mul_assoc, pC.idem]
  have drop (i : Fin n) {x S cost} (sx : Shrinks x cost) (st : State (i * J) i x S) :
      ∃ x S, Shrinks x (cost + (D.rank - f * o) * ((1 - f) * f) * (v * u * (u * g))) ∧ State (i * J) (i + 1) x S := by
    obtain ⟨x', sy, deep⟩ := exists_shrinks_deep (π i * D * (k₀ * x)) (u * g)
    refine ⟨_, op x' • S, sx.mul (sy.mono (le_of_not_gt fun long => ?_)), fun j l => ?_, by rw [map_smul, st.2.1], st.2.2.1.smul sy.norm_le,
      by simpa only [op_mul, mul_smul, smul_sub] using st.2.2.2.smul sy.norm_le⟩
    swap
    · obtain l | l := Nat.lt_succ_iff_lt_or_eq.1 l
      exacts [by simpa only [mul_assoc] using (st.1 j l).mul (θ := u * g) (Bop.deep_zero_iff.2 sy.norm_le) (by simp), by simpa only [mul_assoc, Fin.ext l] using deep]
    have dx := sx.norm_le; have ot := mul_pos o0 t0; have ft := mul_pos f0 t0; have ft' := mul_lt_mul_of_pos_right f₂ t0; have ot' := mul_lt_mul_of_pos_right o₂ t0
    have height : top p₁ g (i * J) ∈ Icc (i * u * g - 2 * f * (u * g)) (i * u * g - 1) := by
      have a := tax (k := i * J) (by gcongr; exact i.2.le) hp₁; have b := mul_nonneg t0.le hp₁.1; have c := (i * J).cast_nonneg (α := ℝ)
      simp only [top, show ((i * J : ℕ) : ℝ) / J = i by simp [J0.ne']]
      constructor <;> linarith only [a, b, c, mul_nonneg c b, mul_lt_mul_of_pos_right d₂ t0]
    have a := mean_le (t := t) (i := X.2) (S := op (D * (k₀ * x)) • T i) (T := P i x + S) (θ := (i * u + f * u) * g + f * u * g + o * (u * g)) (θ' := top p₁ g (i * J) + u * g)
      (u := (1 - 5 * f) * (u * g)) (v := o * (u * g) + 1) fun p => or_iff_not_imp_right.2 fun on => by
        obtain ⟨j, on⟩ := not_forall_not.1 on
        refine len_le_of_near (((read i i.2).1 (((ob i).mono (lq.trans l₂)).smul (int dx)).1 p).mono (by simp [((level₁ i i.2).1 j _ on).1, eg])) ?_ pD.deep ot.le
          (by linarith only [ft', t0]) (by linarith only [height.1, ot'])
        rw [← Cells.Cell.read_left _ _ ((oA oD).mono (compl_subset_compl.2 t.fractionData.subset.2)), (parts st.2.1).1, ← map_sub,
          ← Finset.sum_erase_eq_sub (a := i) (by simp), show Finset.erase _ i = ({j : Fin n | i.1 + 1 ≤ j} : Finset _) by ext; simp; omega]
        exact ((read i i.2).2 ((tail (i := i + 1) (l := (i + 1) * u) dx (by simp [fu.le]) le_rfl le_rfl).mono lq).1 p).mono (by
          simp only [((level₁ i i.2).2 j _ on).1]; linarith only [height.2])
    have b := lower i _ ((ob i).smul (int dx))
    rw [map_smul, op_smul_eq_mul] at b
    have c := ((dy i).len_mul_left (θ := (1 - f) * (o * (u * g))) _ (by linarith only)).trans b
    rw [← mul_assoc (y i), ey, ← mul_assoc (π i)] at c
    have r := Stage.len_add_depth (a := π i * D * (k₀ * x)) (δ := u * g - (1 - f) * (o * (u * g))) ((Bop.rank_mul_le_left ..).trans
      ((blocks.on i).rank_mul (oA oD) disjoint_compl_right).le) ((1 - f) * (o * (u * g))) (by linarith only [ot', ft', t0, mul_pos f0 ot])
    rw [add_sub_cancel, rπ] at r
    exact absurd (short le_rfl i.2.le dx st).1 (narrow_count f0 f₁.le f₂ o0 t0 vu t₄ D.rank_le_one a ((mean_nonneg ..)) (by linarith only [long, r, c])).not_gt
  have all (i) (li : i ≤ n) : ∃ x S, Shrinks x (i * (((D.rank - f * o) * ((1 - f) * f) + d) * (v * u * (u * g)))) ∧ State (i * J) i x S := by
    induction i with
    | zero =>
      refine ⟨1, op ((Q.new - D) * (k₀ * 1)) • T₂, by simpa using Shrinks.one, nofun, by rw [left on₂ oC, ← mul_assoc, pC.idem], ?_, by rw [sub_self]; exact .zero⟩
      simpa [-op_sub, mul_smul] using ((ob₂.mono lq₂).smul (nrm pC)).smul (nrm pk)
    | succ i ih =>
      obtain ⟨x, S, sx, st⟩ := ih (by omega)
      obtain ⟨x, S, sx, st⟩ := drop ⟨i, li⟩ sx st
      generalize eq : _ + (D.rank - f * o) * ((1 - f) * f) * (v * u * (u * g)) = cost at sx
      have (j) (l : j ≤ J) : ∃ x S, Shrinks x (cost + j * (d / J * (v * u * (u * g)))) ∧ State (i * J + j) (i + 1) x S := by
        induction j with
        | zero => exact ⟨x, S, by simpa using sx, st⟩
        | succ j ih =>
          obtain ⟨x, S, sx, st⟩ := ih (by omega)
          obtain ⟨x, S, sx, st⟩ := step (by linarith only [l]) li sx st
          exact ⟨x, S, sx.mono (by push_cast; linarith only), st⟩
      obtain ⟨x, S, sx, st⟩ := this J le_rfl
      exact ⟨x, S, sx.mono (le_of_eq (by rw [← eq]; push_cast; field_simp; ring)), by rwa [Nat.succ_mul]⟩
  obtain ⟨x, S, sx, dead, -, obeys, close⟩ := all n le_rfl
  simp only [Well.val, W.mass_zero tiny c', Nat.cast_mul, mul_div_cancel_right₀ _ J1.ne'] at obeys close
  obtain ⟨x', sy, le⟩ := kill J₃ (obeys.mono (hq _))
  have tp := mul_nonneg t0.le hp₃.1; have tγ := div_pos t0 γ0; have loss := tax le_rfl hp₃; push_cast at loss
  have deep := J₃.deep_read (obeys.mono (lq.trans (lq₁.trans (hq _)))).le fun j z i => ⟨reg (X₃.2 j i), (level₃ j z i).1.ge⟩
  replace sy := sy.mono ((Bop.len_depth_mono _ (by linarith only [tp])).trans (Bop.len_le_rank deep (le_add_of_nonneg_right t0.le)))
  replace close := (close.mono (χ := W.val c' w (β + u * g / γ) 0 (3 * (n * J) * (u * g) + u * g) 0 (-(5 * (n * J)) + u * g - 1)) lq fun z _ =>
    W.val_le i₃ z (by linarith only [tγ]) le_rfl (by linarith only [t0]) (by linarith only) (by linarith only)).smul sy.norm_le
  have last := dz.mul (θ := (1 - 3 * d) * (u * g)) (J₂.deep_read ((close.le.onto (sep_subset ..)).add (le.weaken fun z _ => Leaf.negPower_anti <|
    (W.val_le (l' := n * u) (x' := 0) i₃ z le_rfl (by positivity) le_rfl le_rfl (by simp)).trans_eq (by simp only [Well.val, level]; ring)))
    fun j z i => ⟨⟨reg (X₂.2 j i), by simpa using (level₂ j z i).2⟩, (level₂ j z i).1.ge⟩) (by linarith only [loss, tp])
  rw [smul_sub, sub_add_cancel, map_smul, map_smul, op_smul_eq_mul, op_smul_eq_mul, mul_assoc (J₂.read T₂), ← mul_assoc z, ez] at last
  have dt := mul_pos d0 t0; have d3 : 0 ≤ 1 - 3 * d := by linarith only [d₂, f₂]
  have count := le_of_killed blocks rπ (proj.proj ()) (proj.on ()) pD pC (oA oD) (oA oC) DC CD pk (sx.mul sy) (mul_nonneg d3 t0.le)
    (fun i => by simpa only [mul_assoc] using (dead i i.2).mul (θ := (1 - 3 * d) * (u * g)) (Bop.deep_zero_iff.2 sy.norm_le) (by linarith only [dt])) (by simpa only [mul_assoc] using last)
  have sum := Bop.rank_add_of_orthogonal pD.idem pC.idem DC CD
  rw [add_sub_cancel] at sum
  rw [← mul_assoc _ (w ^ _), ev] at corank
  grw [corank, re, add_sub_cancel_left, rack, volume_girth, mul_left_comm _ (w ^ _), ← mul_assoc _ (w ^ _), ev,
    show Q.new.rank - α + d ≤ (Q.new - D).rank + 2 * d by linarith only [sum, rD, min_le_right ρ d], eβ] at count
  exact wide_count (n := n) (p := (1 - f) * f) (x := f * o) d0 d3 d₁.le ⟨p0.le, by nlinarith only [sq_nonneg (f - 1), f0]⟩ n4 n₄ D.rank_le_one (Q.new - D).rank_le_one
    (le_of_mul_le_mul_right (by convert count using 1 <;> ring) (mul_pos vu t0))

end SteinbergForms.Filling.Chow
