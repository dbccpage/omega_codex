import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Value
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Continuity
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set
open scoped Pointwise

variable [Datum] {σ : Scale} {K M : Lin} [Tensor K] [Tensor M] {B ε : ℝ} {β : Addr → ℝ}

theorem CoordinateFunctions.exists_domain : ∃ (C : Set Addrˣ) (B : ℝ), IsCompact C ∧ ∀ g ∈ Gt, ∀ z : Hs, ∃ δ, unitAddr δ * g ∈ C ∧ HasBoundedDistortion (unitMat δ • z).vec B := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨R, h⟩ := Lam.IsLamination.cocompact (P := Hs) (Γ := Γ) isOpen_interior ⟨1, mem_interior_iff_mem_nhds.2 n⟩
  obtain ⟨B, b⟩ := exists_hasBoundedDistortion_region R
  refine ⟨_, B, c.image continuous_subtype_val, fun g m z => ?_⟩
  obtain ⟨δ, g, rfl⟩ := mem_Gt.1 m
  obtain ⟨γ, i, r⟩ := h g (unitMat δ⁻¹ • z)
  exact ⟨γ * δ⁻¹, ⟨_, interior_subset i, by simp [Γ.smul_G, mul_assoc]⟩, b _ (by rwa [map_mul, mul_smul, ← Γ.smul_eq_unitMat])⟩

namespace Pattern
variable {p : Pattern M} {l : Label M ℝ} {Q : Set (Reader M)}

theorem exists_fresh [Complete M] (p : Pattern M) {k : SubField M} (h : k.HasPackings) : ∃ l, p.Fresh l ∧ l.In k.toClass :=
  let ⟨S, s, o⟩ := p.exists_on; let ⟨l, T, u, i, t, d, m⟩ := h.exists_isUniform s; ⟨l, ⟨u, S, T, s, t, d, o, m⟩, i⟩

theorem eventually_isThin_translate (p : Pattern M) (B) (e : 0 < ε) {C : Set Addrˣ} (c : IsCompact C) :
    ∀ᶠ β in thinThicknessFilter, ∀ g ∈ C, (p.translate g).IsThin B ε fun x => β (x * g) := by
  obtain ⟨H, h⟩ := c.bddAbove_image continuous_modulus.continuousOn
  filter_upwards [p.eventually_isThin_pull B e c, eventually_thin_mul_le (H * jetCostInterpolationConst B) (mul_pos (lt_min e one_pos) p.degree_pos)] with β a b g m
  have a : (p.pull g 0).IsThin B ε fun x => β (x * g) := by simpa using a g m 0 0
  refine ⟨a.probe, fun v k => ?_, by simpa [translate] using a.height, a.thick⟩
  have := jetCostInterpolationConst_pos B
  rw [translate, scale_degree, pull_degree, Real.exp_neg, Real.exp_log (modulus_pos g), mul_left_comm, le_inv_mul_iff₀ (modulus_pos g)]
  grw [← b _ k, h ⟨g, m, rfl⟩, mul_assoc]

namespace Fresh
variable (f : p.Fresh l)
include f

theorem pull (g u) : (p.pull g u).Fresh l := ⟨f.uniform, let ⟨S, T, s, t, d, o, m⟩ := f.apart; ⟨S, T, s, t, d, o.pull g u, m⟩⟩

def reader (τ : ℝ) (b : IsBoundedThickness β) : Reader M :=
  { p with
    degree := p.degreeAt τ, degree_pos := p.degreeAt_pos τ, height := 1, height_pos := one_pos, thick := p.thickAt τ, isThickness := p.isThickness_thickAt τ
    label := l, uniform := f.uniform, apart := let ⟨S, T, s, t, d, o, m⟩ := f.apart; ⟨S, T, s, t, d, o.sub, m⟩
    probe := β, isThickness_fixedThickness := b.1, mass_testElement := mass_pos b.1 b.pos }

theorem dist_mix_reader_coord_le [Complete K] [IsRich K] [AdicAction σ K] (j : SitedFieldEmbedding M K) (b : IsBoundedThickness β) {n : ℕ} [NeZero n] {g : Addrˣ} {z : Hs}
    (h : (p.translate g).IsThin B (1 / n) fun x => β (x * g)) (hz : HasBoundedDistortion z.vec B) :
    dist (((p.map j).slots n).mix fun k => ((f.reader ((k + 1) / n) b).map j).coord g z) ((p.map j).coord g z) ≤ 4 / n := by
  obtain ⟨𝕜, y, ζ, e, e'⟩ := exists_columns z 0
  replace hz : HasBoundedDistortion y B := fun x => by simpa only [show ‖dot y x‖ = ‖dot z.vec x‖ from congrArg (norm : Cl → ℝ) (by simp [dot_apply, e])] using hz x
  let P := (p.map j).translate g
  let q τ := ((f.reader τ b).map j).translate g
  replace h : P.IsThin B (1 / n) _ := h.map j
  have read (τ) : (q τ).readingAtParameter (adic K 𝕜) y ζ 0 (q τ).scaledThicknessAt = P.readingAtParameter (adic K 𝕜) y ζ τ fun x => β (x * g) := by
    have d : (q τ).degreeAt 0 = P.degreeAt τ := by simp [q, P, translate, reader, degreeAt, mul_left_comm]
    have m : (q τ).problem 0 ζ = P.problem τ ζ := congrArg range <| funext fun a => Mark.ext rfl (funext fun x =>
      show Real.exp 0 * 1 * (p.height * _ - max 0 0) = Real.exp 0 * p.height * _ by simp only [max_self, sub_zero, mul_one, mul_assoc]; rfl) rfl
    have b : (q τ).scaledThicknessAt = fun x => β (x * g) := funext fun x => by simp [q, Reader.scaledThicknessAt, Reader.translate, reader]
    unfold readingAtParameter; rw [d, m, b]
  obtain ⟨S, T, -, -, st, s, t⟩ := f.apart
  obtain ⟨A, C, -, -, ac, a, c⟩ := p.apart
  simp only [Reader.coord, coord, Reader.value_eq _ e e', value_eq _ e e']
  refine (P.dist_mix_of_steps (δ := 0) (I := fun k : Fin n => (q ((k + 1) / n)).valueOver (adic K 𝕜) y ζ) _ hz.indep (fun k => ?_) (fun k => ?_) fun k => ?_).trans (by simp)
  · exact Label.In.off_of_disjoint (R := C ∩ S) (S := A ∪ T) (fun V => j.on (On.inter (c V) (s.label V))) (by grind)
      ((q _).on_valueOver _ hz.indep ζ ⟨fun i => j.on (On.inl (a i)), fun V => j.on (On.inr (t V))⟩)
  · refine (excess_eq_zero₂.2 ((q _).valueOver_le _ hz.indep ζ
      (Label.In.off_of_disjoint (fun V => j.on (t V)) st (P.on_stepAt _ hz.indep ζ (fun i => j.on (s.sub i)) _)) ?_)).le
    rw [read]; refine (h.readingAt_le_excess_stepAt _ hz ζ (by positivity) _).trans ?_
    rw [show ((k + 1) / n + 1 / n : ℝ) = (k + 2) / n by ring, excess_self₃]
  rw [Reader.rk_valueOver _ _ hz.indep, read, add_zero]
  refine le_trans ?_ (h.excess_stepAt_le_readingAt _ hz ζ (by gcongr; simp) ⊥)
  rw [show ((k + 1) / n - 1 / n : ℝ) = k / n by ring, excess_bot₂]

theorem exists_countable_coordinate_generators : ∃ Q : Set (Reader M), Q.Countable ∧ (∀ q ∈ Q, q.IsSubpatternWithLabel p l) ∧ p.ReadBy Q := by
  obtain ⟨Z, B, c, domain⟩ := CoordinateFunctions.exists_domain
  let X : CompactExhaustion Addrˣ := default
  choose β b thin using fun (a : D) (m) (n : ℕ+) =>
    (eventually_isBoundedThickness.and ((p.pull 1 (addr a)).eventually_isThin_translate B (ε := 1 / n) (by simp) (X.isCompact m))).exists
  refine ⟨range fun ((a, m, n, k) : D × ℕ × ℕ+ × ℕ) => (f.pull 1 (addr a)).reader ((k + 1) / n) (b a m n), countable_range _,
    forall_mem_range.2 fun _ => ⟨fun a => ⟨a, rfl⟩, rfl⟩, fun v C k ε e => ?_⟩
  obtain ⟨m, sub⟩ := X.exists_superset_of_isCompact (c.mul k)
  obtain ⟨n, n0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_lt_const (half_pos e))).exists
  have t : Tendsto (fun u => ((1 : Addrˣ), u - v, (0 : ℝ), (0 : ℝ))) (𝓝 v) (𝓝 (1, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨a, near⟩ := denseRange_addr.mem_nhds (t.eventually (p.eventually_near (ε := ε / 4) (by positivity)))
  replace near : (p.pull 1 (addr a)).Near (ε / 4) (p.pull 1 v) := by simpa [pull_pull] using Near.pull near 1 v
  have := NeZero.of_pos n0
  refine ⟨n, this, _, fun k => ⟨(a, m, ⟨n, n0⟩, k), rfl⟩, fun j g mem h hC z => ?_⟩
  obtain ⟨δ, i, hz⟩ := domain g mem z
  have A := (f.pull 1 (addr a)).dist_mix_reader_coord_le (n := n) j (b a m ⟨n, n0⟩) (thin a m ⟨n, n0⟩ _ (sub (mul_mem_mul i hC))) hz
  simp only [mul_assoc, Reader.coord_units, coord_units] at A
  exact (dist_triangle ..).trans ((add_le_add A ((((near.map j).pull (g * h) 0).scale _ 0).dist_value z 0)).trans (by linarith))

end Fresh

theorem ReadBy.mono (r : p.ReadBy Q) {Q'} (s : Q ⊆ Q') : p.ReadBy Q' := fun v _ c ε e =>
  let ⟨n, i, q, m, h⟩ := r v c ε e; ⟨n, i, q, fun k => s (m k), h⟩

theorem ReadBy.map (r : p.ReadBy Q) (j : SitedFieldEmbedding M K) : (p.map j).ReadBy ((·.map j) '' Q) := fun v _ c ε e =>
  let ⟨n, i, _, m, h⟩ := r v c ε e; ⟨n, i, _, fun k => ⟨_, m k, rfl⟩, fun k => h (k.comp j)⟩

theorem ReadBy.exists_mix [Complete K] [IsRich K] [AdicAction σ K] {p : Pattern K} {Q} (r : p.ReadBy Q) (e : 0 < ε) :
    ∃ (n : ℕ) (_ : NeZero n) (q : Fin n → Reader K), (∀ k, q k ∈ Q) ∧ ∀ g ∈ Gt, ∀ z, dist ((p.slots n).mix fun k => (q k).coord g z) (p.coord g z) ≤ ε := by
  obtain ⟨n, i, q, m, h⟩ := r 0 (isCompact_singleton (x := 1)) ε e
  refine ⟨n, i, q, m, fun g k z => ?_⟩
  have := h (.id K) g k 1 rfl z
  rw [pull_one, mul_one] at this; exact this

end SteinbergRankThree.Coordinates.Pattern
