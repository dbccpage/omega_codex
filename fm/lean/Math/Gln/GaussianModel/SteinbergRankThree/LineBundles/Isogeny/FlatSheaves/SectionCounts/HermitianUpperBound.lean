import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.Generation
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Filter Topology
open scoped UpperHalfPlane ComplexOrder
variable {S ι : Type} [Ring S] [Algebra ℂ S] [HasDim S] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {A : ℕ → Twist ι} {T : Twist ι}

omit [DecidableEq ι] in
theorem eventually_posDef {α : Type} {l : Filter α} {K : α → Matrix ι ι ℂ} {L : Matrix ι ι ℂ} (t : Tendsto K l (𝓝 L)) (p : L.PosDef) :
    ∀ᶠ a in l, (K a).IsHermitian → (K a).PosDef := by
  have c : Continuous fun z : Matrix ι ι ℂ × (ι → ℂ) => (star z.2 ⬝ᵥ z.1 *ᵥ z.2).re := by fun_prop
  filter_upwards [t.eventually ((isCompact_sphere (0 : ι → ℂ) 1).eventually_forall_of_forall_eventually (P := fun K x => 0 < (star x ⬝ᵥ K *ᵥ x).re)
    fun x m => (c.tendsto (L, x)).eventually_const_lt (p.re_dotProduct_pos (Metric.ne_of_mem_sphere m one_ne_zero)))] with a q h
  refine .of_dotProduct_mulVec_pos h fun x n => Complex.pos_iff.2 ⟨?_, (h.im_star_dotProduct_mulVec_self x).symm⟩
  simpa [mulVec_smul, n] using q (‖x‖⁻¹ • x) (by simp [norm_smul, n])

theorem tendsto_floor_div (a : ℝ) : Tendsto (fun b : ℕ => (⌊a * b⌋ / b : ℝ)) atTop (𝓝 a) := by
  refine (sub_zero a ▸ (tendsto_bdd_div_atTop_nhds_zero (.of_forall fun b : ℕ => Int.fract_nonneg (a * b))
    (.of_forall fun _ => (Int.fract_lt_one _).le) tendsto_natCast_atTop_atTop).const_sub a :).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b p
  rw [Int.fract]
  field

theorem Tends.exists_lower (h : Tends true A T) {η : ℝ} (p : 0 < η) : ∃ B : ℕ → Matrix ι ι ℂ,
    Tends false (fun b f => bif f then B b else A b false) fun f => bif f then (T false)⁻¹ + η • 1 else T false := by
  have s : (T false).IsSymm := .ext fun i j => tendsto_nhds_unique (h.entry ..) ((h.entry ..).congr fun b => by
    obtain ⟨n, e⟩ := Subring.mem_bot.1 (h.mem b false j i)
    simp [← (h.hermitian b false).apply i j, ← e])
  set U := (T false)⁻¹ + η • 1
  replace s : U.IsSymm := s.inv.add (isSymm_one.smul η)
  have k : U.PosDef := h.posDef.inv.add (PosDef.one.smul p)
  refine ⟨fun b => U.map (⌊·.re * b⌋), fun b => Bool.forall_bool.2 ⟨h.hermitian b _, .ext fun i j => by simp [s.apply i j]⟩,
    fun b => Bool.forall_bool.2 ⟨h.mem b false, fun _ _ => intCast_mem _ _⟩, Bool.forall_bool.2 ⟨h.tendsto _, ?_⟩, h.posDef,
    by simpa [Counts.schur, U] using PosDef.one.smul p⟩
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simpa [inv_mul_eq_div, Complex.conj_eq_iff_re.1 ((k.1.apply j i).trans (s.apply i j))] using (tendsto_floor_div (U i j).re).ofReal

theorem mem_homs {τ : ℍ} (e : τ = .I) {z : ℂ} (h : z ∈ entries true) : z ∈ homs τ τ := by
  obtain ⟨n, rfl⟩ := h
  exact add_mem (int_mem_homs _) (mul_mem_homs (int_mem_homs _) (I_mem_homs (e ▸ rfl)))

theorem Tends.atMost_step (e : τ true = .I) {K L} (h : Tends true A T) (k : IsMove (τ true) true K L)
    (u : AtMost S τ (fun b => A b + Pi.single true (K b)) (volume (T + Pi.single true L))) : AtMost S τ A (volume T) := fun r l => by
  let φ (η : ℝ) (D K : Matrix ι ι ℂ) := 2 * (volume (T + Pi.single true L) + η) - ((T false).det.re - η) * (2 * (D + K).det.re - D.det.re)
  let E (η : ℝ) := Counts.schur T - η • 1
  have c : Continuous E := by fun_prop
  have c' : Continuous fun η => φ η (E η) L := by fun_prop
  obtain ⟨η, pos, l, p, small⟩ := (((c'.tendsto 0).eventually_lt_const (l.trans_eq' (by
    rw [volume_eq h.posDef]
    simp [φ, E, volume_eq (h.add (f := true) k).posDef, Counts.schur, sub_add_eq_add_sub]
    ring))).and ((eventually_posDef (c.tendsto 0) (by simpa [E] using h.schur)).and (eventually_lt_nhds (det_re_pos h.posDef)))).exists_gt
  obtain ⟨B, o⟩ := h.exists_lower pos
  let D b := A b true - B b
  have t : Tendsto (fun b : ℕ => (b : ℂ)⁻¹ • D b) atTop (𝓝 (E η)) := by
    simpa [D, E, smul_sub, Counts.schur, sub_sub] using (h.tendsto true).sub (o.tendsto true)
  have c : Continuous (φ η).uncurry := by fun_prop
  filter_upwards [((c.tendsto _).comp (t.prodMk_nhds k.tendsto)).eventually_lt_const l, eventually_posDef t (p (h.schur.1.sub (PosDef.one.smul pos).1)),
    o.generation S τ (sub_lt_self _ pos), u _ (lt_add_of_pos_right _ pos), eventually_gt_atTop 0] with b l p gen u n W c
  have p : IsPolarisation (fun _ => τ true) (D b) := ⟨by
    simpa [n.ne'] using (p (((h.hermitian b true).sub (o.hermitian b true)).smul (by simp [IsSelfAdjoint]))).smul (a := (b : ℂ)) (by simpa),
    fun i j => mem_homs e (sub_mem (h.mem b true i j) ((bot_le : ⊥ ≤ entries true) (o.mem b true i j)))⟩
  have q : IsPolarisation (fun _ => τ true) (D b + K b) := ⟨p.1.add_posSemidef (k.nonneg b), fun i j => add_mem (p.2 i j) (mem_homs e (k.mem b i j))⟩
  have := finiteDimensional_axial q
  obtain ⟨a, a', g, g', s, s', z⟩ := k.pencil b
  let U a := W.F.sections (A b + Pi.single true (K b)) (c + Pi.single true a)
  let Θ := Axial (fun _ => τ true) (D b + K b)
  have gen := gen W c ((Θ a).map (times g') ⊔ (Θ a').map (times g)) ((U a).map (times fun x => g' (x true)) ⊔ (U a').map (times fun x => g (x true))) <| by
    intro _ mem
    obtain ⟨_, ⟨θ, m, rfl⟩, _, ⟨θ', m', rfl⟩, rfl⟩ := Submodule.mem_sup.1 mem
    refine ⟨(s'.1.1.mul m.1).add (s.1.1.mul m'.1), fun Φ v => ?_⟩
    have w {a θ} (m : θ ∈ Θ a) : (fun x => θ (x true) • Φ x) ∈ U a := by
      convert Sheaf.smul_mem_sections ⟨m, fun i => (q.exists_nat i).elim fun d e => ⟨d, e.2⟩⟩ v using 2
      exact funext fun f => by cases f <;> simp [D, ← add_assoc]
    exact Submodule.mem_sup.2 ⟨_, ⟨_, w m, rfl⟩, _, ⟨_, w m', rfl⟩, by ext; simp [add_smul, mul_smul]⟩
  have kos := congr($(realDim_products s s' z W.F (A b) c) / (size S W.M * (b ^ Fintype.card ι) ^ 2))
  have det (X : Matrix ι ι ℂ) : ((b : ℂ)⁻¹ • X).det.re = X.det.re / b ^ Fintype.card ι := by
    rw [det_smul, inv_pow, inv_mul_eq_div]
    exact_mod_cast Complex.div_natCast_re _ (b ^ _)
  have gen := gen.trans' (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (finrank_products s.1 s'.1 z p q) (by positivity)) (sub_pos.2 small).le)
  simp only [Function.comp, Function.uncurry, φ, ← smul_add, det] at l
  simp only [add_div, sub_div, mul_div_assoc, Sharp.density, Bool.cond_false] at kos gen u ⊢
  linarith [u W (c + Pi.single true a), u W (c + Pi.single true a')]

theorem Tends.atMost (e : τ true = .I) (h : Tends true A T) : AtMost S τ A (volume T) := by
  obtain ⟨K, m, p⟩ := h.exists_real e
  exact h.descent (P := fun A T => AtMost S τ A (volume T)) (f := true) m (atMost_step e) fun _ h =>
    atMost_real { h with mem := fun b => Bool.forall_bool.2 ⟨h.mem b false, p b⟩ }
