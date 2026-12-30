import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.SmallLineHeights
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.ThinMatrixSections
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.Shtukas

namespace FormsAsCovers.Blur.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Powers FarHeightComposite FormsAsCovers.Blur.True
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open Grand.Variety (late)
open Grand.Volume (ofMap)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝓔 : True.Ground L n} {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {V : Submodule ℚ (Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {ε : ℝ}

section
variable (M : HodgeModel 𝓔 𝓖 𝔾 V stable A) (gen : Powers.Generates (Op 𝓔.k.lin) A)
include gen

theorem emb_rational (a : Op (Sht (matrices L) n)) : Variety.emb _ M.X.F a ∈ rational M.X.tower := fun _ p => ⟨_, (M.isRatio gen a p).exists.choose_spec⟩

theorem scalar_rational {ψ : Exponent n} {v : V} (e : v.1 = ψ.val) : M.x v ∈ rational M.X.tower := by
  obtain rfl | z := eq_or_ne ψ 0
  · simpa [show v = 0 from Subtype.ext e] using emb_rational M gen 1
  have m : (-ψ).val ∈ V := V.neg_mem (x := ψ.val) (e ▸ v.2)
  refine isRational_of_le fun ε p => ?_
  obtain ⟨i, h⟩ := (M.tame m (neg_ne_zero.2 z) one_pos p).exists
  refine ⟨_, _, ⟨_, h⟩, emb_rational M gen (ofMap (𝓖.u (-ψ) i).rep⁻¹.1) ε p, fun Λ P => le_of_eq_of_le (congrArg _ ?_) drift_mul⟩
  rw [mul_assoc, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, mul_one]
  exact congrArg _ (Subtype.ext (e.trans (neg_neg ψ.val).symm))

set_option maxHeartbeats 800000 in
theorem exists_narrow (p : 0 < ε) : ∃ δ > 0, ∀ q N m, (𝓔.fibre 𝓖).smallness.TinySet δ N → Spreads (Op (Sht.consts (matrices L) n).lin) q N m → 0 ≤ m →
    ∃ p ∈ M.X.tower.𝒜 (real (1 + 1)), ∃ u, IsUnit u ∧ ‖p + u * UltraPower.diag late (Variety.emb _ M.X.F q)‖ ≤ ε * m := by
  obtain ⟨R, 𝓢, e, f, i, H, -, val, made⟩ := M.made
  have count (a) : (M.X.tower.scalars a).Countable := by
    obtain ⟨Θ, _, _, B, _, _, -, -, -, -, e, -⟩ := made
    have := M.countable
    have := Function.Injective.countable (f := i) fun a b h => Subtype.ext (Exponent.ext (by rw [← val, ← val, h]))
    rw [e]; exact (Set.to_countable _).image _
  obtain ⟨δ, z, h⟩ := exists_section count (by
    rintro δ N ⟨g, t, -, sub, -⟩ s m
    obtain ⟨a, -, e⟩ := sub ⟨s, m, rfl⟩
    exact rational_of_copy (Set.mem_of_eq_of_mem e.symm (rational_mul (scalar_rational M gen (val _)) (emb_rational M gen _)))) made
    (fun l ⟨g, t, a, b, c⟩ => ⟨g, t, a, b, c.mono fun _ h => h.mono l⟩) p
  obtain ⟨c, e⟩ := exists_constHom (k := 𝓔.k) (k₀ := Sht.consts (matrices L) n) (σ := .id _) fun m => 𝓔.const m
  refine ⟨δ, z, fun q N m tiny row => h _ _ m ?_ (row.map c (Variety.emb _ M.X.F) fun a => ?_) (tiny.finite.image _)⟩
  · obtain ⟨g, e⟩ := Variety.exists_move_on TestsBoundedBy.odd tiny.finite.countable
    refine ⟨1, (0, ·) '' N, tiny.finite.image _, by simp [Set.image_image], .of_forall fun j => (tiny.copy g).subset ?_⟩
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    exact ⟨s, m, by simpa [Compositum.units] using! (e s m).symm⟩
  · rw [← M.adjoins.tower, ← e]; exact congrArg _ (Op.graph_inj.1 (Laurent.graph_ofFEmb (.id _) _).symm)

set_option maxHeartbeats 800000 in
theorem hasLineRatios : Sound.HasLineRatios M.X (Variety.emb (Op (Sht (matrices L) n)) M.X.F) := by
  obtain ⟨k, rank⟩ := Nat.exists_eq_add_one.2 (fieldRank_pos n)
  have : NeZero k := ⟨by have := NeZero.pos (2 * frank n - 2); omega⟩
  obtain ⟨F, line⟩ := Thin.exists_farData L n rank
  obtain ⟨μ⟩ : Nonempty (Mirror (matrices L) n) := inferInstance
  refine ⟨F.lines μ, F.forall_lines μ (fun i => .second (line _ i)) fun i => .first μ (line _ i), fun C ε p => ?_⟩
  obtain ⟨δ, z, near⟩ := exists_narrow M gen (half_pos p)
  obtain ⟨η, z, tiny⟩ := exists_tiny 𝓔 𝓖 F rank μ z
  obtain ⟨T, T0, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat ((heights (F.lines μ)).card * (C + 1))).eventually_le_const z)).exists
  have a : (0 : ℚ) < (T : ℚ)⁻¹ := by positivity
  have b : (0 : ℝ) < ((T : ℚ)⁻¹ : ℚ) := Rat.cast_pos.2 a
  refine ⟨2 * T, by positivity, fun m m0 => ⟨m / T, by positivity, fun q norm size => ?_⟩⟩
  obtain ⟨r, eq⟩ : ∃ r, OpHom.ofFEmb (𝓔.scaling.emb ((T : ℚ)⁻¹ : ℚ)) q = r := ⟨_, rfl⟩
  replace norm : ‖r‖ = m := by rw [← eq, OpHom.rank_map, norm]
  obtain ⟨w, X, N, unit, rep, one, row, cheap⟩ := exists_row (Sht.consts (matrices L) n) (heights (F.lines μ)) (m0.trans_eq norm.symm)
  rw [norm] at row cheap
  replace cheap := cheap.trans <| Finset.sum_le_card_nsmul _ _ ((C + 1) / T * m) <| forall_heights.2 fun s i => by
    have := s.scales q.ker b T.cast_nonneg
    rw [show (((T : ℚ)⁻¹ : ℚ) : ℝ) * T = 1 by simp [T0.ne']] at this
    rw [← eq, show (OpHom.ofFEmb (𝓔.scaling.emb ((T : ℚ)⁻¹ : ℚ)) q).ker = (Sht.scaling _ n).emb ((T : ℚ)⁻¹ : ℚ) q.ker from Op.ker_map _]
    exact this.trans_le ((mul_le_mul_of_nonneg_left ((size s i).tiltHt_le T.cast_nonneg) b.le).trans_eq (by push_cast; field_simp))
  obtain ⟨s, deg, u, inv, l⟩ := near _ _ _ (tiny X N rep one ((le_of_mul_le_mul_right (cheap.trans_eq (by rw [nsmul_eq_mul]; ring)) m0).trans small)) row (by positivity)
  let φ := UltraPower.map late (M.root ⟨_, a⟩)
  refine ⟨φ s, M.root_mem ⟨_, a⟩ (Set.mem_of_mem_of_subset deg (le_of_eq (congrArg (M.X.tower.𝒜 · |>.carrier) ?_))), φ (u * UltraPower.diag late (Variety.emb _ M.X.F w)),
    (inv.mul ((unit.map _).map _)).map _, ?_⟩
  · ext; simp [real, Rat.smul_def]; field_simp; norm_num
  rw [show UltraPower.diag late (Variety.emb _ M.X.F q) = φ (UltraPower.diag late (Variety.emb _ M.X.F r)) by
    rw [UltraPower.map_diag, M.root_emb, ← eq, flow_cancel (by simpa) (by simp [T0.ne'])], ← map_mul, ← map_add, φ.rank_map, mul_assoc, ← map_mul, ← map_mul]
  exact l.trans_eq (by ring)
end

theorem hasFrames {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (S : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)
    (gen : Powers.Generates (Op (ground 𝓖).k.lin) A) (le : 𝔾 ≤ special n) {c : ℝ} (hom : M.X.geometry.Uniform (ℕ → 𝔾) c) : Equation.HasFrames (S.square mem) 𝓖 :=
  Sound.true_hasFrames S mem (le.trans special_le) (fun g m => absDet_special g (le m)) hom (hasLineRatios M gen)

end FormsAsCovers.Blur.Lines
