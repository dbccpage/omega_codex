import Gln.GaussianModel.RationalPoints.Smearing.LimitFieldSubspace
import Gln.GaussianModel.RationalPoints.Smearing.Lattice
import Gln.GaussianModel.RationalPoints.Smearing.AvoidingOrigin
import Gln.GaussianModel.RationalPoints.SquareVolumes.RankAndHeight

noncomputable section
namespace GaussianFoundations.Points.Smear
open Lin.Sub Filter Topology Rules Point Square MeasureTheory
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] [Module k L'.M]
  [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral] [c.spectrum.Growth] {Λ : Flat c L'} [Λ.emb.KeepsScalars k]
  {ψ : Bump Z} {P Q : Point k L'} {w : ℕ}

theorem bundle_smeared_kernel (s : Smooth ψ) (p : 0 < w) : Bdl (c.K w ψ) := by
  obtain ⟨f, rfl, -⟩ := Rules.exists_frame c p Set.countable_empty
  have := ((axis f).ht_K_le s le_rfl).1
  rw [Axis.T_width, inf_top_eq, axis_K] at this
  exact bundle_of_bundle_pack f.packing (c.finiteHeight_of_const f.const) (f.indep (f.off (c.on_K f.k ψ))) this

abbrev model (e : Presentation (pencil (k := k))) : Square.Model k (Herm.square (1 : Unit ⊕ Unit → GaussianInt)) where
  E₁ p := e.E₁ (p ())
  E₂ p := e.E₂ (p ())
  E p := pencil (M.row 1 p)
  f := e.f
  bundle₁ := (isBundle_iff.1 e.bundle₁).comp _
  bundle₂ := (isBundle_iff.1 e.bundle₂).comp _
  bundle := Subbundle.pencil.comp _
  of_eq := Vect.of_pencil 1
  mem p q v := by simpa [M.row] using e.mem (p ()) (q ()) v

theorem canonical_add_le (s : Smooth ψ) (p : P.Sharp) (q : Q.Sharp) (cP : Λ.Continuous P) (cQ : Λ.Continuous Q) {S : Set Site} (n : S.Countable)
    (d : Disjoint S c.σ.sites) (o : Off Λ (P line)) (oP : On Sᶜ (P line)) (oQ : On S (Q line)) (b : Bdl (P.push (smear Λ ψ).toPHom line)) :
    (P.push (smear Λ ψ).toPHom + Q).canonical ≤ comass ψ * ‖P.cls‖ ^ 2 + ‖Q.cls‖ ^ 2 + 2 * (∫ z, ψ z * (Λ.move (.const z) P).pairing Q).re := by
  have i := On.indep_compl oQ oP
  have h : Sharps Λ (Sum.elim (fun _ : Unit => P) fun _ : Unit => Q) :=
    ⟨Sum.forall.2 ⟨fun _ => ⟨p, cP.mem _⟩, fun _ => ⟨q, cQ.mem _⟩⟩, by rintro (_ | _) (_ | _) <;> simp [i, i.symm]⟩
  obtain ⟨e⟩ := (Subbundle.pencil (k := k)).nonempty_presentation
  obtain ⟨w₁, h₁⟩ := h.exists_ht_cut s ψ.profile.compact (fun _ => cP) (fun _ => cQ) (model e)
  obtain ⟨w₀, h₀⟩ := h.exists_ht_cut .zero .zero (fun _ => cP) (fun _ => cQ) (model e)
  obtain ⟨w, pos, l⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max w₀ w₁))).exists
  obtain ⟨T, t, oT⟩ := exists_on (P line)
  obtain ⟨f, rfl, new⟩ := Rules.exists_frame c pos (n.union t)
  rw [Set.disjoint_union_right] at new
  have fP : On (axis f).sitesᶜ (P line) := by simpa using On.inter o.2.2 (On.compl oT new.2)
  have fQ : On (axis f).sitesᶜ (Q line) := On.compl oQ (by simp [d.symm, new.1])
  obtain ⟨r₁, t₁⟩ := h₁ (axis f) (le_of_max_le_right l) (Sum.forall.2 ⟨fun _ => fP, fun _ => fQ⟩)
  obtain ⟨r₀, t₀⟩ := h₀ (axis f) (le_of_max_le_left l) (Sum.forall.2 ⟨fun _ => fP, fun _ => fQ⟩)
  set V := (model e).V Λ (fun _ => P) (fun _ => Q) (axis f) with hV
  have c₀ : (model e).cut Λ (fun _ => P) (fun _ => Q) 0 (axis f) = V := by simp [hV]
  have c₁ : (model e).cut Λ (fun _ => P) (fun _ => Q) ψ (axis f) = V ⊓ (pack (Λ.emb f.Φ) (Λ.emb (c.K f.k ψ))).pow _ := by
    rw [← Hom.map_pack, ← axis_K]
  rw [c₀] at r₀ t₀; rw [c₁] at r₁ t₁
  rw [Square.Model.V, (OnDistinctSites.joint (P := fun _ : Unit => P) Subsingleton.pairwise).pi_apply () (isBundle_iff.1 e.bundle₁),
    (OnDistinctSites.joint (P := fun _ : Unit => Q) Subsingleton.pairwise).pi_apply () (isBundle_iff.1 e.bundle₂)] at hV
  obtain ⟨ρ, r⟩ := exists_rem c ψ pos
  have oK := Λ.emb.on_iff.2 (c.on_K f.k ψ); have oΦ := Λ.emb.on_iff.2 f.on
  have j : Joint ![P.push (smear Λ ψ).toPHom, Q] := joint_of_indep (by rw [push_apply _ o]; exact (On.indep_compl oQ (on_smear ψ o n d oP)).symm)
  have m : mass ψ = 1 := ψ.mass
  have z : mass (0 : Z → ℝ) = 0 := by simp [mass]
  refine ((r.hom Λ.emb.toHom).canonical_le (V := V) (f.packing.hom Λ.emb.toHom) (Λ.emb.neutral_iff.2 (c.C.neutral f.const)) (Λ.emb.bdl_iff.2 (bundle_smeared_kernel s pos))
    (j.add_mem b q.isBundleLine) (c₀ ▸ h.bundle_cut .zero (model e) _) (On.indep oK oΦ f.disjoint.symm) ?_ ?_ ?_).trans ?_
  · refine (On.indep_compl oΦ (j.add_mem ?_ (On.compl oQ new.1))).symm
    rw [push_apply _ o]; exact on_smear ψ o f.countable f.disjoint (On.compl oT new.2)
  · rw [hV, j.add_apply e, push_apply _ o]
    exact (r.hom _).mixed_le_lift (f.packing.hom _) (On.indep oK (Point.mem oQ _) d.symm) (On.indep oΦ (Point.mem oQ _) new.1)
      (Γ_le_lift ψ (Point.mem (K := Λ.Off (axis f)) ⟨o.1, p.isBundleLine, fP⟩ _)) _
  · rw [axis_width] at r₀ r₁; linarith
  · obtain ⟨b, le⟩ := (axis f).ht_K_le s le_rfl
    rw [Axis.T_width, inf_top_eq, axis_K] at b le
    rw [← Λ.emb.ht_eq b, Hom.map_pack, m, max_eq_left (by simpa [Nat.one_le_iff_ne_zero] using pos.ne')] at le
    have d₁ : degree (fun _ : Unit => P) (block Sum.inl (Herm.square (1 : Unit ⊕ Unit → GaussianInt))) = P.canonical := by simp [degree_apply]
    have d₂ : degree (fun _ : Unit => Q) (block Sum.inr (Herm.square (1 : Unit ⊕ Unit → GaussianInt))) = Q.canonical := by simp [degree_apply]
    have z' : comass (0 : Z → ℝ) = 0 := by simp [comass]
    simp only [d₁, d₂, p.canonical_eq, q.canonical_eq, m, z, z', Square.defect, Square.cross, axis_width, Fintype.sum_unique, Herm.sq_apply, Pi.one_apply,
      star_one, one_mul, _root_.map_one, Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, Complex.zero_re, Zeros.Spectrum.energy_zero] at t₀ t₁ le
    linarith

omit [c.Spectral] [c.spectrum.Growth] in
theorem continuous_move (h : Λ.Continuous P) : Continuous fun z => (Λ.move (.const z) P).cls :=
  continuous_iff_continuousAt.2 fun z => (h.tendsto_at (.const z)).comp (tendsto_comap_iff.2 tendsto_id)

omit [c.Spectral] [c.spectrum.Growth] in
theorem integral_norm_sq (h : Λ.Continuous P) (q : Bdl (Q line)) (s : Continuous ψ) : ∫ z, ψ z * ‖(Λ.move (.const z) P).cls + Q.cls‖ ^ 2 =
    comass ψ * ‖P.cls‖ ^ 2 + ‖Q.cls‖ ^ 2 + 2 * (∫ z, ψ z * (Λ.move (.const z) P).pairing Q).re := by
  have := continuous_move h
  have i : Integrable fun z => ψ z * ⟪(Λ.move (.const z) P).cls, Q.cls⟫_ℂ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (ψ.profile.compact.comp_left Complex.ofReal_zero).mul_right
  have e z : ψ z * ‖(Λ.move (.const z) P).cls + Q.cls‖ ^ 2 =
      Z.exp z * ψ z * ‖P.cls‖ ^ 2 + ψ z * ‖Q.cls‖ ^ 2 + 2 * RCLike.re (ψ z * ⟪(Λ.move (.const z) P).cls, Q.cls⟫_ℂ) := by
    rw [norm_add_sq (𝕜 := ℂ), (Λ.dilates _).norm_sq h.toOver]; simp; ring
  have a := ψ.profile.profile.integrable_exp.mul_const (‖P.cls‖ ^ 2); have b := ψ.profile.integrable.mul_const (‖Q.cls‖ ^ 2)
  simp only [e, ← Point.inner_cls (Λ.over_move _ h.toOver).bdl q]
  rw [integral_add (a.fun_add b) (i.re.const_mul 2), integral_add a b, integral_mul_const, integral_mul_const, integral_const_mul, integral_re i, ψ.mass, one_mul]
  rfl

theorem exists_near (p : P.Sharp) (h : Λ.Continuous P) (n : P.cls ≠ 0) {ε : ℝ} (pos : 0 < ε) : ∃ R : Point k L', Bdl (R line) ∧
    (Λ.C ⊔ c.Alg.image Λ.emb.toHom) (R line) ∧ R pencil ⊓ ker (.pull fun _ : Unit => 0) = ⊥ ∧ ‖R.cls - P.cls‖ ≤ ε := by
  wlog o : On c.σ.sitesᶜ (P line) generalizing P
  · obtain ⟨g, o⟩ := exists_on_compl c.σ.countable (P line)
    rw [← Point.cls_copy p.isBundleLine g] at n ⊢; exact this (p.copy g) (h.copy g) n (by simpa using o)
  replace o : Off Λ (P line) := ⟨h.mem _, p.isBundleLine, o⟩
  obtain ⟨ψ, s, small⟩ : ∃ ψ : Bump Z, Smooth ψ ∧ ∀ z, ψ z ≠ 0 → ‖(Λ.move (.const z) P).cls - P.cls‖ ≤ ε := by
    have := (continuous_move h).tendsto 1
    rw [_root_.map_one, Λ.move_one h.toOver] at this
    obtain ⟨ψ, s, k, sub, -, -, m⟩ := exists_smooth_diagonal (Zeros.Spectrum.Growth.lie c.spectrum) (this (Metric.closedBall_mem_nhds _ pos))
    exact ⟨⟨ψ, s.profile.isProfile k, m⟩, s, fun z n => mem_closedBall_iff_norm.1 (sub (subset_tsupport _ n))⟩
  obtain ⟨a, l⟩ := p.exists_slopesGe_pull .line
  obtain ⟨w, U, q, u, e⟩ := exists_smear_eq ψ o l
  rw [← push_apply _ o] at e
  have b := e ▸ rem_mem Bdl (Λ.emb.bdl_iff.2 (bundle_smeared_kernel s q)) (Λ.C_le_neutral u).1
  refine ⟨P.push (smear Λ ψ).toPHom, b, e ▸ rem_mem _ (le_sup_right (a := Λ.C) ⟨_, c.alg_K w ψ, rfl⟩) (le_sup_left (a := Λ.C) u), ?_, ?_⟩
  · have := congrArg (smear Λ ψ ·) (p.pencil_inf_ker n)
    rwa [PHom.map_inf _ (Point.mem o _) (Class.comap _ (Class.bot _)), PHom.map_comap _ _ (Class.bot _), PHom.map_bot, PHom.map_bot, ← push_apply _ o] at this
  obtain ⟨T, t, oT⟩ := exists_on (P line)
  obtain ⟨g, oQ⟩ := exists_on_compl (c.σ.countable.union t) (((-1 : GaussianInt) • P) line)
  obtain ⟨S, sub, cS, oQ⟩ := On.exists_countable oQ
  rw [Set.subset_compl_iff_disjoint_right, Set.disjoint_union_right] at sub
  rw [← hom_apply] at oQ
  have sQ := (p.smul (-1)).copy g
  have le := canonical_add_le s p sQ h ((h.smul (-1)).copy g) cS sub.1 o (On.compl oT sub.2) oQ b
  have i := (On.indep_compl oQ (on_smear ψ o cS sub.1 (On.compl oT sub.2))).symm
  rw [← push_apply _ o] at i
  replace le := (norm_cls_le ((joint_of_indep i).add_mem b sQ.isBundleLine)).trans le
  rw [← integral_norm_sq h sQ.isBundleLine s.continuous, Point.cls_add b sQ.isBundleLine i, Point.cls_copy (p.smul _).isBundleLine, Point.neg_one_smul, cls_neg p.isBundleLine] at le
  simp only [← sub_eq_add_neg] at le
  refine le_of_sq_le_sq (le.trans ((integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (ψ.profile.1 z) (by positivity))
    (ψ.profile.integrable.mul_const (ε ^ 2)) (.of_forall fun z => ?_)).trans (by rw [integral_mul_const, ψ.mass, one_mul]))) pos.le
  by_cases e : ψ z = 0
  · simp [e]
  · dsimp only; gcongr; exacts [ψ.profile.1 z, small z e]

end GaussianFoundations.Points.Smear
