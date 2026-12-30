import Gln.GaussianModel.QuaternionForms.Stepanov.Interpolation
import Gln.GaussianModel.QuaternionForms.Stepanov.Profiles

noncomputable section
namespace QuaternionForms.Stepanov
open GaussianFoundations.Laurent Set Function MeasureTheory Topology Filter Ram
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F E D : Type} [VField F] [VComplete F] [VField E] [VComplete E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} {Δ : Disc S} {r w δ ε s t N ϱ b ν : ℝ} {P B β : Profile D} {l : 𝒪 F} {θ : D} {ℓ : Size (inertia D)} {e : Const F →ᵣ 𝒪 E} {x y : Point e}

local macro_rules | `(tactic| apart_step) => `(tactic| with_reducible_and_instances refine NHom.apart _ ?_)

theorem exists_isContinuousPotential {R : Type} [NRing R] [HasConst R] {f : R} {p : Pt R} (h : v (p f) < s) (ps : 0 ≤ s) (pε : 0 < ε) (M : ℝ) :
    ∃ A, IsContinuousPotential univ A ∧ A p ≤ s + ε ∧ ∀ (q : Pt R) (t : ℝ), t ≤ M → t ≤ v (q f) → t ≤ A q := by
  obtain ⟨u, i, k⟩ := exists_lowest f ((rks_nonneg s (p f)).lt_of_ne' fun z => h.not_ge (le_v_of_rks z)) (rks_le_one ..)
  obtain ⟨A, b, l⟩ := i.exists_between isClosed_univ (f := fun q => min (v (q f)).toENNReal (.ofReal M))
    (((EReal.continuous_toENNReal.min continuous_const).comp_upperSemicontinuous (Pt.upperSemicontinuous_v f)
      fun _ _ l => min_le_min_right _ (EReal.toENNReal_le_toENNReal l)).upperSemicontinuousOn _) pε fun q _ =>
    (ENNReal.lt_add_right (by simp) (by simpa)).trans_le (add_le_add (min_le_of_left_le (ENNReal.le_of_forall_nnreal_lt fun t l => by
      simpa using (k q t).1 (le_of_not_ge fun n => l.not_ge (by simpa using EReal.toENNReal_le_toENNReal n)))) le_rfl)
  exact ⟨A, b.isContinuousPotential₂, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (by grw [(l p trivial).2.le, (k p s).2 le_rfl, ENNReal.ofReal_add ps pε.le]),
    fun q t m n => (ENNReal.ofReal_le_ofReal_iff (b.nonneg q)).1 (le_trans (le_min (EReal.toENNReal_le_toENNReal n) (by gcongr)) (l q trivial).1.le)⟩

theorem G_move (c : ∀ σ ∈ inertia D, Commute θ σ) (k : tsupport P ⊆ inertia D) : Δ.G P (S.move θ x) (S.move θ y) = Δ.G (expo θ • P) x y := by
  rw [Δ.G_move_right, Δ.G_move_left]; congr; ext σ
  by_cases m : σ ∈ inertia D
  · simp [(c σ m).eq]
  · simp [P.eq_zero_of_notMem (mt (@k _) m), P.eq_zero_of_notMem (σ := θ * σ * θ⁻¹) (mt (@k _) (by simpa using m))]

theorem Gauss.schwarz (g : Gauss (flag Δ) w r δ l) (H : Whole Δ r) (c : ∀ σ ∈ inertia D, Commute θ σ) (o : w ≤ 1) (m : δ ∈ Icc 0 w) (b : β ≤ δ • unit D)
    (k : tsupport P ⊆ inertia D) (f : β.Fits P B) (u : B ≤ unit D) {a} (z : jet Δ B * l * a = 0) (dx : x.depth = 1) (dy : y.depth = 1)
    (n : .ofReal r ≤ Δ.overlap x y) (h : .ofReal (r * P.mass + t) ≤ Δ.G P x y) :
    ((w - δ) * (expo θ * r) + expo θ * t : ℝ) ≤ v (x (S.int θ (jet Δ β)) * y (S.int θ (l * a)) : E) := by
  refine H.schwarz (P := expo θ • P) (Profile.tsupport_smul_subset.trans k) (mul_nonneg (sub_nonneg.2 m.2) (mul_nonneg (by simp) H.pos.le))
    (fun E _ _ e x y d => ⟨fun t h => ?_, fun n => ?_⟩) dx dy n ?_
  · exact covering Δ (x := S.move θ x) (y := S.move θ y) (mass_le_one u) ((Profile.mass_mono b).trans (mass_smul_le (m.2.trans o))) f
      (by simpa [mul_assoc] using congr(S.move θ y $z)) (by rwa [G_move c k])
  · rw [map_mul, map_mul, 𝒪.coe_mul, ← mul_assoc (G := E)]
    exact (g.le_value (x := S.move θ x) (y := S.move θ y) o ⟨m.1, m.2.trans o⟩ b H.pos.le (expPosition_nonneg θ) (by simp [d])
      (by grw [overlap_move, ← n]; simp)).trans (v_le_mul_right (𝒪.v_nonneg _) _)
  · grw [Δ.G_smul, ← h, ← ENNReal.ofReal_mul (by simp)]; exact ENNReal.ofReal_le_ofReal (by simp; linarith)

variable (ℓ N ϱ b ν) in
structure Params : Prop where
  one : 1 ≤ ϱ
  small : ϱ ^ 2 * b = 1 / 100
  large : 1 ≤ N * b ^ 2
  pos : 0 < ν
  low : ν ≤ (bump ℓ 1).mass
  high : (bump ℓ 17).mass ≤ ϱ * ν
  degree : (N + 1) * ((1 + 10 * b) * ϱ * ν) ≤ 3 / 4

theorem Params.bounds (p : Params N ϱ b ν ℓ) : 0 < b ∧ b ≤ 1 / 100 ∧ 1 ≤ N := by
  have o := one_le_pow₀ (n := 2) p.one
  have a : 0 < b := by nlinarith [p.small]
  have c : b ≤ 1 / 100 := by nlinarith [p.small]
  exact ⟨a, c, le_of_mul_le_mul_right (by nlinarith [p.large]) (sq_pos_of_pos a)⟩

variable (Δ ℓ r N w ε) in
structure IsCurve (h h' : ℝ) (A : Pt (ConfigurationRing F (Fin 3)) → ℝ) : Prop where
  pot : IsContinuousPotential univ A
  le (q : Pt _) : A q ≤ (N + 1) * w * r + h
  ge ⦃E : Type⦄ [VField E] [VComplete E] ⦃e : Const F →ᵣ 𝒪 E⦄ (x z y : Point e) : y.depth = 1 → .ofReal r ≤ Δ.overlap z y →
    N * w * r ≤ A (ConfigurationRing.lift ![x, z, y]).pt ∧ (.ofReal r ≤ Δ.overlap x y → (N + 1) * w * r ≤ A (ConfigurationRing.lift ![x, z, y]).pt)
  zero (γ : inertia D) : ∃ σ, ℓ (γ * σ⁻¹) < 1 ∧ ∀ ⦃E : Type⦄ [VField E] [VComplete E] ⦃e : Const F →ᵣ 𝒪 E⦄ (x z y : Point e), x.depth = 1 → z.depth = 1 →
    y.depth = 1 → .ofReal r ≤ Δ.overlap x y → .ofReal r ≤ Δ.overlap z y → .ofReal (r * (bump ℓ 3).mass + h) ≤ Δ.G ((bump ℓ 3).shift σ) x y →
      .ofReal (r * (bump ℓ 3).mass + h') ≤ Δ.G ((bump ℓ 3).shift σ) z y → (N + 1) * w * r + h ≤ A (ConfigurationRing.lift ![x, z, y]).pt
  small : ∃ (E : Type) (_ : VField E) (e : Const F →ᵣ 𝒪 E) (x z y : Point e), x.depth = 1 ∧ z.depth = 1 ∧ y.depth = 1 ∧ .ofReal r ≤ Δ.overlap x y ∧
    .ofReal r ≤ Δ.overlap z y ∧ A (ConfigurationRing.lift ![x, z, y]).pt ≤ (N + 1) * w * r + ε

set_option maxHeartbeats 600000 in
theorem exists_curve (H : Whole Δ r) (c : ∀ σ ∈ inertia D, Commute θ σ) (p : Params (expo θ) ϱ b ν ℓ) (pε : 0 < ε) :
    ∃ A, IsCurve Δ r ((1 + 10 * b) * ϱ * ν) ε (expo θ) ℓ (b ^ 4 * ν / 4) (b * (b ^ 4 * ν / 4)) A := by
  obtain ⟨pb, b1, N1⟩ := p.bounds
  have pr := H.pos; have pν := p.pos; have pϱ := one_pos.trans_le p.one; have pN := expPosition_pos θ
  obtain ⟨w, ew⟩ : ∃ w, w = (1 + 10 * b) * ϱ * ν / 2 := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ h, h = b ^ 4 * ν / 4 / 2 := ⟨_, rfl⟩
  have pw : 0 < w := by rw [ew]; positivity
  have ph : 0 < h := by rw [eh]; positivity
  have o : w ≤ 1 := by nlinarith [p.degree]
  obtain ⟨T, cover⟩ := isCompact_univ.elim_finite_subcover (fun σ => {γ | ℓ (γ * σ⁻¹) < 1}) (fun _ => isOpen_lt (by fun_prop) continuous_const)
    fun γ _ => mem_iUnion.2 ⟨γ, by simp⟩
  have le {a : ℝ} (n) (l : a ≤ 1) (σ : T) : (a • bump ℓ n).shift σ ≤ unit D := fun τ => ((Profile.smul_le_self l _).trans bump_le _).trans (by simp [unit_apply])
  have mass (a n) (p : 0 ≤ a) : (a • bump ℓ n).mass = a * (bump ℓ n).mass := by simp [p]
  obtain ⟨κ, pκ, I⟩ := exists_interpolation (w := w) (m := b * ϱ * ν / 2) (P := ((1 + 6 * b) / 2) • bump ℓ 17) (C := (b / 2) • bump ℓ 1) H N1
    (le (a := (1 + b) / 2) 5 (by linarith)) (le (a := b) 5 (by linarith)) (le (a := 2 * b) 9 (by linarith))
    (fun σ => by rw [Profile.adj_shift, Profile.adj_smul, adj_bump]; exact (fits_bump (by positivity) (by positivity) (by linarith)).middle _)
    (fun σ => by simp only [Profile.shift_smul, ← sharp_bump]; simp only [← Profile.sharp_smul]; exact (fits_bump pb.le (by positivity) (by linarith)).sharp _)
    (Profile.tsupport_smul_subset.trans (subset_of_le bump_le)) (by positivity) (by grw [mass _ _ (by positivity), p.high]; linarith) o
    (by grw [mass _ _ (by positivity), bump_mono (show (1 : ℝ) ≤ 17 by norm_num), p.high]; nlinarith [mul_pos pϱ pν]) ph (by
      grw [mass _ _ (by positivity), ← p.low, ew, eh, show 1 + 10 * b ≤ 1.1 by linarith]
      linarith [show 0 < b ^ 4 * ν ^ 4 * ϱ ^ 3 by positivity])
  obtain ⟨δ, ⟨⟨V₁, V₂⟩, m, ⟨pδ, δw⟩, -, δb⟩, -, δε⟩ := ((((eventually_values Δ (ε := ε / 16) pw o pr one_pos (by positivity) (half_pos pκ)).and
    (eventually_values Δ (ε := ε / 16) pw o pr pN (by positivity) (half_pos pκ))).and (Eventually.and (Ioc_mem_nhdsGT (show 0 < b * ϱ * ν / 2 / 8 by positivity))
    (Eventually.and (Ioc_mem_nhdsGT pw) (Ioc_mem_nhdsGT (half_pos pb))))).and (Ioc_mem_nhdsGT (show 0 < ε / 8 / ((expo θ + 1) * r) by positivity))).exists
  rw [le_div_iff₀ (by positivity)] at δε
  obtain ⟨l, G⟩ := exists_lattice Δ pw o pr.le pδ
  obtain ⟨g, Y, u, u', ap, rY, zY⟩ := I δ m l G
  let β := δ • bump ℓ 0
  have bβ : β ≤ δ • unit D := Profile.smul_mono le_rfl bump_le
  have nβ : β ≠ 0 := Profile.smul_ne_zero pδ (Profile.ne_zero_iff.2 ⟨_, bump_pos (σ := 1).2 (by simp)⟩)
  have ap : g • (l, jet Δ β, jet Δ (w • unit D)) ⫫ (l, jet Δ β, jet Δ (w • unit D), u) := by
    have k {γ : 𝔖} (e : γ • Δ.frames 0 = Δ.frames 0) (P) : γ • jet Δ P = jet Δ P := (lies_jet Δ P).fixed (by simpa using Frame.smul_eq_iff.1 e)
    refine ((ap.of fun γ e => ?_).symm.of (by simp +contextual [k])).symm
    rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul] at e ⊢; revert e; simp +contextual [k]
  let f := ConfigurationRing.var F (0 : Fin 3) (jet Δ β) * ConfigurationRing.var F 2 l * (ConfigurationRing.var F 1 (S.int θ (g • jet Δ β)) * ConfigurationRing.var F 2 (S.int θ (g • l))) *
    ConfigurationRing.var F 2 (jet Δ (w • unit D) * S.int θ (g • jet Δ (w • unit D)) * Y)
  obtain ⟨m₁, V₁⟩ := V₁ l G β nβ bβ
  obtain ⟨m₂, V₂⟩ := V₂ l G β nβ bβ
  obtain ⟨E, _, _, e, y, z, dy, Z⟩ := exists_points Δ H.one (m₁ + m₂)
  have far (i) (l : i < m₁ + m₂) (j) (k : j < i) (P : Profile D) (s) := (H.G_eq (P := P) s (Z j (k.trans l)).1 ((Z i l).2.2 j k).le).trans (congrArg _ ((Z i l).2.2 j k))
  obtain ⟨c₁, v₁, r₁⟩ := V₁ y z (by simpa) (fun i l => by simp [(Z i (by omega)).2.1]) fun i l j k P s => by simp [far i (by omega) j k P s, mul_comm, pr.le]
  obtain ⟨c₂, v₂, r₂⟩ := V₂ (S.move θ y) (S.move θ ∘ z) (by simp [dy]) (fun i l => by simp [overlap_move, (Z i (by omega)).2.1])
    fun i l j k P s => by simp [G_move c s, Δ.G_smul, far i (by omega) j k P s, mul_assoc, mul_comm r]
  rw [← rank_smul g] at r₂
  simp only [Prod.smul_mk, prod_apart, apart_prod] at ap
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, a₁, a₂, -⟩ := ap
  obtain ⟨i, j, vf⟩ := exists_v_le (E := E) (ι := Fin m₁) (κ := Fin m₂)
    (a := fun i => z i.1 (jet Δ β) * y l * y (jet Δ (w • unit D))) (c' := g • c₂) (Y := y Y) (p := y (jet Δ (w • unit D)))
    (a' := fun j => z j.1 (S.int θ (g • jet Δ β)) * y (S.int θ (g • l)) * y (S.int θ (g • jet Δ (w • unit D)))) (p' := y (S.int θ (g • jet Δ (w • unit D)))) v₁
    (fun j => (v₂ j).trans (v_smul ..).ge) (pi_apart.2 fun _ => apart_prod.2 ⟨(pi_apart.2 fun _ => by apart).symm, by apart⟩).symm (by
      refine lt_of_lt_of_le (add_lt_add r₁ (lt_of_eq_of_lt (by simp [smul_sub, Finset.smul_sum]) r₂)) ?_
      rw [← y.hom.rks_zero_depth (dy.trans_ne one_ne_zero)] at rY; simpa using rY)
  obtain ⟨A, pot, small, big⟩ := exists_isContinuousPotential (f := f) (p := (ConfigurationRing.lift ![z i, z j, y]).pt) (s := (expo θ + 1) * w * r + ε / 4) (ε := ε / 8)
    (lt_of_le_of_lt (le_of_eq (by rw [(Apart.comm (by apart)).mul_mul_mul_comm, Pt.v_pt]; simp [f, mul_assoc])) (vf.trans_lt (EReal.coe_lt_coe (by linarith))))
    (by positivity) (by positivity) ((expo θ + 1) * w * r + h)
  have ev {E : Type} [VField E] {e : Const F →ᵣ 𝒪 E} (x z y : Point e) : v ((ConfigurationRing.lift ![x, z, y]).pt f) = v (x (jet Δ β) * y l *
      (z (S.int θ (g • jet Δ β)) * y (S.int θ (g • l))) * y (jet Δ (w • unit D) * S.int θ (g • jet Δ (w • unit D)) * Y) : E) := by rw [Pt.v_pt]; simp [f]
  have v₁ {E : Type} [VField E] [VComplete E] {e : Const F →ᵣ 𝒪 E} {x y : Point e} (d : y.depth = 1) (n : .ofReal r ≤ Δ.overlap x y) :=
    G.le_value (x := x) (y := y) o ⟨pδ.le, δw.trans o⟩ bβ pr.le zero_le_one (by simpa) (by simpa)
  have v₂ {E : Type} [VField E] [VComplete E] {e : Const F →ᵣ 𝒪 E} {x y : Point e} (d : y.depth = 1) (n : .ofReal r ≤ Δ.overlap x y) :
      ((w - δ) * (expo θ * r) : ℝ) ≤ v (x (S.int θ (g • jet Δ β)) * y (S.int θ (g • l)) : E) :=
    (G.le_value (x := S.move θ x) (y := S.move θ y) o ⟨pδ.le, δw.trans o⟩ bβ pr.le pN.le (by simp [d]) (by grw [overlap_move, ← n]; simp)).trans
      ((v_smul g _).symm.trans (by simp [-v_smul])).le
  have p₁ := mul_pos pδ pr; have p₂ := mul_pos p₁ pN; have p₃ := mul_pos pw pr
  rw [show (1 + 10 * b) * ϱ * ν = 2 * w by linarith, show b ^ 4 * ν / 4 = 2 * h by linarith]
  refine ⟨fun q => min (2 * A q + ε / 4) ((expo θ + 1) * (2 * w) * r + 2 * h), ((pot.const_mul zero_le_two).add (.const (by positivity))).min (.const (by positivity)),
    fun _ => min_le_right .., fun E _ _ e x z y d n => ⟨le_min ?_ (by linarith), fun k => le_min ?_ (by linarith)⟩, fun γ => ?_,
    E, _, e, z i, z j, y, (Z i (by omega)).1, (Z j (by omega)).1, dy, (Z i (by omega)).2.1.ge, (Z j (by omega)).2.1.ge, min_le_of_left_le (by linarith)⟩
  · linarith [big _ _ (by linarith) ((((v₂ d n).trans (v_le_mul_left (x (jet Δ β) * y l).v_nonneg _)).trans (v_le_mul_right (𝒪.v_nonneg _) _)).trans (ev x z y).ge)]
  · linarith [big _ _ (by linarith) (((le_v_mul (v₁ d k) (v₂ d n)).trans (v_le_mul_right (𝒪.v_nonneg _) _)).trans (ev x z y).ge)]
  obtain ⟨σ, m, k⟩ := mem_iUnion₂.1 (cover (mem_univ γ))
  lift σ to T using m
  refine ⟨σ, k, fun E _ _ e x z y dx dz d nx nz gx gz => le_min ?_ le_rfl⟩
  suffices ((expo θ + 1) * (w - δ) * r + h : ℝ) ≤ v ((ConfigurationRing.lift ![x, z, y]).pt f) by linarith [big _ _ (by linarith) this]
  have sc {a s t : ℝ} {x} (p : 0 ≤ a) (l : .ofReal (r * (bump ℓ 3).mass + s) ≤ Δ.G ((bump ℓ 3).shift σ) x y) (k : t = a * s) :
      .ofReal (r * ((a • bump ℓ 3).shift σ).mass + t) ≤ Δ.G ((a • bump ℓ 3).shift σ) x y := by
    grw [Profile.mass_shift, mass _ _ p, Profile.shift_smul, Δ.G_smul, ← l, ← ENNReal.ofReal_mul p]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have s₁ := G.schwarz (θ := 1) (t := h) H (by simp) o ⟨pδ.le, δw⟩ bβ (subset_of_le (le (a := 1 / 2) 3 (by norm_num) σ))
    ((fits_bump pδ.le (by simp) (by linarith)).shift _) (le 5 (by linarith) σ) (zY σ).1 dx d nx (sc (by simp) gx (by ring))
  have s₂ := G.schwarz (t := b ^ 2 * h) H c o ⟨pδ.le, δw⟩ bβ (subset_of_le (le (a := b / 2) 3 (by linarith) σ))
    ((fits_bump pδ.le (by positivity) (by linarith)).shift _) (le 5 (by linarith) σ) (zY σ).2.1 dz d nz (sc (by positivity) gz (by ring))
  have s₃ := y.hom.le_v_depth (t := 1) (by simp [← d]) zero_le_one (zY σ).2.2
  have split {a a' u u' Y : E} (c : Commute a' u) : a * a' * Y = a * (1 - u) * a' * Y + a * u * (a' * (1 - u')) * Y + a * a' * (u * u' * Y) := by
    rw [mul_assoc u, c.mul_mul_mul_comm]; noncomm_ring
  have := a₁.symm.apply σ; have := a₂.symm.apply σ
  rw [ev, split (u := y (u σ)) (u' := y (S.int θ (g • u' σ))) (Apart.comm (by apart))]
  rw [← v_smul g] at s₂
  exact le_v_add (le_v_add ((le_v_mul_of_le (s₁.trans_eq (by simp [mul_assoc, β])) (v₂ d nz) (by simp; linarith)).trans (v_le_mul_right (𝒪.v_nonneg _) _))
    ((le_v_mul_of_le ((v₁ d nx).trans (v_le_mul_right (𝒪.v_nonneg _) _)) (s₂.trans_eq (by simp [mul_assoc, smul_sub, β, -v_smul]))
      (by linear_combination h * p.large)).trans (v_le_mul_right (𝒪.v_nonneg _) _)))
    (le_v_mul_of_le (le_v_mul (v₁ d nx) (v₂ d nz)) (s₃.trans_eq (by simp)) (by linarith))

end QuaternionForms.Stepanov
