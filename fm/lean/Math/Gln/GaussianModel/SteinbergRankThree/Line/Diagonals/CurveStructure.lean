import Gln.GaussianModel.MaassForms.Line.Diagonals.LineIsCurve
import Gln.GaussianModel.SteinbergRankThree.Line.Diagonals.FramePairAxioms
import Gln.GaussianModel.MaassForms.Line.Diagonals.Sums
import Gln.GaussianModel.SteinbergRankThree.Line.Frames.Main

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations Maass Maass.Line.Diagonals Adic Filter Topology Polynomial SteinbergRankThree.Line.Embedding Diagonals
variable {K : Type} [Field K] [NumberField K] {v : Ideles.Place K} {σ : Scale} {m r : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Embedding v E}
  {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k} {T T' : Frame k (Shift v) (Away v)}

variable (F 𝒜) in
def AtLevel (r : σ → ℤ) (T : Frame k (Shift v) (Away v)) : Prop := ∃ B g d, Reduces F 𝒜 B r g d T

theorem Reduces.atLevel {B g d} (h : Reduces F 𝒜 B r g d T) : AtLevel F 𝒜 r T := ⟨_, _, _, h⟩

namespace AtLevel

theorem move : AtLevel F 𝒜 r T → ∀ g, AtLevel F 𝒜 r (T.move g)
  | ⟨B, u, d, h⟩, g => ⟨{ B with chart := B.chart.move g }, u, d, h.le_range, h.tendsto, by simp [h.sites],
    fun D => by rw [Frame.move_K, h.K_eq]; exact 𝒜.perm_sub ..⟩

theorem congr : AtLevel F 𝒜 r T → (∀ᶠ i in σ.𝒰, r i = m i) → AtLevel F 𝒜 m T
  | ⟨B, u, d, h⟩, e => ⟨B, u, d, h.le_range, h.tendsto.congr' (e.mono fun _ e => by simp only [e]), h.sites, fun D => by
    rw [h.K_eq]; apply le_antisymm <;> exact 𝒜.sub_mono _ (e.mono fun _ e => by simp only [e, le_rfl])⟩

theorem translate (h : AtLevel F 𝒜 r T) (g : F.Affine) : AtLevel F 𝒜 r (F.lift.symm ((F.lift T).translate g)) := by
  obtain ⟨B, u, d, h⟩ := h
  obtain ⟨c, f, rfl⟩ := exists_affine g
  have z : f.mult ≠ 0 := norm_ne_zero_iff.1 (by simp)
  have := invertibleOfNonzero z
  obtain ⟨e, x⟩ : ∃ e : E[X] ≃ₐ[E] E[X], ∀ p, e p = p.comp (C f.mult * X) := ⟨algEquivCMulXAddC f.mult 0, by simp [comp_eq_aeval]⟩
  have deg (p) : (e p).degree = p.degree := by
    obtain rfl | n := eq_or_ne p 0
    · simp
    rw [degree_eq_natDegree n, degree_eq_natDegree (by simpa), x, natDegree_comp, natDegree_C_mul_X _ z, mul_one]
  refine ⟨{ B with poly i := e.toLinearMap ∘ₗ B.poly i, injective i := e.injective.comp (B.injective i) },
    fun i => shift (f⁻¹ • (shift.symm (u i) + c)), d, h.le_range.mono fun i l => e.surjective.forall.2 fun p m =>
      (@l p (by simpa only [mem_degreeLT, deg] using m)).imp fun _ => congrArg e, h.tendsto, h.sites, fun D => (h.K_eq _).trans ?_⟩
  refine congrArg (𝒜.sub B.chart) (funext fun i => Submodule.ext fun y => ?_)
  change B.poly i y ∈ multiples _ _ ↔ e (B.poly i y) ∈ multiples _ _
  rw [mem_multiples, mem_multiples, deg, F.zeros_dvd_iff, F.zeros_dvd_iff, (MulAction.surjective f).forall]
  refine and_congr_right' (forall_congr' fun a => ?_)
  rw [← map_dvd_iff e, map_pow, x, sub_comp, X_comp, C_comp, f.pos_smul, C_mul, ← mul_sub, mul_pow, ((isUnit_C.2 z.isUnit).pow _).mul_left_dvd]
  obtain ⟨_, e⟩ := shift.surjective (u i)
  by_cases m : a ∈ disc v (r i) <;> simp [orders_apply, m, f.smul_mem_disc, f.addr_smul, ← e, add_assoc]

theorem compatible (t : Tendsto r σ.𝒰 atTop) : AtLevel F 𝒜 r T → AtLevel F 𝒜 r T' → Disjoint T.sites T'.sites →
    (F.lift T).Compatible 0 (.range F.ofShift) (F.lift T')
  | ⟨_, _, _, h⟩, ⟨_, _, _, h'⟩, d => by
    by_cases p : 0 < T.width ∧ 0 < T'.width
    · exact Pair.compatible ⟨h, h', d, t, p.1, p.2⟩
    · exact fun _ => ⟨⊥, fun D D' l l' => (p ⟨D.mass_nonneg.trans_lt l, D'.mass_nonneg.trans_lt l'⟩).elim⟩

variable (F 𝒜) in
theorem «exists» (h : IsLevel v σ r) {w : ℝ} (p : 0 ≤ w) : ∃ T, AtLevel F 𝒜 r T ∧ T.width = w := by
  obtain ⟨B, u, t, -⟩ := exists_tower F 𝒜 h w Set.countable_empty
  obtain ⟨d, m⟩ := HasMass.exists v h.tendsto p
  exact (t.frame 1 m le_rfl).imp fun _ h => ⟨h.1.atLevel, h.2.1⟩

end AtLevel

variable [IsRich k]

namespace Diagonals

variable (F 𝒜) in
theorem exists_curve (h : IsLevel v σ r) :
    ∃ C : Curve k F.Affine (Away v), C.bound = 0 ∧ C.nhd = .range F.ofShift ∧ C.IsFull ∧ ∀ T, AtLevel F 𝒜 r T → F.lift T ∈ C.frames := by
  obtain ⟨C, a, b, e⟩ := Curve.exists_of_diagonals (fun T : {T // AtLevel F 𝒜 r T} => F.lift T.1) le_rfl
    (isOpenEmbedding_ofShift.isOpen_range.mem_nhds ⟨1, map_one _⟩)
    (fun w => let ⟨T, a, e⟩ := AtLevel.exists F 𝒜 h (le_max_right w 0); ⟨⟨T, a⟩, by simp [e]⟩) fun T T' g g' => by
      obtain ⟨τ, d⟩ := Site.exists_disjoint T'.1.countable T.1.countable
      exact ⟨τ, d, (T.2.translate g).compatible h.tendsto ((T'.2.translate g').move τ) d⟩
  exact ⟨C.full, a, b, C.isFull_full, fun T h => mem_full (e.ge ⟨⟨T, h⟩, 1, 0, 1, by apply Frame.ext <;> simp [funext_iff]⟩)⟩

theorem level_succ {C : Curve k F.Affine (Away v)} (f : C.IsFull) (h : IsLevel v σ r) :
    (∀ T, AtLevel F 𝒜 r T → F.lift T ∈ C.frames) ↔ ∀ T, AtLevel F 𝒜 (fun i => r i + 1) T → F.lift T ∈ C.frames := by
  have s {C C' : Curve k F.Affine (Away v)} (f : C.IsFull) (f' : C'.IsFull) (a : ∀ T, AtLevel F 𝒜 r T → F.lift T ∈ C.frames)
      (b : ∀ T, AtLevel F 𝒜 (fun i => r i + 1) T → F.lift T ∈ C'.frames) : C.frames = C'.frames := by
    rw [← full_frames f, ← full_frames f']
    refine full_frames_eq fun w p => ?_
    obtain ⟨B, d, T, t, rfl, -, U, u, e⟩ := exists_cut F 𝒜 h p Set.countable_empty
    have := Ideles.pnorm_pos v
    exact ⟨F.lift T, IsSum.mem_full (U := fun t => F.lift (U t)) ⟨fun t => (u t).1, fun t => (u t).2.1, by simp [u]; field_simp, fun _ => e _⟩
      fun t => a _ (u t).2.2.2, mem_full (b _ t.atLevel), rfl⟩
  obtain ⟨_, -, -, u, a⟩ := exists_curve F 𝒜 h
  obtain ⟨_, -, -, v, b⟩ := exists_curve F 𝒜 (h.add 1)
  exact ⟨fun h => s f v h b ▸ b, fun h => s u f a h ▸ a⟩

end Diagonals

variable (F 𝒜) (h : IsLevel v σ m)

@[irreducible] def affineLine : Curve k F.Affine (Away v) := (exists_curve F 𝒜 h).choose

theorem affineLine_spec : (affineLine F 𝒜 h).bound = 0 ∧ (affineLine F 𝒜 h).nhd = .range F.ofShift ∧ (affineLine F 𝒜 h).IsFull ∧
    ∀ T, AtLevel F 𝒜 m T → F.lift T ∈ (affineLine F 𝒜 h).frames := by rw [affineLine]; exact (exists_curve F 𝒜 h).choose_spec

def line : Curve k (Shift v) (Away v) := F.restrict (affineLine F 𝒜 h)

theorem mem_line : T ∈ (line F 𝒜 h).frames ↔ F.lift T ∈ (affineLine F 𝒜 h).frames := .rfl
@[simp] theorem line_bound : (line F 𝒜 h).bound = 0 := (affineLine_spec F 𝒜 h).1
@[simp] theorem line_nhd : (line F 𝒜 h).nhd = .univ := by simp [line, Embedding.restrict, affineLine_spec]
theorem isFull_affineLine : (affineLine F 𝒜 h).IsFull := (affineLine_spec F 𝒜 h).2.2.1

theorem isFull_line : (line F 𝒜 h).IsFull := fun _ m _ c =>
  isFull_affineLine F 𝒜 h _ m _ (c.relabel F.toDiv rfl c.width (fun _ => rfl) fun _ => rfl)

variable {F 𝒜} in
theorem AtLevel.mem_line (a : AtLevel F 𝒜 r T) (h : IsLevel v σ m) {j : ℤ} (e : ∀ᶠ i in σ.𝒰, r i = m i + j) : T ∈ (line F 𝒜 h).frames := by
  suffices ∀ j : ℤ, ∀ T, AtLevel F 𝒜 (fun i => m i + j) T → F.lift T ∈ (affineLine F 𝒜 h).frames from this j T (a.congr e)
  have s (j) := level_succ (𝒜 := 𝒜) (isFull_affineLine F 𝒜 h) (h.add j)
  intro j; induction j with
  | zero => simpa using (affineLine_spec F 𝒜 h).2.2.2
  | succ j i => simpa only [add_assoc] using (s j).1 i
  | pred j i => exact (s _).2 (by simpa only [add_assoc, sub_add_cancel] using i)

theorem isLine_line : IsLine F 𝒜 m (line F 𝒜 h) := ⟨h, fun P R e p n =>
  (P.exists_frame F 𝒜 (h.of_eq e) p R n).imp fun _ t => ⟨t.1.atLevel.mem_line h e, t.2.1, t.1.sites, t.2.2⟩⟩

variable {F 𝒜} {C : Curve k (Shift v) (Away v)}

theorem IsLine.full_frames (l : IsLine F 𝒜 m C) : C.full.frames = (line F 𝒜 l.level).frames := by
  rw [← Maass.Line.Diagonals.full_frames (isFull_line F 𝒜 l.level)]
  refine full_frames_eq fun w p => ?_
  obtain ⟨D, rfl⟩ : ∃ D : Div v, D.mass = w := (Divisor.exists_disjoint (0 : Div v) 0 p.le).elim fun α h => ⟨α.about 0, by simp [h]⟩
  let P := Poles.ofDivisor l.level D
  obtain ⟨R, -, t⟩ := 𝒜.exists_chart (P.poly l.level) (((P.tendsto_card l.level.tendsto).eventually_ne p.ne').mono fun i n =>
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (mod_cast (div_ne_zero_iff.1 n).1))) Set.countable_empty
  have n : 𝒜.top R ≠ ⊥ := fun h => by simpa [t] using congrArg rk h
  obtain ⟨T, a, w, s, e⟩ := l.frame (j := 0) P R (by simp) p n
  obtain ⟨T', a', w', s', e'⟩ := (isLine_line F 𝒜 l.level).frame (j := 0) P R (by simp) p n
  have x : T.K = T'.K := funext fun D => (e D).trans (e' D).symm
  obtain rfl := Frame.ext x (w.trans w'.symm) (by simpa [x, T'.rk_K, w, w', p.le, p.ne', -Divisor.mass_eq_zero] using (T.rk_K 0).symm) (s.trans s'.symm)
  exact ⟨T, mem_full a, mem_full a', w⟩

theorem IsLine.frames_eq (l : IsLine F 𝒜 m C) (f : C.IsFull) : C.frames = (line F 𝒜 l.level).frames := Maass.Line.Diagonals.full_frames f ▸ l.full_frames

theorem IsLine.full (l : IsLine F 𝒜 m C) : IsLine F 𝒜 m C.full := ⟨l.level, l.full_frames ▸ (isLine_line F 𝒜 l.level).frame⟩

end SteinbergRankThree.Line
