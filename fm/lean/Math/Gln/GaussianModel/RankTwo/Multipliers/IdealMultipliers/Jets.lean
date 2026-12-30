import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Poles
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Descent
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Entropy
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundleJets
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Surf SubsystemClass Filter Topology

section
variable {Ω : Lin} [Tensor Ω] {X Y : Sys Ω} {θ : ℝ}

def Moved (θ : ℝ) (X Y : Sys Ω) : Prop := ∃ N A A', sys N A = X ∧ sys N A' = Y ∧ dist (N ⊓ A) (N ⊓ A') ≤ θ * exc N A

theorem Moved.mul (h : Moved θ X Y) (P) : Moved θ (X * P) (Y * P) := by
  obtain ⟨N, A, A', rfl, rfl, d⟩ := h
  obtain ⟨M, B, S, n, a, -, a', m, b, rfl⟩ := P.exists_apart₄ N A N A'
  refine ⟨_, _, _, (sys_mul n a m b).symm, (sys_mul n a' m b).symm, ?_⟩
  rw [dist_kernel_inf_sup n a a' m b, excess_inf_sup_of_on_compl₂ n a m b, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (exc_nonneg ..)

end

variable {K : Ground} {O : Origin K} {B B' : Ball} {u : ℕ → ℕ} {q : ℕ} {l : Fin q → ℕ} {θ ε d : ℝ} {W W' X P : ℕ → Sys (Fun K.k)}

theorem HasSections.mono (h : HasSections O B u l θ W) (le : θ ≤ ε) : HasSections O B u l ε W :=
  h.imp fun _ h => ⟨h.1, h.2.1.mono fun _ h => ⟨h.1, by linarith⟩, fun j => (h.2.2 j).trans le⟩

theorem HasSections.move (h : HasSections O B u l θ W) (o : K.S.V.family.Over W') (m : ∀ᶠ n in hyperfilter ℕ, Moved θ (W n) (W' n)) (p : 0 ≤ θ) :
    HasSections O B u l (3 * θ) W' := by
  obtain ⟨Z, z, w, e⟩ := h
  let V := (K.upow (tower q)).S.V
  have : ∀ᶠ n in hyperfilter ℕ, ∃ C N A A', subsystemClassMk C N A = Z n ∧ sys N A' = (Fun.map (K.diag _).emb).sysMap (W' n) ∧
      dist (N ⊓ A) (N ⊓ A') ≤ θ * exc N A ∧ (subsystemClassMk C N A).Over V.const V.field ∧ (subsystemClassMk C N A').Over V.const V.field := by
    filter_upwards [z, w, m, o] with n z w ⟨N, A, A', x, y, d⟩ o
    rw [← x, SitedFieldEmbedding.sysMap_sys] at w
    obtain ⟨C, c⟩ := exists_part w.1
    have f := Balls.over_map (K.diag (tower q)) o
    rw [← y, SitedFieldEmbedding.sysMap_sys] at f ⊢
    have g := over_subsystemClassMk.1 (c ▸ z)
    exact ⟨C, _, _, _, c, rfl, by rwa [← Hom.map_inf, ← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq], c ▸ z, over_subsystemClassMk.2 ⟨g.1, g.2.1, Sys.over_sys.1 f⟩⟩
  simp only [skolem] at this
  obtain ⟨C, N, A, A', h⟩ := this
  refine ⟨_, h.mono fun _ h => h.2.2.2.2, ?_, fun j => ?_⟩
  · filter_upwards [h, w] with n ⟨x, y, d, o, o'⟩ w
    refine ⟨by rwa [whole_subsystemClassMk], ?_⟩
    obtain ⟨-, le, -, -, r⟩ := over_subsystemClassMk.1 o
    have r' := (over_subsystemClassMk.1 o').2.2.2.2
    rw [← x, share_subsys, le_div_iff₀ r] at w
    rw [share_subsys, le_div_iff₀ r']
    have a := excess_triangle₄ (C n) (N n ⊓ A' n) (A n)
    have b := excess_triangle₄ (N n) (N n ⊓ A n) (A' n)
    rw [excess_inf_right_of_le₂ le] at a
    rw [excess_self_inf₃] at b
    rw [dist_inf_eq] at d
    have := exc_nonneg (N n ⊓ A n) (A' n)
    have := exc_nonneg (N n ⊓ A' n) (A n)
    obtain c | c := le_total (1 - 3 * θ) 0
    · exact (mul_nonpos_of_nonpos_of_nonneg c r'.le).trans (exc_nonneg ..)
    · nlinarith [mul_le_mul_of_nonneg_left b c]
  · have k := O.abs_error_sub_le (K.centres q j) B (l j • u) (h.mono fun _ h => h.2.2.2.1) (h.mono fun _ h => h.2.2.2.2) (h.mono fun _ h => h.2.2.1)
    rw [O.error_congr _ _ _ (h.mono fun _ h => h.1)] at k
    linarith [abs_le.1 k, e j]

theorem variation_move (o : K.S.V.family.Over W) (o' : K.S.V.family.Over W') (m : ∀ θ > 0, ∀ᶠ n in hyperfilter ℕ, Moved θ (W n) (W' n)) :
    O.variation B u W' ≤ O.variation B u W := le_of_forall_pos_le_add fun θ p => by
  have h := m (θ / 2) (by positivity)
  simp only [Moved, skolem] at h
  obtain ⟨N, A, A', h⟩ := h
  have k := O.variation_le_add B u (N := N) (A := A) (A' := A') ((h.and o).mono fun _ h => by simpa only [h.1.1] using h.2)
    ((h.and o').mono fun _ h => by simpa only [h.1.2.1] using h.2) (h.mono fun _ h => h.2.2)
  rw [O.variation_congr B u (h.mono fun _ h => h.1), O.variation_congr B u (h.mono fun _ h => h.2.1)] at k
  linarith [abs_le.1 k]

theorem exists_moved (x : (K.scaled u).Rational X) (t : Tendsto u (hyperfilter ℕ) atTop) : ∃ Y, (K.scaled u).Rational Y ∧
    (∀ θ > 0, ∀ᶠ n in hyperfilter ℕ, Moved θ (X n) (Y n)) ∧ ∀ d, (∀ i, (K.scaled u).deg X i < d) →
      (∀ i, (K.scaled u).deg Y i ≤ d) ∧ ∀ᶠ n in hyperfilter ℕ, K.S.Fixed (Y n) ∧ ‖K.S.cls (Y n)‖ ≤ 2 * d * u n := by
  choose N A e using fun n => (X n).exists_rep
  obtain rfl := funext e
  obtain ⟨B, l, lim, c⟩ := x.exists_converges
  refine ⟨_, c.rational, fun θ p => ?_, fun d h => ?_⟩
  · filter_upwards [lim.eventually_le_const p, x.over] with n h o
    exact ⟨_, _, _, rfl, rfl, by rwa [inf_eq_right.2 (l n), dist_comm, ← div_le_iff₀ (Sys.over_sys.1 o).2.2]⟩
  have k (i) := ((Varieties.Limit.tendsto_share x.over (.of_forall l) lim).2.2.deg_le c.rational.over x i).trans_lt (h i)
  refine ⟨fun i => (k i).le, ?_⟩
  filter_upwards [c.term, eventually_all.2 fun i => (c.tendsto i).eventually_le_const (k i), t.eventually_ge_atTop 1] with n (f : K.S.Fixed _) h p
  have key (i) : (K.S.cls (sys (N n) (B n))).1 i ≤ d * u n := by
    rw [f.cls_fst, ← div_le_iff₀ (by positivity)]
    simpa [p] using h i
  exact ⟨f, by linarith [(nef_cls (S := K.S) (sys (N n) (B n))).norm_le, key 0, key 1]⟩

theorem rational_smul (x : (K.scaled u).Rational X) (t : Tendsto u (hyperfilter ℕ) atTop) {m : ℕ} (p : 0 < m) : (K.scaled (m • u)).Rational X := by
  have o : (K.scaled (m • u)).Over X := x.over
  refine (o.rational (a := fun i => ((K.scaled u).deg X i + 1) / m) fun i Λ => o.tilt_le Λ.cast_nonneg ?_).1
  filter_upwards [x.over.eventually_tilt_le (Λ * m).cast_nonneg ((x.tilt_le i _).trans_lt (lt_add_one _)), t.eventually_ge_atTop 1] with n h l
  have : (K.scaled (m • u)).unit n = m * (K.scaled u).unit n := by
    have : (1 : ℝ) ≤ m * u n := mod_cast Nat.mul_pos p l
    simp [l, this]
  rw [this, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (by positivity), ← Nat.cast_mul]
  exact h

theorem hasSections_jets {T : MovingFatPoint₂ O B' u} (x : ∀ m, T.Line (O.power B'.members u ^ m * X)) (h : O.Small B) (m : B'.members = B.members) (p : (K.scaled u).Rational P)
    (v : O.variation B' u P < ε) (pos : ∀ j, 0 < l j) (g : O.Generates (K.diag _) (K.centres q) B u l (1 - ε) (X * P)) (r : 2 * B'.radius < B.radius)
    (thin : 32 * (dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members)) / (B.radius * O.weight B)) * B'.radius ≤ ε ^ 2) :
    HasSections O B u l (4 * ε) (T.jets X * P) := by
  let B'' : Ball := ⟨B.members, B.radius - 2 * B'.radius, by linarith⟩
  have r' := B'.pos
  have le : B ≤ B'' := ⟨le_rfl, by simp [B'', r'.le]⟩
  obtain ⟨Z, o, w, e⟩ := T.exists_descent (f := K.diag _) (z := K.centres q) x p v (fun _ => rfl) pos g (h.mono le) m.symm m.symm (by simp only [B'']; linarith)
  refine ⟨Z, o, w.mono fun _ h => ⟨h.1, by linarith⟩, fun j => ?_⟩
  replace x : T.Line X := by simpa using x 0
  have k := h.abs_error_sub_le (B' := B'') (K.centres q j) (tendsto_smul_top T.top (pos j)) rfl le.2 ⟨o, _, rational_smul (x.rational_jets.mul p) T.top (pos j), w.mono fun _ h => h.1⟩
  have e0 := (O.variation_nonneg B' u p.over).trans_lt v
  have : √(1 - O.weight B'' / O.weight B) ≤ ε / 4 := by
    have w := h.weight_pos
    have := B.pos
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    grw [one_sub_div w.ne', (h.weight_sub_mem (B' := B'') K.centre rfl le.2).2, _root_.div_pow, ← thin]
    exact le_of_eq (by simp only [B'']; field_simp; ring)
  linarith [abs_le.1 k, e j]

end RankTwoForms.Label
