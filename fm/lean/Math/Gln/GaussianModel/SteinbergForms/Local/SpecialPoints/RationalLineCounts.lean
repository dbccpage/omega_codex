import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.ExactModels
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.TestModels
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.FarType

noncomputable section

namespace SteinbergForms.Local
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta Sheets
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf hiding Tame
open SteinbergForms.Leaf.Roots
open SteinbergForms.Sheets.Zeros (along)

variable [SteinbergRankThree.Datum] {n : ℕ} (o : Fin n) (B : GL (Fin n) ℚ_[ℓ])

def stretchUnitsHom : ℚ_[ℓ]ˣ →* GL (Fin n) ℚ_[ℓ] := Units.map ((Matrix.diagonalRingHom _ _).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => ℚ_[ℓ]) o))

theorem stretch_eq (u : ℚ_[ℓ]ˣ) : stretch o u = stretchUnitsHom o u := Units.ext (val_stretch o u.ne_zero)

theorem stretch_pow (j : ℕ) : stretch o (ℓ ^ j) = stretch o ℓ ^ j := by
  rw [← Units.val_mk0 (NeZero.ne (ℓ : ℚ_[ℓ])), ← Units.val_pow_eq_pow_val, stretch_eq, stretch_eq, map_pow]

theorem eventually_stretch : ∀ᶠ d : ℕ in atTop, ∀ j (u : ℚ_[ℓ]), ‖u - ℓ ^ j‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + d) → u ≠ 0 ∧ (stretch o (ℓ ^ j) * B)⁻¹ * (stretch o u * B) ∈ integral n := by
  have c : Continuous (stretchUnitsHom o) := Units.continuous_map (continuous_mulSingle (A := fun _ => ℚ_[ℓ]) o).matrix_diagonal
  obtain ⟨ε, p, h⟩ := Metric.mem_nhds_iff.1 (Units.isOpenMap_val.image_mem_nhds
    ((isOpen_integral.preimage ((c.mul_const B).const_mul B⁻¹)).mem_nhds (x := 1) (by simp)))
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt).eventually_lt_const p] with d l j u a
  have z := NeZero.ne ((ℓ : ℚ_[ℓ]) ^ j)
  obtain ⟨v, m, e⟩ := @h (u / ℓ ^ j) (mem_ball_iff_norm.2 (l.trans_le' (by
    rwa [Units.val_one, div_sub_one z, norm_div, div_le_iff₀' (norm_pos_iff.2 z), norm_pow, Padic.norm_p, ← pow_add])))
  obtain rfl : (Units.mk0 _ z * v).1 = u := by rw [Units.val_mul, e, Units.val_mk0, mul_div_cancel₀ _ z]
  refine ⟨Units.ne_zero _, ?_⟩
  rw [stretch_eq, map_mul, ← stretch_eq]; simpa [mul_assoc] using m

theorem column_ne : (B.1 · o) ≠ 0 := Sections.Adapted.ne (B := B) (o := o) ⟨⟨1, one_mem _, (mul_one B).symm⟩, 1, by simp⟩

variable [NeZero n] (b : GL (Fin n) ℚ_[ℓ]) (r : ℝ)

@[irreducible] def levels : ℕ → Roots Cl → Tubes n := Classical.epsilon fun W =>
  ∃ k ∈ integral n, Keeps o (b * k).1 ∧ Levels o (fun y => tube (linePt o B b y) r) (B * stretch o · * b * k) (r / ‖(B * b).1.det‖) W

variable {r} in
theorem levels_spec (p : 0 < r) : ∃ E : ℚ_[ℓ] → GL (Fin n) ℚ_[ℓ], (∀ u, Sections.Adapted (B.1 · o) o (B * stretch o u * b) (E u)) ∧
    Levels o (fun y => tube (linePt o B b y) r) E (r / ‖(B * b).1.det‖) (levels o B b r) := by
  obtain ⟨k, m, kp, W, L⟩ := exists_levels o B b p
  unfold levels
  obtain ⟨k, m, kp, L⟩ := Classical.epsilon_spec (p := fun W =>
    ∃ k ∈ integral n, Keeps o (b * k).1 ∧ Levels o (fun y => tube (linePt o B b y) r) (B * stretch o · * b * k) (r / ‖(B * b).1.det‖) W) ⟨W, k, m, kp, L⟩
  refine ⟨_, fun u => ⟨⟨k, m, rfl⟩, ?_⟩, L⟩
  have kp := (keeps_stretch o u).mul kp
  refine ⟨_, inv_ne_zero (Keeps.ne (b := stretch o u * (b * k)) kp), fun i => ?_⟩
  rw [mul_assoc (B * _), mul_assoc B, Units.val_mul B, Units.val_mul, kp.mul_apply, mul_comm (B.1 i o)]
  exact (inv_mul_cancel_left₀ (Keeps.ne (b := stretch o u * (b * k)) kp) _).symm

omit [NeZero n] in
theorem exists_wide : ∃ R > (ℓ : ℝ) ^ (-4⁻¹ : ℝ), (∀ y : Roots Cl, ‖y‖ ^ 2 ≤ (ℓ : ℝ)⁻¹ → ‖y‖ ≤ R) ∧ ∃ c, Radii R c :=
  (exists_radii (Real.rpow_lt_one_of_one_lt_of_neg Bop.one_lt (show (-4⁻¹ : ℝ) < 0 by simp))).imp fun R ⟨l, h⟩ => ⟨l, fun y s =>
    le_trans (le_of_pow_le_pow_left₀ two_ne_zero Zeros.pos_half.le (s.trans_eq (by
      rw [Zeros.half, ← Real.rpow_mul_natCast (by simp)]; norm_num [Real.rpow_neg_one]))) (Zeros.half_lt.trans l).le, h⟩

namespace Sections
variable {σ : Scale} {H Δ A ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} (𝒮 : Sections σ A toH mat) [Finite ι]
  {k K : Lin} [Tensor k] [Tensor K] [ValuedField K] [AdicField σ K] (T : Test k ι A) {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} (F : Fibre P)

def Lies (g : H) (x : Family P.V.K A) : Prop := ∃ U, 𝒮.Converges P.V (fun _ => g) U x ∧ (∀ m, Antitone (U m)) ∧
  ∀ᶠ C in atTop, ∀ D, ∀ᶠ m in uiter 𝒦 P.inner, Alike C D (levels o B b r m.1 (F.pt m)) (U m)

variable {o B b r 𝒮 F}

theorem Converges.lies {g x} (h : 𝒮.Converges P.V (fun _ => g) (fun m => tube (linePt o B b (F.pt m)) r) x) (p : 0 < r) (off : Off (range F.pt) up) : 𝒮.Lies o B b r F g x :=
  let ⟨_, _, L⟩ := levels_spec o B b p
  ⟨_, h, fun _ => antitone_tube _ p, (L.leaf off).mono fun _ h D => (P.tendsto_fst.eventually (P.free (h D))).mono fun m h => h _ ⟨m, rfl⟩⟩

theorem Converges.lies_levels {g x} (h : 𝒮.Converges P.V (fun _ => g) (fun m => levels o B b r m.1 (F.pt m)) x) (p : 0 < r) : 𝒮.Lies o B b r F g x :=
  let ⟨_, _, L⟩ := levels_spec o B b p
  ⟨_, h, fun _ => L.anti _ _, (eventually_ge_atTop 0).mono fun _ z _ => .of_forall fun _ => ⟨.refl (L.anti _ _) z, .refl (L.anti _ _) z⟩⟩

variable {g : ι → H} {b : ι → GL (Fin n) ℚ_[ℓ]} {r : ι → ℝ} {x x' : ι → Family P.V.K A} {η s : ℝ}

omit [NeZero n] in
theorem below_of_shift {U U' : ι → _ → Tubes n} (h : ∀ l, 𝒮.Converges P.V (fun _ => g l) (U l) (x l)) (h' : ∀ l, 𝒮.Converges P.V (fun _ => g l) (U' l) (x' l))
    (s : ∀ l, ∀ᶠ C in atTop, ∀ D, ∀ᶠ m in uiter 𝒦 P.inner, Shift C D (U' l m) (U l m)) {u v : ℝ} (a : -1 ≤ u) (l : u < v) (b : v ≤ 1) :
    (T.config (lower u x)).Below (T.config (lower v x')) 0 := fun Y => by
  choose Z _ e using fun j => P.V.exists_lim (Y j)
  rw [← funext e, add_zero]
  exact count_le_count T (g := fun _ => g) (g' := fun _ => g) (U := fun m l => U l m) (U' := fun m l => U' l m) h h'
    ((eventually_all.2 s).mono fun C h N i D l => (h l D).mono fun _ h => h.covers i) a l b fun m j => Z j m

variable (lim : ∀ l, 𝒮.Lies o B (b l) (r l) F (g l) (x l))
include lim

theorem below_line {u v : ℝ} (a : -1 ≤ u) (l : u < v) (b : v ≤ 1) : (T.config (lower u x)).Below (T.config (lower v x)) 0 := by
  choose U h anti _ using lim
  exact below_of_shift T h h (fun l => (eventually_ge_atTop 0).mono fun C p D => .of_forall fun m => .refl (anti l m) p) a l b

theorem below_levels (h' : ∀ l, 𝒮.Converges P.V (fun _ => g l) (fun m => levels o B (b l) (r l) m.1 (F.pt m)) (x' l)) {u v : ℝ} (a : -1 ≤ u) (l : u < v) (c : v ≤ 1) :
    (T.config (lower u x)).Below (T.config (lower v x')) 0 ∧ (T.config (lower u x')).Below (T.config (lower v x)) 0 := by
  choose U h _ s using lim
  exact ⟨below_of_shift T h h' (fun l => (s l).mono fun _ h D => (h D).mono fun _ => And.left) a l c,
    below_of_shift T h' h (fun l => (s l).mono fun _ h D => (h D).mono fun _ => And.right) a l c⟩

variable (pos : ∀ l, 0 < r l)
include pos

theorem exists_line : ∃ M : ℕ → 𝒮.Model Unit T g,
    (∀ᶠ j : ℕ in atTop, (M j).IsFar (B * stretch o (ℓ ^ j) * b ·) (fun l => r l / ‖(B * stretch o (ℓ ^ j) * b l).1.det‖) (B.1 · o)) ∧ ∀ {u v : ℝ}, -(1 / 2) ≤ u → u < v → v ≤ 1 / 2 →
      F.Under (T.config (lower u x)) (fun j => config K ((M j).mats () v)) ∧ F.Above (T.config (lower v x)) fun j => config K ((M j).mats () u) := by
  choose E adapted L using fun l => levels_spec o B (b l) (pos l)
  obtain ⟨R, QR, wide, c, ρ⟩ := exists_wide
  obtain ⟨C, on⟩ := (eventually_all.2 fun l => 𝒮.exists_onLine (L l) ρ).exists
  choose M on using fun l => on l (g l)
  obtain ⟨G, f⟩ := 𝒮.exists_atGraphs T g o E fun l => (L l).pos
  let N (k D) : 𝒮.Model (Roots Cl) T g := fun j => M (T.label j) (T.degree j) k D
  obtain ⟨i, I⟩ := (isLine K (M := N) L ρ (fun _ => on _ _) f).exists
  obtain ⟨d, near⟩ := (eventually_all.2 fun l => eventually_stretch o (b l)).exists
  have far : ∀ᶠ j : ℕ in atTop, ∀ u : ℚ_[ℓ], ‖u - ℓ ^ j‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + d) →
      (G u).IsFar (B * stretch o (ℓ ^ j) * b ·) (fun l => r l / ‖(B * stretch o (ℓ ^ j) * b l).1.det‖) (B.1 · o) := by
    filter_upwards [eventually_all.2 fun l => (tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt).eventually_le_const (L l).pos] with j big u a
    obtain _ | ⟨⟨l₀⟩⟩ := isEmpty_or_nonempty ι
    · exact ⟨isEmptyElim, o, isEmptyElim, isEmptyElim, .of_forall fun _ _ b => (IsEmpty.false (T.label b)).elim⟩
    have z := (near l₀ j u a).1
    have e {u} (z : u ≠ 0) (l) : r l / ‖(B * stretch o u * b l).1.det‖ = r l / ‖(B * b l).1.det‖ / ‖u‖ := by simp [det_stretch o z, div_div, mul_right_comm]
    have q (l) : ∃ k ∈ integral n, B * stretch o u * b l = B * stretch o (ℓ ^ j) * b l * k := ⟨_, (near l j u a).2, by group⟩
    choose k' ki' q using q
    refine ⟨fun l => ?_, o, (E · u), fun l => (adapted l u).imp_left fun ⟨k, m, h⟩ => ⟨_, mul_mem (ki' l) m, h.trans (by rw [q, mul_assoc])⟩, ?_⟩
    · rw [e (NeZero.ne _), norm_pow, Padic.norm_p]; exact (one_le_div (pow_pos inv_p_pos _)).2 (big l)
    have this (l) : r l / ‖(B * stretch o (ℓ ^ j) * b l).1.det‖ = r l / ‖(B * b l).1.det‖ / ‖u‖ := by
      rw [← e z, q, Units.val_mul _ (k' l), Matrix.det_mul _ (k' l).1, norm_mul, norm_det_integral (ki' l), mul_one]
    simpa only [this] using f u z
  have close {u v : ℝ} (a : -1 ≤ u) (l : u < v) (c : v ≤ 1) : ∀ᶠ D : ℕ → ℝ in atTop, ∀ C',
      (IsLimit P.V (along (fun k D => (N k D).problem v) D F) C' → (T.config (lower u x)).Below C' 0) ∧
      (IsLimit P.V (along (fun k D => (N k D).problem u) D F) C' → C'.Below (T.config (lower v x)) 0) := by
    filter_upwards [eventually_ge_atTop Nat.cast] with D fast C'
    have t := P.tendsto_fst.mono_right P.free
    have good (l w) (m : ℕ × P.J) := (on l w).good m.1 (D m.1) (F.pt m) (wide _ (F.small m))
    choose y Y using fun l w => exists_isLimit P.V fun m => (M l w m.1 (D m.1)).mat (F.pt m)
    have lim' (l) : 𝒮.Converges P.V (fun _ => g l) (fun m => levels o B (b l) (r l) m.1 (F.pt m)) (y l) := fun w =>
      ⟨C, fun m => ⟨_, _, fun _ => (M l w m.1 (D m.1)).mat (F.pt m)⟩, fun m j => ((good l w m).reads j).int, fun E =>
        (t.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop E)).mono fun m o => have k := (good l w m).mono le_rfl (o.trans (fast _)); ⟨k.1, k.2, k.3, k.4⟩, Y l w⟩
    have e {η} (h : IsLimit P.V (along (fun k D => (N k D).problem η) D F) C') (Z) : C'.count Z = (T.config (lower η y)).count Z := by
      rw [T.config_eq]
      exact h.equiv ((IsLimit.tensor (fun b => (Y (T.label b) (T.degree b)).comap fun j => (T.site j, T.order j - η)) fun m b _ => ((good _ _ m).reads _).int).comap
        fun j => (T.factor j, j)) id Z
    exact (below_levels T lim lim' a l c).imp (fun k h Z => e h Z ▸ k Z) fun k h Z => e h Z ▸ k Z
  have self (j : ℕ) : ‖(ℓ : ℚ_[ℓ]) ^ j - ℓ ^ j‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + d) := by simp
  refine ⟨fun j => G (ℓ ^ j), far.mono fun j h => h _ (self j), fun {u v} a l c => ?_⟩
  obtain ⟨h, p, e⟩ : ∃ h > 0, v = u + 4 * h := ⟨(v - u) / 4, by simpa, by ring⟩
  have cl : clamp h = h ∧ clamp (-h) = -h := by unfold clamp; clear * - a c p e; grind
  have I := I (u + 2 * h) ⟨by linarith, by linarith⟩
  exact ⟨⟨R, i, _, _, I, ⟨QR.le, ρ.lt⟩, (close (by linarith) (by linarith) (by linarith)).mono fun _ h _ => (h _).1, h, p,
      far.mono fun j f => (f _ (self j)).below K (f _ (self j)) (by linarith) (by linarith) (by linarith)⟩,
    R, i, _, _, I, ⟨QR.le, ρ.lt⟩, (close (by linarith) (by linarith) (by linarith)).mono fun _ h _ => (h _).2, h, p, d,
      far.mono fun j f u m => (f _ (self j)).below K (f u m) (by linarith) (by linarith) (by linarith)⟩

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {e φ} (y : Sheet (K := K) N e φ 𝒦)
  {κ : Fin T.m → Type} [∀ a, Finite (κ a)] (m : ∀ a, Mat (κ a) Unit) (Y : ∀ a, K.Sub (κ a)) {X : ∀ a, L.Sub (κ a)} (mem : ∀ a, N.field (X a))
include mem

theorem lt_graph (l : s < (T.config x).count fun a => (P.diag (Y a) ⊓ y.leg F (X a)).map (m a)) : ∀ η ∈ Ioc (0 : ℝ) (1 / 2), ∀ᶠ j : ℕ in atTop, ∀ W : Fin T.m → K.Sub Unit,
    s < 1 - 𝒮.farRank (T.lower η) W g (B * stretch o (ℓ ^ j) * b ·) (fun l => r l / ‖(B * stretch o (ℓ ^ j) * b l).1.det‖) (B.1 · o) +
      ∑ a, dist (W a) ((Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a)) := by
  intro η ⟨p, q⟩
  obtain ⟨M, far, line⟩ := exists_line (T.lower η) lim pos
  filter_upwards [far, Zeros.eventually_lt_count (s := s) (line (u := -η) (v := 0) (by linarith) (by simpa) (by simp)).1 y m Y mem
    (by rw [config_lower]; simpa using! l)] with j far l W
  linarith [far.count_le (column_ne o B) W (η := 0) (by simp), (abs_le.1 ((config K ((M j).mats () 0)).dist_count_le W fun a => (Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a))).1]

theorem graph_lt [Integers.Large L] (lines : y.FromLines) (l : ((T.config x).count fun a => (P.diag (Y a) ⊓ y.leg F (X a)).map (m a)) < s) :
    ∀ᶠ η in 𝓝[<] 0, ∀ᶠ j : ℕ in atTop, ∀ W : Fin T.m → K.Sub Unit,
      1 - 𝒮.farRank (T.lower η) W g (B * stretch o (ℓ ^ j) * b ·) (fun l => r l / ‖(B * stretch o (ℓ ^ j) * b l).1.det‖) (B.1 · o) <
        s + ∑ a, dist (W a) ((Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a)) := by
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 one_half_pos)] with η ⟨p, q⟩
  obtain ⟨M, far, line⟩ := exists_line (T.lower η) lim pos
  obtain ⟨t, i, h⟩ := lines.eventually_count_lt (s := s) (C := fun u => (T.lower η).config (lower u x)) (c := fun u j => config K ((M j).mats () u)) (neg_pos.2 q)
    (fun a l b => line (by linarith) l (by linarith)) m Y mem (fun t i => (below_line (T.lower η) lim (by linarith [i.1]) i.2 (by linarith) _).trans (add_zero _).le)
    (by rw [config_lower]; simpa using! l)
  filter_upwards [far, h] with j far l W
  linarith [far.le_count (column_ne o B) W ⟨i.1, by linarith [i.2]⟩,
    (abs_le.1 ((config K ((M j).mats () t)).dist_count_le W fun a => (Y a ⊓ e (N.act (φ ^ j) (X a))).map (m a))).2]

end Sections
end SteinbergForms.Local
