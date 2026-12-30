import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.NoiseBoxCases
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.HalvingRecursion
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.BoxAgreement
import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.TightBoxForm
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.BarycentreGroups
import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.HalvingDescent

noncomputable section

open Function Set Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W)

def twistedFibrePoint (P : Points) (k : ℕ) (r : ℝ) (g : Γ) : P.Point (T.Reg k × T.Reg k) :=
  graphNoiseFibrePoint P k (T.ρ g T.vec) (T.coord g) fun a => B.along k (T.ρ g T.vec) (T.χ g ^ T.w • B.mul (r • 1) k k a)

def twistAt (S : W.Stage) (k : ℕ) (b X : ℝ) : S.Point (T.Reg k × T.Reg k) :=
  lowerAt T S b X fun p => twistedFibrePoint T S.toPoints k (⌈X ^ T.w⌉₊ / p ^ T.w)

theorem isLower_twistAt (n : Case T → ℕ) :
    (marked T).IsLower (fun c => twistAt T c.S (n c) c.b c.X) fun c p v => range fun a =>
      (B.along (n c) (T.ρ (c.S.frob v) T.vec) a, B.along (n c) (T.χ (c.S.frob v) ^ T.w • T.ρ (c.S.frob v) T.vec)
        (B.mul ((⌈c.X ^ T.w⌉₊ / p ^ T.w : ℝ) • 1) (n c) (n c) a)) := by
  simp only [twistAt, twistedFibrePoint.eq_unfold, B.along_smul, ← B.smul_along]
  exact isLower_graph n (fun c p g a => B.along (n c) (T.χ g ^ T.w • T.ρ g T.vec) (B.mul ((⌈c.X ^ T.w⌉₊ / p ^ T.w : ℝ) • 1) _ _ a))
    fun _ _ => (Scale.isAlmostHom _).comp (Scale.isAlmostHom_mul _ n n)

theorem small_twistAt_double :
    (scale T).Small fun c => ‖twistAt T c.S (2 * c.k) c.b c.X‖ ^ 2 - 2 * ‖twistAt T c.S c.k c.b c.X‖ ^ 2 := by
  obtain ⟨Y', hY', tight⟩ := exists_tight_twisted T
  have lines := isLower_line (T := T) T.coord_vec Case.k fun _ => le_rfl
  simp only [mul_one_self] at lines
  have inv (g) : T.χ g ^ T.w * T.χ g⁻¹ ^ T.w = 1 := (mul_comm ..).trans (T.χ_inv_pow_mul g)
  have halve := (marked T).norm_sq_halve (k := Case.k) (scale T).bounded_size (fun c _ v => ⟨_, T.coord_vec (c.S.frob v)⟩)
    (ψ' := fun c _ v => T.χ (c.S.frob v) ^ T.w • T.ρ (c.S.frob v) T.vec)
    (c := fun c p => (⌈c.X ^ T.w⌉₊ / p ^ T.w : ℝ) • 1)
    (fun c _ v => ⟨T.χ (c.S.frob v)⁻¹ ^ T.w • T.coord (c.S.frob v), by simp [inv]⟩)
    (fun x => Scale.mild_of_le 1 fun c => by
      have : ⌈c.X ^ T.w⌉₊ ≤ x.p c ^ T.w :=
        Nat.ceil_le.2 (by simpa using pow_le_pow_left₀ c.large.pos.le (mem_window.1 (x.mem c)).2.1 T.w)
      rw [_root_.norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (mod_cast this) (by positivity))
    (isLower_twistAt T fun c => 2 * c.k) (isLower_twistAt T Case.k)
    (isLower_line T.coord_vec (fun c => 2 * c.k) fun _ => by omega) hY' lines
    (lines.congr (fun x => Scale.maps_range_range (fun c a => T.χ (c.S.frob (x.v c))⁻¹ ^ T.w • a)
        (Scale.close_of_eq fun c a => by rw [B.smul_along, B.along_smul, smul_smul, inv, one_smul]))
      fun x => Scale.maps_range_range (fun c a => T.χ (c.S.frob (x.v c)) ^ T.w • a)
        (Scale.close_of_eq fun c a => by rw [B.smul_along, B.along_smul]))
  exact (((halve.add tight).add (small_sub_norm_lower_lineInfoSubWhole_sq T)).add
    ((small_norm_sq fun c => isOver_lineInfoSubWhole T c.S le_rfl).const_mul 2)).mono fun c => by linarith

theorem close_smul_mul_div {I : Type*} {S : Scale I} (k κ d : I → ℕ) (ne : ∀ i, d i ≠ 0) (small : S.Small fun i => log (d i)) :
    S.Close (fun i a => (d i : B.Adic) • B.mul ((κ i / d i : ℝ) • 1) (k i) (k i) a) fun i a => (κ i : B.Adic) • a := by
  have mild : S.Mild fun i => B.emb (d i) := small.mild fun i => by simpa using Nat.norm_cast_le (α := B.Space) (d i)
  refine (mild.close_smul_mul (k := k) (fun _ z => z) (fun i => (κ i / d i : ℝ) • 1) k).of_sub fun i a => ?_
  rw [show B.emb (d i) * (κ i / d i : ℝ) • 1 = B.emb (κ i) by ext w; simp [ne, mul_div_cancel₀], B.mul_emb_self, map_natCast, map_natCast]

theorem le_norm_sq_of_close {I : Type*} {S : Scale I} {M : I → Model} {m : S.Marked M} {R A : I → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] {Z} {j j' : ∀ i p, (M i).Place p → R i → A i}
    (h : m.IsLower Z fun i p v => range fun a => (j i p v a, j' i p v a)) (moderate : S.Moderate A) (κ : I → ℕ)
    (close : ∀ c : m.Choice, S.Close (fun i => j' i _ (c.v i)) fun i a => κ i • j i _ (c.v i) a) :
    S.Small fun i => -2 * (M i).mass (Z i) - log (Nat.card (A i)) - ‖Z i‖ ^ 2 := by
  refine ((h.le_inner (S.isAlmostHom_of_add fun i => smul_add (κ i)).represents_graph fun c =>
    Scale.maps_range_range (fun i => j i _ (c.v i)) (Scale.Close.rfl.prod (close c))).const_mul 2).mono fun i => ?_
  have := (sq_nonneg _).trans_eq ((M i).innerPairing.dis_sq_eq_norm_sq_add_sub_pair ((M i).graphOf (κ i • ·)) (Z i))
  simp only [Points.innerPairing_pair, Points.graphOf_eq, Points.norm_relabel, Points.norm_sum_zero, Points.norm_neg_sq] at this ⊢
  linarith

theorem close_twist {S : Scale (Case T)} (small : S.Small fun c => log c.X) (p : Case T → ℕ) (v : ∀ c, c.S.Place (p c))
    (mem : ∀ c, p c ∈ window 1 c.X) :
    S.Close (fun c a => B.along c.k (T.ρ (c.S.frob (v c)) T.vec)
        (T.χ (c.S.frob (v c)) ^ T.w • B.mul ((⌈c.X ^ T.w⌉₊ / p c ^ T.w : ℝ) • 1) c.k c.k a))
      fun c a => ⌈c.X ^ T.w⌉₊ • B.along c.k (T.ρ (c.S.frob (v c)) T.vec) a := by
  have pos c : 0 < p c := (mem_window.1 (mem c)).1.pos
  have close := close_smul_mul_div (B := B) Case.k (fun c => ⌈c.X ^ T.w⌉₊) (fun c => p c ^ T.w)
    (fun c => (pow_pos (pos c) _).ne') ((((S.small_const (log 3)).add small).const_mul T.w).mono fun c => by
      have := pos c
      grw [Nat.cast_pow, log_pow, c.large.le_three_mul (mem c), log_mul three_ne_zero c.large.pos.ne'])
  refine ((Scale.isAlmostHom fun c : Case T => B.along c.k (T.ρ (c.S.frob (v c)) T.vec)).close close).of_sub fun c a => ?_
  rw [T.χ_frob (c.large.isFrob (mem c) (v c)), Nat.cast_pow, Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem small_twistAt_large : (scale T).Small fun c =>
    if log c.X ^ 2 ≤ c.k then T.rank * B.unit * c.k - ‖twistAt T c.S c.k c.b c.X‖ ^ 2 else 0 := by
  let S : Scale (Case T) := .power (comap Case.X atTop ⊓ 𝓟 {c | log c.X ^ 2 ≤ c.k}) (fun c => c.k) Case.one_le
  suffices S.Small fun c => T.rank * B.unit * c.k - ‖twistAt T c.S c.k c.b c.X‖ ^ 2 by
    obtain ⟨a, C, -, lt, nonneg, h⟩ := this
    refine small_of_le (small_rpow C lt) ((eventually_inf_principal.1 h).mono fun c h => ?_)
    split_ifs with le
    exacts [h le, by positivity]
  have pull {f} : (scale T).Small f → S.Small f := fun ⟨a, C, a0, a1, C0, h⟩ => ⟨a, C, a0, a1, C0, h.filter_mono inf_le_left⟩
  have log_X : S.Small fun c => log c.X := Scale.small_power (a := 1 / 2) (C := 1) (by norm_num)
    (eventually_inf_principal.2 (.of_forall fun c h => by rw [one_mul, ← sqrt_eq_rpow]; exact le_sqrt_of_sq_le h))
  let m : S.Marked fun c => c.S.toModel := { marked T with }
  let h (c : Case T) (p : ℕ) g a := B.along c.k (T.ρ g T.vec) (T.χ g ^ T.w • B.mul ((⌈c.X ^ T.w⌉₊ / p ^ T.w : ℝ) • 1) c.k c.k a)
  have hom (p : Case T → ℕ) (g : Case T → Γ) : S.IsAlmostHom fun c => h c (p c) (g c) :=
    (Scale.isAlmostHom _).comp ((Scale.isAlmostHom_of_add fun _ => smul_add _).comp (Scale.isAlmostHom_mul _ Case.k Case.k))
  have lower : m.IsLower (fun c => twistAt T c.S c.k c.b c.X) fun c p v =>
      range fun a => (B.along c.k (T.ρ (c.S.frob v) T.vec) a, h c p (c.S.frob v) a) := by
    simp only [twistAt, twistedFibrePoint.eq_unfold]
    refine m.isLower (x := fun c p v => graphNoiseFibrePoint c.S.toPoints c.k (T.ρ (c.S.frob v) T.vec) (T.coord (c.S.frob v)) (h c p (c.S.frob v)))
      (fun c => ?_) fun y => ?_
    · exact c.isBarycentre fun p g => graphNoiseFibrePoint c.S.toPoints c.k (T.ρ g T.vec) (T.coord g) (h c p g)
    · exact represents_graph (T := T) (n := Case.k) (fun c => c.S.toPoints) (fun c => c.S.frob (y.v c)) (hom y.p fun c => c.S.frob (y.v c))
  have test := le_norm_sq_of_close lower (Scale.Bounded.moderate_level (n := Case.k) B S.bounded_size T.M)
    (fun c => ⌈c.X ^ T.w⌉₊) fun y => close_twist T log_X y.p y.v y.mem
  refine (test.add ((pull (small_weight T)).const_mul 2)).mono fun c => ?_
  have mass := c.mass_lower (isOver_graphInfoSubWhole T c.S (h c)).mass_eq
  rw [show c.lower (fun p g => graphNoiseFibrePoint c.S.toPoints c.k (T.ρ g T.vec) (T.coord g) (h c p g)) = twistAt T c.S c.k c.b c.X by
    simp only [twistAt, twistedFibrePoint.eq_unfold, h, Case.lower]] at mass
  linarith [T.log_card_reg c.k]

theorem tight_twistAt : (scale T).Small fun c => T.rank * B.unit * c.k - ‖twistAt T c.S c.k c.b c.X‖ ^ 2 := by
  obtain ⟨a, C, -, lt, -, h⟩ := exists_of_small ((small_twistAt_double T).max (small_twistAt_large T))
  obtain ⟨C', -, doubling⟩ := exists_le_of_doubling lt C
  refine small_of_le ((small_twistAt_large T).max (small_rpow C' lt)) ?_
  filter_upwards [eventually_case h, eventually_case (tendsto_log_atTop.eventually_ge_atTop 3)] with c h three
  split_ifs with large
  · exact le_max_left ..
  have each (k : ℕ) (ge : c.k ≤ k) (lt : k < 2 * ⌈log c.X ^ 2⌉₊) := max_le_iff.1 <|
    h { c with k := k, k_pos := c.k_pos.trans ge, k_le := by
                have : (k : ℝ) < 2 * ⌈log c.X ^ 2⌉₊ := mod_cast lt
                nlinarith [Nat.ceil_lt_add_one (sq_nonneg (log c.X))] } rfl
  have := Nat.lt_ceil.2 (not_le.1 large)
  refine le_max_of_le_right (doubling (fun k => T.rank * B.unit * k - ‖twistAt T c.S k c.b c.X‖ ^ 2) c.k ⌈log c.X ^ 2⌉₊
    c.k_pos (by omega) (fun k ge lt => ?_) fun k ge ge' lt => (if_pos (Nat.ceil_le.1 ge')).ge.trans (each k ge lt).2)
  have := (each k ge (by omega)).1
  push_cast at this ⊢
  linarith

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
