import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.LatticeChangeHecke

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Grand Grand.𝔸 Grand.Chain Grand.Entry FormsAsCovers.Tube Global
open Grand.Limit (Divisors IsConvex)
open scoped Matrix Matrix.Norms.Operator
variable {n N p : ℕ} {c : Chain n} {x : Frame n} {g u u' : GL (Fin n) 𝔸} {v : Fin n → 𝔸} {r w R : ℝ}

attribute [local irreducible] duration age start stop

def Entered (c : Chain n) (u : GL (Fin n) 𝔸) (r : ℝ) (v : Fin n → 𝔸) : Prop := ∃ y ∈ c.fwd.stab r, real y = 0 ∧ v - y ∈ win u

def Early (c : Chain n) (r : ℝ) : Prop := c.time 1 r + duration c ≤ start c

theorem look_smul : look (u⁻¹ • c) x = (u * adelic x)⁻¹ • c := by rw [look, mul_inv_rev, mul_smul]

theorem entered_smul : Entered (g⁻¹ • c) 1 r v ↔ Entered c g r (g.1 *ᵥ v) := by
  have e {v} : g.1 *ᵥ v ∈ win g ↔ v ∈ win 1 := mulVec_mem_adelicLattice_iff.trans mem_adelicLattice_one_iff.symm
  refine ⟨fun ⟨y, a, b, m⟩ => ⟨_, mem_stab_inv.1 a, by simp [real_mulVec, b], by rwa [← Matrix.mulVec_sub, e]⟩,
    fun ⟨y, a, b, m⟩ => ⟨g⁻¹.1 *ᵥ y, mem_stab_inv.2 ?_, by simp [real_mulVec, b], e.1 ?_⟩⟩ <;> simpa [Matrix.mulVec_sub, -Matrix.coe_units_inv]

theorem related_of_scale {c' : Chain n} {ρ : ℝ} (e : duration (look c x) = ρ * duration (look c' x))
    (a : ∀ v, age (look c' x) v < duration (look c' x) → age (look c x) v = ρ * age (look c' x) v)
    (b : ∀ v, age (look c x).mirror v = ρ * age (look c' x).mirror v) : Related c c' x x 1 ρ 0 :=
  ⟨by simp [e], 1, 1, by simp, by simp, by simp +contextual [a, b]⟩

theorem related_of_entered (s : c.z = 0) (A : c.Atomic r) (pp : p.Prime) (leg : 0 < c.zp p) (good : ¬p ∣ N) (o : realGL u = 1) (o' : realGL u' = 1)
    (loc : ∀ v, IsLocal p (finite (u'.1 *ᵥ v - u.1 *ᵥ v))) (le : win u ≤ win u') (ge : ∀ v ∈ win u', Entered c u r v)
    (h : In N (u⁻¹ • c) x ∧ Early (look (u⁻¹ • c) x) r ∨ In N (u'⁻¹ • c) x ∧ Early (look (u'⁻¹ • c) x) r) :
    In N (u⁻¹ • c) x ∧ In N (u'⁻¹ • c) x ∧ Related (u'⁻¹ • c) (u⁻¹ • c) x x 1 (absDet u' / absDet u) 0 ∧
      Related (u⁻¹ • c) (u'⁻¹ • c) x x 1 (absDet u / absDet u') 0 := by
  obtain ⟨g, hg⟩ : ∃ g, u * adelic x * g = u' * adelic x := ⟨_, mul_inv_cancel_left ..⟩
  have e : g⁻¹ • look (u⁻¹ • c) x = look (u'⁻¹ • c) x := by rw [look_smul, look_smul, ← hg, mul_inv_rev _ g, mul_smul]
  have det : absDet u' / absDet u = absDet g := by
    have := congrArg absDet hg
    simp only [map_mul] at this
    exact (div_eq_iff (absDet_pos u).ne').2 (mul_right_cancel₀ (absDet_pos (adelic x)).ne' (by linarith))
  have hw {v} : v ∈ win g ↔ (u * adelic x).1 *ᵥ v ∈ win u' := by rw [← mulVec_mem_adelicLattice_mul_iff (g := u * adelic x), hg, adelicLattice_mul_adelic]
  have w : Widens (look (u⁻¹ • c) x) g r := by
    rw [look_smul]
    exact ⟨by simpa, atomic_smul.2 A, by simpa [o, o'] using congrArg realGL hg,
      fun v m => hw.2 (le (adelicLattice_mul_adelic.le (mulVec_mem_adelicLattice_iff.2 (mem_adelicLattice_one_iff.1 m)))), fun v m => entered_smul.2 (by simpa only [Entered, adelicLattice_mul_adelic] using ge _ (hw.1 m))⟩
  obtain ⟨st, lt⟩ : Stays (look (u⁻¹ • c) x) ∧ (look (u⁻¹ • c) x).time 1 r < start (look (u⁻¹ • c) x) := by
    obtain ⟨i, l⟩ | ⟨i, l⟩ := h <;> have l := (lt_add_of_pos_right _ i.1.duration_pos).trans_le l
    exacts [⟨i.1, l⟩, w.stays_of (by rw [e]; exact i.1) (by rwa [e])]
  have lg : (look (u⁻¹ • c) x).leg = p :=
    (Nat.prime_dvd_prime_iff_eq (leg_prime _) pp).1 (by_contra fun h => leg.ne' (by simpa [look] using fibreWeight_eq_zero _ h))
  have acc := w.accurate (N := N) st lt (by rwa [lg]) fun v => by
    rw [lg]
    have e : g.1 *ᵥ v - v = (u * adelic x)⁻¹.1 *ᵥ (u'.1 *ᵥ (adelic x).1 *ᵥ v - u.1 *ᵥ (adelic x).1 *ᵥ v) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Units.val_mul, ← hg, inv_mul_cancel_left, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [e, finite_mulVec]
    generalize (u * adelic x)⁻¹.1.map Prod.snd = M
    exact (loc _).map M.mulVecLin.toAddMonoidHom (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨st', e₁, e₂, e₃, e₄⟩ := w.stays st lt
  rw [e] at acc st' e₁ e₂ e₃ e₄
  have q := absDet_pos g
  have l : duration (look (u⁻¹ • c) x) ≤ start (look (u⁻¹ • c) x) - (look (u⁻¹ • c) x).time 1 r := by
    obtain ⟨-, l⟩ | ⟨-, l⟩ := h <;> unfold Early at l <;> nlinarith
  have a := h.elim (·.1.2) fun h => acc.1 h.1.2
  rw [← inv_div (absDet u'), det]
  refine ⟨⟨st, a⟩, ⟨st', acc.2 a⟩, related_of_scale e₂ (fun v k => ?_) e₄, related_of_scale (by simp [e₂, q.ne']) (fun v k => ?_) (by simp [e₄, q.ne'])⟩
  all_goals have e := e₃ v; rw [mul_min_of_nonneg _ _ q.le] at e; replace l := mul_le_mul_of_nonneg_left l q.le
  · replace k := mul_lt_mul_of_pos_left k q; clear * - e l k; grind
  · rw [eq_inv_mul_iff_mul_eq₀ q.ne']; rw [e₂] at k; clear * - e l k; grind

def Sparse (c : Chain n) (u : GL (Fin n) 𝔸) (p : ℕ) (w r : ℝ) : Prop := ∀ y ∈ c.fwd.stab r, p • y ∈ win u → ‖real y‖ ≤ w → real y = 0

def IsEntry (c : Chain n) (u : GL (Fin n) 𝔸) (p : ℕ) (w : ℝ) (v : Fin n → 𝔸) (T : ℝ) : Prop :=
  ∀ r, c.Atomic r → Sparse c u p w r → (Entered c u r v → T ≤ (u⁻¹ • c).time 1 r) ∧ (T < (u⁻¹ • c).time 1 r → Entered c u r v)

theorem exists_entry {P : Type} [Divisors P] {c : P → Chain n} (U : Flat.IsUnits c) [NeZero p] (one : realGL u = 1) (pos : 0 < w) (o : v ∉ win u) (m : p • v ∈ win u) :
    ∃ T : P → ℝ, IsConvex T ∧ ∀ q, (c q).z = 0 → IsEntry (c q) u p w v (T q) := by
  obtain ⟨v, rfl⟩ : ∃ y, u.1 *ᵥ y = v := ⟨u⁻¹.1 *ᵥ v, by simp [-Matrix.coe_units_inv]⟩
  have den {y} : p • u.1 *ᵥ y ∈ win u ↔ finite y ∈ lattice (Fin n) (p : ℚ)⁻¹ := by
    rw [← Matrix.mulVec_smul, mulVec_mem_adelicLattice_iff, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _), mul_one]
  obtain ⟨a, ha⟩ := (Window.exists_inCell (N := .of p 1)).2 (den.1 m)
  obtain ⟨T, cv, e⟩ := (U.smul u⁻¹).fam_entry (.of p 1) w .univ |>.1.convexAt (u := fun q => entry (u⁻¹ • c q) (.of p 1) 1 w (0, a))
    (isCompact_singleton (x := (0, a))) (by simp) (by simp)
  refine ⟨T, cv, fun q s r A sp => ?_⟩
  have A' : (u⁻¹ • c q).Atomic r := atomic_smul.2 A
  have mem {t y} (l : t < (u⁻¹ • c q).time 1 r) (m : y ∈ (u⁻¹ • c q).group 1 t) : y ∈ (u⁻¹ • c q).fwd.stab r := A'.group_time (M := 1) ▸ (u⁻¹ • c q).group_mono 1 l.le m
  rw [← e trivial, ← entered_smul]
  refine ⟨fun ⟨y, m, z, k⟩ => entry_le_of_sharp (by simpa) pos (fun t l _ x ⟨y, i, m⟩ k => Prod.ext ?_ k.1) ⟨finite y, ha.of_sub ?_, ?_⟩ fun k => o ?_, fun l => ?_⟩
  · simpa [real_of_one one] using sp _ (mem_stab_inv.1 (mem l m)) (den.2 (by simpa using i.mem)) (by simpa [real_of_one one] using k.2)
  · simpa using neg_mem (mem_adelicLattice_one_iff.1 k)
  · rw [← z, vec_real_finite, show (Window.of p 1).mod = 1 from rfl, A'.group_time (M := 1)]; exact m
  · rw [show a = 0 from k.1, Window.inCell_zero] at ha
    exact mulVec_mem_adelicLattice_iff.2 (by simpa using ha)
  · by_contra h
    refine l.not_ge ((le_entry_of_sharp (c := u⁻¹ • c q) (N := .of p 1) (x := (0, a)) (by simpa) one_ne_zero pos fun t l => ⟨?_, fun x ⟨y, i, m⟩ k => h ?_⟩).trans_eq
      (by rw [fibreWeight_eq_zero _ (leg_prime _).not_dvd_one, add_zero]))
    · exact (u⁻¹ • c q).isLowerSet_times 1 l.le (A'.time_mem ..)
    · exact ⟨_, mem l m, by
        simpa [real_of_one one] using sp _ (mem_stab_inv.1 (mem l m)) (den.2 (by simpa using i.mem)) (by simpa [real_of_one one] using k.2),
        mem_adelicLattice_one_iff.2 (by simpa using ha.sub_mem (y' := y) (by simpa only [k.1] using i))⟩

end FormsAsCovers.Tests.Hecke
