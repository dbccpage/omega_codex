import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.AdaptedCoordinateChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PartitionOfWeight
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PerturbedCoordinates

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open Grand Grand.𝔸 FormsAsCovers.Tube FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Hecke FormsAsCovers.Tests.Cusp FormsAsCovers.Tests.Space NumberField Filter Topology Finset
open Grand.Limit (Divisors)
open scoped Matrix.Norms.Operator Matrix
attribute [local irreducible] look view duration age
variable {n N M : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {u g : GL (Fin n) 𝔸}

theorem exists_refine {c : Chain n} {x} (fix : c.IsFixed) (m : x ∈ frames n) (s : Stays (look (view c 1) x)) (z : M ≠ 0) (l : c.zp M < duration (look (view c 1) x)) :
    ∃ y ∈ frames n, y.1 = x.1 ∧ In M (view c 1) y ∧ duration (look (view c 1) y) = duration (look (view c 1) x) := by
  obtain ⟨k, mk, a⟩ := (view_toGL c x ▸ s).exists_accurate fix m z (view_toGL c x ▸ l)
  obtain ⟨s, e, -⟩ := change_basis (y := x * (1, k)) (γ := 1) s (by simp)
  exact ⟨x * (1, k), mul_mem m mk, mul_one _, ⟨s, by rw [← look_look, ← view_toGL, look]; exact a⟩, e⟩

@[simp] theorem chainWeight_restrict_patch {c : Chain n} {x} : (look (view c 1) x).zp M = c.zp M := by simp [← view_toGL]

@[simp] theorem zp_inWindow {c : Chain n} : (inWindow u c).zp M = c.zp M := by simp [inWindow]

variable [NeZero N]

theorem span_refine {c : Chain n} {x y} (i : In N (view c 1) x) (j : In M (view c 1) y) (d : N ∣ M) (z : c.zp N = 0) (e : y.1 = x.1) : span N x = span N y :=
  span_unique i.1 j.1 i.2 (j.2.mono d) (by simpa [z] using i.1.duration_pos) (by simp [spot_span, e, Real.log_pos])

variable [NeZero n] (G : Good n N) {f : Lattices n N → ℝ}

instance : NeZero G.p := ⟨G.prime.ne_zero⟩

theorem exists_back (s) {R : ℝ} (b : ∀ g, f (lattice N g) ≠ 0 → extent g ≤ R) : ∃ R, ∀ (c : Chain n), c.IsFixed → c.zp N = 0 → ∀ y ∈ frames n,
    let c' := view (inWindow (G.windows.u s) c) 1
    In N c' y → c.zp (G.p * G.p * (G.p * N)) < duration (look c' y) → f (span N y) ≠ 0 → ∃ x ∈ frames n, size x.1 ≤ R ∧ In (G.p * N) (view c 1) x ∧
      duration (look c' y) ≤ duration (look (view c 1) x) + c.zp (G.p * G.p * (G.p * N)) ∧
      spot (span N y) = spot (span (G.p * N) x) + Real.log (absDet (G.windows.u s)) := by
  have : NeZero (frank n) := ⟨(HasField.fieldRank_pos n).ne'⟩
  have lin : reframe (G.windows.u s)⁻¹ ∈ linearGL n := by simpa using G.windows.linear s
  obtain ⟨h, o⟩ := exists_restrictScalarsGL_eq lin
  replace o := reframe.injective (reframe_rep.trans o)
  obtain ⟨B, le, p⟩ := ((Grand.Cusp.height_compact (isCompact_singleton (x := h⁻¹))).and (eventually_ge_atTop 0)).exists
  obtain ⟨D, _, red⟩ := exists_size n (G.p * N)
  refine ⟨D * (B * Real.exp |RamanujanBound.Change.detPos h⁻¹| * R), fun c fix z y m i l ne => ?_⟩
  obtain ⟨y', m, e, j, d⟩ := exists_refine (M := G.p * G.p * (G.p * N)) (c := inWindow _ c) (fix.smul (inv_mem (G.windows.linear s))) m i.1 (NeZero.ne _) (by simpa)
  rw [span_refine i j (.mul_left (dvd_mul_left ..) _) (by simpa) e] at ne ⊢
  obtain ⟨⟨x, -, sh⟩, g, eg⟩ := And.intro (exists_shifts m lin) (mem_frames.1 m)
  have cl := G.windows.clears (s := s) (s' := s) G.gen G.eq G.mem
  obtain ⟨k, r, -⟩ := sh.related (by simp [G.windows.real_eq]) (.of_mul (g := G.windows.u s) (by simpa using cl.1)) (.of_mul (g := G.windows.u s) (by simpa using cl.2.1))
    (NeZero.ne _) j (by simpa [d])
  rw [show (G.windows.u s)⁻¹⁻¹ • view (inWindow (G.windows.u s) c) 1 = view c 1 by simp [view_inWindow]] at k r
  obtain ⟨x', mx, ex, sz⟩ := red (h⁻¹ * g)
  rw [lattice_shifts eg (o ▸ sh)] at ex
  obtain ⟨s₁, s₂, s₃⟩ := same_tube ex.symm k.1 k.2
  refine ⟨x', mx, sz.trans ?_, ⟨s₁, s₂⟩, by simpa [d, s₃] using r, by rw [ex, sh.spot]; simp [spot_span]⟩
  have := Grand.Cusp.height_pos g⁻¹
  gcongr
  grw [← b g (by rwa [lattice_frame eg]), extent, le _ _ rfl, mul_inv_rev, inv_mul_cancel_right, RamanujanBound.Change.detPos_mul, abs_add_le, Real.exp_add, extent, mul_mul_mul_comm]

theorem exists_pair {c : P → Chain n} {τ τ₁} (h : Places Ω c τ) (K : Charts Ω c τ N) (K₁ : Charts Ω (fun p => inWindow u (c p)) τ₁ N) (K' : Charts Ω c τ (G.p * N))
    (w : IsWeight f) (one : realGL u = 1) (x y : frames n) {γ} {m : Fin (frank n) → ℕ} (le : m ≤ 1) (int : IsInt g (toInt (coords n).vec (.diagonal (G.ϖ ^ m ·))))
    (e : adelic (x.1 * rebase γ) * g = u * adelic y.1) (small : ∀ a, ‖a - 1‖ ≤ K'.ε → ‖(rebase γ).1⁻¹.1 * a * (rebase γ).1.1 - 1‖ ≤ K.δ ∧
      ‖((rebase γ).1 * realGL g)⁻¹.1 * a * ((rebase γ).1 * realGL g).1 - 1‖ ≤ K₁.δ) :
    ∃ (z : frames n) (π π' : Patch (space Ω) _ _) (φ : Weight (Flat.Label n)), Clips π (K.patch z) ∧ Clips π' (K₁.patch y) ∧ (π.e = (K'.patch x).e ∧ π'.e = (K'.patch x).e ∧
      π.label = (K'.patch x).label ∧ π'.label = (K'.patch x).label) ∧ ∀ p, 0 < (K'.patch x).e p → φ ((K'.patch x).label p) = f (K₁.point y p) ∧
        duration (look (view (c p) 1) (here K z p)) = duration (look (view (c p) 1) (here K' x p)) ∧
        duration (look (view (inWindow u (c p)) 1) (here K₁ y p)) ≤ duration (look (view (c p) 1) (here K' x p)) + (c p).zp G.p ∧
        spot (K.point z p) = spot (K'.point x p) ∧ spot (K₁.point y p) = spot (K'.point x p) + Real.log (absDet u) ∧
        Moves (π.e p) (π.a · p) (π'.a · p) (m · * G.Z Ω c p) ∧ Moves (π.e p) (π.b · p) (π'.b · p) fun i => -(m i * G.Z Ω c p) := by
  let z : frames n := x * ⟨_, rebase_mem (γ := γ)⟩
  generalize eM : (rebase γ).1 * realGL g = M at small
  have ey : x.1.1 * M = y.1.1 := by simpa [Tests.Hecke.realGL_adelic, one, mul_assoc, eM] using congrArg realGL e
  have key (p) (q : 0 < (K'.patch x).e p) : (K'.patch x).e p ≤ (K.patch z).e p ∧ (K'.patch x).e p ≤ (K₁.patch y).e p ∧
      Flat.frame ((K₁.patch y).label p) = M⁻¹ * Flat.frame ((K'.patch x).label p) * M ∧ span (G.p * N) (here K z p) = K'.point x p ∧
      adelic (here K z p) * g = u * adelic (here K₁ y p) ∧ In (G.p * N) (view (c p) 1) (here K z p) ∧
      duration (look (view (c p) 1) (here K z p)) = duration (look (view (c p) 1) (here K' x p)) := by
    obtain ⟨s, a, d⟩ := same_tube (span_rebase (γ := γ)) (in_here q).1 (in_here q).2
    obtain ⟨n₁, n₂⟩ := small _ ((K'.isChart x).near q)
    have l := le_here q
    have zp := zParameter_mul (h.sharp p) (NeZero.ne (G.p * N)); have := (c p).fibreWeight_nonneg G.p
    set b := Flat.frame ((K'.patch x).label p)
    have e₀ : here K' x p = x.1 * (b, 1) := rfl
    have e₁ : here K' x p * rebase γ = z.1 * ((rebase γ).1⁻¹ * b * (rebase γ).1, 1) := by ext1 <;> simp [e₀, z, mul_assoc]
    have e₂ : adelic (here K' x p * rebase γ) * g = u * adelic (y.1 * (M⁻¹ * b * M, 1)) := by
      rw [show here K' x p = (x.1.1 * b * x.1.1⁻¹, 1) * x.1 by ext1 <;> simp [e₀],
        show y.1 * (M⁻¹ * b * M, 1) = (x.1.1 * b * x.1.1⁻¹, 1) * y.1 by ext1 <;> simp [← ey, mul_assoc], mul_assoc _ x.1, map_mul, mul_assoc (adelic _), e, map_mul]
      exact (commute_real one _).symm.left_comm _
    obtain ⟨i, dur, -⟩ := moved G (h.fixed p) (mul_mem (here_mem q) rebase_mem) ⟨s, a⟩ (by linarith) le int e₂
    replace dur := neg_le_of_abs_le dur
    obtain ⟨a₁, a₂⟩ := (K.isChart z).core (p := p) (g := (rebase γ).1⁻¹ * b * (rebase γ).1) n₁ (e₁ ▸ s) (e₁ ▸ a.mono (dvd_mul_left ..)) (by rw [← e₁, view_zParameter]; linarith)
    obtain ⟨b₁, b₂⟩ := (K₁.isChart y).core (p := p) (g := M⁻¹ * b * M) n₂ i.1 i.2 (by rw [view_zParameter, zp_inWindow]; linarith)
    rw [← e₁, view_zParameter] at a₂; rw [view_zParameter, zp_inWindow] at b₂
    rw [show here K z p = here K' x p * rebase γ by rw [e₁, ← a₁]; rfl]
    exact ⟨by linarith, by linarith, b₁, span_rebase.symm, by rw [e₂, ← b₁]; rfl, ⟨s, a⟩, d⟩
  obtain ⟨π, cl, e₁, e₂⟩ := exists_clips (K.patch z) (K'.patch x).isLabel fun p => (le_or_gt _ 0).elim (·.trans ((K.patch z).isLabel.nonneg p)) (key p · |>.1)
  obtain ⟨π', cl', e₃, e₄⟩ := exists_clips (K₁.patch y) (K'.patch x).isLabel fun p => (le_or_gt _ 0).elim (·.trans ((K₁.patch y).isLabel.nonneg p)) (key p · |>.2.1)
  obtain ⟨φ, eφ⟩ := w.smooth K₁ y
  have lip : ContDiff ℝ 1 fun a : Flat.Label n => columns (M⁻¹.1 * (Matrix.of a)ᵀ * M.1) := by
    unfold columns; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]; fun_prop
  refine ⟨z, π, π', .mk _ (φ.lipschitz.comp lip.locallyLipschitz), cl, cl', ⟨e₁, e₃, e₂, e₄⟩, fun p q => ?_⟩
  obtain ⟨l₁, l₂, lab, pt, eq, i, d⟩ := key p q
  have q₁ := q.trans_le l₁; have q₂ := q.trans_le l₂
  obtain ⟨-, dur, ⟨κ, a⟩, κ', b⟩ := moved G (h.fixed p) (here_mem q₁) i (by linarith [le_here q]) le int eq
  refine ⟨.trans (congrArg φ ?_) (eφ p q₂), d, by linarith [le_of_abs_le dur], pt ▸ rfl, ?_, ⟨left (look (view (c p) 1) (here K z p)), κ, fun i => ?_⟩,
    right (look (view (c p) 1) (here K z p)), κ', fun i => ?_⟩
  · beta_reduce; rw [← (K'.isChart x).frame q, ← Units.val_mul, ← Units.val_mul, ← lab, (K₁.isChart y).frame q₂]; rfl
  · have := congrArg (Real.log <| absDet ·) eq
    simp only [map_mul, int.absDet, mul_one, Real.log_mul (absDet_pos _).ne' (absDet_pos _).ne'] at this
    simp only [absDet_adelic] at this
    rw [← pt, spot_span, this]; change -Real.log |(here K₁ y p).1.1.det| = _; ring
  · beta_reduce; rw [Good.Z, ← a, cl.a, cl'.a, e₁, e₃, (K.isChart z).a q₁, (K₁.isChart y).a q₂, ← min_assoc, ← min_assoc, min_eq_left l₁, min_eq_left l₂]; exact ⟨rfl, rfl⟩
  · beta_reduce; rw [Good.Z, ← b, cl.b, cl'.b, e₁, e₃, (K.isChart z).b q₁, (K₁.isChart y).b q₂, ← min_assoc, ← min_assoc, min_eq_left l₁, min_eq_left l₂]; exact ⟨rfl, rfl⟩

end FormsAsCovers.Summit.Hecke
