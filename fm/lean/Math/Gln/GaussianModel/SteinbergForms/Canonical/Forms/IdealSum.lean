import Gln.GaussianModel.SteinbergForms.Canonical.Forms.SideIdeals
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.ClassesKillDivisor

noncomputable section
namespace SteinbergForms.Canonical.Forms
open CategoryTheory Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent Round Move Cx Theory

set_option linter.unusedSectionVars false

variable {m : ℕ} [NeZero m] {A B : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] [Ring B] [Sited B] [Filtered B] [Space B m]
  (Z : Cut A) (P : Factor A B)

theorem Factor.twist_emb {F G : Cx (placed A).bundles} (f : F ⟶ G) (j w) : (P.theory.twist j w).ρ (P.embedding.map f) = ((Forms.theory A).twist j w).ρ f := by
  rw [twist.eq_1 (Forms.theory A), tensor_ρ, ← P.ρ_eq, ← P.embedding.ρ_tensor, P.embedding.map_id, ← tensor_ρ,
    tensor_pure (w := w) (n := -j) _ ⟨fun _ => width_O (𝔅 := (placed A).bundles) w, by simp⟩]; simp

theorem Factor.colength (p : Round.Part (placed A).bundles.unit) (d : ∀ j, p.X.deg j = 0) : ∀ᶠ t : ℕ in atTop,
    ((Forms.theory A).tw 0 t).ρ (toMappingCone p.b) = vol m (dg t) - ℓ.len (fun j => Line.width (p.X.line j) + dg t) ((mat p.b).map P.π) := by
  filter_upwards [p.X.eventually_born 0] with t b
  have u (_ : Unit) : (0 : ℤ) = 0 ∧ 0 ≤ 0 + dg t := ⟨rfl, fun _ => by simp⟩
  refine eq_sub_of_add_eq' (.trans (congrArg (· + _) ((P.twist_ρ (P.embedding.map p.b) (fun j => ⟨d j, fun s => neg_le_iff_add_nonneg.1 (by simpa using! b j s)⟩) u).symm.trans (P.twist_emb ..)))
    ((Theory.exact _ (exact_cokernel₂ p.b)).trans ((P.twist_emb ..).symm.trans ((P.twist_ρ _ u u).trans ?_))))
  simp [show Plain.width 1 = 0 from rfl]

variable (A) in
abbrev Factor.self : Factor A A := { π := .id A, σ := id, ker := id, π_σ _ := rfl, π_smul _ _ := rfl, σ_smul _ _ := rfl, π_mem := id, σ_mem := id, fair _ _ := rfl }

namespace Cut
variable {s : Bool → A} (kills : ∀ b, Z.eqn b * s b = 0) (unit : 1 ≤ γ (s true + s false))
include kills unit

theorem exists_unit : ∃ (w : ℝ) (q : _) (x : Bool → A), 0 ≤ w ∧ IsLine q (dg w) ∧ (∀ b, x b ∈ sec q (dg w) ∧ Z.eqn b * x b = 0) ∧ 1 ≤ γ (x true + x false) := by
  obtain ⟨v, -, hs⟩ := exists_width (of fun _ : Unit => s)
  obtain ⟨w, pos, big⟩ := ((eventually_ge_atTop 0).and (eventually_ge_atTop (v + 1))).exists
  choose Q rat using Z.rat
  obtain ⟨S, c, on⟩ := exists_lies Z.eqn
  obtain ⟨q, off, line⟩ := exists_line_off A (dg w) c
  let r := Matrix.diagonal Z.eqn
  have (ε : ℝ) (e : 0 < ε) : ∃ x : Bool → A, (∀ b, x b ∈ sec q (dg w) ∧ Z.eqn b * x b = 0) ∧ 1 - ε ≤ γ (x true + x false) := by
    obtain ⟨η, n, ⟨-, lt⟩, loss⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) <| small (f := fun t => ℓ.null (fun _ => dg t + dg w) r - ℓ.null (fun _ => dg w) r + t)
      (g := fun _ => ε / 2) (by simpa)).pos
    obtain ⟨ι, _, t, ht, zero, l⟩ := exists_kernel (r := r) (Q := (q * Q ·)) (fun i _ => by
      dsimp only [r]; rw [diagonal_apply]; split; exacts [by simpa using twist_ratio (rat i) (on.apply i) off, zero_mem _]) (fun _ => line) .one n
    simp only [sub_zero] at ht l
    obtain ⟨z, -, u, -, eq, k⟩ := Space.solve 1 (s true + s false) (dg η) (t true + t false)
    obtain ⟨a, ha, g⟩ := exists_γ (y := t true + t false) (fun i => add_mem (ht ..).1 (ht ..).1) u (half_pos e)
    have dies b i : Z.eqn b * t b i = 0 := by simpa [r] using congr($zero b i)
    refine ⟨(t · ⬝ᵥ a), fun b => ⟨dot_sec (ht b) ha, by simp [dotProduct, Finset.mul_sum, ← mul_assoc, dies]⟩, ?_⟩
    have i := ℓ.le_rel (u := (Option.elim · 1 fun _ => dg η)) (v := fun _ => dg η + dg w) (of fun (_ : Unit) _ => 1) (h := r) (C := of fun b j => j.elim (s b) (t b))
      (fun b => Option.rec (widen (hs () b)) (widen <| ht b · |>.2)) (by ext _ (_ | _) <;> simp [r, kills, dies])
    grw [ℓ.rel_le_span (u := fun _ => dg η) _ (widen <| ht · · |>.2) zero,
      ← ℓ.sub (g := of fun (_ : Unit) j => Option.elim j (s true + s false) (t true + t false)) (u := (Option.elim · 1 fun _ => dg η)) id id
        (by rintro _ (_ | _) <;> simp [mul_apply]),
      show of (fun (_ : Unit) (_ : Bool) => (1 : A)) * t = of fun _ => t true + t false by ext; simp [mul_apply]] at i
    rw [← eq, add_dotProduct] at g; rw [vol_one] at k; linarith [le_γ_mul (s true + s false) z]
  choose! x hx l using this
  have f b ε p := Lim.wide (hx ε p b).1.2 p
  have g ε p := add_mem (f true ε p) (f false ε p)
  have still (x : A) ε p := Lim.wide (ε := ε) (Filtered.exists_form x).choose_spec p
  obtain ⟨Λ, a, b, d, n, o, e, k⟩ := ((Lim.unit_const q).and <| (eventually_all.2 fun b => Lim.sec (q := fun _ => q) fun ε p => ⟨(hx ε p b).1.1, f b ε p⟩).and <|
    (eventually_all.2 fun b => Lim.equation (still (Z.eqn b)) (f b) (fun ε p (_ : Empty) => f b ε p) (fun ε p _ => f b ε p) fun ε p => by simp [hx ε p]).and <|
    (eventually_all.2 fun b => Lim.form_const (Z.eqn b)).and <| (Lim.form_const (1 : A)).and <|
    (Lim.equation g (still 1) (fun ε p b => f b ε p) (fun ε p _ => still 1 ε p) (by simp [dotProduct])).and (Lim.full g l)).exists
  exact ⟨w, q, _, pos, line, fun i => ⟨a ▸ b i, by simpa [n] using d i⟩, k.trans_eq (congrArg _ (by simpa [dotProduct, o] using e))⟩

theorem isIdeal (big : ∃ c > 0, ∃ᶠ t : ℕ in atTop, c ≤ ((∑ b, ℓ.row (dg t) fun _ : Unit => P.π (Z.eqn b)) - vol m (dg t)) / t ^ (2 * m - 1)) :
    Langton.IsIdeal (theory A) (2 * m - 1) {p | ∀ j, p.X.deg j = 0 ∧ ∃ b, Z.eqn b * mat p.b () j = 0} where
  join h k := Sum.rec h k
  deg h j := (h j).1
  small := by
    obtain ⟨w, q, x, pos, line, hx, full⟩ := Z.exists_unit kills unit
    obtain ⟨n, -, hn⟩ := exists_line A (-dg w) q
    obtain ⟨τ, hτ, u, hu, u', -, τ', i, j, -, k⟩ := exists_untwist (q := fun _ : Unit => 1) (s := fun _ => x) (fun _ b => (mul_one q).symm ▸ (hx b).1.1) hn line (neg_add_cancel _)
      Set.countable_empty (.of_fixed fun _ => funext fun _ => Units.ext (smul_one _)) (by simpa using Nominal.lies q)
    replace k b : τ * x b * u ∈ ratio n 1 ⊓ form (dg w) := ⟨k () b, mul_form (Filtered.mul_mem hτ (hx b).1.2) hu⟩
    obtain ⟨L, good, rfl, width, -⟩ := Line.exists_good hn (Nominal.lies _)
    let p : Round.Part (placed A).bundles.unit := ⟨hom (F := free (𝔅 := (placed A).bundles) ⟨L, Line.one_mem.2 good⟩ Bool 0) (of fun _ b => τ * x b * u)
      (fun _ b => ⟨⟨by simpa [width] using k b, fun _ => ⟨good, .one⟩⟩, fun _ => rfl⟩) (by simp)⟩
    refine ⟨p, fun b => ⟨rfl, b, by simpa [p, mul_assoc] using congr($(Z.stable τ 1 (hx b).2) * u)⟩, ?_⟩
    suffices ∀ᶠ t : ℕ in atTop, ((theory A).tw 0 t).ρ (toMappingCone p.b) / (t + 1) ^ (2 * m - 1) ≤ w * (2 * m : ℕ) from
      (IsBoundedUnder.bddAbove_range ⟨_, this⟩).imp fun _ h t => (div_le_iff₀ (by positivity)).1 (h ⟨t, rfl⟩)
    filter_upwards [(Factor.self A).colength p fun _ => rfl, tendsto_natCast_atTop_atTop.eventually_ge_atTop w] with t e l
    have a := (Space.le_row (dg (t - w)) (τ * (x true + x false) * u)).trans <| ℓ.le (v := fun j => Line.width (p.X.line j) + dg t) (f := (mat p.b).map (Factor.self A).π) 1
      (of fun _ _ => 1) (fun _ _ => one_form (by simp only [p, width]; widths)) (by ext; simp [mul_apply, mul_add, add_mul]; exact Fintype.sum_bool _)
    have v := vol_nonneg m (dg (t - w))
    grw [← γ_mul_le τ' _ u', show τ' * (τ * _ * u) * u' = x true + x false by rw [mul_assoc, mul_assoc, j, mul_one, ← mul_assoc, i, one_mul], ← full, mul_one] at a
    have z := sub_nonneg.2 l
    have two x : ∏ k, dg x k = x ^ 2 := Fin.prod_const ..
    grw [div_le_iff₀ (by positivity), e, ← a, vol_eq (w := dg (t - w)) fun _ => z, vol_eq (w := dg t) fun _ => t.cast_nonneg, two, two, ← pow_mul, ← pow_mul, le_abs_self (_ - _),
      abs_pow_sub_pow_le, sub_sub_cancel, abs_of_nonneg pos]
    gcongr; rw [abs_of_nonneg z, Nat.abs_cast]; exact max_le (by simp) (by linarith)
  big := big.imp fun c ⟨z, h⟩ => ⟨z, fun p k => h.mp <| (P.colength p (k · |>.1)).mono fun t e l => l.trans <| div_le_div_of_nonneg_right (by
    choose b zero using (k · |>.2)
    let r := Matrix.diagonal (P.π <| Z.eqn ·)
    have i := (ℓ.le_left (g := (mat p.b).map P.π) (f := of fun i j => if i = b j then P.π (mat p.b () j) else 0) (of fun _ _ => 1)
      (by ext; simp [mul_apply, -Fintype.univ_bool])).trans <| ℓ.le_null (h := r) (u := fun j => Line.width (p.X.line j) + dg t) (v := fun _ => dg t)
        (fun _ j => by rw [of_apply]; split; exacts [widen (P.π_mem (mat_maps p.b () j).1.1.2) (by simp), zero_mem _])
        (by ext; simp +contextual [r, ← map_mul, zero])
    have j := ℓ.triangle (f := r) (v := fun _ => dg t) (g := fun b => of fun _ _ : Unit => P.π (Z.eqn b)) (u := fun _ _ => dg t) (fun b _ => b) (fun b _ => b)
      (by simp [r, diagonal_apply])
    simp only [Len.null, size, Fintype.sum_bool] at i j ⊢; linarith) (by positivity)⟩

end Cut
end SteinbergForms.Canonical.Forms
