import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ApproximateSplitting

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms

variable {R 𝔾 Ω : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Finite Ω] {Y : Geometry R} {Gen Rel : Set (ℝ × (Ω → R))} {C w t T r ε : ℝ}
  (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (M : Y.Quotient) (fin : Rel.Finite) (rel : ∀ p ∈ Rel, ∀ ω, p.2 ω ∈ sec R p.1)
include sym strong hom fin rel

theorem mean_upper (fin' : Gen.Finite) (gen : ∀ p ∈ Gen, p.1 = w ∧ ∀ ω, p.2 ω ∈ sec R w) (pos : 0 < t) (le : C * t ≤ T)
    (count : tensorLen Y.G Y.Γ ⊥ Gen Rel (w + t) < .ofReal (r * Y.len (Y.Γ t))) (p : 0 < ε) :
    InMean (fun g : 𝔾 => tensorLen M.G M.Γ M.Z (mapColumns (g • ·) Gen) (mapColumns (g • ·) Rel) (w + T)) (.ofReal (r * M.size T + ε)) := by
  have := fin.fintype; have := fin'.fintype; have := Fintype.ofFinite Ω
  have e (p : Gen) (t) : w + t - p.1.1 = t := by simp [(gen p p.2).1]
  simp only [tensorLen, spanOf_map, e]
  refine mean_upper_family sym strong hom M (fun p : Gen => (gen p p.2).2) (fun p : Rel => rel p p.2) pos le ?_ p
  simpa only [tensorLen, spanOf, iSup_subtype', e, Pi.bot_apply, Submodule.map_bot, iSup_bot, sup_bot_eq] using count

theorem exists_lower {a ρ L : ℝ} {s s' : R} (ample : Y.Ample) (pos : 0 < t) (le : C * t ≤ T) (pT : 0 < T) (deg : ∀ p ∈ Rel, p.1 ∈ Set.Ico 0 T) (hi : r ≤ Nat.card Ω)
    (count : Y.G (.pi .univ fun _ : Ω => Y.Γ t) (spanOf Y.Γ Rel t) < .ofReal (r * Y.len (Y.Γ t))) (pa : T < a) (pρ : 0 ≤ ρ)
    (long : .ofReal (r * Y.len (Y.Γ (T + a + t)) - ρ * Y.len (Y.Γ t)) ≤ Y.G (.pi .univ fun _ : Ω => Y.Γ (T + a + t)) (spanOf Y.Γ Rel (T + a + t)))
    (mem : s ∈ sec R T) (mem' : s' ∈ sec R a) (inj : ∀ (g : 𝔾) (h h' : 𝔖), L ≤ (M.G (M.im (g • (h' • s' * h • s)) T) (M.Z (T + a + T))).toReal)
    (cont : ContinuousAt M.size T) (p : 0 < ε) : ∃ g : 𝔾, .ofReal (r * L - ρ * M.size T - ε) ≤
      M.G (.pi .univ fun _ : Ω => M.Γ T) (spanOf M.Γ (mapColumns (g • ·) Rel) T ⊔ .pi .univ fun _ => M.Z T) := by
  classical
  have := fin.fintype; have := Fintype.ofFinite Ω
  replace count := ENNReal.toReal_lt_of_lt_ofReal count
  rw [Nat.card_eq_fintype_card] at hi
  have pΩ := (pos_of_mul_pos_left (ENNReal.toReal_nonneg.trans_lt count) (Y.len_nonneg _)).trans_le hi
  have ne : Nonempty Ω := Fintype.card_pos_iff.1 (Nat.cast_pos.1 pΩ)
  obtain ⟨E, u, const, comm⟩ := exists_passing Ω (Set.countable_range fun p : Rel × Ω => p.1.1.2 p.2)
  let f (p : Rel) := packed E (.refl Ω) ne.some p.1.2
  have eq (Y : Space R) (g : 𝔾) (T) {Z} (z : Y.Stable E Z) : Y.G (.pi .univ fun _ : Ω => Y.Γ T) (spanOf Y.Γ (mapColumns (g • ·) Rel) T ⊔ .pi .univ fun _ => Z) =
      .ofReal (Fintype.card Ω * (Y.G (Y.Γ T) ((⨆ p, Y.im (g • f p) (T - p.1.1)) ⊔ Z)).toReal) := by
    have x (t) : Y.Stable E (Y.Γ t) := fun i j _ => Y.const_smul_mem (const i j)
    have pi {Z : Submodule Y.Λ Y.Amb} (z : Y.Stable E Z) : Y.Stable E (.pi .univ fun _ : Ω => Z) := fun i j ξ m ω k => z i j (m ω k)
    have c (p : Rel) (ω i j) : Commute (g • p.1.2 ω) (E i j) := sym.const g (const i j) ▸ (comm _ ⟨(p, ω), rfl⟩ i j).map (MulSemiringAction.toRingHom _ _ g)
    have smul (p) : g • f p = packed E (.refl Ω) ne.some fun ω => g • p.1.2 ω := by simp [f, packed, Finset.smul_sum, sym.const g (const _ _)]
    rw [ENNReal.ofReal_mul pΩ.le, ENNReal.ofReal_toReal (Y.ne_top le_rfl), ENNReal.ofReal_natCast, spanOf_map,
      Y.len_pack (.refl Ω) ne.some u (pi (x T)) (.sup (.iSup fun p => (x _).column (c p)) (pi z))]
    simp only [Space.im, smul, Y.times_packed _ ne.some u (x _) (c _), Submodule.map_sup, Submodule.map_iSup,
      Y.pack_pi (α := .refl Ω) _ u (fun _ => rfl) (x T), Y.pack_pi (α := .refl Ω) _ u (fun _ => rfl) z]
  have one (T) := eq Y.toSpace 1 T (Z := ⊥) fun _ _ => bot_le
  simp only [one_smul, mapColumns_one, Submodule.pi_univ_bot, sup_bot_eq] at one
  rw [one, ENNReal.toReal_ofReal (by positivity)] at count
  rw [one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at long
  obtain ⟨g, h⟩ := exists_lower_row sym strong hom ample M (f := f) (w := (·.1.1)) (r := r / Fintype.card Ω) (ρ := ρ / Fintype.card Ω)
    (fun p => sum_mem fun ω _ => const_mul_mem (const ..) (rel p p.2 ω)) (fun p => deg p p.2) pos le pT pa ((div_le_one pΩ).2 hi) (by positivity)
    (by rwa [div_mul_eq_mul_div, lt_div_iff₀' pΩ]) (by rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_iff₀' pΩ]) mem mem' inj cont (div_pos p pΩ)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← sub_div, div_le_iff₀' pΩ] at h
  exact ⟨g, (ENNReal.ofReal_le_ofReal h).trans (eq M.toSpace g T fun i j _ => M.const (const i j)).ge⟩

end FormsAsCovers.Blur
