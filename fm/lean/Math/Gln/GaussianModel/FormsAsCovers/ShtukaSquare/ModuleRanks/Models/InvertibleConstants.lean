import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.ExtensionsSymmetries
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.ColumnLengths
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Modules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety FormsAsCovers.Blur.True
open scoped ENNReal
variable {K F σ ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] [Fintype ι] {d : ℕ} [NeZero d] {r ε : ℝ}

section
variable {X : Tower K F late σ d} {z : ℕ → F} {a : σ → ℚ}

theorem eq_zero_of_neg [Serves K F] {f D} (m : f ∈ X.𝒜 D) (k) (l : D k < 0) : f = 0 := by
  obtain ⟨_, -, e⟩ := X.exists_solution (ι := Empty) (β := Unit) (g := 0) (a := fun _ => f) (D := 0) <|
    (tendsto_inv_atTop_nhds_zero_nat.eventually_lt_const (neg_pos.2 l)).mono fun n l ξ i => ⟨0, by simp, fun _ => by
      simpa [eq_comm, X.Γ_eq_bot (t := D + Function.const _ (n : ℝ)⁻¹) fun p => (p k).not_gt (lt_neg_iff_add_neg'.1 l)] using m _ ξ i⟩
  simpa using (e ()).symm

theorem close_of_Rk {w : ι → ℕ → F} {b : ι → σ → ℚ} (h : Rk (X.im (.mk late z) (real a)) (⨆ k, X.im (.mk late (w k)) (real (b k))) ≤ .ofReal r) (pos : 0 ≤ r) (p : 0 < ε) :
    ∀ᶠ m in late, ∀ᶠ i in late, Close K ε (X.κ i * (r + ε)) (tens {z m} (X.pad a i)) (X.row (w · m) b i) := by
  have := (X.Rk_le_iff (s := fun _ : Unit => z) (t := fun _ => real a) (s' := w) (t' := (real <| b ·)) pos).1 (by rw [X.image_unit]; exact h) ε p
  simpa only [approx_rat, Tower.row, Set.iUnion_const] using this

omit [NeZero d] in
theorem Rk_of_mem {f b} (m : f ∈ X.𝒜 (real b - real a)) : Rk (X.im f (real a)) (⨆ _ : Unit, X.im (.mk late fun _ => 1) (real b)) ≤ .ofReal 0 :=
  (Rk.eq_zero (by simpa using X.mem_𝒜.1 m (real a))).trans_le zero_le

end

theorem len_range_le {Λ W : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] (G : Gauge Λ) (fin : G (⊤ : Submodule Λ W) ⊥ ≠ ∞) (ρ : K →+* Module.End Λ W) {ζ : K} {ξ : ι → K} :
    (∃ (a : K) (c : ι → K), ‖a‖ ≤ r ∧ ζ = ζ * a + ∑ i, ξ i * c i) → G (ρ ζ).range (⨆ i, (ρ (ξ i)).range) ≤ .ofReal r * G (⊤ : Submodule Λ W) ⊥ := by
  rintro ⟨a, c, l, e⟩
  calc _ ≤ G ((ρ a).range.map (ρ ζ) ⊔ ⨆ i, (ρ (ξ i)).range) (⨆ i, (ρ (ξ i)).range) := G.mono_left <| by
        rintro _ ⟨w, rfl⟩
        convert Submodule.add_mem_sup (S := (ρ a).range.map (ρ ζ)) (T := ⨆ i, (ρ (ξ i)).range) ⟨_, ⟨w, rfl⟩, rfl⟩
          (sum_mem (t := .univ) fun i _ => Submodule.mem_iSup_of_mem i ⟨ρ (c i) w, rfl⟩) using 1
        exact (congrArg (ρ · w) e).trans (by simp)
    _ ≤ G (ρ a).range ⊥ := by rw [G.sup_self]; exact (G.anti_right (by simp)).trans (G.map_le _ _ ⊥)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top fin (G.mono_left le_top)), len_range G fin, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal fin]; gcongr

variable {X : Polarised K Unit d} {a b : ℚ} {s : X.Lim}

omit [NeZero d] in
@[simp] theorem coe_value_symm (c) : ((value X).symm c).1 = UltraPower.map late (emb K X.F) c := rfl

omit [NeZero d] in
theorem coe_eq (c : consts X.Lim) : c.1 = UltraPower.map late (emb K X.F) (value X c) := by rw [← coe_value_symm]; simp only [RingEquiv.symm_apply_apply]

@[simp] theorem odd_self (c) : (Base.self K F).odd c = od c := by simp [Base.odd]

variable (X) in
abbrev units : (UltraPower K late)ˣ ≃* (consts X.Lim)ˣ := Units.mapEquiv (value X).symm.toMulEquiv

theorem section_eq_zero (m : s ∈ (sections X.Lim).sec a) (l : a < 0) : s = 0 := eq_zero_of_neg (X := X.tower) m () (Rat.cast_lt_zero.2 l)

omit [NeZero d] in
theorem section_mem (m : s ∈ (sections X.Lim).sec (b - a)) : s ∈ X.tower.𝒜 (real (fun _ => b) - real fun _ => a) := by
  change s ∈ sec X.Lim ((b - a : ℚ)) at m; rwa [Rat.cast_sub] at m

theorem keeps_self (m : s ∈ (sections X.Lim).sec (b - a)) : Keeps X.tower (.self K X.F) s a b := by
  rintro z rfl ε p
  simpa only [Tower.row, Set.iUnion_const, Set.singleton_one, one_tens, Set.image_id', show ⇑(OpHom.id X.F) = fun s => s from rfl]
    using! close_of_Rk (Rk_of_mem (section_mem m)) le_rfl p

theorem over_Γ {𝓡} (le : 𝓡 ≤ sections X.Lim) : (ofSpace X.Lim fun t : ℚ => X.geometry.Γ t).Over 𝓡 :=
  over_ofSpace fun a b _ m _ i => by simpa using X.geometry.smul_mem (le _ m) i

theorem len_Γ (t : ℝ) : X.geometry.G (X.geometry.Γ t) ⊥ = .ofReal (X.tower.v * max t 0 ^ d) := (X.tower.Rk_Γ _).trans (by simp [Tower.len])

theorem exists_units {R : Type} [OpField R] (φ : K →ₒ R) (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (Z : Set R) (fin : Z.Finite) :
    ∃ E : Ω → Ω → R, Hall.IsUnits E ∧ ∀ i j, E i j ∈ Set.range φ ∧ ∀ z ∈ Z, Commute z (E i j) := by
  have := fin.to_subtype
  obtain ⟨S, c, l⟩ := exists_lies fun z : Z => z.1
  obtain ⟨E, T, u, -, apart, k⟩ := Hall.exists_units (R := K) (ι := Ω) c
  exact ⟨fun i j => φ (E i j), u.map φ.toRingHom, fun i j => ⟨⟨_, rfl⟩, fun z m => ((l.apply ⟨z, m⟩).apart (φ.lies_iff.2 (k i j)) apart).commute⟩⟩

end FormsAsCovers.Blur.ModuleRanks.Models
