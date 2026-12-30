import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.OneFactor
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.ProductFrames
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Swap

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety FormsAsCovers.Blur.True
variable {K F F' ι : Type} [OpField K] [OpField F] [OpField F'] [Consts K F] [Consts K F'] [Fintype ι] {d : ℕ} [NeZero d] {r ν : ℝ}

namespace Models
variable {X : Tower K F late Unit d} {X₂ : Tower K F' late (Fin 2) d} {x y : F →ₒ F'}

omit [NeZero d] in
theorem above_swap (h : letI : Consts F F' := ⟨x⟩; IsSquare K y) (k : letI : Consts F F' := ⟨y⟩; IsSquare K x) :
    (letI : Consts F F' := ⟨y⟩; k.mixed X).Above (letI : Consts F F' := ⟨x⟩; h.prod X (U := late) tendsto_id tendsto_id).swap :=
  letI : Consts F F' := ⟨y⟩
  ⟨fun a _ _ t p => (k.terms X tendsto_fst_pairFilter tendsto_snd_pairFilter tendsto_id tendsto_id a t p).mono fun _ l => l.mono fun _ => (excess_flip _ _ _ _ _ ∅).2.trans_le,
    fun _ => ((Set.image2_congr (f := fun c c' => y c * x c') fun _ m _ _ => ((X.scalar m).map y).commute _).trans (Set.image2_swap ..)).ge⟩

variable [Consts F F'] [Serves K F'] (h : IsSquare K y) (down : (h.mixed X).Above X₂)

abbrev ofSquare : Base K F F F' := ⟨y, emb F F', emb K F, fun a => (h.y_emb a).trans (h.x_emb a).symm, h.le⟩

include down

theorem mixed_of_Rk (vol : X₂.v = X.v * X.v) {z : ℕ → F'} {w : ι → ℕ → F'} {a} {b : ι → _} (pos : 0 ≤ r)
    (l : Rk (X₂.im (.mk late z) (real a)) (⨆ k, X₂.im (.mk late (w k)) (real (b k))) ≤ .ofReal r) : Mixed X (ofSquare h) r z (a 0, a 1) w fun k => (b k 0, b k 1) :=
  fun ε p => (close_of_Rk l pos (half_pos p)).mono fun m k => (eventually_pair_iff_eventually_eventually.1 (down.close (by positivity) k (half_pos p))).mono fun j k => k.mono fun i k =>
    k.weaken (by linarith) (by rw [show (h.mixed X).v = X₂.v from vol.symm, div_self X₂.v_pos.ne']; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem keeps_of_mem {f D} (m : f ∈ X₂.𝒜 (real D)) (t) : Keeps X (ofSquare h) f t (D 0 + t) := by
  rintro z rfl ε p
  obtain l | l := lt_or_ge 0 (D 0 + t)
  · have same (t : ℚ) (m j) : X.pad₁ t m j = X.pad (fun _ => t) j := congrArg (X.pad · j) (approx_rat (fun _ => t) m)
    refine (h.keeps_over down m (Rat.cast_pos.2 l) (half_pos p)).mono fun m k => k.mono fun j k => ?_
    rw [show ((D 0 + t : ℚ) : ℝ) - real D 0 = t by simp [real], same, same] at k
    exact (Close.of_excess (by simp) (k.trans_lt (half_lt_self p))).weaken le_rfl (by simp)
  obtain n | pos := le_or_gt t 0
  · exact .of_forall fun _ => .of_forall fun _ => ((Close.refl _).subset (by simp [X.empty (t := fun _ => t) fun h => (h ()).not_ge n]) le_rfl).weaken p.le (by positivity)
  exact (eventually_rank_le (eq_zero_of_neg m 0 (Rat.cast_lt_zero.2 (by linarith))) p).mono fun m l => .of_forall fun _ => ⟨by positivity, ev (z m), by rwa [norm_hom],
    (Rk.eq_zero (le_sup_of_le_right ((Submodule.span_le (p := ideal F (ev (z m)))).2
      (tens_subset.2 fun _ e _ _ => Set.mem_singleton_iff.1 e ▸ mem_ideal.2 (dvd_mul_right ..))))).trans_le zero_le⟩

end Models

theorem Models.mixed_swap [Serves K F'] {X : Tower K F late Unit d} {X₂ : Tower K F' late (Fin 2) d} (B : Base K F F F') (k : letI : Consts F F' := ⟨B.x⟩; IsSquare K B.y)
    (down : (letI : Consts F F' := ⟨B.x⟩; k.mixed X).Above X₂.swap) (vol : X₂.v = X.v * X.v) {z : ℕ → F'} {w : ι → ℕ → F'} {a : ℚ × ℚ} {b : ι → ℚ × ℚ} (pos : 0 ≤ r)
    (l : Rk (X₂.im (.mk late z) (real ![a.1, a.2])) (⨆ k, X₂.im (.mk late (w k)) (real ![(b k).1, (b k).2])) ≤ .ofReal r) :
    Mixed X B r z (a.2, a.1) w fun k => ((b k).2, (b k).1) := by
  let _ : Consts F F' := ⟨B.x⟩
  have rev (f) (a : ℚ × ℚ) : X₂.im f (real ![a.1, a.2]) = X₂.swap.im f (real ![a.2, a.1]) :=
    congrArg (X₂.im f) (show _ = real ![a.2, a.1] ∘ Fin.rev by ext i; fin_cases i <;> rfl)
  exact mixed_of_Rk k down vol (a := ![a.2, a.1]) (b := fun k => ![(b k).2, (b k).1]) pos ((congrArg₂ Rk.of (rev ..) (iSup_congr fun _ => rev ..)).ge.trans l)

theorem IsModel.len_le {X : Polarised K Unit d} {τ t 𝓡 π} (h : IsModel X ν τ 𝓡 π) {s : Option ι → X.Lim} {a : Option ι → ℚ} (mem : ∀ k, s k ∈ 𝓡.sec (t - a k)) (l : t ≤ τ)
    (eq : ∃ (u : _) (c : ι → _), ‖u‖ ≤ r ∧ value X (π (a none) t (s none)) = value X (π (a none) t (s none)) * u + ∑ k : ι, value X (π (a k) t (s k)) * c k) :
    .ofReal (ν / X.tower.v) * X.geometry.G (X.geometry.im (s none) (a none)) (⨆ k : ι, X.geometry.im (s k) (a k)) ≤ .ofReal r := by
  let ρ := Module.toModuleEnd (UltraPower K late)ᵐᵒᵖ (S := UltraPower K late) (UltraPower K late)
  have one : Rk (⊤ : Submodule (UltraPower K late)ᵐᵒᵖ (UltraPower K late)) ⊥ = 1 := by simp
  have row {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) (A : Option ι → Submodule Λ V) (f : Option ι → V →ₗ[Λ] V) :
      G ((A none).map (.pi fun _ : Unit => f none)) (⨆ k : ι, (A k).map (.pi fun _ : Unit => f k)) = G ((A none).map (f none)) (⨆ k : ι, (A k).map (f k)) := by
    rw [← G.map_eq (f := .pi fun _ : Unit => .id) (fun _ _ e => congrFun e ()) ((A none).map (f none))]; simp only [Submodule.map_iSup, ← Submodule.map_comp]; rfl
  have len := h.len Rk (one ▸ ENNReal.one_ne_top) (ρ.comp (value X).toRingHom) (Gen := {(t - a none, fun _ : Unit => s none)})
    (Rel := .range fun k : ι => (t - a k, fun _ => s k)) (by rintro _ (rfl | ⟨k, rfl⟩) _ <;> exact mem _) l
  simp only [SubquotientModule₂.span, spanOf, iSup_singleton, iSup_range, sub_sub_cancel, one, mul_one] at len
  refine ((congrArg _ (row X.geometry.G (X.geometry.Γ <| a ·) (X.geometry.act <| s ·)).symm).trans
    (len.symm.trans (row Rk ⊤ fun k => ρ (value X (π (a k) t (s k)))))).trans_le ?_
  simpa only [Pi.top_apply, Submodule.map_top, one, mul_one] using Models.len_range_le Rk (one ▸ ENNReal.one_ne_top) ρ eq

end FormsAsCovers.Blur.ModuleRanks
