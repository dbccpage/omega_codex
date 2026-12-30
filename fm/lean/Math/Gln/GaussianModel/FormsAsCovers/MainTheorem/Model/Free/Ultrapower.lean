import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite

section
variable {K F R : Type} [OpField K] [OpField F] [OpField R] [Consts K F]

def tripleUltrafilter : Ultrafilter (ℕ × ℕ × ℕ) := late.bind fun n => iteratedPairUltrafilter.map (n, ·)

theorem eventually_threefoldUltrafilter {p : ℕ × ℕ × ℕ → Prop} : (∀ᶠ q in tripleUltrafilter, p q) ↔ ∀ᶠ n in late, ∀ᶠ q in iteratedPairUltrafilter, p (n, q) := .rfl

theorem tendsto_stage : Tendsto Prod.fst (tripleUltrafilter : Filter (ℕ × ℕ × ℕ)) late := fun _ m => eventually_threefoldUltrafilter.2 (Eventually.mono m fun _ h => Eventually.of_forall (f := iteratedPairUltrafilter.1) fun _ => h)

theorem tendsto_pad₃ : Tendsto (·.2.2) (tripleUltrafilter : Filter (ℕ × ℕ × ℕ)) late := fun _ m => eventually_threefoldUltrafilter.2 (.of_forall fun _ => tendsto_snd_pairFilter m)

def mk₂ : (ℕ × ℕ → R) →+* UltraPower (UltraPower R late) late :=
  (UltraPower.mk late).comp (RingHom.pi fun k => (UltraPower.mk late).comp (RingHom.pi fun i => Pi.evalRingHom _ (k, i)))

def mk₃ : (ℕ × ℕ × ℕ → R) →+* UltraPower (UltraPower (UltraPower R late) late) late :=
  (UltraPower.mk late).comp (RingHom.pi fun n => mk₂.comp (RingHom.pi fun q => Pi.evalRingHom _ (n, q)))

theorem mk₂_apply (a : ℕ × ℕ → R) : mk₂ a = .mk late fun k => .mk late fun i => a (k, i) := rfl

theorem mk₃_apply (a : ℕ × ℕ × ℕ → R) : mk₃ a = .mk late fun n => mk₂ fun q => a (n, q) := rfl

theorem mk₂_surjective : Function.Surjective (mk₂ (R := R)) := (UltraPower.mk_surjective late).forall.2 fun a =>
  let ⟨b, e⟩ := (UltraPower.mk_surjective late).comp_left a; ⟨b.uncurry, e ▸ rfl⟩

theorem mk₃_surjective : Function.Surjective (mk₃ (R := R)) := (UltraPower.mk_surjective late).forall.2 fun a =>
  let ⟨b, e⟩ := mk₂_surjective.comp_left a; ⟨b.uncurry, e ▸ rfl⟩

theorem tendsto_mk₂ (a : ℕ × ℕ → R) : Tendsto (‖a ·‖) iteratedPairUltrafilter (𝓝 ‖mk₂ a‖) := tendsto_nhds.2 fun _ o m =>
  eventually_pair_iff_eventually_eventually.2 (((UltraPower.tendsto_rank late _).eventually (o.eventually_mem m)).mono fun _ m => UltraPower.tendsto_rank late _ (o.mem_nhds m))

theorem tendsto_mk₃ (a : ℕ × ℕ × ℕ → R) : Tendsto (‖a ·‖) tripleUltrafilter (𝓝 ‖mk₃ a‖) := tendsto_nhds.2 fun _ o m =>
  eventually_threefoldUltrafilter.2 (((UltraPower.tendsto_rank late _).eventually (o.eventually_mem m)).mono fun _ m => tendsto_mk₂ _ (o.mem_nhds m))

theorem mk₂_eq_iff {a b : ℕ × ℕ → R} : mk₂ a = mk₂ b ↔ Tendsto (fun q => ‖a q - b q‖) iteratedPairUltrafilter (𝓝 0) := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]; exact ⟨fun e => e ▸ tendsto_mk₂ _, tendsto_nhds_unique (tendsto_mk₂ _)⟩

theorem mk₃_eq_iff {a b : ℕ × ℕ × ℕ → R} : mk₃ a = mk₃ b ↔ Tendsto (fun q => ‖a q - b q‖) tripleUltrafilter (𝓝 0) := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]; exact ⟨fun e => e ▸ tendsto_mk₃ _, tendsto_nhds_unique (tendsto_mk₃ _)⟩

theorem smul_mk₂ (g : 𝔖) (a : ℕ × ℕ → R) : g • mk₂ a = mk₂ fun q => g • a q := by simp only [mk₂_apply, UltraPower.smul_mk]
theorem smul_mk₃ (g : 𝔖) (a : ℕ × ℕ × ℕ → R) : g • mk₃ a = mk₃ fun q => g • a q := by simp only [mk₃_apply, UltraPower.smul_mk, smul_mk₂]
theorem move_mk₂ (J) (a : ℕ × ℕ → R) : move J (mk₂ a) = mk₂ fun q => move J (a q) := by simp only [mk₂_apply, move_mk]
theorem move_mk₃ (J) (a : ℕ × ℕ × ℕ → R) : move J (mk₃ a) = mk₃ fun q => move J (a q) := by simp only [mk₃_apply, move_mk, move_mk₂]

theorem emb_mk₂ (a : ℕ × ℕ → K) : emb _ _ (mk₂ a) = mk₂ fun q => emb K F (a q) := by simp only [mk₂_apply, emb_mk]
theorem emb_mk₃ (a : ℕ × ℕ × ℕ → K) : emb _ _ (mk₃ a) = mk₃ fun q => emb K F (a q) := by simp only [mk₃_apply, emb_mk, emb_mk₂]

end

namespace Model.Over
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over)

abbrev Fn : Type := UltraPower (UltraPower Y.F late) late

abbrev fn : Y.Ring →+* Y.Fn := UltraPower.mk late

abbrev power : X.Over := ⟨UltraPower Y.K late, UltraPower Y.F late, Y.change.trans (.ultra _ _ late)⟩

abbrev full : X.Over := ⟨Y.C, Y.Fn, Y.change.trans ((Change.ultra _ _ late).trans (.ultra _ _ late))⟩

abbrev flat : X.Over := ⟨UltraPower Y.C late, UltraPower Y.Fn late, Y.full.change.trans (.ultra _ _ late)⟩

theorem fn_const (c) : Y.fn (Y.const c) = emb Y.C Y.Fn (.mk late c) := (emb_mk c).symm

def IsNearly (ε : ℝ) (D : P → ℝ) (a : Y.Fn) : Prop :=
  ∃ τ ∈ Y.all.sec (ε • X.first), ∃ b ∈ Y.all.sec (D + ε • X.first), 1 - ε ≤ ‖Y.fn τ‖ ∧ ‖a * Y.fn τ - Y.fn b‖ ≤ ε

def nearby (D : P → ℝ) : Filter Y.Fn := ⨅ ε > 0, 𝓟 {a | Y.IsNearly ε D a}

end Model.Over
end FormsAsCovers.Summit
