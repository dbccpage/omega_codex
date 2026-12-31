import Gln.GaussianModel.Varieties.Pascal.LargePlaceTypeLimit

noncomputable section
namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers Filter Topology RankTwoForms.Planes
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] (W : AllFields τ L) {ε : ℝ}

open GaussianFoundations.Sheaf MeasureTheory Lin.Sub in
theorem EventuallyCoprime.frequently_place {m : τ → ℕ} {b} (h : EventuallyCoprime m b) (pos : 0 < b) : ∃ᵐ v : L.Place, Remote W v ∧ HasValue (val v) (num W (m ·)) 0 := by
  have mor : (num W (m ·)).Mor 0 _ := Frame.mor_act _ (entries_smul h.size)
  let J := (sheaf (num W (m ·)).graph).map .snd
  have inj : Function.Injective (num W (m ·)) := h.injective (α := Unit)
  have full : sat J = ⊤ := by simpa [J, mor.bundle_graph₃, ← relImage_top] using! (Lin.Map.injective_iff_surjective _ rfl |>.trans (Lin.Map.surjective_iff _)).1 inj
  have size {D} (z : 0 ≤ D) : height (J ⊓ ideal D) = ddeg D - deg (Sum.elim (fun _ => D) 0) (num W (m ·)).graph := by
    rw [← map_inf_comap, height_map, show (ideal D).comap .snd = ideals (Sum.elim (0 : Unit → _) fun _ : Unit => D) by ext; simp [ideals, Unique.forall_iff], ideals,
      Core.height_sheaf_inf_box (by simpa) mor.bundle_graph₃, show (fun i => -Sum.elim (0 : Unit → _) (fun _ : Unit => D) i) = fun i : Unit ⊕ Unit => Sum.elim (fun _ => D) 0 i + -D by
        ext1 (_ | _) <;> simp, deg_add_const]
    · simp [sub_eq_add_neg]
    simp +contextual [mor.bundle_graph₃, Lin.Map.mem_graph]
    intro x a b; rw [b, map_eq_zero_iff _ inj] at a; simp_all [funext_iff]
  have large {D} (z : 0 ≤ D) (o : Ordinary W D) : ddeg D + b ≤ height (J ⊓ ideal D) := by
    have := h.deg_le (W := W) (T := Sum.elim (fun _ => D) 0) (C := 0) (D := D) mor.bundle_graph₃ (by simpa) mor_fst mor_snd fun _ m => by simpa using! (Lin.Map.mem_graph.1 m).symm
    rw [show _ ⊓ Lin.Map.ker _ = ⊥ from bot_unique fun x m => eq_zero_of_graph x m.1 (by simpa using (mem_inf.1 m).2)] at this
    simp at this; linarith [size z]
  have small : height J ≤ b := by
    have := deg_mono (D := Sum.elim 0 fun _ => b • W.infty) (D' := fun _ => b • W.infty)
      (Sum.forall.2 ⟨fun _ => (zero_smul ℝ _).ge.trans (smul_infty_le pos.le), fun _ => le_rfl⟩) (num W (m ·)).graph
    have e := size le_rfl
    simp [mor.deg_eq, deg_const, ← Pi.zero_def] at this e; linarith
  have lies : Sheaf.Lies ∅ J := Class.map _ (lies_sheaf (Frame.on_scalar _ h.adm))
  have zero : ∃ᵐ v, image v J = ⊥ := fun n => by
    have hidden := hiddenPart_sup (I := J) (I' := J) ⟨∅, lies, Lies.mono lies (by simp)⟩
    have : locLen J =ᵐ[volume] 0 := n.mono fun v n => integral_eq_zero_of_ae <| .of_forall fun a => sub_eq_zero.2 <| (corank_le_tail ..).antisymm' <|
      (tail_le_share ..).trans (by simp [share, sheafCorank, full, (eq_bot_or_top (Places.on_image (v := v) lies)).resolve_left n])
    have l := large le_rfl .zero
    simp [sheafCorank, full, hid, integral_congr_ae this] at hidden l; linarith
  refine zero.mono fun v zero => ⟨fun u ⟨D, o, k⟩ => ?_, hasValue_zero_iff.2 (by simpa [J, mor.bundle_graph₃] using zero)⟩
  obtain ⟨D, o, z, l⟩ := o.exists_nonneg
  have : J ⊔ ideal D = ⊤ := le_top.eq_of_not_lt fun l => by
    have := height_lt l (by simp); rw [height_top] at this; linarith [height_sup_add_inf J (ideal D), height_ideal z, large z o]
  exact exists_value (k.mono (by simp) fun _ => l) z (by simpa [zero] using congrArg (image v ·) this)

open Finset Real in
theorem eventually_generic_place {P : L.Place → Prop} (ae : ∀ m b, EventuallyCoprime (τ := τ) m b → ∀ᵐ v, Remote W v → HasValue (val v) (num W (m ·)) 0 → P v)
    (s : Finset (ℝ × Mark)) (pos : 0 < ε) : ∀ᶠ x in atTop, ∃ v, P v ∧ Remote W v ∧ (∃ t > 0, Between W v t 2⁻¹) ∧
    ∀ ⦃α : Type⦄ [Finite α] (l : α → Site) (ξ : Site → ℝ) (m : α → Mark) ⦃K⦄, Neutral K → (∀ a, (ξ (l a), m a) ∈ s) →
      dist (meet l (fun a => finiteLine W ⌈exp (ξ (l a)) * x⌉₊ (m a)) K) (meet l (fun a => val v (line W (ξ (l a)) (m a))) (val v K)) ≤ Nat.card α * ε := by
  obtain ⟨η, η0, η1, small⟩ := ((eventually_lt_nhds one_pos).and (eventually_lt_nhds (div_pos pos (show 0 < 7 by simp)))).exists_gt
  obtain ⟨μ, β, β0, -, late⟩ := exists_moduli W s ⟨η0, η1⟩
  filter_upwards [late, eventually_gt_atTop 0] with x ⟨⟨b, large, giant⟩, ⟨t, t0, _, d⟩, cong⟩ x0
  obtain ⟨v, ⟨remote, zero⟩, p⟩ := ((giant.frequently_place (W := W) (β0.trans_le large)).and_eventually (ae _ _ giant)).exists
  refine ⟨v, p remote zero, remote, ⟨t, t0, remote.of_dvd zero giant.adm admissible_primeIntervalProduct giant.pos d⟩, fun α _ l ξ m K k mem => ?_⟩
  choose M _ scale dvd using fun j => exists_width τ (exp_pos (ξ j))
  have n0 j : 0 < ⌈exp (ξ j) * x⌉₊ := by positivity
  let F j := anyFrame W (M j)
  let B j := packed (packing (F j) (dvd j _ (n0 j)))
  have const : Neutral (Sheaf.box fun a => leg (l a) (B (l a) (m a))) :=
    box_mem fun _ => (along_mem (N := constants L)).2 (Class.HasMap.preimage (neutral_packing ..) (Class.bot _))
  rw [← Alike.meet_eq (fun j => alike_finiteLine (F j) (n0 j) (dvd j _ (n0 j))), meet, ← (val v).rk_eq, val_inf v const ((along_mem (N := constants L)).2 k)]
  have e := meet_point (l := l) (A := fun a => B (l a) (m a)) (K := K) (point v)
  simp only [point_apply] at e; rw [← e]
  refine Alike.lines (A := fun j m => val v (B j m)) (B := fun j m => val v (line W (ξ j) m)) l m (fun j => ?_) _
  obtain _ | ⟨⟨a, e⟩⟩ := isEmpty_or_nonempty {a // l a = j}
  · exact .of_dist isEmptyElim
  obtain ⟨big, cong⟩ := cong (ξ j) (mem_image.2 ⟨_, mem a, by rw [e]⟩)
  exact (alike_value W (F j) _ (scale j) _ η0.le big remote (cong (F j) (scale j) (dvd j _ (n0 j)) (fun a : {a // l a = j} => m a) fun ⟨a, e⟩ => e ▸ mem a) zero).mono (by linarith)

end GaussianVarieties.Pascal
