import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Generic
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Ranks
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Torsion

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image
open QuaternionForms hiding red ulim len
open Grand.Variety (late ev od)
open scoped ENNReal

section
variable {R ι κ : Type} [Sections R] [Finite ι] [Finite κ] {Y : Space R} {w : ℝ}

theorem exists_sample (ample : Y.Ample) {f : ι → R} {a : ι → ℝ} (m : ∀ j, f j ∈ sec R (a j)) (l : ∀ j, a j ≤ w) :
    ∃ z ∈ sec R w, (∀ j, z ∣ f j) ∧ (∀ y, (∀ j, y ∣ f j) → y ∣ z) ∧ ∀ T, Y.im z (T - w) ≤ ⨆ j, Y.im (f j) (T - a j) := by
  let _ : Variety.Consts (QuaternionForms.Const R) R := ⟨Const.incl R⟩
  have : Variety.Serves (QuaternionForms.Const R) R := ⟨fun g T x c f =>
    let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T x c f; ⟨.mk θ m, Const.isUnit_coe.1 u, Const.lies_coe.1 l, e⟩⟩
  choose σ mσ unit using fun j => ample.unit (sub_nonneg.2 (l j))
  obtain ⟨z, mem, dvd⟩ := Variety.exists_sample (QuaternionForms.Const R) (Set.finite_range fun j => f j * σ j)
  have := Fintype.ofFinite ι
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
  have e (j) : c j • (f j * σ j) = f j * (σ j * (c j).unop) := mul_assoc ..
  simp only [e] at dvd
  refine ⟨_, sum_mem fun j _ => add_sub_cancel (a j) w ▸ mul_mem_sec (m j) (mul_const_mem (mσ j) (c j).unop.mem), fun j => (unit j).dvd_mul_right.1 (dvd _ ⟨j, rfl⟩),
    fun y h => Finset.dvd_sum fun j _ => (h j).mul_right _, fun T => Y.times_le.2 fun ξ k => ?_⟩
  rw [Finset.sum_smul]; refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
  exact sub_add_sub_cancel' w (a j) T ▸ Y.im_mul_le _ (mul_const_mem (mσ j) (c j).unop.mem) _ ⟨ξ, k, rfl⟩

theorem le_len_mul (p : R) {z : R} (t) : .ofReal (‖p * z‖ * Y.len (Y.Γ t)) ≤ Y.G (Y.im (p * z) t) ⊥ := by
  obtain ⟨c, m, l, u⟩ := exists_complete (p * z)
  obtain e | fin := eq_or_ne (Y.G (Y.im (p * z) t) ⊥) ∞
  · simp [e]
  have : Y.len (Y.im (p * z + c) t) ≤ Y.len (Y.im (p * z) t) + Y.len (Y.im c t) := ENNReal.toReal_le_add ((Y.G.mono_left (Y.times_le.2 fun ξ k =>
    add_smul (p * z) c ξ ▸ Submodule.add_mem_sup ⟨ξ, k, rfl⟩ ⟨ξ, k, rfl⟩)).trans (Y.G.sup_le_add ..)) fin (Y.ne_top (Y.im_le (const_mem m) t))
  rw [Y.len_const m, Y.len_times u] at this
  exact ENNReal.ofReal_le_of_le_toReal (show _ ≤ Y.len _ by nlinarith [Y.len_nonneg (Y.Γ t)])

theorem exists_ranks (ample : Y.Ample) {f : ι → R} {a : ι → ℝ} {g : κ → R} {c : κ → ℝ} (mf : ∀ j, f j ∈ sec R (a j)) (mg : ∀ j, g j ∈ sec R (c j)) : ∃ ρ ≥ 0, ∃ ρ' ≥ 0, ∀ T,
    Y.G ((⨆ j, Y.im (g j) (T - c j)) ⊔ ⨆ j, Y.im (f j) (T - a j)) ⊥ ≤ .ofReal ((ρ + ρ') * Y.len (Y.Γ T)) ∧
    (∀ b, (∀ j, c j + b ≤ T) → .ofReal (ρ * Y.len (Y.Γ b)) ≤ Y.G (⨆ j, Y.im (g j) (T - c j)) ⊥) ∧
    ∀ b, (∀ j, a j + b ≤ T) → .ofReal (ρ' * Y.len (Y.Γ b)) ≤ Y.G (⨆ j, Y.im (f j) (T - a j)) (⨆ j, Y.im (g j) (T - c j)) := by
  obtain ⟨y, -, dy, least, -⟩ := exists_sample ample mg (Finite.exists_le c).choose_spec
  obtain ⟨z, -, dz, least', -⟩ := exists_sample ample mf (Finite.exists_le a).choose_spec
  obtain ⟨q, reg⟩ := OpField.regular y
  obtain ⟨u, uy, uz, rank⟩ := Variety.exists_gcd y ((1 - y * q) * z)
  refine ⟨‖y‖, norm_nonneg _, ‖(1 - y * q) * z‖, norm_nonneg _, fun T => ⟨?_, fun b l => ?_, fun b l => ?_⟩⟩
  · have sub : (⨆ j, Y.im (g j) (T - c j)) ⊔ ⨆ j, Y.im (f j) (T - a j) ≤ Y.Γ T :=
      sup_le (iSup_le fun j => by simpa using Y.im_le (mg j) (T - c j)) (iSup_le fun j => by simpa using Y.im_le (mf j) (T - a j))
    have x : u ∣ z := by simpa [sub_mul, mul_assoc] using dvd_add (Dvd.intro _ uz) ((Dvd.intro _ uy).mul_right (q * z))
    have := Y.len_nonneg (Y.Γ T)
    grw [← rank, ← Y.len_le_rank sub (sup_le (iSup_le fun j => Y.im_le_of_dvd ((Dvd.intro _ uy).trans (dy j))) (iSup_le fun j => Y.im_le_of_dvd (x.trans (dz j))))]
    exact (ENNReal.ofReal_toReal (Y.ne_top sub)).ge
  · obtain ⟨s, -, d, -, le⟩ := exists_sample ample mg fun j => le_sub_iff_add_le.2 (l j)
    obtain ⟨k, rfl⟩ := least s d
    have := Y.len_nonneg (Y.Γ b)
    grw [rank_mul_le_left, ← one_mul s, le_len_mul]; exact Y.G.mono_left (by simpa using le T)
  · obtain ⟨s, -, d, -, le⟩ := exists_sample ample mf fun j => le_sub_iff_add_le.2 (l j)
    obtain ⟨k, rfl⟩ := least' s d
    have := Y.len_nonneg (Y.Γ b)
    grw [← mul_assoc, rank_mul_le_left, le_len_mul, Space.im, Y.times_mul]
    refine (Y.G.mono (Y.times_mono (by simpa using le T)) (Y.times_le.2 fun ξ m => ?_)).trans (Y.G.map_le (Y.act (1 - y * q)) ..)
    obtain ⟨η, -, rfl⟩ := iSup_le (fun j => Y.im_le_of_dvd (dy j)) m
    simp [← mul_smul, sub_mul, reg]

end

namespace Square
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {R ι κ : Type} [Sections R] [Finite ι] [Finite κ] {Y : Space R} {x : R →ₒ S.R} {v : ℝ}
  (image : HasImage S.whole Y x) (ample : Y.Ample) (pv : 0 ≤ v) (vol : ∀ t > 0, Y.len (Y.Γ t) = v * t ^ S.d)
include image ample pv vol

theorem exists_ranks {f : ι → S.R} {D : ι → ℝ × ℝ} {g : κ → S.R} {E : κ → ℝ × ℝ} (mf : ∀ j, f j ∈ S.sec (D j)) (mg : ∀ j, g j ∈ S.sec (E j)) (t : ℝ) {𝓓 : Set ℝ}
    (count : 𝓓.Countable) : ∃ ρ ρ' : ℝ, ∀ T ∈ 𝓓,
      (0 < T → (S.G (⨆ j, S.im (g j) ((t, T) - E j)) ⊥).toReal + (S.G (⨆ j, S.im (f j) ((t, T) - D j)) (⨆ j, S.im (g j) ((t, T) - E j))).toReal ≤ (ρ + ρ') * T ^ S.d) ∧
      (∀ b > 0, (∀ j, (E j).2 + b ≤ T) → ρ * b ^ S.d ≤ (S.G (⨆ j, S.im (g j) ((t, T) - E j)) ⊥).toReal) ∧
      ∀ b > 0, (∀ j, (D j).2 + b ≤ T) → ρ' * b ^ S.d ≤ (S.G (⨆ j, S.im (f j) ((t, T) - D j)) (⨆ j, S.im (g j) ((t, T) - E j))).toReal := by
  have sub {ι : Type} {f : ι → S.R} {D : ι → ℝ × ℝ} (m : ∀ j, f j ∈ S.sec (D j)) (T) : ⨆ j, S.im (f j) ((t, T) - D j) ≤ S.Γ (t, T) :=
    iSup_le fun j => by simpa using im_le (m j) ((t, T) - D j)
  obtain z | p := le_or_gt t 0
  · exact ⟨0, 0, fun T _ => by simp [bot_unique ((sub mf T).trans (image.empty T z).le), bot_unique ((sub mg T).trans (image.empty T z).le)]⟩
  obtain ⟨c, pc, h⟩ := image.image p
  let F := Sum.elim (fun j => (E j, g j)) fun j => (D j, f j)
  have mF : ∀ j, (F j).2 ∈ S.sec (F j).1 := Sum.forall.2 ⟨mg, mf⟩
  obtain ⟨Φ, h⟩ := h (insert 0 𝓓) (F '' {j | (F j).2 ≠ 0}) (count.insert 0) (Set.toFinite _).countable (Set.forall_mem_image.2 fun j ne => ⟨image.nonneg (mF j) ne, mF j⟩)
  obtain ⟨γ, eγ⟩ := Variety.exists_move_on TestsBoundedBy.even (Set.countable_range fun j => (F j).2)
  obtain ⟨s, onto⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun j => (F j).2)
  obtain ⟨θ, swap⟩ := image.swaps γ s
  have len {α : Type} [Finite α] (i : α → κ ⊕ ι) {T} (m : T ∈ 𝓓) : S.G (⨆ j, S.im (F (i j)).2 ((t, T) - (F (i j)).1)) ⊥ =
      .ofReal c * Y.G (⨆ j, Y.im (ev (Φ (F (i j)).1 (F (i j)).2)) (T - (F (i j)).1.2)) ⊥ := by
    have := h.len (Ω := Unit) (κ := {j // (F (i j)).2 ≠ 0}) (D := fun j => (F (i j)).1) (f := fun j _ => (F (i j)).2) (b := fun _ => 0) (s := fun _ => 1) (.inr m)
      (fun _ => .inl rfl) (fun j _ => ⟨_, j.2, rfl⟩) fun _ => const_mem (Subring.one_mem _)
    have col {R Λ V : Type} [Ring R] [Ring Λ] [AddCommGroup V] [Module R V] [Module Λ V] [SMulCommClass R Λ V] (G : Gauge Λ) (X : α → Submodule Λ V) (s : α → R)
        (z : ∀ j, (F (i j)).2 = 0 → s j = 0) :
        G (⨆ j : {j // (F (i j)).2 ≠ 0}, (X j).map (column Λ V fun _ : Unit => s j)) ⊥ = G (⨆ j, (X j).map (DistribSMul.toLinearMap Λ V (s j))) ⊥ := by
      rw [← G.map_eq (f := (LinearEquiv.funUnique Unit Λ V).1) (LinearEquiv.injective _), Submodule.map_bot, Submodule.map_iSup, iSup_subtype]
      refine congrArg (G · ⊥) (iSup_congr fun j => (em ((F (i j)).2 = 0)).elim (fun e => ?_) fun e => (iSup_pos e).trans (Submodule.map_comp ..).symm)
      exact (iSup_neg (not_not.2 e)).trans (bot_unique (by rintro _ ⟨_, -, rfl⟩; simp [z j e])).symm
    simp only [map_one, mul_one, sub_zero] at this
    refine .trans ?_ ((col S.G (fun j => S.Γ ((t, T) - (F (i j)).1)) (fun j => ev (F (i j)).2) fun j e => by rw [e, map_zero]).symm.trans (this.trans
      (congrArg _ (col Y.G (fun j => Y.Γ (T - (F (i j)).1.2)) (fun j => ev (Φ (F (i j)).1 (F (i j)).2)) (by simp +contextual [h.zero])))))
    have mem (c : consts R) (D) : S.im (x c) D ≤ S.Γ D := by simpa using im_le (D := 0) (image.snd_mem (const_mem c.2)) D
    have same (D) : S.im (x θ.1) D = S.Γ D := (mem ..).antisymm fun ξ m => ⟨_, mem θ⁻¹.1 D ⟨ξ, m, rfl⟩, by simp [← mul_smul, ← map_mul, ← Subring.coe_mul]⟩
    rw [← S.G.map_eq (f := S.act (x θ.1)) (((θ.isUnit.map (consts R).subtype).map x).smul_bijective (β := S.Amb)).1, Submodule.map_bot, Submodule.map_iSup]
    refine congrArg (S.G · ⊥) (iSup_congr fun j => ?_)
    obtain ⟨k, e : _ = (F (i j)).2⟩ := onto ⟨i j, rfl⟩
    rw [← im_mul, show ev (F (i j)).2 = γ • (F (i j)).2 from eγ _ ⟨_, rfl⟩, ← e, swap, im_mul, same]
  have mΦ (j) : ev (Φ (F j).1 (F j).2) ∈ Blur.sec R (F j).1.2 := (em ((F j).2 = 0)).elim (fun e => by simp [e, h.zero]) fun ne => by
    obtain ⟨γ, e : ev _ = _⟩ := exists_move_eq TestsBoundedBy.even (Φ (F j).1 (F j).2)
    obtain ⟨θ, m, u, -, swap⟩ := CField.swaps_const γ ∅ (fun _ => Φ (F j).1 (F j).2) Set.countable_empty nofun
    obtain ⟨θ', inv⟩ := (Const.isUnit_coe (c := .mk θ m) |>.1 u).exists_right_inv
    have := mul_const_mem (const_mul_mem m (h.mem (D := (F j).1) (f := (F j).2) ⟨j, ne, rfl⟩)) θ'.mem
    rwa [swap 0, mul_assoc, show θ * θ' = 1 from congrArg Const.val inv, mul_one, ← e] at this
  obtain ⟨ρ, pρ, ρ', pρ', bounds⟩ := Diagonal.exists_ranks ample (fun j => mΦ (.inr j)) fun j => mΦ (.inl j)
  refine ⟨c * ρ * v, c * ρ' * v, fun T m => ?_⟩
  obtain ⟨up, lo, lo'⟩ := bounds T
  have e₁ : S.G (⨆ j, S.im (g j) ((t, T) - E j)) ⊥ = _ := len .inl m
  have e₂ := len id m
  simp only [iSup_sum, id, Gauge.sup_left, sup_bot_eq] at e₂ up
  change S.G (⨆ j, S.im (g j) ((t, T) - E j)) ⊥ + S.G (⨆ j, S.im (f j) ((t, T) - D j)) (⨆ j, S.im (g j) ((t, T) - E j)) = _ at e₂
  refine ⟨fun q => ?_, fun b q l => (ENNReal.ofReal_le_iff_le_toReal (ne_top (sub mg T))).1 ?_, fun b q l => (ENNReal.ofReal_le_iff_le_toReal (ne_top (sub mf T))).1 ?_⟩
  · rw [← ENNReal.toReal_add (ne_top (sub mg T)) (ne_top (sub mf T))]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    grw [e₂, up, ← ENNReal.ofReal_mul pc.le, vol T q]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · grw [e₁, ← lo b l, ← ENNReal.ofReal_mul pc.le, vol b q]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [mul_add, ← e₁, ENNReal.add_right_inj (ne_top (sub mg T))] at e₂
    grw [e₂, ← lo' b l, ← ENNReal.ofReal_mul pc.le, vol b q]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem grows : S.Grows := fun {ι _ f D w b b'} t m l p q => by
  obtain ⟨ρ, ρ', h⟩ := exists_ranks image ample pv vol (f := Empty.elim) (D := 0) nofun m t (Set.toFinite {b, w + b'}).countable
  have x := (h b (by simp)).1 p
  have y := (h b (by simp)).2.2 b p nofun
  rw [iSup_of_empty (ι := Empty)] at x y
  exact ((div_le_iff₀ (by positivity)).2 (by linarith)).trans ((le_div_iff₀ (by positivity)).2 ((h _ (by simp)).2.1 b' q fun j => add_le_add (l j) le_rfl))

theorem IsGeneric.isLeast {N : Space₂ S.sec} (generic : S.IsGeneric N) : S.IsLeast N := fun 𝔞 𝔟 D b x y p l => by
  have mono (N : Space₂ S.sec) (𝔞 : Gens S.R) : Monotone fun s : Finset 𝔞 => N.ideal N.Γ (Subtype.val '' (s : Set 𝔞)) D := fun _ _ l => N.ideal_mono (Set.image_mono l)
  have sup (N : Space₂ S.sec) (𝔞 : Gens S.R) : N.ideal N.Γ 𝔞 D = ⨆ s : Finset 𝔞, N.ideal N.Γ (Subtype.val '' (s : Set 𝔞)) D := by
    simp only [Space₂.ideal, iSup_image, Finset.mem_coe]; exact iSup_subtype'.trans (iSup_eq_iSup_finset _)
  rw [Space₂.excess, Space₂.excess, sup N 𝔞, sup S.space₂ 𝔟, N.G.iSup_left (mono N 𝔞).directed_le, ENNReal.mul_iSup,
    S.G.iSup_right (i := ∅) (mono S.space₂ 𝔟).directed_le (ne_top (S.space₂.isSub_Γ.ideal_le x))]
  refine iSup_le fun s => le_iInf fun s' => ?_
  have a := Subtype.coe_image_subset 𝔞 s; have c := Subtype.coe_image_subset 𝔟 s'
  refine (mul_le_mul_right (N.G.anti_right (N.ideal_mono c)) _).trans (le_trans ?_ (S.G.mono_left (S.space₂.ideal_mono a)))
  obtain ⟨ρ, ρ', h⟩ := Square.exists_ranks image ample pv vol (fun j : s => x j.1.2) (fun j : s' => y j.1.2) D.1 ((Set.countable_range ((↑) : ℕ → ℝ)).insert D.2)
  have e {𝔞 : Gens S.R} (s : Finset 𝔞) (D) : ⨆ j : s, S.im j.1.1.2 (D - j.1.1.1) = S.whole.ideal S.Γ (Subtype.val '' (s : Set 𝔞)) D := by rw [Space₂.ideal, iSup_image]; exact iSup_subtype
  simp only [e] at h
  obtain ⟨w, le⟩ := Finite.exists_le fun j : s' => j.1.1.1.2
  have lim := tendsto_shift (f := fun b => ρ * b ^ S.d) (d := S.d)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun b p => (mul_div_cancel_right₀ _ (by positivity)).symm)) (-w)
  have rank := le_of_tendsto (b := ρ + ρ') ((lim.add (generic (a.trans x) (c.trans y) D)).comp tendsto_natCast_atTop_atTop) <|
    (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and (eventually_gt_atTop w))).mono fun k ⟨p, q⟩ => by
      obtain ⟨up, lo, -⟩ := h k (.inr ⟨k, rfl⟩)
      rw [Function.comp_apply, ← add_div, div_le_iff₀ (by positivity)]
      exact (add_le_add (lo _ (by linarith) fun j => by linarith [le j]) le_rfl).trans (up p)
  rw [← ENNReal.ofReal_toReal (N.len_ne_top (N.isSub_Γ.ideal_le (a.trans x))), ← ENNReal.ofReal_mul (by positivity), mul_comm]
  exact ENNReal.ofReal_le_of_le_toReal ((mul_le_mul_of_nonneg_right (le_of_add_le_add_left rank) (by positivity)).trans ((h _ (.inl rfl)).2.2 b p fun j => l _ j.1.2))

end Square
end FormsAsCovers.Blur.Diagonal
