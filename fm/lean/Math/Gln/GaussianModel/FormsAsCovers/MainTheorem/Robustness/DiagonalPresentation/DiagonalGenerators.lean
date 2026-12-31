import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.IdealLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.GenericBasis

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000
open Gens (all)

variable {ι : Type} [Fintype ι] {U A : Set (Label n)} {θ η ρ ε : ℝ}
local notation "Sec" => Graded.sec (sections M.X.Lim)
local notation "𝕐" => M.X.geometry.toSpace

theorem exists_finset {Λ W ι : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] (G : Gauge Λ) {X : ι → Submodule Λ W} {U r} (fin : G U ⊥ ≠ ∞) (lt : G U (⨆ i, X i) < r) :
    ∃ s : Finset ι, G U (⨆ i : s, X i) < r := by
  have mono : Monotone fun s : Finset ι => ⨆ i ∈ s, X i := fun s t (l : s ⊆ t) => biSup_mono fun _ m => l m
  rw [iSup_eq_iSup_finset, G.iSup_right mono.directed_le (i := ∅) (by simpa), iInf_lt_iff] at lt
  exact lt.imp fun _ => lt_of_eq_of_lt (congrArg _ iSup_subtype)

theorem siegel {S : Square L n} (h : S.Solves) {x : S.R} {𝔟 D} {a b r : ℝ} (pa : 0 < a) (pb : 0 < b) (pr : 0 ≤ r)
    (lt : S.G (S.im x (a, b)) (S.space₂.ideal S.Γ 𝔟 D) < .ofReal (r * (S.vol * (a * b) ^ S.d))) :
    ∃ τ ∈ S.sec (a, b), 1 - r ≤ ‖τ‖ ∧ ∀ E, ∀ ξ ∈ S.Γ E, (x * τ) • ξ ∈ S.space₂.ideal S.Γ 𝔟 (D + E) := by
  obtain ⟨s, lt⟩ := exists_finset S.G (X := fun p : 𝔟 => S.im p.1.2 (D - p.1.1)) (U := S.im x (a, b))
    (ne_top_of_le_ne_top (S.finite (a, b)) ((S.G.anti_right (by simp)).trans (S.G.map_le (S.act x) _ ⊥))) (lt_of_eq_of_lt (congrArg _ iSup_subtype) lt)
  obtain ⟨τ, m, large, c, mc, e⟩ := h.solve (ι := s) (g := fun p : s => p.1.1.2) (D := fun p : s => D - p.1.1.1) (x := x) pa pb pr lt.le
  refine ⟨τ, m, large, fun E ξ m => ?_⟩
  simp only [e, Finset.sum_smul, mul_smul]
  exact sum_mem fun p _ => S.space₂.smul_mem_ideal p.1.2 (add_sub_right_comm D E _ ▸ S.smul_mem (mc p) m)

variable (Q mem) in
theorem exists_amplified {j : ℕ} {E : Fin (j + 1) → Fin (j + 1) → M.X.Lim} (units : Hall.IsUnits E) (const : E 0 0 ∈ consts M.X.Lim) {D} (pos : 0 ≤ D) (τ : (𝕊).R) :
    ∃ k ∈ (𝕊).sec 0, ∃ c ∈ (𝕊).sec D, ‖c‖ ≤ (j + 1) * (1 - ‖τ‖) ∧ IsUnit (∑ i, (𝕊).snd (E i 0) * (τ * k) * (𝕊).snd (E 0 i) + c) := by
  have key {R K : Type} [CField R] [OpField K] (κ : K →ₒ R) (onto : ∀ c ∈ consts R, c ∈ Set.range κ) {E : Fin (j + 1) → Fin (j + 1) → R} (units : Hall.IsUnits E) (const : E 0 0 ∈ consts R)
      {θ : R} (unit : IsUnit θ) (τ : R) : ∃ k c, ‖θ * κ c‖ ≤ (j + 1) * (1 - ‖τ‖) ∧ IsUnit (∑ i, E i 0 * (τ * κ k) * E 0 i + θ * κ c) := by
    let _ : Sections R := ⟨fun _ => ⊤, fun _ => trivial, fun _ _ => trivial⟩
    obtain ⟨θ, rfl⟩ := unit
    obtain ⟨k, large⟩ := exists_amplify κ onto units const τ
    obtain ⟨c, m, small, unit⟩ := exists_complete (θ⁻¹.1 * amplify E 0 (τ * κ k))
    obtain ⟨c, rfl⟩ := onto c m
    exact ⟨k, c, by grw [Laurent.rank_mul_le_right, small, rank_unit_mul θ⁻¹.isUnit, large]; simp, by simpa [mul_add, amplify] using θ.isUnit.mul unit⟩
  have d := IsDenom.theta (S := 𝕊) pos
  let _ := (True.Polarised.sections Q.polarised).toCField
  obtain ⟨k, c, h⟩ := key (R := Q.polarised.Lim) (Variety.emb (UltraPower 𝕂 late) (UltraPower Q.F late)) (fun _ => id) (map_units units (UltraPower.map late Q.x).toRingHom) (by
    obtain ⟨c, e⟩ := const; obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
    exact ⟨.mk late c, (Variety.emb_mk _).trans (.symm ((congrArg _ (e.symm.trans (Variety.emb_mk _))).trans ((UltraPower.map_mk ..).trans
      (congrArg _ (funext fun _ => Q.isSquare.x_emb _)))))⟩) (isUnit_denom d) τ
  have zero (c) : Variety.emb (UltraPower 𝕂 late) (UltraPower Q.F late) c ∈ (𝕊).sec 0 := ⟨map_zero HodgeSquare.deg ▸ (Q.const_mem c).1, (Q.const_mem c).2⟩
  exact ⟨_, zero k, _, (congrArg (_ ∈ (𝕊).sec ·) (add_zero D)).mp ((𝕊).mul_mem d.1 (zero c)), h⟩

theorem excess_le_excess_range_add_excess_deep {S : Square L n} {R : Type} [OpField R] (φ : R →+* S.R) (h : S.Solves) {j : ℕ} {E : Fin (j + 1) → Fin (j + 1) → R} {f : Fin (j + 1) → R} {Z : Set R} {a b : ℝ} {F}
    (units : Hall.IsUnits E) (const : ∀ a b, φ (E a b) ∈ S.sec 0 ∧ ∀ z ∈ Z, Commute z (E a b)) (scalar : ∀ i x, Commute (φ (f i)) x) (pa : 0 < a) (pb : 0 < b) (pη : 0 < η)
    (amp : ∀ τ, ∃ k ∈ S.sec 0, ∃ c ∈ S.sec (a, b), ‖c‖ ≤ (j + 1) * (1 - ‖τ‖) ∧ IsUnit (∑ i, φ (E i 0) * (τ * k) * φ (E 0 i) + c))
    (lt : S.space₂.excess {(F, φ (∑ i, E i 0 * f i))} (.at F (φ '' Z) ∪ deep S A θ) (F + (a, b)) < .ofReal (η / (j + 1) * (S.vol * (a * b) ^ S.d))) :
    ∃ u ∈ S.sec (a, b), ∃ c ∈ S.sec (a, b), IsUnit u ∧ ‖c‖ ≤ η ∧ ∀ D, S.G (S.im u D) (S.space₂.ideal S.Γ (.at F (φ '' Z) ∪ deep S A θ) ((a, b) + D)) ≤
      S.space₂.excess {(0, 1)} (.range fun i => (F, φ (f i))) D + S.space₂.excess {((a, b), c)} (deep S A θ) ((a, b) + D) := by
  rw [Space₂.excess, ideal_single, add_sub_cancel_left] at lt
  obtain ⟨τ, mτ, large, sub⟩ := siegel h pa pb (by positivity) lt
  obtain ⟨k, mk, c, mc, small, unit⟩ := amp τ
  refine ⟨_, add_mem (sum_mem fun i _ => by simpa using S.mul_mem (S.mul_mem (const i 0).1 (S.mul_mem mτ mk)) (const 0 i).1) mc, c, mc, unit,
    by grw [small, ← large, sub_sub_cancel, mul_div_cancel₀ _ (by positivity)], fun D => ?_⟩
  refine (S.G.mono_left (show _ ≤ S.im (∑ i, φ (E i 0) * (τ * k) * φ (E 0 i)) D ⊔ S.im c D by
    rintro _ ⟨ξ, m, rfl⟩; exact Set.mem_of_eq_of_mem (add_smul ..) (Submodule.add_mem_sup ⟨ξ, m, rfl⟩ ⟨ξ, m, rfl⟩))).trans ((S.G.sup_left ..).trans_le (add_le_add ?_ ?_))
  swap; · exact S.G.mono (by rw [ideal_single, add_sub_cancel_left]; rfl) (le_sup_of_le_right (S.space₂.ideal_mono Set.subset_union_right))
  rw [Space₂.excess, ideal_one]
  refine (S.G.anti_right (Submodule.map_le_iff_le_comap.2 (S.space₂.ideal_le_iff.2 (Set.forall_mem_range.2 fun l ξ m => ?_)))).trans (S.G.map_le ..)
  refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem Finset.sum_smul (Submodule.sum_mem _ fun i _ => ?_))
  have st (D) : S.space₂.ideal S.Γ (.at F (φ '' Z) ∪ deep S A θ) D ≤ (S.space₂.ideal S.Γ (.at F (φ '' Z) ∪ deep S A θ) D).comap (S.act (φ (E i l))) := S.space₂.ideal_le_iff.2 <| by
    rintro p (⟨_, ⟨z, mz, rfl⟩, rfl⟩ | mp) ξ m
    · exact Submodule.mem_comap.2 <| Set.mem_of_eq_of_mem ((smul_smul ..).trans ((congrArg (· • ξ) (((const i l).2 z mz).map φ).symm).trans (mul_smul ..))) <|
        S.space₂.smul_mem_ideal (𝔞 := .at F (φ '' Z) ∪ deep S A θ) (X := S.Γ) (D := D) (.inl ⟨_, ⟨z, mz, rfl⟩, rfl⟩) (zero_add (D - F) ▸ S.smul_mem (const i l).1 m)
    · simpa [smul_smul] using S.space₂.smul_mem_ideal (𝔞 := .at F (φ '' Z) ∪ deep S A θ) (p := (p.1, _))
        (.inr ⟨zero_add p.1 ▸ S.mul_mem (const i l).1 mp.1, mp.2.mul_left (S.poly_mem (const i l).1)⟩) m
  have := st _ (sub _ _ (S.smul_mem (S.mul_mem mk (const 0 i).1) m))
  rw [show F + (a, b) + (0 + 0 + (D - F)) = (a, b) + D by abel] at this
  refine Set.mem_of_eq_of_mem ?_ (Submodule.mem_comap.1 this)
  have e : E i l * ∑ i, E i 0 * f i = E i 0 * f l := by simp [Finset.mul_sum, ← mul_assoc, units.mul]
  simp only [DistribSMul.toLinearMap_apply, smul_smul, ← mul_assoc, ← map_mul, e]
  rw [map_mul, ← (scalar l _).eq, ← (scalar l _).eq]; simp only [mul_assoc]

variable (Q mem) in
theorem exists_excess_snd {τ : ℚ} (pτ : 0 ≤ τ) : ∃ K > (0 : ℝ), ∀ {ι : Type} {f : ι → M.X.Lim} {w t : ℚ} (T : ℚ), (∀ i, f i ∈ Sec w ∧ IsScalar (f i)) → t ≤ τ →
    .ofReal K * (𝕊).space₂.excess {(0, 1)} (.range fun i => ((0, w), (𝕊).snd (f i))) (t, T) ≤ (𝕐).G ((𝕐).Γ T) (Layer.idealInDegree 𝕐 (.range fun i => (w, f i)) T) := by
  obtain ⟨ν, pν, small⟩ := exists_pos_mul_lt one_pos ((τ : ℝ) ^ (2 * frank n - 2))
  obtain ⟨Φ, h⟩ := exists_direct (Q := Q) (mem := mem) true pν pτ (mul_comm ν _ ▸ small) (Set.empty_subset _) Set.countable_empty
  refine ⟨_, div_pos pν M.X.tower.v_pos, fun {ι f w t} T m l => ?_⟩
  have mf (i) := Graded.subset_closure (F := ∅ ∪ onto Q mem false (sections M.X.Lim).all) (.inr ⟨(w, f i), (m i).1, rfl⟩)
  have := Layer.excess_idealInDegree_image h l (A := {(0, 1)}) (B := .range fun i => ((0, w), (𝕊).snd (f i))) (by rintro _ rfl; exact (Graded.closure _).one_mem) (Set.range_subset_iff.2 mf) T
  refine le_trans (le_of_eq (congrArg _ (by congr 1 <;> simp [Layer.gens, ← Set.range_comp', Layer.deg, Prod.ext_iff]))) (this.ge.trans (le_trans ((𝕐).G.mono ?_ ?_) ((𝕐).G.map_le ((𝕐).act (Φ (t, 0) (t, 0) 1)) ..)))
  · simp [Layer.idealInDegree, Layer.img]; rfl
  simp only [Layer.idealInDegree, Layer.img, iSup_image, iSup_range, Submodule.map_iSup]
  refine iSup_mono fun i => ?_
  rw [show Φ _ _ ((𝕊).snd (f i)) = _ from h.other (a := both true t 0 - (0, w)) (b := both true t 0) (by rw [sub_sub_cancel]; exact mf i) (by exact sub_zero t), (m i).2.ev_eq, ((m i).2.commute _).eq,
    h.shift (a := both true t 0 - (0, w)) (b := both true t 0 - (0, w)) (a' := (t, 0)) (b' := (t, 0)) (by rw [sub_self]; exact Graded.one_mem _) (by rw [sub_self]; exact Graded.one_mem _) (by exact sub_zero t) (by exact sub_zero t)]
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨ξ, m, mul_smul ..⟩

variable (Q mem) in
def coeff : M.X.Lim →+* (𝕊).R := (show M.X.Lim →+* (𝕊).R from (𝕊).snd.toRingHom).comp (od.comp (ev.comp ev))

variable (Q mem A θ) in
theorem exists_finset_generators_le_add_excess {b e τ : ℚ} (pe : 0 < e) (lt : e < b) (pτ : 0 ≤ τ) (pη : 0 < η) {Δ} (pΔ : 0 < Δ) : ∃ Z : Finset M.X.Lim, (∀ s ∈ Z, s ∈ Sec (b - e)) ∧
    .ofReal (η * (𝕊).vol * (b / 2) ^ (𝕊).d / M.X.tower.v) * (𝕐).G (⨆ s ∈ Z, (𝕐).im (ev (od (ev (ev s)))) (2 * e : ℚ)) ⊥ ≤ (𝕊).space₂.excess {(0, 1)} (deep 𝕊 A θ) (b, b) ∧
    ∃ u ∈ (𝕊).sec (b, e), ∃ c ∈ (𝕊).sec (b, e), IsUnit u ∧ ‖c‖ ≤ η ∧ ∀ t ≤ τ, (𝕊).G ((𝕊).im u ((t - b : ℚ), (b - e + e : ℚ)))
      ((𝕊).space₂.ideal (𝕊).Γ (.at (0, (b - e : ℚ)) (coeff Q mem '' Z) ∪ deep 𝕊 A θ) (t, b + e)) ≤ Δ + (𝕊).space₂.excess {(((b : ℝ), (e : ℝ)), c)} (deep 𝕊 A θ) (t, b + e) := by
  classical
  have pb := pe.trans lt; have pv := M.X.tower.v_pos; have pV := (𝕊).vol_pos
  obtain ⟨K, pK, bound⟩ := exists_excess_snd Q mem pτ
  obtain ⟨ι, _, u, mu, fills⟩ := Layer.exists_scalars (M := M) (sub_pos.2 lt) pe (ENNReal.mul_pos (ENNReal.ofReal_pos.2 pK).ne' pΔ.ne')
  obtain ⟨j, f, mf, fill⟩ : ∃ j, ∃ f : Fin (j + 1) → M.X.Lim, (∀ i, f i ∈ Sec (b - e) ∧ IsScalar (f i)) ∧
      (𝕐).G ((𝕐).Γ (b - e + e : ℚ)) (Layer.idealInDegree 𝕐 (.range fun i => (b - e, f i)) (b - e + e)) ≤ .ofReal K * Δ :=
    ⟨_, fun i => Diagonal.mono M ((b - e) • Fin.cons (α := fun _ => V) (γ 0) (u ∘ (Fintype.equivFin ι).symm) i),
      fun i => ⟨Layer.mono_sec (sub_pos.2 lt).le (i.cases (mem 0) fun _ => mu _), isScalar_mono _⟩, le_trans ((𝕐).G.anti_right (biSup_mono (by
        rintro _ ⟨i, rfl⟩; exact ⟨(Fintype.equivFin ι i).succ, by simp⟩))) (fills.self_of_nhds _ ⟨(sub_pos.2 lt).le, le_rfl⟩ 0 (by simp) 1 fun _ => ⟨(sections _).one_mem, by simp⟩)⟩
  have sec {s} (m : s ∈ Sec (b - e)) : coeff Q mem s ∈ (𝕊).sec (0, (b - e : ℚ)) := (Q.mem_sec₁ mem (Image.move_mem odd (Image.move_mem even (Image.move_mem even m)))).2
  let rest (Z : Finset M.X.Lim) := (𝕊).space₂.excess {(0, 1)} (.at (0, (b - e : ℚ)) (coeff Q mem '' Z) ∪ deep 𝕊 A θ) (b, b)
  let gain := ENNReal.ofReal (η / (j + 1) * ((𝕊).vol * (b * e) ^ (𝕊).d))
  by_contra bad
  suffices ∀ N : ℕ, ∃ Z : Finset M.X.Lim, (∀ s ∈ Z, s ∈ Sec (b - e)) ∧ .ofReal (η * (𝕊).vol * (b / 2) ^ (𝕊).d / M.X.tower.v) * (𝕐).G (⨆ s ∈ Z, (𝕐).im (ev (od (ev (ev s)))) (2 * e : ℚ)) ⊥ ≤ N * gain ∧
      N * gain + rest Z ≤ (𝕊).space₂.excess {(0, 1)} (deep 𝕊 A θ) (b, b) by
    obtain ⟨N, large⟩ := ENNReal.exists_nat_mul_gt (a := gain) (ENNReal.ofReal_pos.2 (by positivity)).ne' (excess_ne_top (𝕊).space₂ (𝔞 := {(0, 1)}) (Set.singleton_subset_iff.2 (𝕊).one_mem) (deep 𝕊 A θ) (b, b))
    exact (this N).elim fun _ h => large.not_ge (le_self_add.trans h.2.2)
  refine Nat.rec ⟨∅, by simp, by simp, by simp [rest, Gens.at]⟩ fun N ⟨Z, mZ, cost, total⟩ => ?_
  obtain ⟨E, units, const⟩ := Models.exists_units (cst M) (Fin (j + 1)) Z Z.finite_toSet
  replace const (a b) := (const a b).imp_left fun ⟨_, e⟩ => (e ▸ cst_const _ : _ ∈ consts M.X.Lim)
  have moved (a b) := (Layer.moveConsts odd (Layer.moveConsts even (Layer.moveConsts even ⟨_, (const a b).1⟩))).2
  have same (i) : od (ev (ev (f i))) = f i := by simp only [(mf i).2.ev_eq, (mf i).2.odd_eq_self]
  obtain small | large := lt_or_ge ((𝕊).space₂.excess {(((0 : ℝ), ((b - e : ℚ) : ℝ)), coeff Q mem (∑ i, E i 0 * f i))} (.at (0, (b - e : ℚ)) (coeff Q mem '' Z) ∪ deep 𝕊 A θ) (b, b)) gain
  · obtain ⟨u, mu, c, mc, unit, rank, near⟩ := excess_le_excess_range_add_excess_deep (A := A) (θ := θ) (F := (0, (b - e : ℚ))) (f := f) (Z := Z) (coeff Q mem) (models Q mem).solves units
      (fun a b => ⟨(Q.mem_sec₁ mem (Blur.const_mem (moved a b))).2, (const a b).2⟩) (fun i => (((same i).symm ▸ (mf i).2 : IsScalar (od (ev (ev (f i))))).map (𝕊).snd).commute)
      (Rat.cast_pos.2 pb) (Rat.cast_pos.2 pe) pη (exists_amplified Q mem (map_units units (od.comp (ev.comp ev))) (moved 0 0) ⟨(Rat.cast_pos.2 pb).le, (Rat.cast_pos.2 pe).le⟩)
      (lt_of_eq_of_lt (congrArg _ (by simp)) small)
    refine (bad ⟨Z, mZ, cost.trans (le_self_add.trans total), u, mu, c, mc, unit, rank, fun t l => ?_⟩).elim
    rw [show ((t : ℝ), (b + e : ℝ)) = ((b : ℝ), (e : ℝ)) + (((t - b : ℚ) : ℝ), ((b - e + e : ℚ) : ℝ)) by ext <;> simp; ring]
    refine (near _).trans (add_le_add_left ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 pK).ne' (by simp)).1 (le_trans ?_ ((bound (t := t - b) _ mf (by linarith)).trans fill))) _)
    simp only [show ∀ i, coeff Q mem (f i) = _ from fun i => congrArg (𝕊).snd (same i), le_rfl]
  refine ⟨insert (∑ i, E i 0 * f i) Z, (Finset.forall_mem_insert ..).2 ⟨sum_mem fun i _ => const_mul_mem (const ..).1 (mf i).1, mZ⟩, ?_, le_trans ?_ total⟩ <;> rw [Nat.cast_succ, add_one_mul]
  · rw [Finset.iSup_insert, sup_comm, Gauge.sup_left, mul_add]
    refine add_le_add cost ((mul_le_mul_right (le_trans ((𝕐).G.mono ?_ (by simp)) ((𝕐).G.map_le ((𝕐).act (ev (od (ev (ev (∑ i, E i 0 * f i)))))) ((𝕐).im (ev (od (ev (ev (E 0 0))))) (2 * e : ℚ)) ⊥)) _).trans_eq ?_)
    · rintro _ ⟨ξ, m, rfl⟩
      refine ⟨_, ⟨ξ, m, rfl⟩, (smul_smul ..).trans (congrArg (· • ξ) ?_)⟩
      simp only [← map_mul, Finset.sum_mul, fun i => ((mf i).2.commute (E 0 0)).right_comm, units.mul, ↓reduceIte]
    rw [← ENNReal.ofReal_toReal (a := (𝕐).G ((𝕐).im (ev (od (ev (ev (E 0 0))))) (2 * e : ℚ)) ⊥) ((𝕐).ne_top ((𝕐).im_le (Image.move_mem even (Blur.const_mem (moved 0 0))) _)), ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg _ ((congrArg _ ((M.X.geometry.len_const (Layer.moveConsts even ⟨_, moved 0 0⟩).2 _).trans
      (congrArg₂ _ (norm_unit (map_units units (ev.comp (od.comp (ev.comp ev)))) 0) (M.X.len_eq _)))).trans ?_)
    simp [Tower.len, pe.le, mul_pow, div_pow, show (𝕊).d = 2 * frank n - 2 from rfl]; field_simp
  grw [add_assoc]; refine add_le_add le_rfl ((add_le_add large (le_of_eq ?_)).trans (excess_add _ (Set.singleton_subset_iff.2 (sec (sum_mem fun i _ => const_mul_mem (const ..).1 (mf i).1))) ..).le)
  simp only [rest, Gens.at, Finset.coe_insert, Set.image_insert_eq, Set.singleton_union, Set.insert_union]

end FormsAsCovers.Summit.Robustness.Slow
