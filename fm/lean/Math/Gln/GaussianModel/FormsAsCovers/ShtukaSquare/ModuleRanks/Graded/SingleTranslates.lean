import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.SubsequentialLimits

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety Steady Submodule
open FormsAsCovers.Blur.True (Polarised termwise termwise_const)
open scoped ENNReal NNReal

section
variable {R 𝔾 Ω ι κ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Geometry R} (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) {𝔞 𝔟 : Set (ℚ × R)}
  {A B C : Ω → Set (ℚ × R)} {T w : ℚ} {𝓦 : Set ℚ} {𝓣 : Finset ℚ} {r ε : ℝ≥0∞}

theorem directSumIdeal_eq [Finite Ω] [DecidableEq Ω] (Y : Space R) (φ : Ω → R → R) :
    directSumIdeal Y (fun ω => moved (φ ω) (A ω)) T = ⨆ k : Σ ω, A ω, (Y.Γ (T - k.2.1.1)).map (column _ _ (Pi.single k.1 (φ k.1 k.2.1.2))) := by
  simp only [directSumIdeal, generatedSubmodule_moved, ← iSup_map_single, iSup_sigma, Submodule.map_iSup, Space.im, Space.times, ← Submodule.map_comp]
  congr! 5 with ω; ext ξ ω'; by_cases e : ω' = ω <;> simp [e]

theorem idealInDegree_moved_mul (Y : Space R) (k : R) : idealInDegree Y (moved (k * ·) 𝔞) T = (idealInDegree Y 𝔞 T).map (Y.act k) := by
  rw [generatedSubmodule_moved, idealInDegree, iSup_subtype', Submodule.map_iSup]; exact iSup_congr fun _ => Y.times_mul ..

theorem len_iSup {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) (Z : κ → Submodule Λ V) (W) : G (⨆ k, Z k) W = ⨆ s : Finset κ, G (⨆ k : s, Z k) W := by
  classical
  rw [iSup_eq_iSup_finset Z, G.iSup_left (Monotone.directed_le (f := fun s : Finset κ => ⨆ k ∈ s, Z k) fun _ _ l => biSup_mono (f := Z) fun _ m => Finset.mem_of_subset l m)]
  exact iSup_congr fun _ => by rw [iSup_subtype']

include sym strong in
set_option maxHeartbeats 800000 in
theorem len_smul [Fintype Ω] (g : 𝔾) {f : κ → Ω → R} {v : κ → ℝ} (mem : ∀ k ω, f k ω ∈ sec R (v k)) (T : ℝ) :
    Y.G (⨆ k, (Y.Γ (T - v k)).map (column Y.Λ Y.Amb (g • f k))) ⊥ = Y.G (⨆ k, (Y.Γ (T - v k)).map (column Y.Λ Y.Amb (f k))) ⊥ := by
  classical
  obtain _ | ne := isEmpty_or_nonempty Ω
  · congr 1; exact Subsingleton.elim ..
  rw [len_iSup, len_iSup]; refine iSup_congr fun s => ?_
  obtain ⟨E, u, const, comm⟩ := exists_passing Ω (Set.countable_range fun x : s × Ω => f x.1 x.2)
  have secs (k) : ∑ ω, E ω ne.some * f k ω ∈ sec R (v k) := sum_mem fun _ _ => const_mul_mem (const ..) (mem ..)
  have fin {x : s → R} (m : ∀ k : s, x k ∈ sec R (v k)) : Y.G (⨆ k, Y.im (x k) (T - v k)) ⊥ ≠ ∞ := Y.ne_top (t := T) (iSup_le fun k => by simpa using Y.im_le (m k) (T - v k))
  rw [Image.len_pack Y.G u ne.some (f := fun k : s => f k) (fun k ω => comm (f k ω) ⟨(k, ω), rfl⟩) fun _ _ _ _ => Y.const_smul_mem (const ..),
    Image.len_pack Y.G u ne.some (f := fun k : s => g • f k) (fun k ω i j => sym.const g (const i j) ▸ (comm (f k ω) ⟨(k, ω), rfl⟩ i j).map (MulSemiringAction.toRingHom _ _ g))
      fun _ _ _ _ => Y.const_smul_mem (const ..)]
  refine congrArg _ ?_
  simpa only [Finset.smul_sum, smul_mul', sym.const g (const _ _)] using!
    (ENNReal.toReal_eq_toReal_iff' (fin fun k => sym.sec g (secs k)) (fin (secs ·))).1 (strong.len g T fun k : s => secs k)

include sym strong in
theorem excess_column_smul [Fintype Ω] (g : 𝔾) {f : κ → Ω → R} {v : κ → ℝ} {f' : ι → Ω → R} {v' : ι → ℝ} (mem : ∀ k ω, f k ω ∈ sec R (v k)) (mem' : ∀ k ω, f' k ω ∈ sec R (v' k)) (T : ℝ) :
    Y.G (⨆ k, (Y.Γ (T - v k)).map (column Y.Λ Y.Amb (g • f k))) (⨆ k, (Y.Γ (T - v' k)).map (column Y.Λ Y.Amb (g • f' k))) =
      Y.G (⨆ k, (Y.Γ (T - v k)).map (column Y.Λ Y.Amb (f k))) (⨆ k, (Y.Γ (T - v' k)).map (column Y.Λ Y.Amb (f' k))) := by
  have e := len_smul sym strong g (f := Sum.elim f' f) (v := Sum.elim v' v) (Sum.rec mem' mem) T
  simp only [iSup_sum, Sum.elim_inl, Sum.elim_inr, Y.G.sup_left, sup_bot_eq, len_smul sym strong g mem'] at e
  refine (ENNReal.add_right_inj (ne_top_of_le_ne_top (b := Y.G (.pi .univ fun _ : Ω => Y.Γ T) (.pi .univ fun _ => ⊥)) ?_ (Y.G.mono ?_ (by simp)))).1 e
  · rw [Y.G.pi]; exact ENNReal.sum_ne_top.2 fun _ _ => Y.finite _
  · exact iSup_le fun k => map_le_iff_le_comap.2 fun _ m ω _ => by simpa using Y.smul_mem (mem' k ω) m

include sym strong in
theorem excess_idealInDegree_smul (g : 𝔾) (a : ∀ p ∈ 𝔞, p.2 ∈ sec R p.1) (b : ∀ p ∈ 𝔟, p.2 ∈ sec R p.1) :
    Y.G (idealInDegree Y.toSpace (moved (g • ·) 𝔞) T) (idealInDegree Y.toSpace (moved (g • ·) 𝔟) T) = Y.G (idealInDegree Y.toSpace 𝔞 T) (idealInDegree Y.toSpace 𝔟 T) := by
  simp only [← Y.G.map_eq (f := (.pi fun _ => .id : Y.Amb →ₗ[Y.Λ] Unit → Y.Amb)) (fun _ _ e => congrFun e ()) (idealInDegree ..)]
  simp only [generatedSubmodule_moved]
  simp only [idealInDegree, iSup_subtype', Submodule.map_iSup, Space.im, Space.times, ← Submodule.map_comp]
  exact excess_column_smul sym strong g (f := fun (p : 𝔞) _ => p.1.2) (f' := fun (p : 𝔟) _ => p.1.2) (fun p _ => a p p.2) (fun p _ => b p p.2) T

include sym strong in
theorem Cert.smul [Fintype Ω] (h : Cert Y.toSpace A B C 𝓦 𝓣 r ε) (g : 𝔾) (mem : ∀ ω, ∀ p ∈ A ω ∪ B ω ∪ C ω, p.2 ∈ sec R p.1) :
    Cert Y.toSpace (moved (g • ·) <| A ·) (moved (g • ·) <| B ·) (moved (g • ·) <| C ·) 𝓦 𝓣 r ε := by
  classical
  obtain ⟨w, m, κ, _, u, card, mu, le⟩ := h
  refine ⟨w, m, κ, ‹_›, g • u, card, fun k ω => rspan_induction (DistribSMul.toAddMonoidHom R g) _ (fun p m s k => ?_) (mu k ω), fun T m => (le T m).trans' ?_⟩
  · simpa using mul_mem_rspan (𝔞 := moved (g • ·) (C ω)) ⟨p, m, rfl⟩ (sym.sec g k)
  have single (ω : Ω) (s : R) : g • (Pi.single ω s : Ω → R) = Pi.single ω (g • s) := (Pi.single_smul' ..).symm
  have secs {s : R} {t} (m : s ∈ sec R t) (ω ω' : Ω) : (Pi.single ω s : Ω → R) ω' ∈ sec R t := by by_cases e : ω' = ω <;> simp [e, m]
  have e (A : Ω → Set (ℚ × R)) := directSumIdeal_eq (A := A) (T := T) Y.toSpace fun _ => id
  simp only [moved, Prod.map_id, Set.image_id] at e
  have := excess_column_smul sym strong g (f := fun k : Σ ω, A ω => Pi.single k.1 k.2.1.2) (f' := Sum.elim u fun k : Σ ω, B ω => Pi.single k.1 k.2.1.2)
    (v' := Sum.elim (fun _ => w) (·.2.1.1)) (fun k => secs (mem _ _ (.inl (.inl k.2.2))) _)
    (Sum.rec (fun k ω => rspan_le (fun p m => mem ω p (.inr m)) (mu k ω)) fun k => secs (mem _ _ (.inl (.inr k.2.2))) _) T
  simp only [iSup_sum, Sum.elim_inl, Sum.elim_inr, single] at this
  rw [directSumIdeal_eq, directSumIdeal_eq, e, e]; exact this.le

include strong in
theorem exists_multiplier (ample : Y.Ample) (Z : Finset ι) {δ : ℚ} {ε : ℝ} (pδ : 0 < δ) (pε : 0 < ε) : ∃ (𝓢 : Finset ℚ) (η : ℝ≥0∞), 0 < η ∧
    ∀ (w : ℚ) (u : ι → R) (C : ι → Set (ℚ × R)), (∀ i, (C i).Finite) → (∀ i, ∀ t ∈ 𝓢, Y.G (Y.im (u i) t) (idealInDegree Y.toSpace (C i) (w + t)) ≤ η) →
      ∃ τ ∈ sec R δ, 1 - ε ≤ ‖τ‖ ∧ ∀ i ∈ Z, u i * τ ∈ rspan (C i) (w + δ) := by
  classical
  induction Z using Finset.induction generalizing δ ε with
  | empty =>
    obtain ⟨τ, m, u⟩ := ample.unit (t := δ) (by positivity)
    exact ⟨∅, 1, one_pos, fun _ _ _ _ _ => ⟨τ, m, by linarith [isUnit_iff_rank.1 u], by simp⟩⟩
  | insert i Z _ h =>
    obtain ⟨𝓢, η, pη, h⟩ := h (half_pos pδ) (half_pos pε)
    obtain ⟨v, pv, d, vol⟩ := ample.volume
    have pos : 0 < Y.len (Y.Γ (δ / 2 : ℚ)) := by rw [vol _ (by positivity)]; positivity
    refine ⟨insert δ 𝓢, η ⊓ .ofReal (ε / 2 * Y.len (Y.Γ (δ / 2 : ℚ))), lt_min pη (ENNReal.ofReal_pos.2 (by positivity)), fun w u C fin near => ?_⟩
    obtain ⟨τ, m, big, exact⟩ := h w u C fin fun i t m => (near i t (by simp [m])).trans inf_le_left
    have := (fin i).fintype
    obtain ⟨τ', m', big', b, mb, e⟩ := exists_factor strong (a := u i * τ) (f := fun p : C i => p.1.2) (t := fun p => (w + δ : ℚ) - p.1.1) pos (half_pos pε).le <|
      le_trans (Y.G.mono (by simpa using Y.im_mul_le (u i) m (δ / 2)) (by rw [idealInDegree, iSup_subtype'])) ((near i δ (by simp)).trans inf_le_right)
    refine ⟨τ * τ', by simpa using mul_mem_sec m m', by linarith [rank_sylvester τ τ'], Finset.forall_mem_insert .. |>.2 ⟨?_, fun j k => ?_⟩⟩ <;> rw [← mul_assoc]
    exacts [e ▸ sum_mem fun p _ => mul_mem_rspan p.2 (mb p), rspan_mul (exact j k) (by convert m' using 2; push_cast; ring)]

def Narrow (Y : Space R) (t δ : ℝ) (ζ : ℝ≥0∞) : Prop := ∀ τ ∈ sec R δ, 1 - δ ≤ ‖τ‖ → Y.G (Y.Γ (δ + t)) (Y.im τ t) ≤ ζ

theorem coker_le (Y : Space R) {τ : R} {δ : ℝ} (m : τ ∈ sec R δ) (t) : Y.G (Y.Γ (δ + t)) (Y.im τ t) ≤ .ofReal (Y.len (Y.Γ (δ + t)) - ‖τ‖ * Y.len (Y.Γ t)) := by
  rw [← ENNReal.ofReal_toReal (Y.ne_top le_rfl), Y.len_quot (Y.im_le m t)]; gcongr; exact Y.le_len_im m t

theorem cols_mul [Fintype κ] (Y : Space R) (u : κ → Ω → R) (τ : R) (t t') : Y.G (cols Y u t') (cols Y (u · · * τ) t) ≤ Fintype.card κ * Y.G (Y.Γ t') (Y.im τ t) := by
  refine (Y.G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => le_trans (Y.G.anti_right ?_) (Y.G.map_le (column _ _ (u k)) _ (Y.im τ t))).trans (by simp))
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; simpa only [mul_smul] using! mem_cols (u := (u · · * τ)) k m

end

variable {K Ω 𝔾 : Type} [OpField K] {d : ℕ} [NeZero d] (X : Polarised K Unit d)
set_option maxHeartbeats 1600000

theorem eventually_narrow (t : ℝ) {ζ : ℝ≥0∞} (p : 0 < ζ) : ∀ᶠ x : ℝ × ℝ in 𝓝 (t, 0), Narrow X.geometry.toSpace x.1 x.2 ζ := by
  have : Continuous fun t => X.geometry.len (X.geometry.Γ t) := by simp only [X.len_eq]; fun_prop
  filter_upwards [(ENNReal.continuous_ofReal.comp ((this.comp (continuous_snd.add continuous_fst)).sub
    ((continuous_const (y := 1).sub continuous_snd).mul (this.comp continuous_fst)))).tendsto (t, 0) |>.eventually_le_const (u := ζ) (by simpa)] with x h τ m big
  exact (coker_le _ m _).trans (le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left (mul_le_mul_of_nonneg_right big (X.geometry.len_nonneg _)) _)) h)

variable [Group 𝔾] [𝒜 : X.Acts 𝔾] [Fintype Ω]
local notation "Y" => X.geometry.toSpace

theorem jumps_directSumIdeal (g : Ω → ℕ → 𝔾) {A : Ω → Set (ℚ × X.Lim)} (fin : ∀ ω, (A ω).Finite ∧ ∀ p ∈ A ω, p.2 ∈ sec X.Lim p.1) (T) :
    Jumps X T (fun m => directSumIdeal Y (fun ω => moved (UltraPower.map late (𝒜.hom (g ω m))) (A ω)) T) fun j => directSumIdeal Y (fun ω => moved (g ω • ·) (moved (fastSubsequence j) (A ω))) T := by
  classical
  have := fun ω => (fin ω).1.fintype
  refine ⟨Σ ω, A ω, inferInstance, (·.2.1.1), fun k ω m => (Pi.single k.1 (UltraPower.map late (𝒜.hom (g k.1 m)) k.2.1.2) : Ω → X.Lim) ω, fun k ω m => ?_, fun m => directSumIdeal_eq .., ?_⟩
  · dsimp only; rw [Pi.single_apply]; split_ifs
    exacts [termwise_const (𝒜.hom _) _ ▸ (X.symmetric 𝔾).1.sec (fun _ => g k.1 m) ((fin _).2 _ k.2.2), zero_mem _]
  filter_upwards [eventually_all.2 fun k : Σ ω, A ω => jump_map (𝒜.hom <| g k.1 ·) fun _ => k.2.1.2, fastSubsequence_diag (0 : X.F)] with j a b
  simp only [moved, Set.image_image]
  refine (directSumIdeal_eq Y fun ω s => g ω • fastSubsequence j s).trans (iSup_congr fun k => ?_)
  congr 2; ext ω; by_cases e : ω = k.1
  · subst e; simp only [Pi.single_eq_same]; exact (a k).symm
  · simpa [e] using b.symm

theorem Cert.single {g : Ω → ℕ → 𝔾} {A B : Ω → Set (ℚ × X.Lim)} {w δ : ℚ} {𝓣 : Finset ℚ} {r ε ζ ε' : ℝ≥0∞}
    (h : Cert Y (fun ω => moved (g ω • ·) (A ω)) (fun ω => moved (g ω • ·) (B ω)) (fun ω => moved (g ω • ·) (A ω)) {w} 𝓣 r ε) (pw : 0 ≤ w) (pδ : 0 < δ)
    (narrow : ∀ T ∈ 𝓣, Narrow Y (T - (w + δ : ℚ)) δ ζ ∧ Narrow Y (T - (w + δ + δ : ℚ)) δ ζ) (pε : 0 < ε') :
    ∃ (𝓢 : Finset ℚ) (η : ℝ≥0∞), 0 < η ∧ ∀ (A' B' C' : Ω → Set (ℚ × X.Lim)) (a b : Ω → ℝ≥0∞),
      (∀ F ∈ [A, B, A', B', C'], ∀ ω, (F ω).Finite ∧ ∀ p ∈ F ω, p.2 ∈ sec X.Lim p.1) →
      (∀ ω, ∀ᶠ j in fast, ∃ k ∈ consts X.Lim, (∀ T ∈ 𝓣, X.geometry.G (idealInDegree Y (moved (fastSubsequence j) (A' ω)) T) (idealInDegree Y (moved (k * ·) (A ω ∪ B ω)) T) ≤ a ω) ∧
        (∀ T ∈ 𝓣, X.geometry.G (idealInDegree Y (moved (k * ·) (B ω)) T) (idealInDegree Y (moved (fastSubsequence j) (B' ω)) T) ≤ b ω) ∧
        ∀ T ∈ 𝓢, X.geometry.G (idealInDegree Y (moved (k * ·) (A ω)) T) (idealInDegree Y (moved (fastSubsequence j) (C' ω)) T) ≤ η) →
      ∀ᶠ m in late, let F (A : Ω → Set (ℚ × X.Lim)) (ω) := moved (UltraPower.map late (𝒜.hom (g ω m))) (A ω)
        Cert Y (F A') (F B') (F C') {w + δ + δ} 𝓣 r (∑ ω, a ω + (ε + (r * ζ + ∑ ω, b ω)) + ε' + r * ζ) := by
  classical
  obtain ⟨sym, strong⟩ := X.symmetric 𝔾
  obtain ⟨w', e, κ, _, u, card, mu, gen⟩ := h
  rw [Set.mem_singleton_iff] at e; subst w'
  obtain ⟨𝓢, η, pη, solve⟩ := exists_multiplier strong X.ample (.univ : Finset (κ × Ω)) pδ (Rat.cast_pos.2 pδ)
  refine ⟨𝓢.image (w + δ + ·), η / 2 / Fintype.card Ω, ENNReal.div_pos (ENNReal.half_pos pη.ne').ne' (by simp), fun A' B' C' a b fin near => ?_⟩
  simp only [List.forall_mem_cons] at fin
  obtain ⟨fa, fb, fa', fb', fc', -⟩ := fin
  obtain ⟨U, mU, lim⟩ := eventually_exists_jump_eq_mul X (u := fun x : κ × Ω => u x.1 x.2) pδ pw fun x => rspan_le (𝔞 := moved (g x.2 • ·) (A x.2))
    (Set.forall_mem_image.2 fun p m => sym.sec _ ((fa _).2 p m)) (mu x.1 x.2)
  choose k const near using fun ω => exists_constants X (α := 𝓣 ⊕ 𝓣 ⊕ 𝓢.image (w + δ + ·)) (A := Sum.elim (fun _ => (∅, A' ω)) (Sum.elim (fun _ => (B ω, ∅)) fun _ => (A ω, ∅)))
    (B := Sum.elim (fun _ => (A ω ∪ B ω, ∅)) (Sum.elim (fun _ => (∅, B' ω)) fun _ => (∅, C' ω))) (T := Sum.elim (·.1) (Sum.elim (·.1) (·.1)))
    (r := Sum.elim (fun _ => a ω) (Sum.elim (fun _ => b ω) fun _ => η / 2 / Fintype.card Ω)) (by simp [(fa ω).1, (fb ω).1, (fa' ω).1]) (by simp [(fa ω).1, (fb ω).1, (fb' ω).1, (fc' ω).1])
    (by simpa only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Subtype.forall, mixed, moved, Set.image_empty, Set.union_empty, Set.empty_union] using near ω)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Subtype.forall, mixed, moved, Set.image_empty, Set.union_empty, Set.empty_union] at near
  have columns (T) : Jumps X T (fun m => cols Y (fun i ω => k ω m * U (i, ω) m) (T - (w + δ : ℚ))) fun j => cols Y (fun i ω => jump j (k ω) * jump j (U (i, ω))) (T - (w + δ : ℚ)) :=
    ⟨κ, ‹_›, fun _ => w + δ, fun i ω m => k ω m * U (i, ω) m, fun _ _ _ => const_mul_mem (const _ _) (mU _ _), fun _ => rfl,
      (eventually_all.2 fun i => eventually_all.2 fun ω => jump_mul (k ω) (U (i, ω))).mono fun j e => by simp only [e]; rfl⟩
  have secs {A : Ω → Set (ℚ × X.Lim)} (f : ∀ ω, (A ω).Finite ∧ ∀ p ∈ A ω, p.2 ∈ sec X.Lim p.1) : ∀ᶠ j in fast, ∀ ω, ∀ p ∈ moved (fastSubsequence j) (A ω), p.2 ∈ sec X.Lim p.1 := by
    simp only [Set.forall_mem_image]
    exact eventually_all.2 fun ω => (f ω).1.eventually_all.2 fun p m => jump_mem X.tower (a := fun _ => p.1) fun _ => (f ω).2 p m
  have times {c} (m : c ∈ consts X.Lim) {𝔞 : Set (ℚ × X.Lim)} (h : ∀ p ∈ 𝔞, p.2 ∈ sec X.Lim p.1) : ∀ p ∈ moved (c * ·) 𝔞, p.2 ∈ sec X.Lim p.1 :=
    Set.forall_mem_image.2 fun p k => const_mul_mem m (h p k)
  have swap {c} (m : c ∈ consts X.Lim) (g : ℕ → 𝔾) (𝔞 T) : idealInDegree Y (moved (g • ·) (moved (c * ·) 𝔞)) T = (idealInDegree Y (moved (g • ·) 𝔞) T).map (X.geometry.act c) := by
    simp only [← idealInDegree_moved_mul, moved, Set.image_image, Prod.map, smul_mul', sym.const g m]
  let φ (j) : (Ω → X.geometry.Amb) →ₗ[X.geometry.Λ] Ω → X.geometry.Amb := .pi fun ω => X.geometry.act (jump j (k ω)) ∘ₗ .proj ω
  have pi (j) (Z : Ω → Submodule X.geometry.Λ X.geometry.Amb) : (Submodule.pi .univ Z).map (φ j) = .pi .univ fun ω => (Z ω).map (X.geometry.act (jump j (k ω))) :=
    SetLike.coe_injective (Set.piMap_image_univ_pi (fun ω => X.geometry.act (jump j (k ω))) (Z ·))
  have main (T) (mT : T ∈ 𝓣) := (jumps_directSumIdeal X g fa' T).eventually_le ((columns T).sup (jumps_directSumIdeal X g fb' T)) (r := ∑ ω, a ω + (ε + (r * ζ + ∑ ω, b ω))) (by
    filter_upwards [eventually_all.2 near, lim, secs fa', secs fb'] with j near ⟨τ, mτ, rank, e⟩ sa sb
    refine (X.geometry.G.triangle _ ((directSumIdeal Y (fun ω => moved (g ω • ·) (A ω ∪ B ω)) T).map (φ j)) _).trans <| add_le_add ?_ <|
      (X.geometry.G.triangle _ ((cols Y u (T - w) ⊔ directSumIdeal Y (fun ω => moved (g ω • ·) (B ω)) T).map (φ j)) _).trans <| add_le_add ((X.geometry.G.map_le ..).trans ?_) ?_
    · simp only [directSumIdeal, pi, Gauge.pi]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← swap (near ω).1, excess_idealInDegree_smul sym strong _ (sa ω) (times (near ω).1 fun p m => m.elim ((fa ω).2 p) ((fb ω).2 p))]; exact (near ω).2.1 T mT
    · refine (X.geometry.G.triangle ..).trans ((add_le_add (le_of_eq (b := 0) ?_) ((X.geometry.G.sup_le_add _ (directSumIdeal Y (fun ω => moved (g ω • ·) (B ω)) T) _).trans
        (add_le_add (gen T mT) (X.geometry.G.eq_zero le_sup_right).le))).trans (by simp))
      simp only [directSumIdeal, ← iSup_map_single, moved, Set.image_union, generatedSubmodule_union, Submodule.map_sup, iSup_sup_eq, Gauge.self]
    rw [Submodule.map_sup]
    refine (X.geometry.G.sup_sup ..).trans (add_le_add ?_ ?_)
    · simp only [e, ← mul_assoc]
      refine (X.geometry.G.mono_left (map_le_iff_le_comap.2 (cols_le fun i ξ m => ?_))).trans <| (cols_mul Y (fun i ω => jump j (k ω) * u i ω) τ _ (T - w)).trans <|
        mul_le_mul' card (by convert (narrow T mT).1 τ mτ (by rw [rank]; simpa using pδ.le) using 3; push_cast; ring)
      simpa only [mul_smul] using! mem_cols (u := fun i ω => jump j (k ω) * u i ω) i m
    · simp only [directSumIdeal, pi, Gauge.pi]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← swap (near ω).1, excess_idealInDegree_smul sym strong _ (times (near ω).1 (fb ω).2) (sb ω)]; exact (near ω).2.2.1 T mT) pε
  have inside (t) (mt : t ∈ 𝓢) := (columns (w + δ + t)).eventually_le (jumps_directSumIdeal X g fc' _) (r := η / 2) (by
    filter_upwards [eventually_all.2 near, lim, secs fc'] with j near ⟨τ, mτ, _, e⟩ sc
    refine (X.geometry.G.mono_left (X' := (directSumIdeal Y (fun ω => moved (g ω • ·) (A ω)) (w + δ + t)).map (φ j)) (cols_le fun i ξ m =>
      ⟨fun ω => (u i ω * τ) • ξ, fun ω _ => rspan_smul (rspan_mul (mu i ω) (by simpa using mτ)) m, by ext; simp only [e, mul_smul]; rfl⟩)).trans ?_
    simp only [directSumIdeal, pi, Gauge.pi]
    refine (Finset.sum_le_card_nsmul _ _ (η / 2 / Fintype.card Ω) fun ω _ => ?_).trans (by simpa using ENNReal.mul_div_le)
    rw [← swap (near ω).1, excess_idealInDegree_smul sym strong _ (times (near ω).1 (fa ω).2) (sc ω)]; exact (near ω).2.2.2 _ (Finset.mem_image_of_mem _ mt)) (ENNReal.half_pos pη.ne')
  filter_upwards [𝓣.eventually_all.2 main, 𝓢.eventually_all.2 inside] with m main inside
  obtain ⟨τ, mτ, big, exact⟩ := solve (w + δ) (fun x => k x.2 m * U x m) (fun x => moved (UltraPower.map late (𝒜.hom (g x.2 m))) (C' x.2)) (fun _ => (fc' _).1.image _) fun x t mt => by
      refine le_trans (X.geometry.G.mono ?_ ?_) ((X.geometry.G.map_le (.proj x.2) ..).trans ((inside t mt).trans (ENNReal.add_halves η).le))
      exacts [X.geometry.times_le.2 fun ξ k => ⟨_, mem_cols x.1 (by simpa using k), rfl⟩, Submodule.map_le_iff_le_comap.2 fun ξ k => k x.2 trivial]
  refine ⟨_, rfl, κ, ‹_›, fun i ω => k ω m * U (i, ω) m * τ, card, fun i ω => exact (i, ω) (by simp), fun T mT => (X.geometry.G.triangle ..).trans (add_le_add (main T mT) ?_)⟩
  refine (X.geometry.G.sup_sup ..).trans ?_
  rw [Gauge.self, add_zero]
  exact (cols_mul ..).trans (mul_le_mul' card (by convert (narrow T mT).2 τ mτ big using 3; push_cast; ring))

end FormsAsCovers.Blur.ModuleRanks.Layer
