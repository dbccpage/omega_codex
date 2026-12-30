import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Macaulay
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Presentation

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal NNReal
variable {R 𝔾 ℒ κ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Preorder ℒ] [Fintype κ] {X : Set (ℝ × R)} {C τ r r' r'' : ℝ} {a t T : ℚ} {e e' e'' f u₀ E₀ : R}
  {Y : Geometry R}

abbrev rowOf (w : κ → ℝ) (q : κ → R) : Set (ℝ × R) := .range fun k => (w k, q k)

theorem quo_mix {w : κ → ℝ} {q q' : κ → R} {E} (pair : IsPair E) (x : IsGens (rowOf w q)) (y : IsGens (rowOf w q')) (z : IsGens (rowOf w fun k => E 0 0 * q k + E 1 1 * q' k))
    (a : ∀ k, Passes E (q k)) (b : ∀ k, Passes E (q' k)) (T) :
    ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, N.quo (rowOf w q) T + N.quo (rowOf w q') T ≤ 2 * N.quo (rowOf w fun k => E 0 0 * q k + E 1 1 * q' k) T := by
  have key (i) {p} (x : IsGens (rowOf w p)) (a : ∀ k, Passes E (p k)) (eq : ∀ k, E i i * (E 0 0 * q k + E 1 1 * q' k) = E i i * p k) : ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _,
      N.quo (rowOf w p) T ≤ 2 * N.G (N.im (E i i) T T) (N.cl (rowOf w p) T) ∧ E i i ∈ N.𝓡.sec (T - T) ∧
        N.cl (rowOf w fun k => E 0 0 * q k + E 1 1 * q' k) T ≤ (N.cl (rowOf w p) T).comap (N.M.act T T (E i i)) := by
    have mem (i j) := const_mem (pair.const i j)
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => ThickModuleData.has (mem i j), eventually_all.2 fun j =>
      ThickModuleData.takes (a := T) (.of_commute x (mem j i) (Set.forall_mem_range.2 (a · j i |>.symm))) x x (add_zero _),
      ThickModuleData.takes (a := T) (.of_gens (mem i i) (Set.forall_mem_range.2 fun k => by rw [eq, ← a]; exact ideal_sections_mul (x.secs ⟨k, rfl⟩) (mem i i) (add_comm ..))) z x (add_zero _)]
      with N has keeps takes
    replace has (i j) : E i j ∈ N.𝓡.sec (T - T) := (has i j).mem
    refine ⟨(N.G.mono_left (X' := ⨆ j, (N.im (E i i) T T).map (N.M.act T T (E j i))) ?_).trans <| (N.G.iSup_le_sum ..).trans <|
      (Finset.sum_le_sum fun j _ => (N.G.map_left ..).trans_le (N.G.anti_right (keeps j))).trans (by simp), has i i, takes⟩
    rintro _ ⟨ξ, m, rfl⟩
    rw [← pair.sum, N.thick.map_sum _ fun j => has j j, LinearMap.sum_apply]
    exact sum_mem fun j _ => mem_iSup_of_mem j ⟨_, ⟨_, N.thick.top (has i j) ξ m, rfl⟩, by simp [N.thick.act_act (has ..) (has ..), pair.mul]⟩
  filter_upwards [key 0 x a (by simp [mul_add, pair.mul']), key 1 y b (by simp [mul_add, pair.mul'])] with N ⟨a, m, x⟩ ⟨b, n, y⟩
  grw [a, b, ← mul_add, ← N.G.prod]
  refine mul_le_mul_right ((N.G.map_le ((N.M.act T T (E 0 0)).prod (N.M.act T T (E 1 1))) _ _).trans'
    (N.G.mono ?_ (Submodule.map_le_iff_le_comap.2 fun _ m => by exact ⟨x m, y m⟩))) _
  rintro ⟨_, _⟩ ⟨⟨ξ, i, rfl⟩, η, j, rfl⟩
  exact ⟨_, add_mem (N.thick.mem_part m i) (N.thick.mem_part n j), by simp [N.thick.act_act m m, N.thick.act_act m n, N.thick.act_act n m, N.thick.act_act n n,
    pair.mul, N.thick.zero]⟩

variable (h : Nice 𝔾 Y C)
include h

theorem Nice.kleiman {w : κ → ℝ} {p : κ → R} {π} (gens : IsGens (rowOf w p)) (mπ : π ∈ sec R t) (pos : 0 < τ) (cuts : Cuts Y.toSpace e r) (idem : e * e = e)
    (onto : ∀ s ≥ C * τ, Y.Γ (t + s) ≤ cl Y.toSpace (insert ((t : ℝ), π) (rowOf w p)) (t + s)) (count : Y.G (Y.Γ (t + τ)) (Y.ideal (rowOf w p) (t + τ)) < Y.G (Y.im e τ) ⊥)
    {β : ThickModuleData Y.toSpace → ℝ≥0∞} (each : ∀ g : 𝔾, ∀ᶠ N in largeRingFilter _, β N ≤ N.quo (rowOf w (g • p)) (T + t)) :
    ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, (∀ g ∈ N.𝒢, C * τ ≤ T - g) → β N ≤ .ofReal r * N.quo ∅ T := by
  suffices ∀ (𝒢 : Finset ℚ) (n : ℕ), ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, (∀ g ∈ 𝒢, C * τ ≤ T - g) → N.𝒢 = 𝒢 → β N ≤ .ofReal r * N.quo ∅ T + N.m * 𝒢.card * .ofReal (1 / (n + 1)) by
    simp only [← eventually_countable_forall] at this
    exact this.mono fun N l k => by
      simpa using ge_of_tendsto' ((ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (.inr (by finiteness))).const_add _) (l _ · k rfl)
  refine fun 𝒢 n => eventually_imp_distrib_left.2 fun room => ?_
  have mem (i : Option κ) : i.elim π p ∈ sec R (i.elim t w) := i.rec mπ fun k => gens.mem _ ⟨k, rfl⟩
  have ideal (q : κ → R) (D) : Y.ideal (rowOf w q) D = ⨆ k, Y.im (q k) (D - w k) := by rw [ideal_eq, iSup_range]
  obtain ⟨q, mix, c, const, near⟩ := exists_mixture h.sym h.strong h.hom mem cuts.1 idem pos (S := 𝒢.image fun g : ℚ => (T - g : ℝ)) (by simpa)
    (ENNReal.toReal_strict_mono (Y.ne_top (Y.im_le (const_mem cuts.1) τ)) ((Y.G.mono (Y.im_le mπ τ) (ideal ..).le).trans_lt count)) (Nat.one_div_pos_of_nat (n := n))
  have good {q} (mix : Mixture 𝔾 (fun i : Option κ => i.elim π p) q) : IsGens (rowOf w (q ·)) := .range (mix.mem h.sym mem <| some ·) fun k => gens.rat _ ⟨k, rfl⟩
  have low : ∀ᶠ N in largeRingFilter _, β N ≤ N.quo (rowOf w (q ·)) (T + t) := by
    clear near; induction mix with
    | base g => exact each g
    | mix x y pair a b i j =>
      filter_upwards [i, j, quo_mix pair (good x) (good y) (good (x.mix y pair a b)) (a ·) (b ·) (T + t)] with N i j k
      exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ((two_mul _).trans_le ((add_le_add i j).trans k))
  have mq := mix.mem h.sym mem
  have mu : q none * c ∈ sec R t := mul_const_mem (mq none) const
  filter_upwards [low, cuts.2 T, ThickModuleData.has mu, ThickModuleData.has (const_mem cuts.1), ThickModuleData.takes (a := T) (b := T + t) (.of_gens (I := ∅) mu fun _ => False.elim) .empty (good mix),
    ThickModuleData.near (a := T + t) ((good mix).insert (mul_const_mem mu cuts.1) (cast_mem t)) (const_mem (one_mem _)) (add_zero _)] with N low cut hu he takes small eq
  refine low.trans ((N.G.triangle ..).trans ((add_comm ..).trans_le (add_le_add ?_ (small.trans ?_))))
  · grw [ThickModuleData.excess_insert (a := T), N.G.self, add_zero, ← ThickModuleData.map_im hu.mem (he.mem (add_zero _)), N.G.map_left, ← takes, cut]
  rw [mul_assoc (N.m : ℝ≥0∞), ← nsmul_eq_mul, eq]
  refine mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun g m => ?_) _
  rw [Rat.cast_add, add_comm, add_sub_assoc, ideal_insert, ideal, sup_comm, mul_assoc, Space.im, Y.times_one]
  refine (Y.G.triangle _ (⨆ i, Y.im (q i) (t + (T - g) - i.elim (t : ℝ) w)) _).trans ((add_le_add (le_of_eq ?_) (le_trans ?_ (near _ (𝒢.mem_image_of_mem _ m)))).trans (zero_add _).le)
  · have this {q : Option κ → R} (m : ∀ i, q i ∈ sec R (i.elim (t : ℝ) w)) := Y.len_quot (t := t + (T - g)) (X := ⨆ i, Y.im (q i) (t + (T - g) - i.elim (t : ℝ) w))
      (iSup_le fun i => Y.times_le.2 fun _ x => sec_smul (m i) x)
    refine ((ENNReal.toReal_eq_toReal_iff' (Y.ne_top le_rfl) (Y.ne_top le_rfl)).1 ((this mq).trans (.trans ?_ (this mem).symm))).trans ?_
    · rw [mix.len_eq h.sym h.strong mem]
    · simpa [iSup_option, ideal_insert, ideal] using le_cl.1 (onto _ (room g m))
  · simp only [iSup_option, Option.elim, add_sub_cancel_left]
    exact (Y.G.sup_le_add ..).trans ((add_le_add le_rfl (Y.G.eq_zero le_sup_left).le).trans (add_zero _).le)

theorem Nice.exists_onto (const : e ∈ consts R) (pos : 0 < τ) (rτ : τ ∈ rationalSubring) (rC : C ∈ rationalSubring) (count : Y.G (Y.Γ (t + τ)) (Y.ideal {(0, 1 - e)} (t + τ)) < Y.G (Y.Γ τ) ⊥) (pt : 0 < t) :
    ∃ π ∈ sec R t, ∀ s ≥ C * τ, Y.Γ (t + s) ≤ cl Y.toSpace {((t : ℝ), π), (0, 1 - e)} (t + s) := by
  have one := const_mem (one_mem (consts R))
  have ce := sub_mem (one_mem _) const
  have gB := IsGens.single (const_mem ce) (zero_mem _)
  have all {u} (m : u ∈ sec R t) : u ∈ secs Y.toSpace {(0, 1)} t := one_mul u ▸ ideal_sections_mul (mem_ideal_sections rfl one) m
  have fix (g : 𝔾) : mv g {((0 : ℝ), 1 - e)} = {(0, 1 - e)} := by rw [mv, Set.image_singleton, h.sym.const g ce]
  obtain ⟨π, mem, -, gen⟩ := h.exists_generator (w := t) (fun g u _ s m x k _ => ⟨_, all (h.sym.sec g m.1), fix g ▸ k.mv h x gB g, by
    simpa only [fix] using (h.im_smul g gB m.1 s).ge⟩) (.single one (zero_mem _)) gB (one_mem _) (mul_one _) pos le_rfl rτ (mul_mem rC rτ) (by simpa [ideal_eq] using count)
  refine ⟨π, mem.1, fun s le => ?_⟩
  have p := mul_pos h.pos pos
  have pt : (0 : ℝ) < t := mod_cast pt
  simpa using h.raise (m := 1) (w := 0) (t := t + s) (gB.insert mem.1 (cast_mem t)) (add_pos pt p) (by linarith) (by
    simpa [le_cl, ideal_insert] using Y.G.zero_trans (h.hom.generate h.sym h.ample pt p) (Y.G.iSup_eq_zero.2 fun σ => gen _ (all σ.2)))

omit h in
theorem coker_const (D) : Y.G (Y.Γ D) (Y.ideal {(0, 1 - e)} D) ≤ Y.G (Y.im e D) ⊥ :=
  (Y.G.anti_right (Y' := Y.Γ D ⊓ (Y.act e).ker) fun ξ x => by
    rw [ideal_eq, iSup_singleton]; exact ⟨ξ, by simpa using x.1, by simpa [sub_smul] using x.2⟩).trans
    ((Y.G.self_inf ..).trans (Y.G.map_bot ..).symm).le

namespace System
variable {Ω : ℒ → Type} [∀ l, Fintype (Ω l)] {I I₀ : ∀ l, Ω l → Set (ℝ × R)} (S : System I Y.toSpace) (S₀ : System I₀ Y.toSpace)

def EmbedsInTwist (t : ℝ) : Prop := ∀ ⦃u u₀⦄, u ∈ secs Y.toSpace S.A S.w → S₀.Spans u₀ t → ∃ f ∈ sec R t, ∀ s ∈ rationalSubring, ∀ ξ ∈ Y.Γ s,
  u • ξ ∈ cl Y.toSpace S.B (S.w + s) ↔ u₀ • f • ξ ∈ cl Y.toSpace S₀.B (S₀.w + (t + s))

variable {S S₀}

theorem EmbedsInTwist.lower {u} (trade : S.EmbedsInTwist S₀ t) (p : S.Presents u X a (T + a) a) (low : ∀ q ∈ X, q.1 ≤ T + a)
    (p₀ : S₀.Presents u₀ {((t + (T + a) : ℝ), E₀), (0, 1 - e)} t (t + (T + a)) a) (source : E₀ * e' = E₀) (const : e ∈ consts R) (cut : Cuts Y.toSpace (1 - e) (1 - r))
    (cut' : Cuts Y.toSpace e' r') (cut'' : Cuts Y.toSpace e'' r'') (idem : e'' * e'' = e'') (le : a ≤ τ) (room : C * τ ≤ T) (rτ : τ ∈ rationalSubring) (rC : C ∈ rationalSubring)
    (small : Y.G (Y.im e (t + τ)) ⊥ < Y.G (Y.Γ τ) ⊥) (count : Y.G (Y.im e (t + τ)) ⊥ < Y.G (Y.im e'' τ) ⊥ + S.len τ) {β : ThickModuleData Y.toSpace → ℝ≥0∞}
    (each : ∀ g : 𝔾, ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, ↑N.𝒢 ⊆ Set.Icc 0 a → N.quo (mv g X) (T + 3 * a) ≤ β N) : ∀ᶠ N : ThickModuleData Y.toSpace in largeRingFilter _, ↑N.𝒢 ⊆ Set.Icc 0 a →
      N.quo ∅ (T + 3 * a + t) ≤ .ofReal r'' * N.quo ∅ (T + 3 * a) + (β N + (.ofReal r' * N.quo ∅ (2 * a) + .ofReal (1 - r) * N.quo ∅ (T + 3 * a + t))) := by
  obtain ⟨f, mf, same⟩ := trade p.mem p₀.toSpans
  have pos := p.pos.trans_le le
  obtain ⟨π, mπ, onto⟩ := h.exists_onto const pos rτ rC ((coker_const _).trans_lt small) (mod_cast p₀.pos)
  have eq (f : R) : rowOf (cond · (t : ℝ) 0) (cond · f (1 - e)) = {((t : ℝ), f), (0, 1 - e)} := by ext; simp [eq_comm, or_comm]
  classical
  refine (h.kleiman (T := T + 3 * a) (eq f ▸ (IsGens.single (const_mem cut.1) (zero_mem _)).insert mf (cast_mem t)) mπ pos cut'' idem
    (fun s l => (onto s l).trans (cl_mono (Set.insert_subset_insert (by simp [eq])))) ?_ (β := fun N => if ↑N.𝒢 ⊆ Set.Icc 0 a then
      N.quo ∅ (T + 3 * a + t) - (β N + (.ofReal r' * N.quo ∅ (2 * a) + .ofReal (1 - r) * N.quo ∅ (T + 3 * a + t))) else 0) fun g => ?_).mono fun N l sub => by
    simpa only [sub, ↓reduceIte, tsub_le_iff_right] using l fun g m => by push_cast; linarith [p.pos, (Rat.cast_le (K := ℝ)).2 (sub m).2]
  · refine lt_of_add_lt_add_right (count.trans_le' (le_trans ?_ ((coker_add _ (Y.im_le mf τ) _).trans_le (coker_const _))))
    rw [eq, ideal_insert]
    refine add_le_add le_rfl ((p.mono h le).le.trans ?_)
    rw [exc, ← G_cl]; simp only [Space.im, Space.times, Y.G.map_left]
    refine (Y.G.self_inf ..).le.trans' (Y.G.anti_right ?_)
    exact fun ξ x => (same τ rτ ξ x.1).2 (p₀.takes.smul (cl_mono (Set.subset_insert ..) (Y.G.le_closure _ x.2)))
  have gens := p₀.gens.mv h.sym g
  have mE := h.sym.sec g (p₀.gens.mem _ (.inl rfl))
  have pair : mv g {((t + (T + a) : ℝ), E₀), (0, 1 - e)} = {((t + (T + a) : ℝ), g • E₀ * e'), (0, 1 - e)} := by
    rw [mv_pair, h.sym.const g cut.1, ← h.sym.const g cut'.1, ← smul_mul', source]
  filter_upwards [each g, ThickModuleData.takes_at (a := T + 3 * a) (b := T + 3 * a + t) (p.gens.mv h.sym g) gens (h.sym.sec g mf), ThickModuleData.has (h.sym.sec g mf), ThickModuleData.has mE,
    ThickModuleData.has (const_mem cut'.1), ThickModuleData.takes (a := 2 * a) (b := T + 3 * a + t) (.of_gens (I := ∅) mE fun _ => False.elim) .empty .empty, cut.2 (T + 3 * a + t), cut'.2 (2 * a)]
    with N each takes hf hE he keeps c c'
  split_ifs with sub; swap
  · exact zero_le
  have := (ThickModuleData.im_le_quo hf.mem <| takes fun d m => Set.forall_mem_image.2 fun q k => by
    have mq := p.gens.mem q k
    have := p₀.ker_le h (t := (T + 3 * a : ℚ) - d - q.1) (mul_mem_sec mf mq) (h.mem_idealSections_of_im_le_cl S₀.gens (mul_mem_sec p₀.mem.1 (mul_mem_sec mf mq)) fun n =>
      Y.times_le.2 fun ξ x => by
        simpa only [mul_smul, add_assoc] using (same _ (add_mem (p.gens.rat q k) ⟨1 / (n + 1), by simp⟩) _ (Y.smul_mem mq x)).1 (p.takes.smul ((p.gens.secs k).2 ξ x)))
      (by linarith [low q k]) (by push_cast; linarith [(Rat.cast_le (K := ℝ)).2 (sub m).2])
    rw [le_cl, ← h.im_smul g p₀.gens (mul_mem_sec mf mq), ← le_cl, smul_mul'] at this
    exact this.trans_eq (congrArg _ (by push_cast; ring))).trans (each sub)
  rw [tsub_le_iff_right, show g • (cond · f (1 - e)) = (cond · (g • f) (1 - e)) by ext (_ | _); exacts [h.sym.const g cut.1, rfl], eq]
  rw [pair] at this
  refine (N.G.triangle ..).trans (add_le_add le_rfl ((N.G.triangle _ (N.cl {((t + (T + a) : ℝ), g • E₀ * e'), (0, 1 - e)} (T + 3 * a + t)) _).trans (add_le_add ?_ ?_)))
  · grw [ThickModuleData.excess_insert (a := T + 3 * a), this, N.G.eq_zero (ThickModuleData.cl_mono (Set.subset_insert ..)), add_zero]
  grw [ThickModuleData.excess_insert (a := 2 * a), ← insert_empty_eq, ThickModuleData.excess_insert (add_zero _), N.G.self, add_zero, c, ← ThickModuleData.map_im hE.mem (he.mem (add_zero _)), N.G.map_left, ← keeps, c']

end System
end FormsAsCovers.Blur.ModuleRanks.Formula
