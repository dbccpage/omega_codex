import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Flatness

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function
open scoped ENNReal

variable {K E ι : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Fintype ι] {d m : ℕ} {X : Variety K E d} {D W w : Val E → ℝ} {δ ε : ℝ}

omit [Fintype ι] in
theorem gens_le_pi {s : Set (ι → X.Lim)} (h : ∀ b ∈ s, ∀ j, b j ∈ X.𝒜 D) : gens X W s ≤ .pi .univ fun _ => X.Γ (D + W) :=
  gens_le.2 fun b m ξ k j _ => h b m j W ξ k

theorem Rk_pi (Z : ι → Submodule (Values K)ᵐᵒᵖ X.Amb) : Rk (.pi .univ Z) ⊥ = ∑ j, Rk (Z j) ⊥ := by rw [← Submodule.pi_univ_bot, Rk.pi]

theorem Rk_gens_le {s : Set (ι → X.Lim)} (h : ∀ b ∈ s, ∀ j, b j ∈ X.𝒜 D) (Y) : Rk (gens X W s) Y ≤ .ofReal (Fintype.card ι * X.vol (D + W)) :=
  (Rk.mono (gens_le_pi h) bot_le).trans (by simp [Rk_pi, X.Rk_Γ, ENNReal.ofReal_mul])

theorem exists_greedy {𝒦 : Set (ι → X.Lim)} {a : ℝ≥0∞} (l : Rk (gens X w 𝒦) ⊥ < m * a) :
    ∃ s : Finset (ι → X.Lim), ↑s ⊆ 𝒦 ∧ s.card ≤ m ∧ ∀ b ∈ 𝒦, Rk ((X.Γ w).map (col b)) (gens X w s) ≤ a := by
  classical
  by_contra! h
  have (k : ℕ) (le : k ≤ m) : ∃ s : Finset (ι → X.Lim), ↑s ⊆ 𝒦 ∧ s.card ≤ k ∧ k * a ≤ Rk (gens X w (s : Set (ι → X.Lim))) ⊥ := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨s, sub, card, big⟩ := ih (by omega)
      obtain ⟨b, i, lt⟩ := h s sub (by omega)
      refine ⟨insert b s, by simp [Set.insert_subset_iff, i, sub], (s.card_insert_le b).trans (by omega), ?_⟩
      grw [Finset.coe_insert, gens_insert, Rk.sup_left, sup_bot_eq, ← big, ← lt]; simp [add_mul]
  obtain ⟨s, sub, -, big⟩ := this m le_rfl
  exact l.not_ge (big.trans (Rk.mono_left (gens_mono le_rfl sub)))

theorem exists_denominator (p : IsPolytope w) (a : Absorbs X w) (pos : 0 < δ) {s : Finset (ι → X.Lim)} {b : ι → X.Lim}
    (h : Rk ((X.Γ w).map (col b)) (gens X w s) ≤ .ofReal (X.vol w * δ)) :
    ∃ τ ∈ X.𝒜 w, (∀ ξ ∈ X.Γ W, (fun j => b j • τ • ξ) ∈ gens X (w + W) s) ∧ 1 - 2 * δ ≤ ‖τ‖ := by
  classical
  let g (j : ι) (c : Option s) : X.Lim := c.elim (-b j) (·.1 j)
  by_contra! n
  have small := (Under.proj (fun _ => w) g none).Rk_le p (r := 1 - 2 * δ) <| by
    rintro _ ⟨α, m, rfl⟩
    obtain ⟨m, e⟩ := mem_sols.1 m
    refine (n _ (m none) fun ξ k => ?_).le
    convert sum_mem (t := .univ) fun (c : s) _ => mem_gens (s := (s : Set (ι → X.Lim))) c.2 (m (some c) W ξ k) using 1
    ext j
    simpa [g, add_smul, Finset.sum_smul, mul_smul, neg_add_eq_zero] using congrArg (· • ξ) (e j)
  have all : gens X w s ≤ (Submodule.pi .univ fun _ : s => X.Γ w).map (.pi fun j => row fun c : s => c.1 j) := gens_le.2 fun c m ξ k =>
    ⟨Pi.single ⟨c, m⟩ ξ, fun i _ => by by_cases e : i = ⟨c, m⟩ <;> simp [e, k], by ext; simp [Pi.single_apply]⟩
  have big : (gens X w s).comap (col b) ⊓ X.Γ w ≤ (sols X.Γ (fun _ => w) g).map (.proj none) := fun ξ m => by
    obtain ⟨η, k, e⟩ := all m.1
    exact ⟨(·.elim ξ η), mem_sols.2 ⟨Option.forall.2 ⟨m.2, (k · trivial)⟩, fun j => by simpa [g, neg_add_eq_zero] using (congrFun e j).symm⟩, rfl⟩
  have v := a.vol_pos
  have := (X.Rk_Γ w).ge
  have z : 0 < 1 - 2 * δ := by simpa using n 0 (zero_mem _) fun _ _ => by simpa using! zero_mem _
  grw [gauge_split _ _ ((gens X w s).comap (col b)), ← Rk.map_left, h, big, small] at this
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  nlinarith

variable [Algebra ℚ K]

theorem isUnit_nat (A : Type) [Ring A] [Algebra ℚ A] (n : ℕ) (h : n ≠ 0) : IsUnit (n : A) := by
  simpa using (IsUnit.mk0 (n : ℚ) (mod_cast h)).map (algebraMap ℚ A)

theorem exists_bounded_rk_gens_le (𝒦 : Submodule (UltraPower K late)ᵐᵒᵖ (ι → X.Lim)) (deg : ∀ b ∈ 𝒦, ∀ j, b j ∈ X.𝒜 D) (p : IsPolytope w) (a : Absorbs X w) (pos : 0 < δ)
    (l : Fintype.card ι * X.vol (D + w) < m * (X.vol w * δ)) (W) {ε : ℝ≥0∞} (z : ε ≠ 0) : ∃ s : Finset (ι → X.Lim), (∀ b ∈ s, b ∈ 𝒦) ∧ s.card ≤ m + 1 ∧
      Rk (gens X W (𝒦 : Set (ι → X.Lim))) ⊥ ≤ Rk (gens X (w + W) (s : Set (ι → X.Lim))) ⊥ + (.ofReal (Fintype.card ι * (X.vol (D + W) * (2 * δ))) + ε + ε) := by
  classical
  obtain ⟨s, sub, card, near⟩ := exists_greedy (m := m) (a := .ofReal (X.vol w * δ)) ((Rk_gens_le (W := w) (s := 𝒦) deg _).trans_lt (by
    simpa [ENNReal.ofReal_mul] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (by simp) (by simp))).2 l))
  have fin W Y : Rk (gens X W (𝒦 : Set (ι → X.Lim))) Y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Rk_gens_le deg Y)
  let V (T : Finset 𝒦) := T.sup fun b => (X.Γ W).map (col b.1)
  obtain ⟨T, most⟩ : ∃ T, Rk (gens X W (𝒦 : Set (ι → X.Lim))) (V T) < ε := iInf_lt_iff.1 <| by
    rw [← Rk.iSup_right (Monotone.directed_le (f := V) fun _ _ => Finset.sup_mono) (fin W (V ∅)), Rk.eq_zero]
    exacts [z.bot_lt, gens_le.2 fun b m ξ k => Submodule.mem_iSup_of_mem {⟨b, m⟩} (by simp only [V, Finset.sup_singleton]; exact ⟨ξ, k, rfl⟩)]
  let I := gens X (w + W) (s : Set (ι → X.Lim))
  let f (b : 𝒦) := Rk ((X.Γ (w + W)).map (col b.1)) I
  obtain ⟨b, best⟩ : ∃ b, iSup f < f b + ε / T.card := lt_iSup_iff.1 <| (ENNReal.lt_add_right
    (ne_top_of_le_ne_top (fin (w + W) I) (iSup_le fun b => Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun _ => mem_gens b.2))) (by simpa)).trans_eq (ENNReal.iSup_add f)
  obtain ⟨τ, mem, into, big⟩ := exists_denominator (W := W) p a pos (near b b.2)
  obtain ⟨g, apart⟩ := exists_apart_copy τ fun (c : T) j => c.1.1 j
  obtain ⟨θ, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := UltraPower K late) (F := X.Lim) g ∅ (fun _ => τ) Set.countable_empty (by simp)
  replace e : emb _ X.Lim θ.1 * τ = g • τ * emb _ X.Lim θ.1 := e 0
  let t := act (Values K)ᵐᵒᵖ (ι → X.Amb) (g • τ)
  have one (c : 𝒦) (i : c ∈ T) : Rk ((X.Γ W).map (col c.1)) ((I ⊔ (X.Γ (w + W)).map (col b.1)).comap t) ≤ ε / T.card := by
    rw [← Rk.map_left t]
    refine le_trans (Rk.mono_left ?_) (pencil' Rk (isUnit_nat _) (Rk_ne_top X le_rfl _) (g := col (MulOpposite.op θ.1 • c.1)) fun n =>
      le_trans (le_iSup_of_le (f := f) (b + n • MulOpposite.op θ.1 • c) (Rk.mono_left (le_of_eq (congrArg (Submodule.map · _) ?_)))) best.le)
    · rintro _ ⟨_, ⟨ξ, k, rfl⟩, rfl⟩
      have k : emb _ X.Lim θ⁻¹.1 • ξ ∈ X.Γ W := by simpa using X.const_mem θ⁻¹.1 W ξ k
      refine ⟨_, ⟨mem W _ k, into _ k⟩, funext fun j => ?_⟩
      change (c.1 j * emb _ X.Lim θ.1) • τ • emb _ X.Lim θ⁻¹.1 • ξ = (g • τ) • c.1 j • ξ
      simp only [← mul_smul]
      rw [mul_assoc, ← mul_assoc _ τ, e, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, ((apart.symm.apply ⟨c, i⟩).apply j).commute.eq]
    · ext ξ j; simp [add_smul, -nsmul_eq_mul]
  have two : Rk ((V T).map t) (I ⊔ (X.Γ (w + W)).map (col b.1)) ≤ ε := (Rk.map_left ..).trans_le <|
    (Rk.finsetSup_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ one).trans (by simpa using ENNReal.mul_div_le))
  have three : Rk (V T ⊓ t.ker) ⊥ ≤ .ofReal (Fintype.card ι * (X.vol (D + W) * (2 * δ))) := by
    have : V T ≤ gens X W 𝒦 := Finset.sup_le fun c _ => Submodule.map_le_iff_le_comap.2 fun _ => mem_gens c.2
    refine (Rk.mono_left (X := V T ⊓ t.ker) (X' := .pi .univ fun _ : ι => X.Γ (D + W) ⊓ (X.act (g • τ)).ker) fun ξ m j k => ⟨gens_le_pi deg (this m.1) j k, congrFun m.2 j⟩).trans ?_
    rw [Rk_pi, Finset.sum_const, ENNReal.ofReal_mul (by simp)]
    grw [Rk_ker_le, show 1 - ‖g • τ‖ ≤ 2 * δ by rw [rank_smul]; linarith] <;> simp
  refine ⟨insert b.1 s, Finset.forall_mem_insert .. |>.2 ⟨b.2, sub⟩, (s.card_insert_le _).trans (by omega), ?_⟩
  grw [Finset.coe_insert, gens_insert, Rk.triangle _ (V T), most, ← Rk.map_add_ker t (V T), three, Rk.triangle ((V T).map t) (I ⊔ (X.Γ (w + W)).map (col b.1)), two]
  exact le_of_eq (by ring)

theorem exists_bound (ι : Type) [Fintype ι] (d n : ℕ) {q : ℚ} (q0 : 0 < q) (pos : 0 < ε) : ∃ m : ℕ,
    ∀ {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {X : Variety K E d} {H D W : Val E → ℝ}
      (𝒦 : Submodule (UltraPower K late)ᵐᵒᵖ (ι → X.Lim)), IsPolytope H → Absorbs X H → D ≤ (n : ℝ) • H → W ≤ (n : ℝ) • H → (∀ b ∈ 𝒦, ∀ j, b j ∈ X.𝒜 D) →
      ∃ b : Fin m → ι → X.Lim, (∀ l, b l ∈ 𝒦) ∧ Rk (gens X W (𝒦 : Set (ι → X.Lim))) ⊥ ≤ Rk (gens X ((q : ℝ) • H + W) (.range b)) ⊥ + .ofReal (ε * X.vol H) := by
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt (a := ε / 3) (by positivity) (Fintype.card ι * (n + n) ^ d * 2)
  obtain ⟨m, l⟩ := exists_nat_gt (Fintype.card ι * (n + q) ^ d / (q ^ d * δ))
  rw [div_lt_iff₀ (by positivity)] at l
  refine ⟨m + 1, fun {K E _ _ _ _ X H D W} 𝒦 p a hD hW deg => ?_⟩
  have v := a.vol_pos
  have le {W} {q : ℚ} (z : 0 ≤ q) (l : W ≤ (q : ℝ) • H) : X.vol (D + W) ≤ (n + q) ^ d * X.vol H := by
    simpa using (vol_mono X (D := D + W) (by simpa [add_smul] using add_le_add hD l)).trans (vol_smul X p (q := n + q) (by positivity)).le
  obtain ⟨s, sub, card, big⟩ := exists_bounded_rk_gens_le (m := m) 𝒦 deg (p.ratCast_smul q0.le) (a.smul (mod_cast q0)) d0
    (by grw [le q0.le le_rfl, vol_smul X p q0.le]; nlinarith) W (ε := .ofReal (ε / 3 * X.vol H)) (by positivity)
  refine ⟨fun l => s.toList.getD l 0, fun l => ?_, big.trans (add_le_add (Rk.mono_left (gens_mono le_rfl fun b i => ?_)) ?_)⟩
  · by_cases h : l < s.card
    · simpa [h] using sub _ (Finset.mem_toList.1 (List.getElem_mem _))
    · simp [h]
  · obtain ⟨l, h, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 i)
    exact ⟨⟨l, by simp at h; omega⟩, (List.getD_eq_getElem _ _ h).trans e⟩
  · grw [le (W := W) (q := n) (by simp) (by simpa), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by push_cast; nlinarith)

end FormsAsCovers.Sheaf.Ring
