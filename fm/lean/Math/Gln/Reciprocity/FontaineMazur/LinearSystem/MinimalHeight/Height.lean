import Gln.Reciprocity.FontaineMazur.LinearSystem.MinimalHeight.SubquotientTensor

noncomputable section

open Filter Topology MetricLattice ValuedModule

namespace FontaineMazurTheory.System.Minimal

variable {Λ : DepthSpace} {ι κ : Type} [Fintype ι] [Fintype κ] (M : System Λ)

abbrev SubFun := ∀ ⦃ι : Type⦄ [Fintype ι], M.Sub ι → ℝ

def gap (δ : ι → Λ) (γ : κ → Λ) (A : M.Sub ι) (t : Matrix κ ι ℚ) (B : M.Sub κ) : ℝ :=
  (M.deg δ A - M.deg 0 A) + (M.deg γ B - M.deg 0 B) - (M.deg δ (A.infComap t B) - M.deg 0 (A.infComap t B)) -
    (M.deg γ (A.mapSup t B) - M.deg 0 (A.mapSup t B))

structure IsHeight (d : ℝ) (h : SubFun M) : Prop where
  nonneg : ∀ {ι : Type} [Fintype ι] {S : M.Sub ι}, M.FinDeg S → 0 ≤ h S
  act : ∀ {ι : Type} [Fintype ι] (m) {S : M.Sub ι}, M.FinDeg S → h ((M.act m).app S) = h S
  add_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι ℚ} {δ γ}, RespectsTwists t δ γ →
    ∀ {A B}, M.FinDeg A → M.FinDeg B → h (A.infComap t B) + h (A.mapSup t B) + d * gap M δ γ A t B ≤ h A + h B

def Below (d : ℝ) (h : SubFun M) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] ⦃S : M.Sub ι⦄, M.FinDeg S → h S + d * M.deg 0 S ≤ 0

def IsMinimal : Prop := ∀ ⦃h⦄, IsHeight M 1 h → Below M 1 h →
  ∀ ⦃ι : Type⦄ [Fintype ι] ⦃S : M.Sub ι⦄, M.FinDeg S → 0 ≤ h S + M.deg 0 S

variable {M} {d d' : ℝ} {h h' : SubFun M} {S : M.Sub ι}

theorem IsHeight.add (H : IsHeight M d h) (H' : IsHeight M d' h') :
    IsHeight M (d + d') fun _ _ S => h S + h' S where
  nonneg hS := add_nonneg (H.nonneg hS) (H'.nonneg hS)
  act m _ hS := by simp only [H.act m hS, H'.act m hS]
  add_le r _ _ hA hB := by linear_combination H.add_le r hA hB + H'.add_le r hA hB

theorem IsHeight.div (H : IsHeight M d h) (pos : 0 < d') : IsHeight M (d / d') fun _ _ S => h S / d' where
  nonneg hS := div_nonneg (H.nonneg hS) pos.le
  act m _ hS := by simp only [H.act m hS]
  add_le r _ _ hA hB := by linear_combination H.add_le r hA hB / d'

theorem Below.div (H : Below M d h) (pos : 0 < d) : Below M 1 fun _ _ S => h S / d := fun _ _ S hS => by
  have : h S / d ≤ -M.deg 0 S := by rw [div_le_iff₀ pos]; linarith [H hS]
  linarith

theorem IsMinimal.eq (min : IsMinimal M) (H : IsHeight M d h) (below : Below M d h) (hd : 0 ≤ d)
    (hS : M.FinDeg S) : h S + d * M.deg 0 S = 0 := by
  refine (below hS).antisymm ?_
  obtain rfl | pos := hd.eq_or_lt
  · simpa using H.nonneg hS
  · have : -M.deg 0 S ≤ h S / d := by linarith [min (div_self pos.ne' ▸ H.div pos) (below.div pos) hS]
    rw [le_div_iff₀ pos] at this
    linarith

theorem IsMinimal.stable_one (min : IsMinimal M) (hS : M.FinDeg S) {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, ∀ d h, d ≤ 1 → IsHeight M d h → Below M 1 h → 0 ≤ h S + M.deg 0 S + ε + n * (1 - d) := by
  by_contra! no
  choose d h le H below lt using no
  have hd : Tendsto d (hyperfilter ℕ) (𝓝 1) := by
    refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 1 + M.deg 0 S / n)
      (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (M.deg 0 S)).const_add 1) tendsto_const_nhds ?_
      (.of_forall le)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← le_sub_iff_add_le', div_le_iff₀ (Nat.cast_pos.2 hn)]
    linarith [lt n, (H n).nonneg hS]
  let g : SubFun M := fun _ _ A => limUnder (hyperfilter ℕ : Filter ℕ) fun n => h n A
  have lim {κ : Type} [Fintype κ] {A : M.Sub κ} (hA : M.FinDeg A) :
      Tendsto (fun n => h n A) (hyperfilter ℕ) (𝓝 (g A)) := by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := 0) (b := -M.deg 0 A)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun n => h n A)
      (Ultrafilter.mem_map.2 (univ_mem' fun n => ⟨(H n).nonneg hA, by linarith [below n hA]⟩))
    exact tendsto_nhds_limUnder ⟨x, hx⟩
  have G : IsHeight M 1 g :=
    { nonneg hA := ge_of_tendsto' (lim hA) fun n => (H n).nonneg hA
      act m _ hA := by simp only [g, (H _).act m hA]
      add_le r _ _ hA hB := le_of_tendsto_of_tendsto'
        (((lim (hA.infComap _ hB)).add (lim (hA.mapSup _ hB))).add (hd.mul_const _)) ((lim hA).add (lim hB))
        fun n => (H n).add_le r hA hB }
  have := min G (fun _ _ A hA => le_of_tendsto' ((lim hA).add_const _) fun n => below n hA) hS
  have : g S ≤ -M.deg 0 S - ε := le_of_tendsto' (lim hS) fun n => by
    linarith [lt n, mul_nonneg n.cast_nonneg (sub_nonneg.2 (le n))]
  linarith

theorem IsMinimal.stable (min : IsMinimal M) (hS : M.FinDeg S) {ε : ℝ} (pos : 0 < ε) :
    ∃ K : ℝ, ∀ ⦃d D h⦄, 0 ≤ d → d ≤ D → IsHeight M d h → Below M D h →
      0 ≤ h S + D * (M.deg 0 S + ε) + K * (D - d) := by
  obtain ⟨n, hn⟩ := min.stable_one hS pos
  refine ⟨n, fun d D h hd le H below => ?_⟩
  obtain rfl | pos := (hd.trans le).eq_or_lt
  · simpa [le.antisymm hd] using H.nonneg hS
  · refine (mul_nonneg pos.le (hn _ _ ((div_le_one pos).2 le) (H.div pos) (below.div pos))).trans_eq ?_
    field_simp
    ring

variable (M) in
theorem exists_minimal_height : ∃ h, IsHeight M 1 h ∧ Below M 1 h ∧ ∀ g, IsHeight M 1 g →
    (∀ ⦃ι : Type⦄ [Fintype ι] ⦃S : M.Sub ι⦄, M.FinDeg S → g S ≤ h S) →
    ∀ ⦃ι : Type⦄ [Fintype ι] ⦃S : M.Sub ι⦄, M.FinDeg S → h S ≤ g S := by
  let X := {h : SubFun M // IsHeight M 1 h ∧ Below M 1 h}
  have : Nonempty X := ⟨fun _ _ S => -M.deg 0 S,
    { nonneg hS := neg_nonneg.2 (deg_nonpos hS)
      act m _ hS := by simp only [M.deg_act m _ hS]
      add_le r _ _ hA hB := by unfold gap; linarith [M.deg_add_le r hA hB] }, fun _ _ _ _ => by simp⟩
  let R (h g : X) := ∀ ⦃ι : Type⦄ [Fintype ι] ⦃S : M.Sub ι⦄, M.FinDeg S → g.1 S ≤ h.1 S
  suffices ∀ c, IsChain R c → c.Nonempty → ∃ u, ∀ a ∈ c, R a u by
    obtain ⟨h, min⟩ := exists_maximal_of_nonempty_chains_bounded this fun a b _ _ _ hS => (b hS).trans (a hS)
    exact ⟨h.1, h.2.1, h.2.2, fun g G le => min ⟨g, G, fun _ _ _ hS => by linarith [le hS, h.2.2 hS]⟩ le⟩
  intro c chain ⟨x, hx⟩
  have : Nonempty c := ⟨x, hx⟩
  let g : SubFun M := fun _ _ S => ⨅ a : c, a.1.1 S
  have le (a : c) {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : M.FinDeg S) : g S ≤ a.1.1 S :=
    ciInf_le (f := fun a : c => a.1.1 S) ⟨0, Set.forall_mem_range.2 fun a => a.1.2.1.nonneg hS⟩ a
  refine ⟨⟨g, ⟨fun hS => le_ciInf fun a => a.1.2.1.nonneg hS, fun m _ hS => iInf_congr fun a => a.1.2.1.act m hS, ?_⟩,
    fun _ _ _ hS => by linarith [le ⟨x, hx⟩ hS, x.2.2 hS]⟩, fun a ha _ _ _ => le ⟨a, ha⟩⟩
  intro ι κ _ _ t δ γ r A B hA hB
  refine le_ciInf_add_ciInf fun a b => ?_
  have : Std.Refl R := ⟨fun _ _ _ _ _ => le_rfl⟩
  obtain ⟨z, hz, az, bz⟩ := chain.directedOn a.1 a.2 b.1 b.2
  linarith [z.2.1.add_le r hA hB, az hA, bz hB, le ⟨z, hz⟩ (hA.infComap t hB), le ⟨z, hz⟩ (hA.mapSup t hB)]

@[reducible] def withHeight (H : IsHeight M 1 h) (below : Below M 1 h) : System Λ where
  toRankModule := M.toRankModule
  FinDeg := M.FinDeg
  deg δ S := M.deg δ S - M.deg 0 S - h S
  act := M.act
  laws := M.laws
  finDeg_closed := M.finDeg_closed
  finDeg_top := M.finDeg_top
  finDeg_act := M.finDeg_act
  deg_act m δ _ hS := by simp only [M.deg_act m _ hS, H.act m hS]
  deg_bot {ι} _ δ := by
    linarith [M.deg_bot δ, M.deg_bot (0 : ι → Λ), H.nonneg (ι := ι) .bot, below (ι := ι) .bot]
  deg_add_const δ c _ hS := by linarith [M.deg_add_const δ c hS]
  deg_add_le r _ _ hA hB := by
    have := H.add_le r hA hB
    unfold gap at this
    linarith
  deg_unit_nonpos hS := by linarith [H.nonneg hS]

theorem exists_isMinimal (neutral : M.IsNeutral) (dims : M.DimsMultiply) (vols : M.VolumesMultiplicative) :
    ∃ N : System Λ, IsMinimal N ∧ N.IsNeutral ∧ N.DimsMultiply ∧ N.VolumesMultiplicative ∧ Nonempty (M.Map N) := by
  obtain ⟨h, H, below, min⟩ := exists_minimal_height M
  refine ⟨withHeight H below, fun g G le ι _ S hS => ?_, ?_, dims, ?_, 
    ⟨(1 : M.toValuedModule.Hom M.toValuedModule), fun _ _ => rfl, fun hS => hS, ?_, ?_⟩⟩
  · suffices h S ≤ g S by dsimp only; linarith
    refine min g ⟨G.nonneg, G.act, fun r _ _ hA hB => ?_⟩ (fun _ _ A hA => ?_) hS
    · have := G.add_le r hA hB
      simp only [gap] at this ⊢
      linarith
    · have := le hA
      dsimp only at this
      linarith
  · unfold IsNeutral at neutral ⊢
    dsimp only
    linarith [H.nonneg M.finDeg_top, below M.finDeg_top]
  · intro ι κ _ _ δ γ T' T Z hT' hT le hZ
    have := vols δ γ hT' hT le hZ
    simp only [degOn, between, left, right, even, odd, prodTwist_zero_zero] at this ⊢
    linear_combination this
  · intro ι _ S hS
    change _ ≤ M.deg 0 S - M.deg 0 S - h S
    linarith [below hS]
  · intro ι _ δ S hS
    change M.deg δ S - M.deg 0 S - h S - (M.deg 0 S - M.deg 0 S - h S) = _
    ring

end FontaineMazurTheory.System.Minimal
