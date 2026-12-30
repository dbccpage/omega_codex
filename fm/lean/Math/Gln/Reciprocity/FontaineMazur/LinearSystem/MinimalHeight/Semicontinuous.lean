import Gln.Reciprocity.FontaineMazur.LinearSystem.MinimalHeight.Height

noncomputable section

open MetricLattice ValuedModule Matrix
open scoped Kronecker

namespace FontaineMazurTheory.System.Minimal

variable {Λ : DepthSpace} {ι κ : Type} [Fintype ι] [Fintype κ] {M : System Λ} {S A : M.Sub ι} {B : M.Sub κ}
  {a b c d : ℝ}

def IsLow (S : M.Sub ι) (c : ℝ) : Prop := ∃ K ≥ (0 : ℝ), ∀ (μ : Type) [Fintype μ] (V : M.Sub (ι × μ)),
  M.FinDeg V → c * Fintype.card μ + M.deg 0 V ≤ K * dist V (M.left μ S)

theorem isLow_zero (S : M.Sub ι) : IsLow S 0 := ⟨0, le_rfl, fun _ _ _ hV => by simpa using deg_nonpos hV⟩

theorem IsLow.le (h : IsLow S c) (hS : M.FinDeg S) : c ≤ -M.deg 0 S := by
  obtain ⟨K, -, h⟩ := h
  have := h Unit _ hS.left
  simp [deg_zero_left hS] at this
  linarith

theorem IsLow.mono (h : IsLow S c) (le : d ≤ c) : IsLow S d :=
  h.imp fun _ h => ⟨h.1, fun μ _ V hV => le_trans (by gcongr) (h.2 μ V hV)⟩

theorem IsLow.of_act (h : IsLow S c) {m : Move} (eq : (M.act m).app (M.even A) = M.even S) : IsLow A c := by
  refine h.imp fun K h => ⟨h.1, fun μ _ V hV => ?_⟩
  have := h.2 μ _ (hV.act m)
  rwa [M.deg_act _ _ hV, left, ← eq, ← app_onFst, (M.act m).isometry_app.dist_eq] at this

theorem exists_undo (m : Move) (S : M.Sub ι) : ∃ m', (M.act m').app (M.even ((M.act m).app S)) = M.even S := by
  have laws := M.laws ι
  cases m with
  | rename f =>
    have inj := (f.trans IndexRelabelling.even).injective
    have inj' : (Function.extend (f.trans IndexRelabelling.even) IndexRelabelling.even IndexRelabelling.odd).Injective := fun a b eq => by
      classical
      rw [Function.extend_def, Function.extend_def] at eq
      split_ifs at eq with ha hb hb
      · exact ha.choose_spec.symm.trans ((congrArg _ (IndexRelabelling.even.injective eq)).trans hb.choose_spec)
      · exact (Move.even_ne_odd _ _ eq).elim
      · exact (Move.even_ne_odd _ _ eq.symm).elim
      · exact IndexRelabelling.odd.injective eq
    refine ⟨.rename ⟨_, inj'⟩, ?_⟩
    refine (laws.rename_rename _ _ _).trans ((laws.rename_rename _ _ _).trans ?_)
    exact congrArg (fun g => (M.act (.rename g)).app S) (Function.Embedding.ext (inj.extend_apply _ _))
  | perm g =>
    refine ⟨(Move.perm g⁻¹).first, (laws.first_even _ _).trans (congrArg M.even ?_)⟩
    exact (laws.perm_perm _ _ _).trans (inv_mul_cancel g ▸ laws.perm_one S)

theorem isLow_act (m : Move) : IsLow ((M.act m).app S) c ↔ IsLow S c :=
  ⟨fun h => h.of_act ((M.laws ι).first_even m S), fun h => h.of_act (exists_undo m S).choose_spec⟩

theorem exists_near (h : ¬IsLow A a) {K : ℝ} (hK : 0 ≤ K) : ∃ (μ : Type) (_ : Fintype μ), Nonempty μ ∧
    ∀ {ν ρ : Type} [Fintype ν] [Fintype ρ], (Σ _ : ν, μ) ≃ ρ →
      ∃ V, M.FinDeg V ∧ K * dist V (M.left ρ A) ≤ a * Fintype.card ρ + M.deg 0 V := by
  simp only [IsLow, not_exists, not_and, not_forall, not_le] at h
  obtain ⟨μ, i, V, hV, lt⟩ := h K hK
  refine ⟨μ, i, not_isEmpty_iff.1 fun _ => ?_, fun {ν ρ} _ _ e => ⟨Sub.pi (blocks ι e) fun _ => V, .pi fun _ => hV, ?_⟩⟩
  · rw [Fintype.card_eq_zero, Nat.cast_zero] at lt
    linarith [deg_nonpos hV, mul_nonneg hK (dist_nonneg (x := V) (y := M.left μ A))]
  · rw [left_eq_pi e, dist_pi_const, deg_pi_const _ hV, card_blocks e]
    linear_combination (Fintype.card ν : ℝ) * lt.le

variable (M) in
theorem exists_vol_near (δ : ι → Λ) : ∃ K ≥ (0 : ℝ), ∀ {μ : Type} [Fintype μ] {V : M.Sub (ι × μ)} {S},
    M.FinDeg V → M.FinDeg S →
    |M.deg (prodTwist δ 0) V - M.deg 0 V - Fintype.card μ * (M.deg δ S - M.deg 0 S)| ≤ K * dist V (M.left μ S) := by
  refine ⟨size (∑ i, |δ i|), size_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun {μ} _ V S hV hS => ?_⟩
  have := abs_vol_sub_le (δ := prodTwist δ (0 : μ → Λ)) (δ' := 0) (c := ∑ i, |δ i|) (fun p => by
    simpa [prodTwist] using Finset.single_le_sum (fun i _ => abs_nonneg (δ i)) (Finset.mem_univ p.1)) hV hS.left
  simpa [deg_left _ _ hS, deg_zero_left hS, mul_sub] using this

theorem IsLow.add_le {t : Matrix κ ι ℚ} {δ γ} (r : RespectsTwists t δ γ) (hA : M.FinDeg A) (hB : M.FinDeg B)
    (hc : IsLow (A.infComap t B) c) (hd : IsLow (A.mapSup t B) d) (ha : ¬IsLow A a) (hb : ¬IsLow B b) :
    c + d + gap M δ γ A t B ≤ a + b := by
  classical
  obtain ⟨K₁, h₁, hc⟩ := hc
  obtain ⟨K₂, h₂, hd⟩ := hd
  obtain ⟨K₃, h₃, volδ⟩ := exists_vol_near M δ
  obtain ⟨K₄, h₄, volγ⟩ := exists_vol_near M γ
  have hK : 0 ≤ K₁ + K₂ + 2 * (K₃ + K₄) := by positivity
  obtain ⟨μ, _, _, near⟩ := exists_near ha hK
  obtain ⟨ν, _, _, near'⟩ := exists_near hb hK
  obtain ⟨V, hV, near⟩ := near (Equiv.sigmaEquivProd ν μ)
  obtain ⟨V', hV', near'⟩ := near' ((Equiv.sigmaEquivProd μ ν).trans (Equiv.prodComm μ ν))
  let u := t ⊗ₖ (1 : Matrix (ν × μ) (ν × μ) ℚ)
  have resp : RespectsTwists u (prodTwist δ 0) (prodTwist γ 0) := fun k i ne =>
    add_le_add (r _ _ (left_ne_zero_of_mul ne)) le_rfl
  have close : dist (V.mapSup u V') (M.left _ (A.mapSup t B)) + dist (V.infComap u V') (M.left _ (A.infComap t B)) ≤
      dist V (M.left _ A) + dist V' (M.left _ B) := by
    simp only [left, Hom.app_mapSup, Hom.app_infComap, onFst_mapSup, onFst_infComap]
    exact M.toPremodule.dist_mapSup_add_dist_infComap_le
  have hQ := hV.infComap u hV'
  have hP := hV.mapSup u hV'
  have q := (le_add_of_nonneg_left dist_nonneg).trans close
  have p := (le_add_of_nonneg_right dist_nonneg).trans close
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Fintype.card_pos (α := ν × μ)))
  unfold gap
  linear_combination hc _ _ hQ + hd _ _ hP + M.deg_add_le resp hV hV' + near + near' +
    (abs_le.1 (volδ hV hA)).1 + (abs_le.1 (volγ hV' hB)).1 + (abs_le.1 (volδ hQ (hA.infComap t hB))).2 +
    (abs_le.1 (volγ hP (hA.mapSup t hB))).2 + (K₁ + K₃) * q + (K₂ + K₄) * p +
    K₄ * dist_nonneg (x := V) (y := M.left _ A) + K₃ * dist_nonneg (x := V') (y := M.left _ B)

theorem IsMinimal.isLow (min : IsMinimal M) (hS : M.FinDeg S) (lt : c < -M.deg 0 S) : IsLow S c := by
  let h : SubFun M := fun _ _ S => sSup {c | IsLow S c}
  have le {ι : Type} [Fintype ι] {S : M.Sub ι} {c} (hS : M.FinDeg S) (low : IsLow S c) : c ≤ h S :=
    le_csSup (s := {c | IsLow S c}) ⟨_, fun _ low => IsLow.le low hS⟩ low
  have low {ι : Type} [Fintype ι] {S : M.Sub ι} {c} (lt : c < h S) : IsLow S c := by
    obtain ⟨d, low, lt⟩ := exists_lt_of_lt_csSup (s := {c | IsLow S c}) ⟨0, isLow_zero S⟩ lt
    exact IsLow.mono low lt.le
  have H : IsHeight M 1 h := by
    refine ⟨fun hS => le hS (isLow_zero _), fun m _ _ => by simp only [h, isLow_act], fun r A B hA hB => ?_⟩
    refine le_of_forall_pos_le_add fun ε pos => ?_
    have pos : 0 < ε / 4 := by positivity
    have := IsLow.add_le r hA hB (low (sub_lt_self _ pos)) (low (sub_lt_self _ pos))
      (mt (le hA) (lt_add_of_pos_right _ pos).not_ge) (mt (le hB) (lt_add_of_pos_right _ pos).not_ge)
    linarith
  have below : Below M 1 h := fun _ _ S hS => by
    have : h S ≤ -M.deg 0 S := csSup_le ⟨0, isLow_zero S⟩ fun _ low => IsLow.le low hS
    linarith
  exact low (by linarith [min H below hS])

end FontaineMazurTheory.System.Minimal
