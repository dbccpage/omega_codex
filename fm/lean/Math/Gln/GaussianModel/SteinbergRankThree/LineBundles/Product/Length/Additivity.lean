import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.BoundedLattices

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite
open scoped ENNReal

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype ι] [Fintype κ] {W X Y Z : K.Mod ι}

theorem extLength_eq (w : Y ≲ Z := by within) : extendedLength Y Z = .ofReal (len Y Z) := by simp [extendedLength, w]

theorem modRelLength_eq_zero_iff : extendedLength Y Z = 0 ↔ Y ≤ Z := by
  by_cases w : Y ≲ Z
  · rw [extLength_eq, ENNReal.ofReal_eq_zero]; exact ⟨le_of_len w, fun l => (len_of_le l).le⟩
  · simpa [extendedLength, w] using mt Within.of_le w

theorem modRelLength_mono (h : W ≤ Y) (k : Z ≤ X) : extendedLength W X ≤ extendedLength Y Z := by
  by_cases w : Y ≲ Z
  · rw [extLength_eq w, extLength_eq (w.mono h k)]; exact ENNReal.ofReal_le_ofReal (len_mono h k)
  · simp [extendedLength, w]

theorem modRelLength_inf (Y Z : K.Mod ι) : extendedLength Y (Y ⊓ Z) = extendedLength Y Z := by by_cases w : Y ≲ Z <;> simp [extendedLength, len_inf, w]

theorem modRelLength_eq_sup_add (h : Y ≤ X) (Z) : extendedLength X Z = extendedLength X (Y ⊔ Z) + extendedLength Y Z := by
  by_cases w : X ≲ Z
  · rw [extLength_eq w, extLength_eq (w.trans_le le_sup_right), extLength_eq (h.trans_within w), len_eq_of_le_left h Z, ENNReal.ofReal_add] <;> simp
  by_cases a : X ≲ Y ⊔ Z <;> by_cases b : Y ≲ Z <;> simp [extendedLength, w, a, b]
  exact (w (by within)).elim

theorem modRelLength_act_eq_preact (F : K.Map ι κ) (Y Z) : extendedLength (F.act Y) Z = extendedLength Y (F.submodulePreimage Z) := by
  have e : F.act Y ≲ Z ↔ Y ≲ F.submodulePreimage Z := by simp only [Within, ← act_twist, act_le_iff]
  by_cases w : Y ≲ F.submodulePreimage Z
  swap; simp [extendedLength, e, w]
  have k : sub F.ker ≤ F.submodulePreimage Z := le_trans (by simpa using (preact_act F ⊥).ge) (preact_mono F bot_le)
  rw [extLength_eq w, extLength_eq (e.2 w), ← sup_eq_left.2 k, ← len_act_act F Y _ (w.trans_le le_sup_left)]
  exact congrArg _ (len_congr_right (le_antisymm (le_inf inf_le_left ((act_inf_preact ..).ge.trans (act_mono _ inf_le_right)))
    (inf_le_inf_left _ (act_le_iff.2 le_rfl))))

variable [Datum]

section
variable {A B : Submodule (UnitBallSubring₆ K) (ι → Bop K)}

instance : Nonempty {Z : K.Mod ι // Z ≲ ball 0 ∧ cols Z ≤ A} := ⟨⊥, by simp⟩

theorem colength_le (l : cols Z ≤ A) (b : Z ≲ ball 0 := by within) : colength Y A ≤ extendedLength Y Z := iInf_le_of_le ⟨Z, b, l⟩ le_rfl

theorem colength_mono (h : X ≤ Y) : colength X A ≤ colength Y A := iInf_mono fun _ => modRelLength_mono h le_rfl

theorem colength_cols (b : Y ≲ ball 0) : colength Y (cols Z) = extendedLength Y Z :=
  ((colength_le (Z := Y ⊓ Z) (cols_mono inf_le_right)).trans (modRelLength_inf ..).le).antisymm (le_iInf fun X => modRelLength_mono le_rfl ((cols_le_cols X.2.1).1 X.2.2))

theorem colength_act (t : ι → κ → Bop K) (b : Y ≲ ball 0) (A) : colength ((matMap t).act Y) A = colength Y (cols Y ⊓ A.comap (colMap t)) := by
  refine le_antisymm (le_iInf fun ⟨Z, z, l⟩ => ?_) (le_iInf fun ⟨Z, z, l⟩ => ?_)
  · refine (colength_le ((map_cols t z).ge.trans (Submodule.map_le_iff_le_comap.2 (l.trans inf_le_right))) (matMap_within t z)).trans ?_
    rw [modRelLength_act_eq_preact]; exact modRelLength_mono le_rfl (act_le_iff.1 le_rfl)
  · rw [modRelLength_act_eq_preact, ← modRelLength_inf]
    exact colength_le (by rw [cols_inf, ← comap_cols]; exact inf_le_inf_left _ (Submodule.comap_mono l)) (inf_le_left.trans_within b)

theorem iSup_colength (b : X ≲ ball 0) : ⨆ Y : {Y // Y ≲ ball 0 ∧ cols Y ≤ cols X}, colength Y.1 A = colength X A :=
  le_antisymm (iSup_le fun Y => colength_mono ((cols_le_cols Y.2.1).1 Y.2.2)) (le_iSup_of_le ⟨X, b, le_rfl⟩ le_rfl)

theorem colength_add (h : A ≤ B) (k : B ≤ cols X) : colength X B + ⨆ Y : {Y // Y ≲ ball 0 ∧ cols Y ≤ B}, colength Y.1 A = colength X A := by
  refine le_antisymm (le_iInf fun ⟨Z, z, l⟩ => (ENNReal.add_iSup _).trans_le (iSup_le fun ⟨Y, y, m⟩ => ?_))
    (ENNReal.iInf_add.ge.trans' (le_iInf fun ⟨Y, y, m⟩ => ?_)) <;> have e := modRelLength_eq_sup_add ((cols_le_cols y).1 (m.trans k))
  · exact (add_le_add (colength_le ((cols_sup y z).trans_le (sup_le m (l.trans h))) (y.sup z)) (colength_le l z)).trans (e Z).ge
  refine le_trans ?_ (add_le_add le_rfl (le_iSup _ ⟨Y, y, m⟩))
  exact ENNReal.add_iInf.ge.trans' (iInf_mono fun Z => (e Z).trans_le (add_le_add (modRelLength_mono le_rfl le_sup_left) le_rfl))

end

variable {M M' J : Type*} [AddCommGroup M] [Module (UnitBallSubring₆ K) M] [AddCommGroup M'] [Module (UnitBallSubring₆ K) M'] {A B : Submodule (UnitBallSubring₆ K) M}

theorem le_length {n : ℕ} {π : (Fin n → UnitBallSubring₆ K) →ₗ[UnitBallSubring₆ K] M} (h : LinearMap.range π ≤ A) :
    colength (ball 0) ((LinearMap.ker π).map (intCols K (Fin n))) ≤ length A := by rw [length]; exact le_iSup_of_le n (le_iSup₂_of_le π h le_rfl)

theorem length_le {d : ℝ≥0∞} (h : ∀ (n : ℕ) (x : Fin n → M), (∀ i, x i ∈ A) →
    colength (ball 0) ((LinearMap.ker (Fintype.linearCombination (UnitBallSubring₆ K) x)).map (intCols K (Fin n))) ≤ d) : length A ≤ d := by
  simp only [length, iSup_le_iff]
  intro n π l
  convert h n (fun i => π (Pi.single i 1)) fun _ => l ⟨_, rfl⟩
  ext; simp

theorem le_length' {n : ℕ} {x : Fin n → M} (h : ∀ i, x i ∈ A) :
    colength (ball 0) ((LinearMap.ker (Fintype.linearCombination (UnitBallSubring₆ K) x)).map (intCols K (Fin n))) ≤ length A :=
  le_length (by simpa [Submodule.span_le, Set.range_subset_iff])

@[gcongr] theorem length_mono (h : A ≤ B) : length A ≤ length B := length_le fun _ _ m => le_length' fun i => h (m i)

theorem length_map_free {j : M →ₗ[UnitBallSubring₆ K] ι → Bop K} (i : Function.Injective j) (π : M →ₗ[UnitBallSubring₆ K] M') (A) :
    length (Submodule.map π A) = ⨆ Y : {Y // Y ≲ ball 0 ∧ cols Y ≤ A.map j}, colength Y.1 ((LinearMap.ker π).map j) := by
  have key {n} (x : Fin n → M) : colength (ball 0) ((LinearMap.ker (Fintype.linearCombination (UnitBallSubring₆ K) fun k => π (x k))).map (intCols K (Fin n))) =
      colength ((matMap fun k => j (x k)).act (ball 0)) ((LinearMap.ker π).map j) := by
    have e (c) : colMap (fun k => j (x k)) (intCols K _ c) = j (∑ k, c k • x k) := by simp only [map_sum, map_smul]; rfl
    rw [colength_act _ .rfl, ← range_intCols, ← Submodule.map_comap_eq]
    congr 2; ext c
    rw [Submodule.mem_comap, Submodule.mem_comap, e, ← Submodule.mem_comap, Submodule.comap_map_eq_of_injective i]
    simp [Fintype.linearCombination_apply]
  refine le_antisymm (length_le fun n y m => ?_) (iSup_le fun ⟨Y, b, l⟩ => ?_)
  · choose x m e using m
    rw [← funext e, key]
    exact le_iSup_of_le ⟨_, matMap_within _ .rfl, (span_eq_cols _).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ⟨_, m k, rfl⟩))⟩ le_rfl
  obtain ⟨n, y, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (cols_fg b)
  choose x m k using fun k => l (e.le (Submodule.subset_span ⟨k, rfl⟩))
  rw [← funext k, span_eq_cols] at e
  exact (colength_mono ((cols_le_cols b).1 e.ge)).trans ((key x).ge.trans (le_length' fun k => ⟨_, m k, rfl⟩))

theorem length_map_top (π : (ι → UnitBallSubring₆ K) →ₗ[UnitBallSubring₆ K] M) : length (.map π ⊤) = colength (ball 0) ((LinearMap.ker π).map (intCols K ι)) := by
  rw [length_map_free intCols_injective, Submodule.map_top, range_intCols, iSup_colength .rfl]

theorem relLength_cols {ι : Type} [Finite ι] {Y Z : K.Mod ι} (b : Y ≲ ball 0) : relLength (cols Y) (cols Z) = extendedLength Y Z := by
  have := Fintype.ofFinite ι
  rw [relLength, length_map_free (j := .id) fun _ _ e => e, Submodule.map_id, Submodule.map_id, Submodule.ker_mkQ, iSup_colength b, colength_cols b]

theorem length_eq_zero (h : ∀ x ∈ A, ∀ c : UnitBallSubring₆ K, ‖c.1.unop‖ < 1 → c • x = 0) : length A = 0 := by
  refine nonpos_iff_eq_zero.1 (length_le fun n x m => ?_)
  have c : Filter.Tendsto (fun t : ℝ => ENNReal.ofReal (t * n)) (nhdsWithin 0 (.Ioi 0)) (nhds 0) :=
    ((ENNReal.continuous_ofReal.comp (continuous_mul_const _)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto c (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
  refine (colength_le (Z := ball t) (fun v k => ?_) (ball_within_ball ..)).trans (by rw [extLength_eq, len_ball_ball p.le]; simp)
  have l i := (mem_cols_ball.1 k i).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg Bop.one_lt (neg_neg_of_pos p))
  obtain ⟨d, rfl⟩ := range_intCols.ge (mem_cols_zero.2 fun i => (l i).le)
  apply Submodule.mem_map_of_mem
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
  exact Finset.sum_eq_zero fun i _ => h (x i) (m i) (d i) (l i)

@[simp] theorem length_bot : length (⊥ : Submodule (UnitBallSubring₆ K) M) = 0 := length_eq_zero (by simp)

theorem length_iSup_of_directed {A : J → Submodule (UnitBallSubring₆ K) M} (h : Directed (· ≤ ·) A) : length (⨆ a, A a) = ⨆ a, length (A a) := by
  cases isEmpty_or_nonempty J
  · simp [iSup_of_empty]
  refine le_antisymm (length_le fun n x m => ?_) (iSup_le fun a => length_mono (le_iSup A a))
  choose a m using fun i => (Submodule.mem_iSup_of_directed A h).1 (m i)
  obtain ⟨b, l⟩ := h.finite_le a
  exact le_iSup_of_le b (le_length' fun i => l i (m i))

theorem length_iSup_map {A : J → Submodule (UnitBallSubring₆ K) M} (h : Directed (· ≤ ·) A) (f : M →ₗ[UnitBallSubring₆ K] M') : length ((⨆ a, A a).map f) = ⨆ a, length ((A a).map f) := by
  rw [Submodule.map_iSup]; exact length_iSup_of_directed fun a b => (h a b).imp fun _ => .imp Submodule.map_mono Submodule.map_mono

theorem length_le_of_fg {d : ℝ≥0∞} (h : ∀ B ≤ A, B.FG → length B ≤ d) : length A ≤ d := length_le fun _ x m =>
  (le_length' fun i => Submodule.subset_span (Set.mem_range_self i)).trans
    (h _ (Submodule.span_le.2 (Set.range_subset_iff.2 m)) (Submodule.fg_span (Set.finite_range x)))

theorem length_map_add (f : M →ₗ[UnitBallSubring₆ K] M') (A) : length (Submodule.map f A) + length (A ⊓ LinearMap.ker f) = length A := by
  have h {A : Submodule (UnitBallSubring₆ K) M} (g : A.FG) : length (A.map f) + length (A ⊓ LinearMap.ker f) = length A := by
    obtain ⟨n, π, rfl⟩ := (Submodule.fg_iff_exists_fin_linearMap _ _).1 g
    rw [← Submodule.map_top, ← Submodule.map_comp, Submodule.map_inf_eq_map_inf_comap, ← LinearMap.ker_comp, top_inf_eq, length_map_top, length_map_top,
      length_map_free intCols_injective]
    exact colength_add (Submodule.map_mono (LinearMap.ker_le_ker_comp ..)) (LinearMap.map_le_range.trans range_intCols.le)
  let B (B : {B : Submodule (UnitBallSubring₆ K) M // B.FG ∧ B ≤ A}) := B.1
  have d : Directed (· ≤ ·) B := fun a b => ⟨⟨_, a.2.1.sup b.2.1, sup_le a.2.2 b.2.2⟩, le_sup_left, le_sup_right⟩
  have e : A = ⨆ a, B a := le_antisymm (fun x m => Submodule.mem_iSup_of_mem ⟨_, Submodule.fg_span_singleton x, by simpa⟩
    (Submodule.mem_span_singleton_self x)) (iSup_le fun a => a.2.2)
  rw [e, d.iSup_inf_eq, length_iSup_of_directed d, length_iSup_map d,
    length_iSup_of_directed (A := (B · ⊓ LinearMap.ker f)) fun a b => (d a b).imp fun _ => .imp (inf_le_inf_right _) (inf_le_inf_right _),
    ENNReal.iSup_add_iSup]
  · exact iSup_congr fun a => h a.2.1
  · exact fun a b => (d a b).imp fun c l => by gcongr; exacts [l.1, l.2]

end SteinbergRankThree.Bundles
