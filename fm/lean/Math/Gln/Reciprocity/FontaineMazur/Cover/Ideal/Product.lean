import Gln.Reciprocity.FontaineMazur.Cover.Ideal.Sheaf
import Gln.Reciprocity.FontaineMazur.Cover.Product.LeastSlope
import Gln.Reciprocity.FontaineMazur.Cover.Divisor

noncomputable section

open MeasureTheory Real Set Topology MetricLattice
open Filter hiding map_sup map_inf

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}
  {X : Scales ℕ} [X.IsFar] [law.Along X] {d d' a s ε η η' : ℝ} {S S' : (Pt K → ℝ) → G.Sub} {c c' : ℝ → ℝ} {U U' R : G.Sub}

namespace Ideal

theorem exists_amplified (jets : HasJets V d S c) (pos : 0 < ε) : ∃ m > (0 : ℝ), ∀ {Z N : G.Sub} {a η}, 0 < val Z →
    N ≤ G.tensor.right Z → SlopesGE Sub.deg ⊥ N a → IsSheaf X V d S c (N ⊔ G.tensor.left (S (base c))) (η * val Z) →
    ∃ U, SlopesGE Sub.deg ⊥ U a ∧ IsSheaf X V d S c (U ⊔ G.tensor.left (S (base c))) (m * η) ∧
      ∀ I, |relVal U (G.tensor.left I) - relVal N (G.tensor.left I) / val Z| ≤ ε := by
  obtain ⟨m, hm, h⟩ := exists_lines_copies G pos
  refine ⟨m, hm, fun {Z N a η} hZ le slopes sheaf => ?_⟩
  obtain ⟨k, C, hk, deg, hC, span⟩ := h Z hZ
  obtain ⟨t, hl, hr⟩ : ∃ t : ℕ → Tensor G.toBundle G.toBundle G.toBundle,
      (∀ j A, (t j).left A = (onRight G (IndexRelabelling.factor (some j))).sub A) ∧
      ∀ j A, (t j).right A = G.tensor.right ((G.copy (none : Option ℕ)).sub A) :=
    ⟨fun j => G.tensorOn _ _ (relabelling_ne_trans_odd (f := IndexRelabelling.factor (some j)) (g := IndexRelabelling.factor (none : Option ℕ)) (by simp)),
      fun _ _ => G.tensorOn_left .., fun _ _ => (G.tensorOn_right ..).trans (rename_trans_odd ..)⟩
  have fix : ∀ j I, (t j).left (G.tensor.left I) = G.tensor.left I := by simp [hl]
  let Θ (A : G.Sub) := (Finset.range k).sup fun j => (t j).left A ⊓ (t j).right (C j)
  have rel : ∀ A B W, (∀ j ∈ Finset.range k, (t j).left B ⊓ (t j).right (C j) ≤ W) →
      relVal (Θ A) W ≤ relVal A B / val Z := fun A B W h => by
    refine (relVal_finset_sup_le_sum ..).trans ((Finset.sum_le_sum fun j hj =>
      (relVal_mono le_rfl (h j hj)).trans ((t j).relVal_inf_inf_le ..)).trans ?_)
    simp only [hC, relVal_eq_zero_iff.2 le_rfl, mul_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    nlinarith [relVal_nonneg A B]
  refine ⟨Θ N, ?_, ?_, fun I => abs_le.2 ⟨?_, ?_⟩⟩
  · exact Finset.sup_induction (p := fun U => SlopesGE Sub.deg ⊥ U a) (.refl .bot) (fun _ h _ h' => h.sup h')
      fun j _ => by simpa using (t j).slopesGE_bot slopes ((deg j).slopesGE .bot bot_le)
  · have cond : ∀ W, IsSheaf X V d S c (G.tensor.left (S (base c)) ⊔ G.tensor.right W) 0 := fun W =>
      ⟨_, (jets.hasDefect_condition X G.tensor (isDivisor_base jets.nonneg jets.integrable) le_rfl W).hasLattice⟩
    have term : ∀ j, IsSheaf X V d S c ((t j).left N ⊓ (t j).right (C j) ⊔ G.tensor.left (S (base c))) (η * val Z) := by
      intro j
      rw [sup_comm, ← fix j, (t j).left_sup_inf, fix, hl, hr, sup_comm _ N]
      exact ((sheaf.copy _).inf (cond _)).mono (add_zero _).le
    have hη : 0 ≤ η := nonneg_of_mul_nonneg_left sheaf.nonneg hZ
    refine .mono (η := k * (η * val Z)) ?_ (by nlinarith)
    dsimp only [Θ]
    clear * - cond term
    induction k with
    | zero => simpa using cond ⊥
    | succ k ih =>
      rw [Finset.range_add_one, Finset.sup_insert, sup_sup_distrib_right]
      exact ((term k).sup ih).mono (by push_cast; linarith)
  · have h := rel (G.tensor.right Z) (N ⊔ G.tensor.left I) (Θ N ⊔ G.tensor.left I) fun j hj => by
      rw [(t j).left_sup_inf_right, fix]
      exact sup_le_sup (Finset.le_sup (f := fun j => (t j).left N ⊓ (t j).right (C j)) hj) inf_le_left
    have whole : 1 - ε ≤ val (Θ (G.tensor.right Z)) := by
      refine span.trans (((G.tensor.val_right _).trans (by rw [G.dim_eq, one_mul])).symm.trans_le ?_)
      simp [Θ, hl, hr, map_finset_sup, Function.comp_def, Ground.copy]
    have e : relVal (G.tensor.right Z) (N ⊔ G.tensor.left I) = (1 - val I) * val Z - relVal N (G.tensor.left I) := by
      rw [relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, ← sup_assoc, sup_eq_left.2 le, sup_comm, G.tensor.val_sup]
      simp; ring
    rw [e, sub_div, mul_div_cancel_right₀ _ hZ.ne'] at h
    rw [relVal_eq_val_sup_sub (Θ N), G.tensor.val_left, G.dim_eq]
    linarith [val_sub_val (Θ (G.tensor.right Z)) (Θ N ⊔ G.tensor.left I),
      relVal_nonneg (Θ N ⊔ G.tensor.left I) (Θ (G.tensor.right Z))]
  · linarith [rel N (G.tensor.left I) (G.tensor.left I) fun j _ => inf_le_left.trans (fix j I).le]

structure HasRoom (V : Places P law) (d : ℝ) (S : (Pt K → ℝ) → G.Sub) (c : ℝ → ℝ) (d' s : ℝ) : Prop extends
    HasJets V d S c where
  pos : 0 < s
  slopesGE : SlopesGE Sub.deg ⊥ (S (base c)) (-s)
  exists_null : ∃ N, Weil.IsNullDivisor N ∧ c ≤ N ∧ d' + Weil.deg N < d ∧ Weil.wt N ≤ s

theorem HasRoom.mono {s' : ℝ} (h : HasRoom V d S c d' s) (le : s ≤ s') : HasRoom V d S c d' s' :=
  ⟨h.1, h.pos.trans_le le, h.slopesGE.mono (neg_le_neg le),
    h.exists_null.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans le⟩⟩

variable (X) in
theorem HasRoom.eventually_exists_sheaf (h : HasRoom V d S c d' s) (hS' : IsWeakCurve V d' S')
    (slopes : SlopesGE Sub.deg ⊥ R (-s)) (pos : 0 < ε) : ∀ᶠ Δ in thin K, 0 < deg Δ / d' ∧ ∃ U,
      IsSheaf X V d S c U ε ∧ SlopesGE Sub.deg ⊥ U (-(2 * s)) ∧ G.tensor.left (S (base c)) ≤ U ∧
      ∀ D, IsDivisor D → D ≤ base c → |d * relVal U (G.tensor.left (S D)) -
        lengthMod (X.farDepth V D) (X.old R) (X.farSections S' Δ) / (deg Δ / d')| ≤ ε := by
  have hd := h.curve.pos
  have hs := h.pos
  have hc : IsDivisor (base c : Pt K → ℝ) := isDivisor_base h.nonneg h.integrable
  obtain ⟨c', null, le, lt, wt⟩ := h.exists_null
  obtain ⟨m, hm, amplify⟩ := exists_amplified (X := X) h.1 (ε := ε / 2 / d) (by positivity)
  obtain ⟨η, hη, h₁, h₂, h₃⟩ : ∃ η > 0, η ≤ s ∧ η ≤ ε / 2 ∧ η ≤ ε / m :=
    ⟨min s (min (ε / 2) (ε / m)), by positivity, by simp⟩
  have thinPos : ∀ᶠ Δ in thin K, 0 < deg Δ := eventually_thin.2 ⟨1, one_pos, fun χ _ p _ =>
    eventually_mem_nhdsWithin.mono fun t ht => by rw [deg_smul]; exact mul_pos ht p⟩
  filter_upwards [h.curve.eventually_exists_product hS' X G.tensor null lt slopes wt hη, thinPos]
    with Δ ⟨Z, N, valZ, _, inside, slopes, _, ⟨Y, lattice⟩, profile⟩ hΔ
  have hZ : 0 < val Z := valZ ▸ div_pos hΔ hS'.pos
  have lattice := lattice.restrict h.1 le
  rw [sup_assoc, ← map_sup, sup_eq_right.2 (h.curve.anti hc (isDivisor_base null.nonneg null.integrable)
    (base_mono le))] at lattice
  obtain ⟨U, slopes, sheaf, jets⟩ := amplify hZ inside slopes ⟨_, lattice⟩
  rw [← valZ]
  refine ⟨hZ, _, sheaf.mono ((le_div_iff₀' hm).1 h₃), (slopes.mono (by linarith)).sup ?_, le_sup_right, fun D hD below => ?_⟩
  · exact .mono (a := -s) (by simpa using G.tensor.slopesGE_bot h.slopesGE (.of_neutral .bot)) (by linarith)
  rw [relVal_sup_eq_of_le (G.tensor.left_mono (h.curve.anti hD hc below))]
  have a := (le_div_iff₀' hd).1 (jets (S D))
  have b := (div_le_iff₀ hZ).2 (profile D hD (below.trans (base_mono le)))
  nth_rw 1 [← abs_of_pos hd] at a
  rw [← abs_mul, mul_sub] at a
  rw [← abs_of_pos hZ, ← abs_div, sub_div, mul_div_assoc] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans (by linarith))

end FontaineMazurTheory.Cover.Ideal
