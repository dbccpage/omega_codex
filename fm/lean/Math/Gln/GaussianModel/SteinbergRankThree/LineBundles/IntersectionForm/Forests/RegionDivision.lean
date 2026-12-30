import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.RegularSubmodules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Trees
open Half Lam Finset Filter
open scoped NNReal

variable [Datum] {P ι κ : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {ω μ ν : P → ℝ≥0} {f : P → Cl} {k : ℕ} {ε : ℝ≥0}

variable (𝕜 Y ω) in
def twists (μ : P → ℝ≥0) (k : ℕ) := Sec 𝕜 Y (μ * ω ^ k)

theorem twists_mono (l : μ ≤ ν) (k) : twists 𝕜 Y ω μ k ≤ twists 𝕜 Y ω ν k := Sec_mono .rfl fun z _ => mul_le_mul_left (l z) _

theorem graded_twists {θ : κ → P → Cl} (h : ∀ c, θ c ∈ Sec 𝕜 Y ω) (μ) : Graded θ (twists 𝕜 Y ω μ) := fun c k f m => by
  rw [twists, pow_succ', mul_left_comm]; exact mul_mem_Sec (h c) m

theorem eventually_regular [Fintype κ] [LinearOrder κ] (d : Domain 𝕜 Y) {𝓡 : Finset (P → ℝ≥0)} (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) {θ : κ → P → Cl}
    (a : ∀ c, IsFn 𝕜 (θ c)) (e : ∀ z ∈ Y, univ.sup (‖θ · z‖₊) = ω z) :
    ∀ᶠ n : ℕ in atTop, ∀ τ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ μ, Set.EqOn μ (τ * ω ^ n) Y → ∀ m : ℕ,
      Regular θ (twists 𝕜 Y ω ((ℓ : ℝ≥0)⁻¹ ^ m • μ)) (twists 𝕜 Y ω μ) := by
  filter_upwards [eventually_forall_ge_atTop.2 (d.koszul_exact h a e)] with n h τ t μ e m k
  have x (r : ℝ≥0) (j) : twists 𝕜 Y ω (r • μ) (k + j) = Sec 𝕜 Y (r • (τ * ω ^ (n + k + j))) := Sec_congr fun z i => by simp [e i]; ring
  have y := x 1
  simp only [one_smul] at y
  simpa only [x, y, sum_const, smul_eq_mul, mul_one, pow_zero, one_smul] using h (n + k) le_self_add τ t (fun _ => 1) θ 0 one_pos (by simp) m

theorem _root_.SteinbergRankThree.Bundles.OnChart.mem {θ} (h : OnChart 𝕜 Y ω θ (μ * ω ^ k) f) (p : ∃ c > 0, ∀ z ∈ Y, c ≤ (ν * ω ^ k) z) :
    f ∈ onChart θ (fun k => twists 𝕜 Y ω μ k ⊔ twists 𝕜 Y ω ν k) k := by
  obtain ⟨c, p, l⟩ := p
  refine (h c p).mono fun j h => ?_
  simp only [twists, pow_add, ← mul_assoc]
  exact sup_le_sup_left (Sec_mono .rfl fun z m => mul_le_mul_left (l z m) _) (Sec 𝕜 Y _) h

theorem divides [DecidableEq ι] (d : Domain 𝕜 Y) {n : ι → ℕ} {θ : ∀ c, Fin (n c) → P → Cl} (fn : ∀ c a, IsFn 𝕜 (θ c a))
    (sup : ∀ c, ∀ z ∈ Y, univ.sup (‖θ c · z‖₊) = ω z) {ρ : ι → P → ℝ≥0} (le : ∀ c, ρ c ≤ 1) (pos : ∀ z ∈ Y, 0 < μ z ∧ 0 < ω z)
    (nef : ∀ U, NefOn 𝕜 Y (μ * ∏ c ∈ U, ρ c)) {W : ι → (P → ℝ≥0) → Prop} (div : ∀ c a, HasDivision 𝕜 Y ω (θ c a) (W c) (ρ c)) (depth : ι → ℕ)
    (lev : ∀ c U (r : ℝ≥0) (k : ℕ), (∀ b ∈ U, b ≠ c ∧ depth b ≤ depth c) → W c ((r • (μ * ∏ b ∈ U, ρ b)) * ω ^ k)) (m N : ℕ)
    (reg : ∀ c U, Regular (θ c) (twists 𝕜 Y ω ((ℓ : ℝ≥0)⁻¹ ^ m • μ)) (twists 𝕜 Y ω (μ * ∏ b ∈ U, ρ b))) (E S : Finset ι)
    (above : ∀ c ∈ E, ∀ b ∈ S, b ≠ c ∧ depth b ≤ depth c) (k) :
    twists 𝕜 Y ω (μ * ∏ b ∈ S, ρ b) k ⊓ ((⨆ c ∈ E, twists 𝕜 Y ω ((ℓ : ℝ≥0) ^ N • (μ * ρ c)) k) ⊔ twists 𝕜 Y ω ((ℓ : ℝ≥0)⁻¹ ^ m • μ) k) ≤
      (⨆ c ∈ E, twists 𝕜 Y ω (μ * ∏ b ∈ insert c S, ρ b) k) ⊔ twists 𝕜 Y ω ((ℓ : ℝ≥0)⁻¹ ^ m • μ) k := by
  induction E using Finset.strongInduction generalizing S k with | _ E ind
  obtain rfl | ne := E.eq_empty_or_nonempty
  · simp
  let X U := twists 𝕜 Y ω (μ * ∏ b ∈ U, ρ b)
  let Z := twists 𝕜 Y ω ((ℓ : ℝ≥0)⁻¹ ^ m • μ)
  let J (E : Finset ι) k := (⨆ c ∈ E, twists 𝕜 Y ω ((ℓ : ℝ≥0) ^ N • (μ * ρ c)) k) ⊔ Z k
  let A (E S : Finset ι) k := (⨆ c ∈ E, X (insert c S) k) ⊔ Z k
  change ∀ D ⊂ E, ∀ S : Finset ι, _ → ∀ k, X S k ⊓ J D k ≤ A D S k at ind
  change X S k ⊓ J E k ≤ A E S k
  obtain ⟨c, ce, leaf⟩ := E.exists_max_image depth ne
  have gr := graded_twists (Koszul.mem_of_sup (fn c) (sup c))
  have grA (E S) : Graded (θ c) (A E S) := .sup (.iSup fun _ => .iSup fun _ => gr _) (gr _)
  have anti {U U'} (l : U ⊆ U') (k) : X U' k ≤ X U k := twists_mono (mul_le_mul_right (prod_le_prod_of_subset_of_le_one l fun _ _ _ => le _) _) k
  have regA (D) (l : D ⊆ E) (S) (a : ∀ c ∈ D, ∀ b ∈ S, b ≠ c ∧ depth b ≤ depth c) : Regular (θ c) Z (A D S) := by
    induction D using Finset.induction_on_min_value depth generalizing S with
    | empty => simpa [A] using Regular.self
    | insert r D o low i =>
      obtain ⟨re, l⟩ := insert_subset_iff.1 l
      have a := (forall_mem_insert .. |>.1 a).2
      have a' (c) (x : c ∈ D) : ∀ b ∈ insert r S, b ≠ c ∧ depth b ≤ depth c := by grind
      convert (i l S a).sup ((reg c (insert r S)).sup_self (gr _)) (i l _ a') (grA _ _) (.sup (gr _) (gr _)) (fun _ => le_sup_right) fun k =>
        le_antisymm (le_inf (sup_le_sup_right (iSup₂_mono fun _ _ => anti (by grind) k) _) (sup_le_sup_right (iSup₂_le fun _ _ => anti (subset_insert ..) k) _)) ?_
        using 2 with k
      · simp only [A, Finset.iSup_insert]; change _ = _ ⊔ (X _ k ⊔ Z k); order
      change A D S k ⊓ (X _ k ⊔ Z k) ≤ _
      rw [← inf_sup_assoc_of_le _ le_sup_right, inf_comm]
      refine sup_le (le_trans (inf_le_inf_left _ (sup_le_sup_right (iSup₂_mono fun b _ => ?_) _)) (ind D ⟨l, fun h => o (h re)⟩ _ a' k)) le_sup_right
      exact (anti (U := {b}) (by simp) k).trans (twists_mono (fun z => by simpa using le_mul_of_one_le_left' (one_le_pow₀ one_lt_ell.le)) k)
  have isFn (E S k) : A E S k ≤ Sec 𝕜 ∅ 0 := sup_le (iSup₂_le fun _ _ _ h => ⟨h.1, nofun⟩) fun _ h => ⟨h.1, nofun⟩
  refine fun f ⟨x, y⟩ => (regA E subset_rfl S above).mem (grA _ _) (fun _ => le_sup_right) (F := {f | IsFn 𝕜 f}) (fun a _ h => (fn c a).mul h)
    (fun k f a g b h => ⟨IsFn.sub a (isFn _ _ _ b).1, fun z i => le_of_mul_le_mul_right ?_ (pos z i).2⟩) x.1 fun a => ?_
  · nth_rw 1 [← sup c z i]; rw [NNReal.mul_finset_sup]
    exact Finset.sup_le fun a _ => by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using (h a).2 z i
  have nef' (t : ℤ) (U k) : NefOn 𝕜 Y ((ℓ : ℝ≥0) ^ t • (μ * ∏ b ∈ U, ρ b) * ω ^ k) :=
    (((isFn_const (P := P) (zpow_mem (natCast_mem 𝕜 ℓ) (-t))).nefOn.mul (nef U)).mul ((Koszul.nefOn_of_sup (fn c) (sup c)).pow k)).congr fun _ _ => by simp
  have low : ∃ c > 0, ∀ z ∈ Y, c ≤ ((ℓ : ℝ≥0)⁻¹ ^ m • μ * ω ^ k) z :=
    d.exists_pos (by simpa using nef' (-m) ∅ k) fun z i => mul_pos (mul_pos (pow_pos (inv_pos.2 ell_pos) _) (pos z i).1) (pow_pos (pos z i).2 _)
  obtain ⟨T, lin, kill, keep⟩ := div c a
  replace keep (t : ℤ) (U) (u : ∀ b ∈ U, b ≠ c ∧ depth b ≤ depth c) {ν} (e : (ℓ : ℝ≥0) ^ t • (μ * ∏ b ∈ U, ρ b) = ν) {f} (h : f ∈ twists 𝕜 Y ω ν k) :
      T f ∈ onChart (θ c a) (fun k => twists 𝕜 Y ω ν k ⊔ Z k) k ∧ f - T f ∈ onChart (θ c a) (fun k => twists 𝕜 Y ω (ν * ρ c) k ⊔ Z k) k := by
    subst e
    obtain ⟨p, q⟩ := keep _ (lev c U _ k u) (nef' t U k) ((nef' t (U.cons c fun h => (u c h).1 rfl) k).congr fun _ _ => by rw [prod_cons]; simp; ring) f h
    exact ⟨p.mem low, OnChart.mem (by rwa [mul_right_comm]) low⟩
  let M : Submodule 𝕜.int (P → Cl) :=
    { carrier := {f | IsFn 𝕜 f ∧ T f ∈ onChart (θ c a) (J (E.erase c)) k}
      zero_mem' := ⟨isFn_zero, by simp [show T 0 = 0 by simpa using lin.smul (zero_mem 𝕜) x.1]⟩
      add_mem' p q := ⟨p.1.add q.1, lin.add p.1 q.1 ▸ add_mem p.2 q.2⟩
      smul_mem' t _ p := ⟨(isFn_int t).mul p.1, (congrArg (· ∈ _) (lin.smul t.2.1 p.1)).mpr (Submodule.smul_mem _ t p.2)⟩ }
  have into : J E k ≤ M := by
    refine sup_le (iSup₂_le fun b i f h => ⟨h.1, ?_⟩) fun f h => ⟨h.1, onChart_mono (fun _ => sup_le le_sup_right le_sup_right) (keep (-m) ∅ (by simp) (by simp) h).1⟩
    obtain rfl | e := eq_or_ne b c
    · obtain ⟨B, l⟩ := d.exists_le (nef' N ∅ k)
      refine onChart_mono (fun k => le_sup_of_le_right (sup_le (twists_mono zero_le k) le_rfl)) (OnChart.mem (μ := 0) ?_ low)
      rw [zero_mul]; exact kill B f (Sec_mono .rfl (fun z i => le_of_eq_of_le (by simp; ring) (mul_le_mul_left (l z i) _)) h)
    · exact onChart_mono (fun _ => sup_le_sup_right (le_iSup₂_of_le b (mem_erase.2 ⟨e, i⟩) le_rfl) _) (keep N {b} (by simp [e, leaf b i]) (by simp) h).1
  obtain ⟨p, q⟩ := keep 0 S (above c ce) (by simp) x
  rw [← sub_add_cancel f (T f)]
  refine add_mem (onChart_mono (fun k => sup_le_sup_right (le_iSup₂_of_le c ce (twists_mono ?_ k)) _) q) ?_
  · rw [prod_insert fun h => (above c ce c h).1 rfl]; exact le_of_eq (by ring)
  refine (Eventually.and p (into y).2).mono fun j h => (?_ : (X S _ ⊔ Z _) ⊓ J _ _ ≤ _) h
  rw [sup_comm, sup_inf_assoc_of_le _ le_sup_right]
  exact sup_le le_sup_right ((ind _ (erase_ssubset ce) S (fun b i => above b (mem_of_mem_erase i)) _).trans
    (sup_le_sup_right (biSup_mono fun _ => mem_of_mem_erase) _))

end SteinbergRankThree.Bundles.Trees
