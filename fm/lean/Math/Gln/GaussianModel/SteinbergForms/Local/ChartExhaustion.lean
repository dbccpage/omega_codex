import Gln.GaussianModel.SteinbergForms.Local.BoundedLeafSaturated
import Gln.GaussianModel.SteinbergForms.Local.TubeEquations
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.NormalTubes
import Gln.GaussianModel.SteinbergForms.Local.Kummer.Main

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Topology Set MvPolynomial
open Kummer (box IsChart)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n a : ℕ} {U : Set (Shtuka Cl n)} {G : Set (Shtuka Cl n → Cl)} {ω ρ : Shtuka Cl n → ℝ} {ι : Type}

abbrev gens (G : Set (Shtuka Cl n → Cl)) : G → Shtuka Cl n → Cl := Subtype.val

namespace Kummer.IsChart
variable (h : IsChart a U G ω)
include h

theorem over_box : U ⊆ box n a ∧ Kummer.generators n a ⊆ G := by
  induction h with
  | base => simp
  | cut _ _ _ _ i => exact ⟨fun _ m => i.1 m.1, i.2.trans (subset_insert ..)⟩

theorem saturated : Saturated U (gens G) := by
  induction h with
  | base => exact saturated_box
  | @cut U G _ f c _ e z _ i =>
    obtain ⟨g, m, e⟩ := e
    obtain ⟨F, E⟩ := exists_of_mem_ring (u := gens G) ((Subring.closure_le (t := (Local.ring _).toSubring)).2 (fun g m => Algebra.subset_adjoin ⟨⟨g, m⟩, rfl⟩) m)
    have k := i.localise F z
    rw [show {y ∈ U | ‖c‖ ≤ ‖eval (gens G · y) F‖} = {y ∈ U | ‖c‖ ≤ ‖f y‖} from sep_ext_iff.2 fun y m => by rw [E, e m]] at k
    have eq (y) (m : y ∈ {y ∈ U | ‖c‖ ≤ ‖f y‖}) : eval (gens G · y) F = f y := by rw [E, e m.1]
    refine Saturated.of_range (u := fun (a : Option G) y => a.elim (c / f y) (gens G · y)) ⟨fun a y m => eq y m ▸ k.le a y m, fun s ε p => ?_⟩ (by ext; simp [Option.range_eq, Function.comp_def])
    exact (k.near s ε p).imp fun Q => .imp (fun r q i y m => eq y m ▸ r q i y m) fun H w l z => (H w l z).imp fun y ⟨m, o⟩ => ⟨m, by simpa only [eq y m] using o⟩

theorem family (i j) : Family (Local.ring (gens G)) U fun z => Roots.up (z.entry i j) :=
  family_box h.over_box.1 (fun i j _ => Algebra.subset_adjoin (Subtype.range_val.ge (h.over_box.2 ⟨mem_polyAlg.1 (entry_mem_polyAlg i j _), by simp⟩))) i j

theorem exhaust (k : IsAbs (Local.ring (gens G)) U ρ) (p : ∀ z, 0 ≤ ρ z) : ∃ (V : ℕ → Set (Shtuka Cl n)) (τ : ℕ → Shtuka Cl n → ℝ) (F : ℕ → Set (Shtuka Cl n → Cl)),
    (∀ l, IsChart a (V l) (F l) (τ l) ∧ V l ⊆ U ∧ ∃ c > 0, ∀ z ∈ V l, c ≤ ρ z) ∧ (∀ c > 0, ∃ l, ∀ z ∈ U, c ≤ ρ z → z ∈ V l) ∧
      ∀ z ∈ U, ρ z ≠ 0 → ∀ η > 0, ∀ᶠ l in atTop, z ∈ V l ∧ τ l z ≤ ω z + η := by
  have ip := inv_p_pos
  obtain ⟨M, M0, b⟩ := k.bdd
  obtain ⟨κ, κ0, κ1⟩ := NormedField.exists_norm_lt ℂ_[ℓ] (div_pos ip M0)
  have one (l : ℕ) : ∃ τ F, IsChart a {z ∈ U | (ℓ : ℝ)⁻¹ ^ (l + 1) ≤ ρ z * ‖κ‖} F τ ∧
      ∀ z ∈ U, (ℓ : ℝ)⁻¹ ^ (l + 1) ≤ ρ z * ‖κ‖ → τ z = ω z + Real.logb (ℓ : ℝ)⁻¹ (ρ z * ‖κ‖) / (l + 1) := by
    obtain ⟨g, m, e⟩ := (k.mul (isAbs_norm (limits.const κ)) p (by simp)).exists_mem (pow_pos ip (l + 1 + 1))
    obtain ⟨P, E⟩ := exists_of_mem_ring m
    obtain ⟨D, D0, f, I, N⟩ := h.saturated.exists_int (f := P) inv_p_lt fun z m => E z ▸ (le_max_left ..).trans ((e z m).trans_le
      (max_le (by grw [b z m, κ1.le, mul_div_cancel₀ _ M0.ne']) (pow_le_of_le_one ip.le inv_p_lt.le (by simp))))
    have lt := pow_lt_pow_right_of_lt_one₀ ip inv_p_lt (l + 1).lt_add_one
    have c : ‖((ℓ : Cl) ^ (l + 1)) ^ D‖ = ((ℓ : ℝ)⁻¹ ^ (l + 1)) ^ D := by simp
    have := h.cut (f := fun z => eval (gens G · z) f) (c := ((ℓ : Cl) ^ (l + 1)) ^ D) ⟨aeval (gens G) f,
      eval₂_mem (fun d _ => Subring.subset_closure (h.over_box.2 ⟨mem_polyAlg.1 (Subalgebra.algebraMap_mem _ _), fun _ _ => I d⟩)) fun g => Subring.subset_closure g.2,
      fun z _ => (comp_aeval_apply (gens G) (Pi.evalAlgHom Cl _ z) f).symm⟩ (by simp [NeZero.ne]) (by rw [c, ← pow_mul]; exact pow_lt_one₀ ip.le inv_p_lt (by positivity))
    refine ⟨_, _, (congrArg (IsChart a · _ _) (sep_ext_iff.2 fun z m => ?_)).mp this, fun z m o => ?_⟩
    · rw [c, N z m, E, pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) D0.ne']
      have := e z m; generalize (ℓ : ℝ)⁻¹ ^ (l + 1 + 1) = u, (ℓ : ℝ)⁻¹ ^ (l + 1) = v at this lt; clear * - this lt; grind
    rw [c, N z m, E, (max_eq_max.1 (e z m)).resolve_right fun k => by linarith [k.2]]
    simp only [Real.logb, Real.log_pow]; push_cast; field_simp
  choose τ F H e using one
  refine ⟨_, τ, F, fun l => ⟨H l, sep_subset .., _, div_pos (pow_pos ip (l + 1)) κ0, fun z m => (div_le_iff₀ κ0).2 m.2⟩,
    fun c p => (exists_pow_lt_of_lt_one (mul_pos p κ0) inv_p_lt).imp fun l o z m k => ⟨m, by grw [pow_le_pow_of_le_one ip.le inv_p_lt.le l.le_succ, o, k]⟩, fun z m o η q => ?_⟩
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one ip.le inv_p_lt).comp (tendsto_add_atTop_nat 1)).eventually_le_const (mul_pos ((p z).lt_of_ne' o) κ0),
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.logb (ℓ : ℝ)⁻¹ (ρ z * ‖κ‖))).comp (tendsto_add_atTop_nat 1)).eventually_le_const q] with l a b
  exact ⟨⟨m, a⟩, by simpa [e l z m a] using b⟩

end Kummer.IsChart

variable [NeZero n]

theorem Moving.translate {S α : Type} {Y : Set S} {u : α → S → Cl} {z : S → Shtuka Cl n} (h : Moving Y u z) (b : GL (Fin n) ℚ_[ℓ]) : Moving Y u fun s => (z s).translate b :=
  ⟨h.saturated, fun i j => by simpa [Shtuka.entry_translate] using family_sum (t := .univ) fun k => (h.family i k).smul (b k j),
    by simpa only [image_image] using h.tame.translate b.det_ne_zero⟩

variable (n) in
def offGraphs : Set (Shtuka Cl n) := {z | log z.base ≠ 0}

theorem translate_mem {z} (m : z ∈ offGraphs n) (b : GL (Fin n) ℚ_[ℓ]) : z.translate b ∈ offGraphs n := by
  simpa [offGraphs, Shtuka.base_translate, b.det_ne_zero] using m

variable (U G) in
structure Suits (b : ι → GL (Fin n) ℚ_[ℓ]) : Prop where
  moving : Moving U (gens G) id
  cut (i : ι) {r : ℝ} : 0 < r → ∀ᶠ C in atTop, IsCut U (gens G) (fun z => tube (z.translate (b i)) r) C

theorem exists_charts [Finite ι] (a : ℕ) (b : ι → GL (Fin n) ℚ_[ℓ]) : ∃ (U : ℕ → ℕ → ℕ → Set (Shtuka Cl n)) (ω : ℕ → ℕ → ℕ → Shtuka Cl n → ℝ),
    (∀ j k l, ∃ G, IsChart a (U j k l) G (ω j k l) ∧ Suits (U j k l) G b) ∧
    (∀ j, ∀ c > 0, ∃ k l, ∀ z ∈ box n a, c ≤ ‖log z.base‖ → (∀ i, c ≤ margin j (z.translate (b i))) → z ∈ U j k l) ∧
    ∀ z ∈ offGraphs n ∩ box n a, ∀ η > 0, ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∀ᶠ l in atTop, z ∈ U j k l ∧ ω j k l z ≤ η := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨V, τ, F, H, X, E⟩ := (IsChart.base (n := n) (a := a)).exhaust (isAbs_norm (limits.log (Shtuka.family_base IsChart.base.family))) (by simp)
  obtain ⟨R, R1, bd⟩ := exists_box_le a
  have mv (k) : Moving (V k) (gens (F k)) id := ⟨(H k).1.saturated, (H k).1.family,
    (image_id _).symm ▸ ⟨⟨R, R1, fun z m => by simpa only [pi_norm_le_iff_of_nonempty] using fun i j => bd _ ((H k).2.1 m i j)⟩, (H k).2.2⟩⟩
  have nn (j) (s : Finset ι) (z : Shtuka Cl n) : 0 ≤ ∏ i ∈ s, margin j (z.translate (b i)) := Finset.prod_nonneg fun _ _ => margin_nonneg ..
  have ab (j k) (s : Finset ι) : IsAbs (Local.ring (gens (F k))) (V k) fun z => ∏ i ∈ s, margin j (z.translate (b i)) := by
    induction s using Finset.cons_induction with
    | empty => simpa using isAbs_norm (limits.const (A := ring (gens (F k))) (Y := V k) 1)
    | cons i s _ h => simpa only [Finset.prod_cons, id] using (((mv k).translate (b i)).abs_margin j).mul h (fun _ => margin_nonneg ..) (nn j s)
  choose U ω G I X' e using fun j k => (H k).1.exhaust (ab j k .univ) (nn j _)
  refine ⟨U, ω, fun j k l => ?_, fun j c p => (X c p).imp fun k h => (X' j k (∏ _ : ι, c) (by positivity)).imp fun l h' z m o q =>
    h' z (h z m o) (by gcongr; exact q _), fun z m η p => ?_⟩
  · obtain ⟨h, s, c, p, o⟩ := I j k l
    have M : Moving (U j k l) (gens (G j k l)) id := ⟨h.saturated, h.family, (mv k).tame.mono (image_mono s)⟩
    refine ⟨_, h, M, fun i r => ?_⟩
    obtain ⟨B, q, L⟩ := (ab j k (Finset.univ.erase i)).bdd
    refine (M.translate (b i)).isCut (j := j) (div_pos p q) fun z m => ?_
    grw [div_le_iff₀ q, o z m, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; exact mul_le_mul_of_nonneg_left (L z (s m)) (margin_nonneg ..)
  filter_upwards [eventually_all.2 fun i => (finite_of_encard_le_coe (encard_margin_eq_zero_le (translate_mem m.1 (b i)))).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with j o
  filter_upwards [E z m.2 (norm_ne_zero_iff.2 m.1) _ (half_pos p)] with k h
  exact (e j k z h.1 (Finset.prod_ne_zero_iff.2 fun i _ => o i) _ (half_pos p)).mono fun l => .imp_right fun l => by linarith [show τ k z ≤ 0 + _ from h.2]

end SteinbergForms.Local
