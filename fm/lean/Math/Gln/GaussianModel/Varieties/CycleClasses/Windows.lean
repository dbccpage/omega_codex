import Gln.GaussianModel.Varieties.CycleClasses.WindowGauge
import Gln.GaussianModel.Varieties.CycleClasses.SmoothedSolutions
import Gln.GaussianModel.Varieties.CycleClasses.SubspaceGap

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function Family TensorProduct
open Omega (rows cross extend IsWindow)
open Fintype (card)

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R}

theorem exists_of_seq {T : ℕ → Type*} [∀ i, Nonempty (T i)] (f : ∀ i, T i → ℝ) {p : ∀ i, T i → Prop}
    (H : ∀ x : ∀ i, T i, Tendsto (fun i => f i (x i)) γ.filter (𝓝 0) → ∀ᶠ i in γ.filter, p i (x i)) : ∃ η > 0, ∀ᶠ i in γ.filter, ∀ x, |f i x| ≤ η → p i x := by
  classical
  by_contra n
  let bad (i m : ℕ) := ∃ x, |f i x| ≤ 1 / (m + 1) ∧ ¬p i x
  have h (m) : ∀ᶠ i in γ.filter, bad i m := (Ultrafilter.eventually_not.2 fun h => n ⟨1 / (m + 1), by positivity, h⟩).mono fun _ h => by simpa [bad] using h
  choose! x a b using fun i (h : bad i 0) => Nat.findGreatest_spec (γ.n i).zero_le h
  have t : Tendsto (fun i => Nat.findGreatest (bad i) (γ.n i)) γ.filter atTop :=
    tendsto_atTop.2 fun m => ((γ.tendsto.eventually_ge_atTop m).and (h m)).mono fun _ h => Nat.le_findGreatest h.1 h.2
  obtain ⟨i, h, k⟩ := ((h 0).and (H x (squeeze_zero_norm' ((h 0).mono a) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t)))).exists
  exact b i h k

theorem exists_steps (a g : ℕ) {d : ℝ} {l : List ℝ} (h : ∀ x ∈ d :: l, 0 < x ∧ x ≤ 1) : ∃ δ : Thick, steps a g δ l.length = l.map (a + a, ·) ++ [(g, d)] := by
  induction l with
  | nil => exact ⟨⟨fun _ => d, fun _ => h d (by simp)⟩, rfl⟩
  | cons x l ih =>
    obtain ⟨⟨δ, m⟩, e⟩ := ih (by grind)
    exact ⟨⟨update δ (l.length + 1) x, by grind⟩, congrArg₂ (fun x l => (a + a, x) :: l) (update_self _ x δ)
      ((steps_congr (δ := update δ (l.length + 1) x) (δ' := δ) l.length (by grind)).trans e)⟩

variable (S γ) in
structure Window (t : ℤ) (L i : ℕ) where
  {κ : Type}
  [fintype : Fintype κ] [nonempty : Nonempty κ]
  A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)
  η : ℝ
  out : IsWindow (γ.n i) t L (η * (card κ * S.volume (γ.n i))) A

attribute [instance] Window.fintype Window.nonempty

instance (t L i) : Nonempty (Window S γ t L i) := ⟨{ κ := Unit, A := ⊥, η := 0, out := ⟨fun _ => bot_le, fun _ => Submodule.fg_bot, by simp +contextual [← Pi.zero_def],
  fun _ _ => by simpa [Omega.defect] using show 0 ≤ rdim R _ from ENNReal.toReal_nonneg⟩ }⟩

theorem exists_realises_rows_inf_eq {t} {b L : ℕ} {n : ℤ} (x : ∀ i, Window S γ t L i) (h : Tendsto (fun i => (x i).η) γ.filter (𝓝 0)) (l : n ≤ b ∧ b + n.toNat ≤ L) {P} (usual : Usual (S.var Qbar) (Pairing.symm P)) :
    ∃ (M : ℕ → (S.var Qbar).Rep R) (_ : ∀ i, Spaced (M i)) (p : Probe (S.var Qbar) γ n), p.P = P ∧ (∀ i, p.w i = card (x i).κ) ∧
      (∀ i, p.A i = (M i).twist ((S.embedded Qbar).degree (S.degree (γ.n i) (t + b)))) ∧
      ∀ i, ∃ V ι, Realises (M i) V ι ∧ rows S R _ (S.degree (γ.n i) (t + b)) ⊓ V = (x i).A b := by
  choose M _ V ι r eq using fun i => (x i).out.exists_rep (S.var Qbar) (.Icc 0 (L + S.width + 1))
  have deg (i j) : j • (axesAt (S.var Qbar) γ id i).deg + (S.embedded Qbar).degree (S.degree (γ.n i) (t + b)) = (S.embedded Qbar).degree (S.degree (γ.n i) (t + (b + j))) := by
    rw [degree_eq, degree_eq, ← add_assoc, add_smul _ j, add_comm]; rfl
  refine ⟨M, ‹_›, ⟨P, usual, ⟨fun i => (M i).twist _⟩, _, fun i => Nat.cast_pos.2 (Fintype.card_pos (α := (x i).κ)), fun j => ?_, fun j k => ?_⟩, rfl, fun _ => rfl, fun _ => rfl,
    fun i => ⟨_, _, r i, eq i _ (by simp; omega)⟩⟩
  · obtain ⟨C, C0, le⟩ := S.exists_finrank_le fun _ => (t + (b + j) : ℤ)
    refine ⟨C, C0.le, fun i => ?_⟩
    rw [dim_twist, deg, (r i).dim, ← γ.vol_stages]
    grw [realModuleDim_mono (inf_le_left.trans (Problem.sol_empty (u := 1)).ge), Problem.rdim_sol_empty_eq_card_mul, le _ _ (S.units_pos (γ.pos i)) (by simp [-Blocks.cast_units])]
    exact le_of_eq (by unfold Stages.vol; ring)
  · refine squeeze_zero (fun i => div_nonneg (div_nonneg (defect_nonneg ..) (Nat.cast_nonneg _)) (γ.volAt_pos S i).le) (fun i => ?_) h
    obtain ⟨a, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b + j by grind)
    rw [div_div, div_le_iff₀ (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (γ.volAt_pos S i)), defect_twist, deg, e]
    refine le_trans (((r i).defect _ _).trans_le ?_) (S.cast_volume _ ▸ (x i).out.defect_le a (by grind))
    rw [show (fun T : Finset (Fin (S.width + 1)) => rows S R _ (fun k => S.degree (γ.n i) (t + a) k + T.card * (S.units (γ.n (id i)) k : ℕ)) ⊓ V i) = fun T => (x i).A (a + T.card) from
      funext fun T => Eq.trans (congrArg (rows S R _ · ⊓ _) (funext fun _ => by dsimp only [Blocks.degree, id]; ring)) (eq i _ (by have := T.card_le_univ; simp at this ⊢; grind))]
    have _ (a) := Module.Finite.iff_fg.2 ((x i).out.fg a)
    rw [rdim_pi_univ_eq_sum]; rfl

theorem Block.near_cross {a₀ a l δ} (B : Block S γ id a l δ) [Fintype α] [DecidableEq α] {W : Problem S F α} (h : γ.RegularFrom a₀ W) {n} (p : Probe (S.var Qbar) γ n)
    (le : B.kernel.radius 3 + margin R (S.var Qbar) ≤ n) {g : ℕ} (big : a₀ + n ≤ g) {κ : ℕ → Type} [∀ i, Fintype (κ i)] {M : ℕ → (S.var Qbar).Rep R} [∀ i, Spaced (M i)]
    {d : ℕ → S.ι → ℤ} {A : ∀ i, Submodule R (κ i → _)} (eq : ∀ i, p.A i = (M i).twist ((S.embedded Qbar).degree (d i)))
    (r : ∀ i, ∃ V ι, Realises (M i) V ι ∧ rows S R _ (d i) ⊓ V = A i) :
    (nullVolumeOrder S γ).times (fun i => S.volAt (γ.n i) ^ (l + 1) * p.w i) fun i => |rdim R (Omega.cross (Omega.extend p.P.left (A i)) (γ.smoothed W p.P.right (steps a g (δ i) l) i).val) -
      pair p.P (B.kernel.cx i) (p.A i) ((reps _ γ (γ.chosenLift W)).twist (axesAt _ γ id) g i)| := by
  have f := (follows_of_regularFrom (X := S.var Qbar) h).mono (j := g - n) (by omega)
  obtain ⟨x, y⟩ := B.near (M := ⟨fun i => p.P.box (p.A i) ((reps _ γ (γ.chosenLift W)).twist (axesAt _ γ id) g i)⟩) (p.defect_box le absorbs f.regular f.small)
  have := Order.add _ x y
  rw [Order.times_times _ B.kernel.pos_le] at this
  refine Order.le _ this fun i => ?_
  obtain ⟨V, ι, r, e⟩ := r i
  have k {a b c d : ℝ} (h : c ∈ Set.Icc a b) (l : a ≤ d) : |c - d| ≤ d - a + (b - a) := abs_le.2 ⟨by linarith only [h.1, h.2], by linarith only [h.2, l]⟩
  rw [← e]
  obtain ⟨_, q⟩ := realises_rep (S.var Qbar) (S.units (γ.n i)) (f.finite i)
  have x := extends_sols p.P.right (S.units (γ.n i)) (f.finite i) (S.degree (γ.n i) g)
  rw [← solutions_eq] at x
  have this (N : (S.var Qbar).Rep R) : ∃ b, p.P.Boxes ((M i).twist ((S.embedded Qbar).degree (d i))) N (p.P.box (p.A i) N) b := eq i ▸ p.P.exists_boxes ..
  obtain ⟨_, b⟩ := this ((reps _ γ (γ.chosenLift W)).twist (axesAt _ γ id) g i)
  have := B.cross i (U := .of (γ.n i) p.P.right (γ.chosenLift W i)) r q (degree_eq ..) x b
  exact k this ((lrank_step _).trans_le (linearMapRealRank_le_src _))

end GaussianVarieties.Class
