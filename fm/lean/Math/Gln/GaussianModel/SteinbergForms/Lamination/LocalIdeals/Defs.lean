import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
noncomputable section
namespace SteinbergRankThree.Lam.Cuts
open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H ι : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  (L : Cuts K P H)

def vanish (ρ : σ → H → P → ℝ≥0) : L.Sub where
  carrier := {s | ∃ τ, IsWeight τ ∧ L.Le s fun i g z => τ i g z * ρ i g z}
  zero_mem' := ⟨_, .const 1, .zero⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c,
    (b.trans fun _ _ _ => mul_le_mul_left le_sup_left _).add (d.trans fun _ _ _ => mul_le_mul_left le_sup_right _)⟩
  smul_mem' c s := fun ⟨τ, a, b⟩ => by
    obtain ⟨t, h⟩ := mem_span_le.1 (Submodule.smul_mem _ c (Submodule.subset_span (s := {s | L.Le s _}) b))
    exact ⟨_, (IsMetric.size t).1.mul a, by simpa only [mul_assoc] using h⟩

def vanishTo (θ : P → ℝ≥0) (t : ℝ) : L.Sub := L.vanish fun i _ z => θ z ^ expo t i

def boxIdeal (θ : ι → P → ℝ≥0) (t : ι → ℝ) : L.Sub := ⨆ n, L.vanishTo (θ n) (t n)

variable {L} {ρ ρ' τ : σ → H → P → ℝ≥0} {s : L.Fun} {Z : Set H}

theorem only_univ_of_vanish (h : s ∈ L.vanish ρ) : L.only .univ s = s := h.elim fun _ h => h.2.1

theorem vanish_le (w : IsWeight τ) (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, ρ i g z ≤ τ i g z * ρ' i g z) : L.vanish ρ ≤ L.vanish ρ' :=
  fun _ ⟨_, a, b⟩ => ⟨_, a.mul w, b.mono fun R => (l R).mono fun i l g w z m => by grw [l g w z m, mul_assoc]⟩

theorem vanish_mono (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ ρ' i g z) : L.vanish ρ ≤ L.vanish ρ' :=
  vanish_le (.const 1) fun _ => l.mono fun _ l g _ z _ => by simpa using l g z

theorem only_mem_vanish (m : MeasurableSet Z) (h : s ∈ L.vanish ρ) : L.only Z s ∈ L.vanish ρ :=
  Exists.imp (fun _ h => ⟨h.1, h.2.only m fun _ => .of_forall fun _ _ _ _ _ => le_rfl⟩) h

theorem only_mem_vanish_of_le (m : MeasurableSet Z) (h : s ∈ L.vanish ρ) (l : ∀ᶠ i in σ.𝒰, ∀ g ∈ Z, ∀ z, ρ i g z ≤ ρ' i g z) : L.only Z s ∈ L.vanish ρ' :=
  Exists.imp (fun _ h => ⟨h.1, h.2.only m fun _ => l.mono fun _ l g m z _ => mul_le_mul_right (l g m.1 z) _⟩) h

theorem mul_mem_vanish [OpensMeasurableSpace H] {f} (m : IsMult f) (h : s ∈ L.vanish ρ) (w : IsWeight ρ) : L.mul f s ∈ L.vanish ρ :=
  let ⟨_, a, b⟩ := h; ⟨_, m.isWeight.mul a, by simpa only [mul_assoc] using b.mul (a.mul w) m⟩

theorem mem_vanish_one [OpensMeasurableSpace H] : (s ∈ L.vanish fun _ _ _ => 1) ↔ L.only .univ s = s :=
  ⟨only_univ_of_vanish, fun e => let ⟨b, l⟩ := exists_le e; ⟨_, (isMetric_stair b).1, by simpa⟩⟩

theorem only_univ_cut (m : MeasurableSet Z) (s) : L.only .univ (L.only Z s) = L.only Z s := by rw [only_only .univ m, Set.univ_inter]

theorem vanishTo_mono {θ θ' : P → ℝ≥0} (l : ∀ z, θ z ≤ θ' z) (t) : L.vanishTo θ t ≤ L.vanishTo θ' t :=
  vanish_mono (.of_forall fun _ _ z => pow_le_pow_left' (l z) _)

theorem vanishTo_anti {θ : P → ℝ≥0} {t u} (o : ∀ z, θ z ≤ 1) (l : u ≤ t) : L.vanishTo θ t ≤ L.vanishTo θ u :=
  vanish_mono ((scaledExponent_mono l).mono fun _ l _ z => pow_le_pow_right_of_le_one' (o z) l)

theorem mem_vanishTo_of_nonpos [OpensMeasurableSpace H] {θ : P → ℝ≥0} {t} (l : t ≤ 0) (e : L.only .univ s = s) : s ∈ L.vanishTo θ t := by
  simpa [vanishTo, exponent_eq_zero_of_nonpos l, mem_vanish_one]

variable {θ : ι → P → ℝ≥0} {t u : ι → ℝ}

theorem vanishTo_le_boxIdeal (θ : ι → P → ℝ≥0) (t n) : L.vanishTo (θ n) (t n) ≤ L.boxIdeal θ t := le_iSup_of_le n le_rfl
theorem boxIdeal_anti (o : ∀ n z, θ n z ≤ 1) (l : u ≤ t) : L.boxIdeal θ t ≤ L.boxIdeal θ u := iSup_mono fun n => vanishTo_anti (o n) (l n)

theorem only_mem_iSup {α : Sort*} {A : α → L.Sub} (k : ∀ a, ∀ s ∈ A a, L.only Z s ∈ A a) : ∀ s ∈ ⨆ a, A a, L.only Z s ∈ ⨆ a, A a :=
  (iSup_le fun a s m => Submodule.mem_iSup_of_mem a (k a s m) : ⨆ a, A a ≤ .comap (L.only Z) (⨆ a, A a))

theorem only_mem_boxIdeal (m : MeasurableSet Z) (h : s ∈ L.boxIdeal θ t) : L.only Z s ∈ L.boxIdeal θ t :=
  only_mem_iSup (fun _ _ => only_mem_vanish m) s h

theorem only_mem_of_fine [OpensMeasurableSpace H] {M : L.Sub} (m : MeasurableSet Z) (h : ∀ᶠ Y in L.fine, Y.set ⊆ Z → L.only Y.set s ∈ M) : L.only Z s ∈ M := by
  obtain ⟨x, a, e⟩ := fine_induction (L := L) (fun a => ∃ x ∈ M, ∀ z, x z = a * s z) m ⟨0, zero_mem _, by simp⟩
    (fun a b ⟨x, p, q⟩ ⟨y, u, v⟩ => ⟨x + y, add_mem p u, by simp [q, v, add_mul]⟩) (h.mono fun Y h l => ⟨_, h l, only_apply _ _⟩)
  rwa [show L.only Z s = x from DFunLike.ext _ _ fun z => by rw [e, only_apply]]

end SteinbergRankThree.Lam.Cuts
