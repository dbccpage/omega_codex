import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.ConvergentSums
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.TaylorBounds

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  {A : σ → (P → Cl) → P → Cl} {L : Cuts K P H} {Y : Set H} {x : P} {s : L.Fun} {t : ℝ}

structure Cuts.Absorbs (L : Cuts K P H) (I : L.Sub) : Prop where
  isClosed : IsClosed (I : Set L.Fun)
  only {Z s} : MeasurableSet Z → s ∈ I → L.only Z s ∈ I
  mul {f s} : IsMult f → s ∈ I → L.mul f s ∈ I

theorem Cuts.Absorbs.iInf {ι : Sort*} {I : ι → L.Sub} (h : ∀ k, L.Absorbs (I k)) : L.Absorbs (⨅ k, I k) := by
  refine ⟨by simpa using isClosed_iInter fun k => (h k).isClosed, ?_, ?_⟩ <;> simp only [Submodule.mem_iInf]
  exacts [fun m a k => (h k).only m (a k), fun m a k => (h k).mul m (a k)]

theorem IsReduction.absorbs (h : IsReduction A) (m : MeasurableSet Y) : L.Absorbs (LinearMap.ker (L.only Y * L.app A)) := by
  refine ⟨isClosed_eq ((continuous_only Y).comp (Jets.continuous_app h.isOper)) continuous_const, @fun Z s n => ?_, @fun f s k => ?_⟩ <;>
    simp only [LinearMap.mem_ker, Module.End.mul_apply] <;> intro e
  · rw [← only_app Z h.isOper, only_only m n, Set.inter_comm, ← only_only n m, e, map_zero]
  have a := L.app_congr (h.isOper.comp (k.isOper.comp h.isOper)) (h.isOper.comp k.isOper) <|
    let ⟨_, a, b⟩ := (h.mul.and k.eventually_isFn).exists; b.mono fun i b g c => a i _ g b (c.mono bot_le)
  rw [L.app_comp h.isOper (k.isOper.comp h.isOper), L.app_comp k.isOper h.isOper, L.app_comp h.isOper k.isOper] at a
  rw [← show L.app A (L.mul f (L.app A s)) = L.app A (L.mul f s) from LinearMap.congr_fun a s, only_app _ h.isOper, only_mul _ k, e]; simp

theorem Cuts.Absorbs.op [OpensMeasurableSpace H] {I} (h : L.Absorbs I) (Q : Terms σ P H) (m : s ∈ I) : Q.op L s ∈ I :=
  (Q.hasSum L s).tsum_eq ▸ tsum_mem h.isClosed fun a => h.only (Q.measurable a) (h.mul (Q.isMult a) m)

def Cuts.NearSize (L : Cuts K P H) (Y : Set H) (x : P) (t : ℝ) (s : L.Fun) : Prop :=
  ∃ ρ, IsWeight ρ ∧ L.Le s ρ ∧ (∀ g ∉ Y, ∀ i z, ρ i g z = 0) ∧ ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ core x, ρ i g z ≤ size t i

namespace Terms

variable {Q Q' : Terms σ P H}

def Leads (Q : Terms σ P H) (Y : Set H) (x : P) : Prop := ∃ a, Y ⊆ Q.Z a ∧ SizeLe (Q.f a) 0 0 ∧ (∀ᶠ i in σ.𝒰, ‖Q.f a i x‖₊ = 1) ∧
  ∃ δ < 0, ∀ b ≠ a, (Q.Z b ∩ Y).Nonempty → SizeLe (Q.f b) 0 δ

theorem leads_single {Z : Set H} {f : σ → P → Cl} {m h k} (l : Y ⊆ Z) (b : SizeLe f 0 0) (e : ∀ᶠ i in σ.𝒰, ‖f i x‖₊ = 1) :
    (single (Y := Z) (f := f) m h k).Leads Y x := ⟨(), l, b, e, -1, by simp⟩

theorem Leads.mul (h : Q.Leads Y x) (k : Q'.Leads Y x) : (Q.mul Q').Leads Y x := by
  obtain ⟨⟨a, l, b, e, δ, p, h⟩, a', l', b', e', δ', p', k⟩ := And.intro h k
  refine ⟨(a, a'), Set.subset_inter l l', (b.mul b').mono (by simp), (e.and e').mono (by simp +contextual), δ ⊔ δ', max_lt p p', ?_⟩
  rintro ⟨c, c'⟩ n ⟨g, ⟨u, v⟩, y⟩
  obtain rfl | d := eq_or_ne c a
  · exact (b.mul (k c' (by simpa using n) ⟨g, v, y⟩)).mono (by simp)
  refine ((h c d ⟨g, u, y⟩).mul (u := 0) ?_).mono (by simp)
  obtain rfl | d := eq_or_ne c' a'
  exacts [b', (k c' d ⟨g, v, y⟩).mono p'.le]

theorem Leads.pow (h : Q.Leads Y x) : ∀ n, (Q.pow n).Leads Y x
  | 0 => leads_single (by simp) (by simp [SizeLe]) (by simp)
  | n + 1 => h.mul (h.pow n)

section
variable [OpensMeasurableSpace H]

theorem Leads.exists_contracts (h : Q.Leads Y x) (m : x ∈ region P 0) :
    ∃ f, IsMult f ∧ ∃ δ < 0, ∀ s t, L.NearSize Y x t s → L.NearSize Y x (δ + t) (s - L.mul f (Q.op L s)) := by
  obtain ⟨a, l, b, e, δ, p, h⟩ := h
  obtain ⟨f, k, inv⟩ := exists_near_inverse (f := Q.f a) m ((b.and e).mono fun i h => ⟨⟨Q.isFn a i, by simpa using h.1⟩, h.2⟩)
  have this (R : ℕ) : ∃ t, (R = 0 → t = δ) ∧ ∀ b ≠ a, (Q.Z b ∩ Y).Nonempty → (Q.Z b ∩ closure L.window).Nonempty → SizeLe (Q.f b) R t := by
    obtain _ | R := R
    exacts [⟨δ, by simp, fun b n y _ => h b n y⟩, (Q.exists_sizeLe L.bounded _).imp fun t h => ⟨by simp, fun b _ _ => h b⟩]
  choose c c₀ tail using this
  refine ⟨f, k, -1 ⊔ δ, by simpa, fun s t ⟨ρ, w, b, o, near⟩ => ?_⟩
  have w' : IsWeight fun i g z => stair c i g z * ρ i g z := (isMetric_stair c).toIsWeight.mul w
  have k' := (IsMult.const 1).sub (k.mul (Q.isMult a))
  have r := Q.isScalar.le_tail {a} w w' (fun b n R => by
    filter_upwards [(Finset.range (R + 1)).eventually_all.2 fun R _ => eventually_all.2 fun y => eventually_all.2 (tail R b (by simpa using n) y)]
      with i h g m z r
    by_cases y : g ∈ Y
    · gcongr; exact h (level z) (by simpa [level_le]) ⟨g, m.1, y⟩ ⟨g, m.1, subset_closure m.2⟩ z (level_le.1 le_rfl)
    · simp [o g y]) b
  have e : L.only (Q.Z a) s = s := by
    conv_rhs => rw [← b.only_univ, ← Set.union_compl_self (Q.Z a), only_union (Q.measurable a) (Q.measurable a).compl disjoint_compl_right]
    simpa using (b.only (τ := 0) (Q.measurable a).compl fun _ => .of_forall fun i g m z _ => (o g (fun y => m.1 (l y)) i z).le).eq_zero
  rw [Finset.sum_singleton, only_mul _ (Q.isMult a), e] at r
  replace e : L.mul (fun i z => 1 - f i z * Q.f a i z) = 1 - L.mul f * L.mul (Q.f a) := by
    rw [← Jets.mul_mul k (Q.isMult a), ← Jets.mul_one']; exact Jets.mul_sub' (.const 1) (k.mul (Q.isMult a))
  refine ⟨_, (k'.isWeight.mul w).sup (k.isWeight.mul w'), ?_, by simp +contextual [o], ?_⟩
  · convert ((b.mul w k').trans le_sup_left).sub ((r.mul w' k).trans le_sup_right) using 1; simp [e, op]
  filter_upwards [inv, near] with i inv near g z y
  rw [stair, c₀ _ (Nat.le_zero.1 (level_le.2 (core_subset m y)))]
  grw [(inv z y).1, (inv z y).2, near g z y]; simp [← size_add]

theorem Leads.cancel (h : Q.Leads Y x) (m : MeasurableSet Y) (a : IsFat x A) (e : L.only Y (L.app A (Q.op L s)) = 0) :
    L.only Y (L.app A s) = 0 := by
  classical
  obtain ⟨f, k, δ, p, c⟩ := h.exists_contracts (L := L) a.mem
  have I := a.absorbs (L := L) m
  obtain ⟨t, h⟩ : ∃ t, L.NearSize Y x t (L.only Y s) := by
    obtain ⟨b, l⟩ := exists_le (s := L.only .univ s) (by simp [only_only])
    refine ⟨b 0, _, .ite m (isMetric_stair b).toIsWeight (.const 0), ?_, by simp +contextual, .of_forall fun i g z y => ?_⟩
    · simpa [only_only m] using l.only (τ := fun i g z => if g ∈ Y then stair b i g z else 0) m (by simp +contextual)
    · split <;> simp [stair, Nat.le_zero.1 (level_le.2 (core_subset a.mem y))]
  have r (n : ℕ) : ∃ s', L.NearSize Y x (n * δ + t) s' ∧ L.only Y (L.app A (Q.op L s')) = 0 ∧ L.only Y (L.app A s') = L.only Y (L.app A s) := by
    induction n with
    | zero =>
      refine ⟨L.only Y s, by simpa, ?_, by simp [← only_app Y a.isOper, only_only m m]⟩
      rw [show Q.op L (L.only Y s) = _ from LinearMap.congr_fun (Q.isScalar.commute_only m) s]; exact I.only m e
    | succ n h =>
      obtain ⟨s', b, e, d⟩ := h
      have z : L.only Y (L.app A (L.mul f (Q.op L s'))) = 0 := I.mul k e
      have z' : L.only Y (L.app A (Q.op L _)) = 0 := I.op Q z
      exact ⟨_, by convert c _ _ b using 1; push_cast; ring, by simp [e, z'], by simp [z, d]⟩
  obtain ⟨n, c, b⟩ := a.le
  refine eq_zero_of_le (((IsWeight.const (ℓ ^ 2)).mul IsMetric.height.toIsWeight).power c) fun u => ?_
  obtain ⟨N, l⟩ := exists_lt_nsmul (neg_pos.2 p) (t - u)
  obtain ⟨s', ⟨ρ, w, le, -, near⟩, -, e⟩ := r N
  refine e ▸ (le.app w a.isOper ?_).only m fun _ => .of_forall fun _ _ _ _ _ => le_rfl
  refine b.mono fun 𝕜 b R ε p => ⟨0, near.mono fun i near g _ f k z _ => le_mul_of_one_le_of_le (one_le_size.2 p.le) (b i _ f ⟨k.1, fun z y => ?_⟩ z)⟩
  grw [k.2 z (core_subset a.mem y), near g z y]; rw [nsmul_eq_mul] at l; exact size_mono (by linarith)

end

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {j : Cocycle σ P Γ} {ρ : σ → P → ℝ≥0}

structure Falls (Q : Terms σ P H) (j : Cocycle σ P Γ) (Y : Set H) (ρ : σ → P → ℝ≥0) : Prop where
  bounded : IsCompact (closure Y)
  subset (a) : Q.Z a ⊆ Y
  isWeight : IsWeight fun i (_ : H) => ρ i
  keeps : j.Keeps fun i (_ : H) => ρ i
  le : ∃ c > 0, Q.IsBoundedByWeight fun i z => (height z)⁻¹ ^ expo c i * ρ i z

namespace Falls
variable (h : Q.Falls j Y ρ)

include h in
theorem decays : Q.Decays j := by
  obtain ⟨c, p, l⟩ := h.le
  have w := h.isWeight
  refine ⟨⟨_, h.bounded, fun a => (h.subset a).trans subset_closure⟩, _, l, h.keeps.decays (t := 0) w (by ordinary) (half_pos p) ?_⟩
  filter_upwards [eventually_mul_lt_exponent (half_lt_self p)] with i e g z
  rw [size_zero, one_mul, ← NNReal.rpow_natCast]
  exact mul_le_mul' (NNReal.rpow_le_rpow_of_exponent_ge (by simp) (inv_le_one_of_one_le₀ (by simp)) e.le) le_rfl

abbrev series : Terms σ P H := h.decays.series

theorem exists_series_le : ∃ c > 0, ∀ a R, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖h.series.f a i z‖₊ ≤ (height (a.1⁻¹ • z))⁻¹ ^ expo c i * ρ i z := by
  refine h.le.imp fun c ⟨p, l⟩ => ⟨p, fun a R => ?_⟩
  obtain ⟨R', r⟩ := have := IsFoliation.leafAction (P := P) (Γ := Γ) (H := H); exists_region_smul P a.1⁻¹ R
  obtain ⟨g, -⟩ := (IsFoliation.transversal (P := P) (Γ := Γ) (H := H)).dense
  filter_upwards [l a.2 R', h.keeps a.1] with i l k z m
  change ‖_ * _‖₊ ≤ _
  grw [nnnorm_mul, l _ (r z m), mul_left_comm, k g z]

theorem series_le : h.series.IsBoundedByWeight ρ := let ⟨_, _, l⟩ := h.exists_series_le; fun a R => (l a R).mono fun _ l z m =>
  (l z m).trans (mul_le_of_le_one_left' (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ (by simp))))

theorem leads (k : Q.Leads Y x) (o : ∀ i, ∀ z ∈ region P 0, ρ i z = 1)
    (far : ∀ γ : Γ, ∀ g ∈ Y, γ • g ∈ Y → ∀ z ∈ region P 1, γ • z ∈ region P 1 → γ = 1) : h.series.Leads Y x := by
  obtain ⟨⟨a, l, b, e, δ, p, k⟩, c, q, d⟩ := And.intro k h.exists_series_le
  have one (f : σ → P → Cl) : j.orbit f 1 = f := by ext; simp [Cocycle.orbit, j.one]
  refine ⟨(1, a), by simpa, by simpa [one], by simpa [one], δ ⊔ -(c / 2), by simp [*], ?_⟩
  rintro ⟨γ, b⟩ n ⟨g, u, v⟩
  obtain rfl | n' := eq_or_ne γ 1
  · simpa [one] using (k b (by simpa using n) ⟨g, by simpa using u, v⟩).mono le_sup_left
  refine .mono ?_ le_sup_right
  filter_upwards [d (γ, b) 0, inv_pow_exponent_le_size (neg_lt_neg (half_lt_self q))] with i d s z m
  grw [d z m, o i z m, mul_one, ← s]; gcongr
  · exact ell_pos
  exact le_of_not_ge fun l => n' (inv_eq_one.1 (far _ g v (h.subset b (Set.mem_smul_set_iff_inv_smul_mem.1 u)) z (region_mono zero_le m)
    (by simpa [mem_region_iff_height])))

end Falls

end Terms

end SteinbergRankThree.Lam
