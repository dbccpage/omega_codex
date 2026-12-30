import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Rigidity
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.LengthsAtDepth
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.RandomOperators

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) {s t θ : ℝ} {J : Type} [Fintype J] {D E : Filling.Divisor n}

def Above (t : ℝ) (f : Y.Pt → Bop K) : Prop := ∀ᶠ y in Y.gauss.mean.ae, Deep t (f y)

def meanValuationCount (t : ℝ) (f : Y.Pt → Bop K) : ℝ := Y.gauss.mean fun y => (f y).count t

variable {Y} {f g : Y.Pt → Bop K}

namespace Above

theorem mono (h : Above Y t f) (l : s ≤ t := by linarith) : Above Y s f := Eventually.mono h fun _ h => h.mono l
theorem congr (h : Above Y t f) (e : f =ᶠ[Y.gauss.mean.ae] g) : Above Y t g := (e.and h).mono fun _ h => h.1 ▸ h.2
protected theorem zero : Above Y t 0 := .of_forall fun _ => .zero
protected theorem one : Above Y 0 1 := .of_forall fun _ => .one
protected theorem pw (t) : Above Y t (pw t) := .of_forall fun _ => .power t
protected theorem add (h : Above Y t f) (k : Above Y t g) : Above Y t (f + g) := (h.and k).mono fun _ h => h.1.add h.2
protected theorem sub (h : Above Y t f) (k : Above Y t g) : Above Y t (f - g) := (h.and k).mono fun _ h => h.1.sub h.2
protected theorem neg (h : Above Y t f) : Above Y t (-f) := Eventually.mono h fun _ => .neg
protected theorem perm (h : Above Y t f) (σ : Equiv.Perm Site) : Above Y t (σ • f) := Eventually.mono h fun _ h => h.perm σ
protected theorem mul (h : Above Y s f) (k : Above Y t g) (l : θ ≤ s + t := by linarith) : Above Y θ (f * g) := (h.and k).mono fun _ h => h.1.mul h.2 l

protected theorem sum {α : Type*} {u : Finset α} {f : α → _} (h : ∀ j, Above Y t (f j)) : Above Y t (∑ j ∈ u, f j) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero fun j _ => h j

theorem meanValuationCount_of_above (h : Above Y t f) (l : s < t := by linarith) : meanValuationCount Y s f = 0 :=
  (Y.gauss.mean.congr_ae (g := fun _ => 0) (Eventually.mono h fun _ h => ((h.small le_rfl).count_le l).antisymm (Bop.count_nonneg ..))).trans (by simp)

theorem length_eq (h : Above Y 0 f) (θ) : Y.gauss.length 0 θ f = Y.gauss.mean fun y => dep θ (f y).lattice ⊥ :=
  Y.gauss.mean.congr_ae (Eventually.mono h fun _ _ => by simp [dep, lenIn])

end Above

theorem integral_iff (z : Y.gauss.height D = 0) : Y.Integral D f ↔ f ∈ Y.forms D ∧ Above Y 0 f := by
  have e (m : f ∈ Y.forms D) := Y.gauss.vanishes_iff_ae (t := 0) m
  simp only [z, sub_zero, ← deep_iff, ← Frames.List.integral_iff, Fibre.integral_iff] at e
  exact ⟨fun h => ⟨h.mem, (e h.mem).1 h⟩, fun h => (e h.1).2 h.2⟩

attribute [scoped simp] height_std height_div

theorem _root_.SteinbergForms.Filling.Forms.Integral.above (h : Y.Integral D f) (z : Y.gauss.height D = 0 := by simp) : Above Y 0 f := ((integral_iff z).1 h).2

theorem widen (h : Y.Integral D f) (l : D ≤ E) (z : Y.gauss.height D = 0 := by simp [*]) (e : Y.gauss.height E = 0 := by simp [*]) : Y.Integral E f :=
  (integral_iff e).2 ⟨Y.forms_mono l h.mem, h.above z⟩

theorem meanValuationCount_nonneg (t) (f : Y.Pt → Bop K) : 0 ≤ meanValuationCount Y t f := Y.gauss.mean.nonneg fun _ => Bop.count_nonneg ..
theorem tally_mono (f : Y.Pt → Bop K) (l : s ≤ t) : meanValuationCount Y s f ≤ meanValuationCount Y t f := Y.gauss.mean.mono fun _ => Bop.count_mono _ l
theorem meanValuationCount_le_rank (t) (f : Y.Pt → Bop K) : meanValuationCount Y t f ≤ Y.gauss.rank f := Y.gauss.mean.mono fun _ => Bop.count_le_rank ..
theorem meanValuationCount_sub_comm (t) (f g : Y.Pt → Bop K) : meanValuationCount Y t (f - g) = meanValuationCount Y t (g - f) := by rw [← neg_sub]; simp only [meanValuationCount, Pi.neg_apply, Bop.count_neg]

theorem meanValuationCount_add_le (t) (f g : Y.Pt → Bop K) : meanValuationCount Y t (f + g) ≤ meanValuationCount Y t f + meanValuationCount Y t g :=
  (Y.gauss.mean.mono fun y => Bop.count_add_le t (f y) (g y)).trans_eq (Weight.map_add ..)

theorem lenIn_mem (a : Bop K) (l : s ≤ t) : lenIn s t a ∈ Set.Icc ((t - s) * a.count s) ((t - s) * a.count t) := by
  have e := len_split (ball s) (inf_le_left : a.lattice ⊓ ball t ≤ _) (by simpa using a.lattice_within_ball t)
  rw [len_inf, sup_eq_right.2 (inf_le_of_right_le (ball_le_ball l)), inf_comm _ (ball t), len_inf_of_le inf_le_left] at e
  convert a.len_sub_len_mem l using 1
  unfold lenIn Bop.len; linarith

theorem length_mem (f : Y.Pt → Bop K) (l : s ≤ t) : Y.gauss.length s t f ∈ Set.Icc ((t - s) * meanValuationCount Y s f) ((t - s) * meanValuationCount Y t f) := by
  simp only [meanValuationCount, ← Weight.const_mul]
  exact ⟨Y.gauss.mean.mono fun _ => (lenIn_mem _ l).1, Y.gauss.mean.mono fun _ => (lenIn_mem _ l).2⟩

theorem deep_of_forall {a : Bop K} (h : ∀ s : ℚ, s < t → Deep s a) : Deep t a := by
  have c : Continuous fun s : ℝ => (SteinbergRankThree.Datum.ℓ : ℝ) ^ (-s) := (Real.continuous_const_rpow (one_pos.trans Bop.one_lt).ne').comp continuous_neg
  exact ge_of_tendsto (x := 𝓝[<] t) c.continuousWithinAt (eventually_nhdsWithin_of_forall fun _ l => let ⟨q, u, v⟩ := exists_rat_btwn l; (h q v).mono u.le)

theorem slowly {β : Type*} {𝒰 : Filter ℕ} [u : Unbounded 𝒰] {l : Filter β} [l.IsCountablyGenerated] {P : β → ℕ → Prop} (h : ∃ᶠ b in l, ∀ᶠ i in 𝒰, P b i) :
    ∃ b : ℕ → β, Tendsto b 𝒰 l ∧ ∀ᶠ i in 𝒰, P (b i) i := by
  classical
  obtain ⟨b, t, h⟩ := frequently_iff_seq_forall.1 h
  obtain ⟨f, u⟩ := u.out
  exact ⟨fun i => b (Nat.findGreatest (fun k => P (b k) i) (f i)), t.comp (tendsto_atTop.2 fun k => ((u.eventually_ge_atTop k).and (h k)).mono fun _ h => Nat.le_findGreatest h.1 h.2),
    (h 0).mono fun i => Nat.findGreatest_spec (P := fun k => P (b k) i) (Nat.zero_le _)⟩

theorem exists_slow {𝒰 : Filter ℕ} [Unbounded 𝒰] {P : ℝ → ℕ → Prop} (h : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ i in 𝒰, P ε i) :
    ∃ e : ℕ → ℝ, Tendsto e 𝒰 (𝓝 0) ∧ (∀ i, e i ∈ Set.Ioc 0 1) ∧ ∀ᶠ i in 𝒰, P (e i) i := by
  classical
  obtain ⟨e, t, h⟩ := slowly h.frequently
  have k : ∀ᶠ i in 𝒰, e i = if e i ∈ Set.Ioc 0 1 then e i else 1 := (t.eventually_mem (Ioc_mem_nhdsGT one_pos)).mono fun _ h => by simp only [h, ↓reduceIte]
  exact ⟨_, (t.mono_right nhdsWithin_le_nhds).congr' k, fun _ => by split; exacts [‹_›, by simp], (k.and h).mono fun _ h => h.1 ▸ h.2⟩

theorem of_pos {P : ℝ → Prop} (h : ∀ ε > 0, P ε) : ∀ᶠ ε in 𝓝[>] 0, P ε := eventually_nhdsWithin_of_forall h

variable (Y)

structure Nearly where
  Near : ℝ → (Y.Pt → Bop K) → Prop
  trans {ε δ f g} : Near ε f → 2 * Y.gauss.rank (g - f) + ε ≤ δ → Near δ g
  add {ε δ f g} : Near ε f → Near δ g → Near (ε + δ) (f + g)
  mul {ε δ f g} : Near ε f → Near δ g → Near (ε + δ) (f * g)
  perm {ε f} (g : Equiv.Perm Site) : Near ε f → Near ε (g • f)
  inverse {ε f} (g) : Near ε f → Near (2 * Y.gauss.rank (1 - f * g) + ε) g
  neg_one : Near 0 (-1)
  power (t : ℝ) : Near 0 (pw t)
  packing (k : ℕ) : ∃ P : FilledFibreForms.Packing K (Fin (k + 1)) ∅, ∀ i, Near 0 (fun _ => P.u i) ∧ Near 0 fun _ => P.w i
  sites {ε f} : Near ε f → ∃ S : Set Site, S.Countable ∧ ∀ g : Y.Pt → Equiv.Perm Site, (∀ y, ∀ s ∈ S, g y s = s) → Y.gauss.rank ((fun y => g y • f y) - f) ≤ ε
  general {J : Type} [Fintype J] {f : J → Y.Pt → Bop K} {θ ε} : 0 < θ → 0 < ε → (∀ j, Near ε (f j) ∧ ∀ y, Deep 0 (f j y)) →
    ∃ a : J → Bop K, (∀ j, Deep 0 (a j) ∧ Near 0 fun _ => a j) ∧
      (Y.gauss.mean fun y => dep θ (values f y) (∑ j, f j y * a j).lattice) ≤ 2 * θ * (Fintype.card J + 1) * ε

variable [NeZero n]

theorem off_empty {P : Type} (a : P → Bop K) : Off ∅ a := fun _ => by rw [Set.compl_empty]; exact on_univ _
theorem std_le {u w : Fin 2 → ℝ} (l : u ≤ w) : std n u ≤ std n w := by simpa using Divisor.std_nonneg (n := n) (sub_nonneg.2 l)

def Form (w : Fin 2 → ℝ) (f : Y.Pt → Bop K) : Prop := Y.Integral (std n w) f ∧ Off Y.sites f

def image (u w : Fin 2 → ℝ) (s : J → Y.Pt → Bop K) := Finset.univ.sup fun j => (Y.act (std n u) (std n w) (s j)).act (ball 0)

def gap (θ : ℝ) (u w : Fin 2 → ℝ) (s : J → Y.Pt → Bop K) : ℝ := θ * rk (Y.frame (std n (u + w))) - len (image Y u (u + w) s) (ball θ)

variable {Y}

def IsRationalToDepth (R : Subring (Y.Pt → Bop K)) (θ : ℝ) (f : Y.Pt → Bop K) : Prop := ∃ h ∈ R, Above Y θ (f - h)

def Solvable (R : Subring (Y.Pt → Bop K)) (θ : ℝ) (e w : Fin 2 → ℝ) (F : Y.Pt → Bop K) (k : ℕ) (c : ℝ) : Prop :=
  ∃ s : Fin k → Y.Pt → Bop K, (∀ j, (Form Y w (s j) ∧ Above Y θ (F * s j)) ∧ IsRationalToDepth R θ (s j)) ∧ gap Y θ e w s ≤ c

variable (Y) in
structure Rules where
  ring : Subring (Y.Pt → Bop K)
  congr {f g : Y.Pt → Bop K} : f ∈ ring → f =ᶠ[Y.gauss.mean.ae] g → g ∈ ring
  smul_mem (g : Equiv.Perm Site) {f} : f ∈ ring → g • f ∈ ring
  exists_on {f : Y.Pt → Bop K} : f ∈ ring → ∃ S : Set Site, S.Countable ∧ ∀ᶠ y in Y.gauss.mean.ae, (f y).On S
  power_mem_aux (t : ℝ) : pw t ∈ ring
  packing (k : ℕ) : ∃ P : FilledFibreForms.Packing K (Fin (k + 1)) ∅, ∀ i, (fun _ => P.u i) ∈ ring ∧ (fun _ => P.w i) ∈ ring
  inv_mem {c d} : c ∈ ring → Y.Inverse 0 c d → d ∈ ring
  unit {D : Poles n} : Poles.deg D = 0 → ∃ a ∈ ring, ∃ b ∈ ring, Y.Inverse D.div a b
  general {J : Type} [Fintype J] {f : J → Y.Pt → Bop K} {θ} : 0 < θ → (∀ j, f j ∈ ring ∧ Above Y 0 (f j)) → ∃ a : J → Y.Pt → Bop K,
    (∀ j, a j ∈ ring ∧ Y.Integral 0 (a j)) ∧ (Y.gauss.mean fun y => dep θ (values f y) ⊥) ≤ Y.gauss.length 0 θ (∑ j, f j * a j)
  descend {w u : Fin 2 → ℝ} {θ b F} {J : Type} [Fintype J] {x : J → _} : (∀ k, 0 < w k) → (∀ k, 0 < u k) → 1 ≤ θ → 0 < b → F ∈ ring → Above Y 0 F →
    (∀ᶠ y in Y.gauss.mean.ae, (F y).On Y.sitesᶜ) → (∀ j, Form Y w (x j) ∧ Above Y θ (F * x j)) →
      ∃ e k, (∀ i, 0 < e i) ∧ Solvable ring θ e w F k (gap Y θ u w x + b)
  limit {I J : Type} [Countable I] [Countable J] {D : J → Poles n} {F : I → J → Y.Pt → Bop K} {T : I → Finset J} {θ : I → ℝ} {o τ l} :
    (∀ i j, F i j ∈ ring) → (∀ s : Finset I, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ x : J → Y.Pt → Bop K,
      (∀ j, Y.Integral ((D j).div + std n fun _ => ε) (x j) ∧ IsRationalToDepth ring ε⁻¹ (x j)) ∧ (∀ i ∈ s, meanValuationCount Y (θ i - ε) (∑ j ∈ T i, F i j * x j) ≤ ε) ∧
        l - ε ≤ Y.gauss.length 0 τ (x o)) →
    ∃ x : J → Y.Pt → Bop K, (∀ j, Y.Integral (D j).div (x j) ∧ x j ∈ ring) ∧ (∀ i, Above Y (θ i) (∑ j ∈ T i, F i j * x j)) ∧ l ≤ Y.gauss.length 0 τ (x o)

end SteinbergForms.Canonical.Model.Const
