import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Results
import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {ι κ : Type} {l : Filter ι} {l' : Filter κ} {U : Ultrafilter ι} {E E' : ι → Type} [∀ i, VField (E i)] [∀ i, VField (E' i)]
  {F F' K : Type} [VField F] [VField F'] [VField K] {a b : ∀ i, E i} {a' : ∀ i, E' i} {x : F} {y : F'} {s s' r : ℝ}
  {A : Type} [Ring A] [MulSemiringAction 𝔖 A] [Nominal A] {β γ δ : Type*} [MulAction 𝔖 γ] [MulAction 𝔖 δ] {z : γ} {w : δ}

theorem Family.exists_sites {α : β → Type*} [∀ i, MulAction 𝔖 (α i)] [∀ i, Nominal (α i)] (x : ∀ i, α i) {S T : Set Site} (c : S.Countable)
    (d : T.Countable) (h : S ⊆ Tᶜ) : ∃ g : β → 𝔖, (∀ i, ∀ s ∈ S, g i s = s) ∧ Lies Tᶜ fun i => g i • x i := by
  classical
  obtain ⟨u, j, n⟩ := GaussianFoundations.Site.exists_new ℕ (c.union d)
  have k i : ∃ g : 𝔖, (∀ s ∈ S, g s = s) ∧ Lies (S ∪ range u) (g • x i) := by
    obtain ⟨B, b, l⟩ := exists_lies (x i)
    obtain ⟨e, inj⟩ := countable_iff_exists_injOn.1 b
    obtain ⟨g, f⟩ := GaussianFoundations.Site.exists_extend (c.union b) (f := fun s => if s ∈ S then s else u (e s)) fun p hp q hq => by
      have := @inj p; have := @j (e p) (e q); have := n (e p); have := n (e q); grind
    exact ⟨g, by grind, (l.image g).mono (by grind)⟩
  choose g f l using k
  exact ⟨g, f, (Family.lies_of_countable (c.union (countable_range u)) l).mono (by grind)⟩

theorem Family.choice_on {α : β → Type*} [∀ i, MulAction 𝔖 (α i)] [∀ i, Nominal (α i)] {P : ∀ i, α i → Prop} {S : Set Site} (c : S.Countable)
    (h : ∀ i, ∃ x, P i x) (k : ∀ g : 𝔖, (∀ s ∈ S, g s = s) → ∀ i x, P i x → P i (g • x)) : ∃ x : ∀ i, α i, Lies univ x ∧ ∀ i, P i (x i) := by
  choose x h using h
  obtain ⟨g, f, l⟩ := Family.exists_sites x c countable_empty (by simp)
  exact ⟨_, l.mono (subset_univ _), fun i => k _ (f i) _ _ (h i)⟩

theorem Family.choice {α α' : β → Type*} [∀ i, MulAction 𝔖 (α i)] [∀ i, Nominal (α i)] [∀ i, MulAction 𝔖 (α' i)] {P : ∀ i, α i → Prop}
    {y : ∀ i, α' i} (l : Lies univ y) (h : ∀ i, ∃ x, P i x) (k : ∀ (g : 𝔖) i x, g • y i = y i → P i x → P i (g • x)) :
    ∃ x : ∀ i, α i, Lies univ x ∧ ∀ i, P i (x i) :=
  let ⟨_, _, c, e⟩ := l; Family.choice_on c h fun g f i x => k g i x (congrFun (e g f) i)

theorem Family.lies_of {α α' : β → Type*} [∀ i, MulAction 𝔖 (α i)] [∀ i, MulAction 𝔖 (α' i)] {x : ∀ i, α i} {y : ∀ i, α' i} {S : Set Site}
    (l : Lies S x) (h : ∀ (g : 𝔖) i, g • x i = x i → g • y i = y i) : Lies S y := l.of fun g e => funext fun i => h g i (congrFun e i)

theorem Family.lies_of₂ {α α' α'' : β → Type*} [∀ i, MulAction 𝔖 (α i)] [∀ i, MulAction 𝔖 (α' i)] [∀ i, MulAction 𝔖 (α'' i)] {x : ∀ i, α i}
    {y : ∀ i, α' i} {z : ∀ i, α'' i} {S : Set Site} (l : Lies S x) (k : Lies S y)
    (h : ∀ (g : 𝔖) i, g • x i = x i → g • y i = y i → g • z i = z i) : Lies S z :=
  (lies_pair l k).of fun g e => funext fun i => h g i (congrArg (·.1 i) e) (congrArg (·.2 i) e)

theorem Family.exists_common {α : β → Type*} [∀ i, MulAction 𝔖 (α i)] [∀ i, Nominal (α i)] [Nominal γ] (x : ∀ i, α i) (z : γ) :
    ∃ g : β → 𝔖, (∀ i, g i • z = z) ∧ Lies univ fun i => g i • x i := by
  obtain ⟨S, c, k⟩ := exists_lies z
  obtain ⟨g, f, l⟩ := Family.exists_sites x c countable_empty (by simp)
  exact ⟨g, fun i => k.fixed (f i), l.mono (subset_univ _)⟩

theorem Family.exists_common_apart {α : β → Type*} [∀ i, MulAction 𝔖 (α i)] [∀ i, Nominal (α i)] (x : ∀ i, α i) (h : z ⫫ w) :
    ∃ g : β → 𝔖, (∀ i, g i • z = z) ∧ (fun i => g i • x i) ⫫ w := by
  obtain ⟨T, d, ⟨S, s, c, k⟩, o⟩ := h.exists_countable
  obtain ⟨g, f, l⟩ := Family.exists_sites x c d s
  exact ⟨g, fun i => k _ (f i), .symm ⟨T, o, l⟩⟩

namespace Tight

theorem of_tendsto (h : Tendsto (fun i => rks s (a i)) l (𝓝 0)) (k : Lies univ a := by exact Nominal.lies _) : Tight l a :=
  ⟨k, fun _ p => ⟨s, h.eventually_lt_const p⟩⟩

theorem of_eventually (h : ∀ᶠ i in l, s ≤ v (a i)) (k : Lies univ a := by exact Nominal.lies _) : Tight l a :=
  of_tendsto (tendsto_nhds_of_eventually_eq (h.mono fun _ h => rks_eq_zero_of_le h (sub_one_lt s))) k

theorem of_v (h : ∀ i, s ≤ v (a i)) (k : Lies univ a := by exact Nominal.lies _) : Tight l a := of_eventually (.of_forall h) k

theorem of_pole {C : ℝ≥0∞} (f : C ≠ ∞) (h : ∀ᶠ i in l, pole (a i) ≤ C) (k : Lies univ a := by exact Nominal.lies _) : Tight l a := by
  refine ⟨k, fun ε p => ⟨-((C.toReal + 1) / ε), h.mono fun i h => ?_⟩⟩
  have q : 0 < (C.toReal + 1) / ε := by positivity
  have := (ENNReal.ofReal_le_iff_le_toReal f).1 (le_add_self.trans ((add_le_poleAt (neg_nonpos.2 q.le) (a i)).trans h))
  refine lt_of_mul_lt_mul_left ?_ q.le
  rw [div_mul_cancel₀ _ p.ne']; linarith

theorem of_rks_le (t : Tight l a') (h : ∀ s < 0, ∀ᶠ i in l, rks s (a i) ≤ rks s (a' i)) (k : Lies univ a := by exact Nominal.lies _) :
    Tight l a := by
  refine ⟨k, fun ε p => ?_⟩
  obtain ⟨s, e⟩ := t.small ε p
  exact ⟨min s (-1), by filter_upwards [e, h (min s (-1)) (by simp)] with i e h using (h.trans (rks_mono _ inf_le_left)).trans_lt e⟩

theorem of_near (h : ∀ ε > 0, ∃ b s, Tight l b ∧ ∀ᶠ i in l, rks s (a i - b i) ≤ ε) (k : Lies univ a := by exact Nominal.lies _) :
    Tight l a := by
  refine ⟨k, fun ε p => ?_⟩
  obtain ⟨b, s, t, h⟩ := h _ (half_pos p)
  obtain ⟨r, e⟩ := t.small _ (half_pos p)
  refine ⟨min s r, (e.and h).mono fun i h => ?_⟩
  have := rks_add_le (min s r) (a i - b i) (b i)
  rw [sub_add_cancel] at this
  linarith [rks_mono (a i - b i) (min_le_left s r), rks_mono (b i) (min_le_right s r)]

theorem int (a : ∀ i, 𝒪 (E i)) (k : Lies univ a := by exact Nominal.lies _) : Tight l fun i => (a i : E i) :=
  of_v (s := 0) (by simp) (Family.lies_of k fun _ _ => congrArg 𝒪.val)

theorem ofConst (c : ∀ i, Const (E i)) (k : Lies univ c := by exact Nominal.lies _) : Tight l fun i => (c i : E i) :=
  of_v (s := 0) (fun i => v_const_nonneg (c i).mem) (Family.lies_of k fun _ _ => congrArg Const.val)

theorem hom (φ : ∀ i, A →ᵣ 𝒪 (E i)) (c : A) : Tight l fun i => (φ i c : E i) :=
  int _ ((Nominal.lies c).of fun g e => funext fun i => (map_smul (φ i) g c).symm.trans (congrArg _ e))

theorem image (φ : ∀ i, K →ᵥ E i) (c : K) : Tight l fun i => φ i c :=
  ⟨(Nominal.lies c).of fun g e => funext fun i => (map_smul (φ i) g c).symm.trans (congrArg _ e),
    fun _ p => ((tendsto_rks_atBot c).eventually_lt_const p).exists.imp fun _ h => by simp [h]⟩

@[simp] protected theorem const (c : K) : Tight l fun _ => c := image (fun _ => .id K) c
@[simp] protected theorem zero : Tight l fun i => (0 : E i) := of_v (s := 0) (by simp) (.of_fixed fun g => funext fun _ => smul_zero g)
@[simp] protected theorem one : Tight l fun i => (1 : E i) := of_v (s := 0) (by simp) (.of_fixed fun g => funext fun _ => smul_one g)

protected theorem add (h : Tight l a) (k : Tight l b) : Tight l fun i => a i + b i :=
  of_near (fun ε p => let ⟨s, e⟩ := h.small ε p; ⟨b, s, k, e.mono fun _ e => by simpa using e.le⟩)
    (Family.lies_of₂ h.lies k.lies (by simp +contextual))

protected theorem sub (h : Tight l a) (k : Tight l b) : Tight l fun i => a i - b i :=
  of_near (fun ε p => let ⟨s, e⟩ := k.small ε p; ⟨a, s, h, e.mono fun _ e => by simpa using e.le⟩)
    (Family.lies_of₂ h.lies k.lies (by simp +contextual [smul_sub]))

protected theorem neg (h : Tight l a) : Tight l fun i => -a i := by simpa using Tight.zero.sub h

protected theorem mul (h : Tight l a) (k : Tight l b) : Tight l fun i => a i * b i := by
  refine ⟨Family.lies_of₂ h.lies k.lies (by simp +contextual), fun ε p => ?_⟩
  obtain ⟨s, h⟩ := h.small _ (half_pos p); obtain ⟨r, k⟩ := k.small _ (half_pos p)
  exact ⟨s + r, (h.and k).mono fun i h => by linarith [rks_mul_le s r (a i) (b i)]⟩

protected theorem pow (h : Tight l a) (n : ℕ) : Tight l fun i => a i ^ n := by
  induction n with
  | zero => simp
  | succ n k => simpa only [pow_succ] using k.mul h

protected theorem smul (h : Tight l a) (g : 𝔖) : Tight l fun i => g • a i :=
  h.of_rks_le (by simp) ((h.lies.image g).mono (subset_univ _))

protected theorem sum {t : Finset β} {a : β → ∀ i, E i} (h : ∀ j ∈ t, Tight l (a j)) : Tight l fun i => ∑ j ∈ t, a j i := by
  simpa only [Finset.sum_fn] using Finset.sum_induction a (Tight l) (fun _ _ => Tight.add) .zero h

protected theorem map (h : Tight l a) (φ : ∀ i, E i →ᵥ E' i) : Tight l fun i => φ i (a i) :=
  h.of_rks_le (by simp) (Family.lies_of h.lies fun _ i => (φ i).toOpHom.smul_eq_iff.2)

@[simp] theorem map_iff {φ : ∀ i, E i →ᵥ E' i} : Tight l (fun i => φ i (a i)) ↔ Tight l a :=
  ⟨fun h => h.of_rks_le (by simp) (Family.lies_of h.lies fun _ i => (φ i).toOpHom.smul_eq_iff.1), (·.map φ)⟩

protected theorem comp (h : Tight l a) {f : κ → ι} (t : Tendsto f l' l) : Tight l' fun j => a (f j) :=
  ⟨h.lies.of fun _ e => funext fun j => congrFun e (f j), fun ε p => (h.small ε p).imp fun _ e => t.eventually e⟩

protected theorem mono {m : Filter ι} (h : Tight l a) (k : m ≤ l) : Tight m a := h.comp (f := id) k

protected theorem congr (h : Tight l a) (e : ∀ᶠ i in l, a i = b i) (k : Lies univ b := by exact Nominal.lies _) : Tight l b :=
  h.of_rks_le (fun _ _ => e.mono (by simp +contextual)) k

end Tight

end QuaternionForms
