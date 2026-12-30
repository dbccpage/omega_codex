import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Classes.PartialEmbeddings
import Gln.GaussianModel.Foundations.Flow.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology

structure Flow.Seq (Z : Flow) where
  toFun : ℕ → Z
  lim : Z
  tendsto : Tendsto toFun (hyperfilter ℕ) (𝓝 lim)

namespace Flow.Seq
variable {Z : Flow}

instance : CoeFun Z.Seq fun _ => ℕ → Z := ⟨toFun⟩

@[ext] theorem ext {z u : Z.Seq} (h : ∀ n, z n = u n) : z = u := by
  obtain ⟨z, a, s⟩ := z; obtain ⟨u, b, t⟩ := u
  obtain rfl : z = u := funext h
  obtain rfl := tendsto_nhds_unique s t; rfl

instance instGroup : Group Z.Seq where
  mul z u := ⟨fun n => z n * u n, z.lim * u.lim, z.tendsto.mul u.tendsto⟩
  one := ⟨fun _ => 1, 1, tendsto_const_nhds⟩
  inv z := ⟨fun n => (z n)⁻¹, z.lim⁻¹, z.tendsto.inv⟩
  mul_assoc _ _ _ := ext fun _ => mul_assoc ..
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  inv_mul_cancel _ := ext fun _ => inv_mul_cancel _

variable (z u : Z.Seq) (a : Z) (n : ℕ)

def const : Z →* Z.Seq := ⟨⟨fun a => ⟨fun _ => a, a, tendsto_const_nhds⟩, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem mul_apply : (z * u) n = z n * u n := rfl
@[simp] theorem one_apply : (1 : Z.Seq) n = 1 := rfl
@[simp] theorem inv_apply : z⁻¹ n = (z n)⁻¹ := rfl
@[simp] theorem const_apply : const a n = a := rfl
@[simp] theorem lim_mul : (z * u).lim = z.lim * u.lim := rfl
@[simp] theorem lim_one : (1 : Z.Seq).lim = 1 := rfl
@[simp] theorem lim_inv : z⁻¹.lim = z.lim⁻¹ := rfl
@[simp] theorem lim_const : (const a).lim = a := rfl

theorem tendsto_exp : Tendsto (fun n => Z.exp (z n)) (hyperfilter ℕ) (𝓝 (Z.exp z.lim)) := (Z.continuous_exp.tendsto _).comp z.tendsto

theorem exists_of_compact {s : Set Z} (c : IsCompact s) {f : ℕ → Z} (h : ∀ᶠ n in hyperfilter ℕ, f n ∈ s) : ∃ z : Z.Seq, z.toFun = f ∧ z.lim ∈ s :=
  let ⟨a, m, t⟩ := c.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (le_principal_iff.2 h); ⟨⟨f, a, t⟩, rfl, m⟩

theorem uniformly {s : Set Z} (c : IsCompact s) {p : ℕ → Z → Prop} (h : ∀ z : Z.Seq, z.lim ∈ s → ∀ᶠ n in hyperfilter ℕ, p n (z n)) :
    ∀ᶠ n in hyperfilter ℕ, ∀ a ∈ s, p n a := by
  by_contra H
  rw [← Ultrafilter.eventually_not] at H
  push Not at H
  obtain ⟨f, H⟩ := H.choice
  obtain ⟨z, rfl, m⟩ := exists_of_compact c (H.mono fun _ h => h.1)
  obtain ⟨n, a, b⟩ := (H.and (h z m)).exists
  exact a.2 b

end Flow.Seq

variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι]

def Class.Approximates (K : Class L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃A Y : L.Sub ι⦄ ⦃b : ℝ⦄, K A → Bdl Y → 0 ≤ b →
  ∃ X, K X ∧ Bdl X ∧ ht X + b * dist X A ≤ ht Y + b * dist Y A

namespace Limit.Power
variable (Λ : Power L L') {X : ℕ → L.Sub ι} {Y : L'.Sub ι} {P : ℕ → Class L} {C : ℝ}

theorem exists_lim (h : Tame (L := fun _ => L) (hyperfilter ℕ) (fun _ => 1) X) : ∃ Y, Λ.To X Y :=
  let ⟨_, s, o⟩ := exists_on_family X; Λ.exists_lim_of_on s o h

theorem exists_lim_of_ht (h : ∀ᶠ n in hyperfilter ℕ, Bdl (X n) ∧ ht (X n) ≤ C) : ∃ Y, Λ.To X Y ∧ Bdl Y ∧ ht Y ≤ C :=
  have h : ∀ᶠ n in hyperfilter ℕ, Bdl (X n) ∧ ht (X n) / 1 ≤ C := by simpa using h
  (Λ.exists_lim (.of_ht_le h)).imp fun _ t => ⟨t, t.ht_le h⟩

theorem to_lim_of_ht (h : ∀ᶠ n in hyperfilter ℕ, Bdl (X n) ∧ ht (X n) ≤ C) : Λ.To X (Λ.lim X) :=
  let ⟨_, t, _⟩ := Λ.exists_lim_of_ht h; t.lim_eq ▸ t

theorem to_lim_of_neutral (h : ∀ n, Neutral (X n)) : Λ.To X (Λ.lim X) := Λ.to_lim_of_ht (.of_forall fun n => ⟨(h n).1, (h n).2.le⟩)

def Acts (φ : ∀ n, PartialRankEmbedding (P n) L) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : ℕ → L.Sub ι⦄ ⦃Y⦄, Λ.To X Y → (∀ n, P n (X n)) → ∃ Y', Λ.To (fun n => φ n (X n)) Y'

variable {φ : ∀ n, PartialRankEmbedding (P n) L}

theorem acts_of_neutral (h : ∀ n ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P n X → Neutral (φ n X)) : Λ.Acts φ :=
  fun _ _ _ _ _ p => ⟨_, Λ.to_lim_of_neutral fun n => h n (p n)⟩

theorem acts_of_ht (a : ∀ n, (P n).Approximates) {r : ℝ}
    (h : ∀ᶠ n in hyperfilter ℕ, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P n X → Bdl X → Bdl (φ n X) ∧ ht (φ n X) ≤ r * ht X) : Λ.Acts φ := by
  refine fun ι _ X Y t p => Λ.exists_lim fun ε e => ?_
  obtain ⟨C, H⟩ := t.tame _ (half_pos e)
  refine ⟨|r| * (2 * (|C| + 1)), (H.and h).mono fun n ⟨⟨V, v, d, l⟩, h⟩ => ?_⟩
  obtain ⟨b, pos, eb⟩ : ∃ b > 0, b * ε = 2 * (|C| + 1) := ⟨2 * (|C| + 1) / ε, by positivity, by field_simp⟩
  obtain ⟨W, m, w, k⟩ := a n (p n) v pos.le
  rw [div_one] at l
  have k : ht W + b * dist W (X n) ≤ b * ε := by nlinarith [le_abs_self C]
  refine ⟨φ n W, (h m w).1, ?_, ?_⟩
  · rw [(φ n).dist_eq m (p n)]; nlinarith [ht_nonneg w]
  · rw [div_one]
    exact (h m w).2.trans (mul_le_mul (le_abs_self r) (by nlinarith [@dist_nonneg _ _ W (X n)]) (ht_nonneg w) (abs_nonneg r))

variable {Λ}

theorem Acts.exists_pEmb (h : Λ.Acts φ) : ∃ ψ : PartialRankEmbedding (Λ.cls P) L',
    ∀ {ι : Type} [Finite ι] {X : ℕ → L.Sub ι} {Y}, Λ.To X Y → (∀ n, P n (X n)) → Λ.To (fun n => φ n (X n)) (ψ Y) := by
  have (ι : Type) [Finite ι] (Y : L'.Sub ι) : ∃ Y', ∀ {X}, Λ.To X Y → (∀ n, P n (X n)) → Λ.To (fun n => φ n (X n)) Y' := by
    by_cases m : Λ.cls P Y
    · obtain ⟨X, t, p⟩ := m
      exact (h t p).imp fun _ s X' t' p' => s.congr_dist (by simpa [p, p'] using t'.dist_zero t)
    · exact ⟨⊥, fun t p => (m ⟨_, t, p⟩).elim⟩
  choose ψ s using this
  refine ⟨⟨⟨fun Y => ψ _ Y, ?_, ?_, ?_⟩, ?_⟩, fun t p => s _ _ t p⟩
  · rintro ι _ Y Y' ⟨X, t, p⟩ ⟨X', t', p'⟩
    exact (s _ _ (t.inf t') fun n => (P n).inf (p n) (p' n)).unique (by simpa [p, p'] using (s _ _ t p).inf (s _ _ t' p'))
  · rintro ι κ _ _ f Y ⟨X, t, p⟩
    exact (s _ _ (t.map f) fun n => (P n).map (p n)).unique (by simpa [p] using (s _ _ t p).map f)
  · rintro ι κ _ _ f Y ⟨X, t, p⟩
    exact (s _ _ (t.comap f) fun n => (P n).comap (p n)).unique (by simpa [p] using (s _ _ t p).comap f)
  · rintro ι _ Y ⟨X, t, p⟩
    exact tendsto_nhds_unique (s _ _ t p).tendsto_rk (by simpa [p] using t.tendsto_rk)

def Acts.emb (h : Λ.Acts φ) : PartialRankEmbedding (Λ.cls P) L' := h.exists_pEmb.choose

theorem Acts.to_emb (h : Λ.Acts φ) (t : Λ.To X Y) (p : ∀ n, P n (X n)) : Λ.To (fun n => φ n (X n)) (h.emb Y) := h.exists_pEmb.choose_spec t p

theorem Acts.on_emb (h : Λ.Acts φ) (t : Λ.To X Y) (p : ∀ n, P n (X n)) {S : Set Site} (o : ∀ n, On S (φ n (X n))) : On S (h.emb Y) :=
  Λ.on_of_to (h.to_emb t p) o

end Limit.Power
end GaussianFoundations
