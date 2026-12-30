import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.BlockCount

namespace SteinbergRankThree.Separation.Coords.BezoutWitnessCost
open GaussianFoundations MeasureTheory Filter

variable [Datum] {K : Lin} [Tensor K] {ι N : Type} [Fintype ι] {𝒞 : Coords K} (𝒮 : 𝒞.BezoutWitnessCost ι) (P : Val K) (y : ι → CMPoint) (c : Set Addr)

def Joined (κ a b : ℝ) (u : N → ι → Addr) (G : N → N → Prop) : Prop := ∃ (B : Type) (_ : Fintype B) (κ' a' : B → ℝ) (G' : B → N → N → Prop),
  (∀ p, 0 ≤ a' p ∧ 𝒮.Simple P y c (κ' p) (a' p) b u (G' p)) ∧ ∑ p, κ' p ≤ κ ∧ ∑ p, a' p ≤ a ∧ ∀ i j, G i j → ∃ p, G' p i j

protected def Sep (κ : ℝ) (R : (ι → Addr) → Set (ι → Addr) → Prop) : Prop := ∀ (n : ℕ) (u : Fin n → ι → Addr) (G : Fin n → Fin n → Prop),
  (∀ i, (∃ j, G i j) → ∃ s, R (u i) s ∧ ∀ j, G i j → u j ∈ s) → 𝒮.Joined P y c κ 0 0 u G

def Deep (κ a b : ℝ) (r : (ι → Addr) → (ι → Addr) → Prop) : Prop :=
  ∀ (n : ℕ) (u : Fin n → ι → Addr), 𝒮.Joined P y c κ a b u fun i j => r (u i) (u j)

variable {𝒮 P y c} {c' : Set Addr} {κ κ' a a' b : ℝ} {u : N → ι → Addr} {G G' : N → N → Prop} {R R' : (ι → Addr) → Set (ι → Addr) → Prop}
  {r r' : (ι → Addr) → (ι → Addr) → Prop}

theorem Sharp.simple {loss gain : ℝ} (h : 𝒮.Sharp P y c κ a b loss gain u G) (g : 0 < gain) : 𝒮.Simple P y c κ a b u G := fun ε e => by
  filter_upwards [h, (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 g))).eventually_le_const e]
    with t ⟨T, β, O, k, _, Λ, n, θ, l, p⟩ s
  have s := mul_le_mul_of_nonneg_right s k.pos.le
  refine ⟨T, β, O, k, Λ, n, θ, l, fun i x => ?_⟩
  obtain ⟨M, m, Z, z, x, w⟩ := p i x
  exact ⟨M, m, Z, z, x.trans s, fun j g => (w j g).imp fun _ h => ⟨h.1, h.2.trans s⟩⟩

theorem Simple.subset (h : 𝒮.Simple P y c κ a b u G) (s : c' ⊆ c) : 𝒮.Simple P y c' κ a b u G := fun ε e =>
  (h ε e).mono fun _ ⟨T, β, O, k, p⟩ => ⟨T, β, O, k.cover le_rfl fun m v i => ⟨m, v, fun j x => s (i j x), rfl, le_rfl⟩, p⟩

theorem Simple.joined (h : 𝒮.Simple P y c κ a b u G) (z : 0 ≤ a) : 𝒮.Joined P y c κ a b u G :=
  ⟨Unit, inferInstance, fun _ => κ, fun _ => a, fun _ => G, fun _ => ⟨z, h⟩, by simp⟩

namespace Joined

theorem zero (h : ∀ i j, ¬G i j) : 𝒮.Joined P y c 0 0 b u G := ⟨Empty, inferInstance, 0, 0, fun _ => G, by simpa using h⟩

theorem mono (h : 𝒮.Joined P y c κ a b u G) (s : c' ⊆ c) (k : κ ≤ κ') (g : ∀ i j, G' i j → G i j) : 𝒮.Joined P y c' κ' a b u G' :=
  let ⟨B, f, κ, a, G, h, k', l, e⟩ := h
  ⟨B, f, κ, a, G, fun p => ⟨(h p).1, (h p).2.subset s⟩, k'.trans k, l, fun i j x => e i j (g i j x)⟩

theorem add (h : 𝒮.Joined P y c κ a b u G) (h' : 𝒮.Joined P y c κ' a' b u G') : 𝒮.Joined P y c (κ + κ') (a + a') b u fun i j => G i j ∨ G' i j := by
  obtain ⟨B, _, κ, a, G, h, k, l, e⟩ := h
  obtain ⟨B', _, κ', a', G', h', k', l', e'⟩ := h'
  exact ⟨B ⊕ B', inferInstance, Sum.elim κ κ', Sum.elim a a', Sum.elim G G', Sum.rec h h', by simpa using add_le_add k k',
    by simpa using add_le_add l l', fun i j x => Sum.exists.2 (x.imp (e i j) (e' i j))⟩

end Joined

namespace Sep

theorem of_simple (h : ∀ (n : ℕ) (u : Fin n → ι → Addr) (G : Fin n → Fin n → Prop),
    (∀ i, (∃ j, G i j) → ∃ s, R (u i) s ∧ ∀ j, G i j → u j ∈ s) → 𝒮.Simple P y c κ 0 0 u G) : 𝒮.Sep P y c κ R :=
  fun n u G g => (h n u G g).joined le_rfl

theorem zero : 𝒮.Sep P y c 0 fun _ s => s = ∅ := fun _ _ _ g => .zero fun i j x => by
  obtain ⟨s, rfl, m⟩ := g i ⟨j, x⟩
  exact m j x

theorem mono (h : 𝒮.Sep P y c κ R) (s : c' ⊆ c) (k : κ ≤ κ') (e : ∀ u s, s.Nonempty → R' u s → ∃ s' ⊇ s, R u s') : 𝒮.Sep P y c' κ' R' :=
  fun n u G g => (h n u G fun i ⟨j, x⟩ =>
    let ⟨s, r, m⟩ := g i ⟨j, x⟩
    let ⟨s', l, r⟩ := e _ s ⟨_, m j x⟩ r
    ⟨s', r, fun j x => l (m j x)⟩).mono s k fun _ _ => id

theorem add (h : 𝒮.Sep P y c κ R) (h' : 𝒮.Sep P y c κ' R') : 𝒮.Sep P y c (κ + κ') fun u s => ∃ s₁ s₂, s ⊆ s₁ ∪ s₂ ∧ R u s₁ ∧ R' u s₂ := fun n u G g => by
  choose! s g m using g
  choose! s₁ s₂ l r r' using g
  have := (h n u (fun i j => G i j ∧ u j ∈ s₁ i) fun i ⟨j, x⟩ => ⟨_, r i ⟨j, x.1⟩, fun _ => And.right⟩).add
    (h' n u (fun i j => G i j ∧ u j ∈ s₂ i) fun i ⟨j, x⟩ => ⟨_, r' i ⟨j, x.1⟩, fun _ => And.right⟩)
  rw [add_zero] at this
  exact this.mono le_rfl le_rfl fun i j x => and_or_left.1 ⟨x, l i ⟨j, x⟩ (m i ⟨j, x⟩ j x)⟩

theorem bezout [Complete K] (h : 𝒮.Sep P y c κ R) (s : c ⊆ unitCell) (o : IsOpen c) (n : ℕ) (u : Fin n → ι → Addr) (e : ∀ i, R (u i) (u '' Set.Iio i)) :
    n * volume.real c ^ Fintype.card ι ≤ 𝒮.C * (1 + κ) ^ (3 * Fintype.card ι) :=
  let ⟨_, _, _, _, _, h, k, l, g⟩ := h n u (fun i j => j < i) fun i _ => ⟨_, e i, fun j x => ⟨j, x, rfl⟩⟩
  count_blocks h k l (fun i j x => x.gt_or_lt.imp (g i j) (⟨·, l⟩)) s o

end Sep

namespace Deep

theorem of_simple (z : 0 ≤ a) (h : ∀ (n : ℕ) (u : Fin n → ι → Addr), 𝒮.Simple P y c κ a b u fun i j => r (u i) (u j)) : 𝒮.Deep P y c κ a b r :=
  fun n u => (h n u).joined z

theorem zero : 𝒮.Deep P y c 0 0 b fun _ _ => False := fun _ _ => .zero fun _ _ => id

theorem mono (h : 𝒮.Deep P y c κ a b r) (s : c' ⊆ c) (e : ∀ u u', r' u u' → r u u') : 𝒮.Deep P y c' κ a b r' :=
  fun n u => (h n u).mono s le_rfl fun _ _ => e _ _

theorem cost (h : 𝒮.Deep P y c κ a b r) (k : κ ≤ κ') : 𝒮.Deep P y c κ' a b r := fun n u => (h n u).mono le_rfl k fun _ _ => id

theorem add (h : 𝒮.Deep P y c κ a b r) (h' : 𝒮.Deep P y c κ' a' b r') : 𝒮.Deep P y c (κ + κ') (a + a') b fun u u' => r u u' ∨ r' u u' :=
  fun n u => (h n u).add (h' n u)

theorem bezout [Complete K] (h : 𝒮.Deep P y c κ a b r) (d : a ≤ b) (s : c ⊆ unitCell) (o : IsOpen c) (n : ℕ) (u : Fin n → ι → Addr)
    (e : ∀ i j, i ≠ j → r (u i) (u j)) : n * volume.real c ^ Fintype.card ι ≤ 𝒮.C * (1 + κ) ^ (3 * Fintype.card ι) :=
  let ⟨_, _, _, _, _, h, k, l, g⟩ := h n u
  count_blocks h k (l.trans d) (fun i j x => .inl (g i j (e i j x))) s o

end Deep
end SteinbergRankThree.Separation.Coords.BezoutWitnessCost
