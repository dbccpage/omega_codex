import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.GeneralSublattices

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

namespace BoundedHeightData
variable (𝒮 : BoundedHeightData 𝓛) {F G Q : Form 𝓛} {U : Set Site} {A w : ℝ} {g : ℕ}

structure Built (F : Form 𝓛) : Prop where
  valid : F.Valid
  made : Made 𝒮.H 𝒮.base 𝒮.rod F.gen F.count F.sys
  plain {u 𝒦} : 𝒮.Good u 𝒦 → 𝒦.Plain (F.amb u)
  late {u 𝒦} : 𝒮.Good u 𝒦 → 0 < F.gen → 𝒦.Late (F.amb u)

structure IsCut (i : Bool) (A w : ℝ) (V Q : Form 𝓛) : Prop where
  built : 𝒮.Built V
  numbers : V.gen = 0 ∧ V.count = 1 ∧ V.deg = Pi.single i A ∧ Q.gen = 0 ∧ Q.count = 0 ∧ Q.deg = 0 ∧ Q.sys = 1
  valid : Q.Valid
  const (u) : (Q.amb u).IsConst
  subset : V.sites ⊆ Q.sites
  le : Q.N ≤ V.N
  rank : V.rank ≤ Q.rank
  cut {u 𝒦} : 𝒮.Good u 𝒦 → ∃ G : (𝒦.withError 𝒮.η).Cut i A w, G.V = V.amb u ∧ G.Q = Q.amb u

variable {𝒮} in
protected theorem Built.mul (f : 𝒮.Built F) (g : 𝒮.Built G) (l : G.gen < F.gen) (d : Disjoint F.sites G.sites := by sites) : 𝒮.Built (F * G) :=
  ⟨f.valid.mul g.valid d, by simpa [l.le] using f.made.mul g.made l, fun h => (f.plain h).mul (g.plain h) d, fun {u _} h _ => by
    have := f.late h (by omega); have := g.plain h; have : (G.amb u).gen < (F.amb u).gen := l
    rw [Form.form_ambient_mul]; amb⟩

variable {𝒮} in
theorem Built.mul_cut {i V} (f : 𝒮.Built F) (c : 𝒮.IsCut i A w V Q) (d : Disjoint F.sites Q.sites := by sites) : 𝒮.Built (F * Q) :=
  ⟨f.valid.mul c.valid d, by simpa [c.numbers] using f.made, fun h => (f.plain h).mul (.of (.inr (c.const _))) d, fun {u _} h l => by
    have := f.late h (by simpa [c.numbers] using l); have := c.const u
    rw [Form.form_ambient_mul]; amb⟩

theorem exists_built_count_eq_one (i) (m : A ∈ Icc 0 𝒮.H) (c : U.Countable) : ∃ F, 𝒮.Built F ∧ Disjoint U F.sites ∧ F.gen = 0 ∧ F.count = 1 ∧ F.deg = Pi.single i A := by
  obtain ⟨F, f, d, e, a, g, n, h⟩ := Form.exists_factor (𝒮.over_oneDirectional i A) (Pi.single i A) 0 c (Pi.single_nonneg.2 m.1)
  exact ⟨F, ⟨f, by rw [e, g, n]; exact .rod m, fun {u _} k => let ⟨_, v, r, e⟩ := h u; .of (.inl (e ▸ 𝒮.basic_oneDirectional k m v r)), by simp [g]⟩, d, g, n, a⟩

theorem exists_built_count_eq_three (m : g ∈ Icc 1 9) (a : Bool → ℝ) (l : ∀ i, a i ∈ Icc 0 𝒮.H) (c : U.Countable) :
    ∃ F, 𝒮.Built F ∧ Disjoint U F.sites ∧ F.gen = g ∧ F.count = 3 ∧ F.deg = a := by
  obtain ⟨F, f, d, e, z, g', n, h⟩ := Form.exists_factor (𝒮.over_base m) 0 g c le_rfl
  obtain ⟨X, x, d₁, e₁, z₁, g₁, n₁, h₁⟩ := Form.exists_factor (𝒮.over_oneDirectional true (a true)) (Pi.single true (a true)) 0 (c.union f.countable) (Pi.single_nonneg.2 (l _).1)
  obtain ⟨Y, y, d₂, e₂, z₂, g₂, n₂, h₂⟩ := Form.exists_factor (𝒮.over_oneDirectional false (a false)) (Pi.single false (a false)) 0 ((c.union f.countable).union x.countable)
    (Pi.single_nonneg.2 (l _).1)
  have late {u 𝒦} (k : 𝒮.Good u 𝒦) : 𝒦.Late ((F * X * Y).amb u) := by
    obtain ⟨⟨_, v, r, e⟩, ⟨_, v₁, r₁, e₁⟩, _, v₂, r₂, e₂⟩ := And.intro (h u) (And.intro (h₁ u) (h₂ u))
    exact ⟨F.amb u, X.amb u * Y.amb u, e ▸ 𝒮.basic_base k m v r, .mul (.of (.inl (e₁ ▸ 𝒮.basic_oneDirectional k (l _) v₁ r₁))) (.of (.inl (e₂ ▸ 𝒮.basic_oneDirectional k (l _) v₂ r₂))) (by sites),
      by simpa [g', g₁, g₂] using Nat.lt_of_succ_le m.1, by sites, (mul_assoc ..).symm⟩
  exact ⟨F * X * Y, ⟨(f.mul x (by sites)).mul y (by sites), by simpa [e, e₁, e₂, g', g₁, g₂, n, n₁, n₂] using .late m (l _) (l _), fun k => (late k).plain, fun k _ => late k⟩,
    by sites, by simp [g', g₁, g₂], by simp [n, n₁, n₂], funext fun i => by cases i <;> simp [z, z₁, z₂]⟩

theorem exists_cut (i) (m : w ∈ Ioc 0 A) (l : A ≤ 𝒮.H) (c : U.Countable) : ∃ V Q, 𝒮.IsCut i A w V Q ∧ Disjoint U Q.sites := by
  obtain ⟨V, v, d, g, n, a⟩ := 𝒮.exists_built_count_eq_one i ⟨m.1.le.trans m.2, l⟩ c
  have f := v.valid; have big := le_mul_of_one_le_left f.rank_pos.le ((one_le_div m.1).2 m.2)
  obtain ⟨T, Γ, t, d', k, -, h⟩ := 𝒮.exists_sample (Cheap.fits_of f.neutral le_rfl f.source_on le_rfl) f c big
  simp only [Cheap.at, Cheap.of_d, Cheap.of_N, id, union_empty, ← f.lat] at h
  have r : V.rank ≤ rk (span (neutralLat 𝓛 Γ)) := (h 0).1 ▸ le_min big (by simpa [f.lat, f.rank_eq] using excess_le_rk₂ (Fun.const E V.N) V.A)
  have q := Form.Valid.const (f.countable.union t) k.neutral (by simpa using k.on_sites) (f.rank_pos.trans_le (by simpa using r))
  exact ⟨V, _, ⟨v, ⟨g, n, a, rfl, rfl, rfl, rfl⟩, q, fun u => ⟨q.amb u, rfl⟩, subset_union_left, k.le, r, fun {u 𝒦} good =>
    ⟨⟨V.amb u, v.plain good, g, by simp [n], by simp [a], by simp [a], T, neutralLat 𝓛 Γ, (h u).2.2 𝒦 good, (h u).1⟩, rfl, rfl⟩⟩, by sites⟩

theorem le_pow (k : ℕ) (l : k ≠ 0 := by simp) : 𝒮.M ≤ 𝒮.M ^ k := le_self_pow₀ (by linarith [𝒮.M_large]) l

theorem add_le_pow {a b : ℕ} (l : b ≤ a := by simp) : 𝒮.M ^ a + 𝒮.M ^ b ≤ 𝒮.M ^ (a + 1) := by
  have := 𝒮.M_large
  rw [pow_succ]; nlinarith [pow_le_pow_right₀ (show 1 ≤ 𝒮.M by linarith) l, pow_pos 𝒮.M_pos a]

end BoundedHeightData
end RankTwoForms.Lift
