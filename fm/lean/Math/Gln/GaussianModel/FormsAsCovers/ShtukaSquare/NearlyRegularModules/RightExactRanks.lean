import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits RamanujanBound ZeroObject

variable {𝓜 : Type*} [Category 𝓜] [Abelian 𝓜] {P : 𝓜 → Prop} {irr t ρ : 𝓜 → ℝ} {C : ℝ} {M N : 𝓜} {l : List 𝓜}

inductive Layers : 𝓜 → List 𝓜 → Prop
  | nil {M : 𝓜} : IsZero M → Layers M []
  | cons {T : ShortComplex 𝓜} {l : List 𝓜} : T.ShortExact → Layers T.X₁ l → Layers T.X₂ (T.X₃ :: l)

noncomputable def total : List 𝓜 → 𝓜
  | [] => 0
  | N :: l => total l ⊞ N

theorem layers_total : ∀ l : List 𝓜, Layers (total l) l
  | [] => .nil (isZero_zero _)
  | N :: l => .cons (ShortComplex.Splitting.ofHasBinaryBiproduct (total l) N).shortExact (layers_total l)

theorem layers_of_chain {F : ℕ → 𝓜} (i : ∀ n, F n ⟶ F (n + 1)) [∀ n, Mono (i n)] (z : IsZero (F 0)) :
    ∀ n, Layers (F n) ((List.range n).reverse.map fun k => cokernel (i k))
  | 0 => .nil z
  | n + 1 => by
    rw [List.range_succ, List.reverse_append]
    exact .cons (T := .mk (i n) (cokernel.π _) (by simp)) { exact := ShortComplex.exact_cokernel _ } (layers_of_chain i z n)

variable (P ρ) in
def IsSubadditive : Prop := ∀ T : ShortComplex 𝓜, T.ShortExact → P T.X₁ → P T.X₂ → P T.X₃ → ρ T.X₂ ≤ ρ T.X₁ + ρ T.X₃

theorem isSubadditive_len {A : Type*} [Category A] [Abelian A] [SemiLength A] (F : 𝓜 ⥤ A) [F.Additive] [PreservesFiniteColimits F] (h : IsAdditive ρ)
    (p : 0 ≤ C) : IsSubadditive P fun M => C * (len (F.obj M) - ρ M) := fun T t _ _ _ => by
  have : len (F.obj T.X₂) = rank (F.map T.f) + rank (F.map T.g) := len_of_exact (t.exact.map_of_epi_of_preservesCokernel F t.epi_g inferInstance)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [h T t, rank_le_src (F.map T.f), rank_le_tgt (F.map T.g)]) p

variable (P irr t C) in
structure HasRanks : Prop where
  nonneg : 0 ≤ C
  closed {T : ShortComplex 𝓜} : T.ShortExact → (P T.X₂ ↔ P T.X₁ ∧ P T.X₃)
  zero {M : 𝓜} : IsZero M → P M ∧ irr M = 0
  sum {M N : 𝓜} : P M → P N → irr (M ⊞ N) = irr M + irr N
  ext : IsSubadditive P irr
  plus : ∃ ρ, (∀ M, P M → |ρ M - t M| ≤ C * irr M) ∧ IsSubadditive P ρ
  minus : ∃ ρ, (∀ M, P M → |ρ M - -t M| ≤ C * irr M) ∧ IsSubadditive P ρ

namespace HasRanks

variable (o : HasRanks P irr t C)
include o

theorem neg : HasRanks P irr (-t ·) C := { o with plus := o.minus, minus := by simpa only [neg_neg] using o.plus }

theorem irr_le (h : Layers M l) (m : P M) : P (total l) ∧ irr M ≤ irr (total l) := by
  induction h with
  | nil z => exact (o.zero (isZero_zero _)).imp_right fun e => ((o.zero z).2.trans e.symm).le
  | cons t h ih =>
    obtain ⟨x, z⟩ := (o.closed t).1 m
    exact ⟨(o.closed (ShortComplex.Splitting.ofHasBinaryBiproduct ..).shortExact).2 ⟨(ih x).1, z⟩, by
      rw [total, o.sum (ih x).1 z]; linarith [o.ext _ t x m z, (ih x).2]⟩

theorem le_sum (h : Layers M l) (m : P M) : t M ≤ (l.map t).sum + 2 * C * irr (total l) := by
  obtain ⟨ρ, near, sub⟩ := o.plus
  suffices ρ M ≤ (l.map t).sum + C * irr (total l) by nlinarith [(abs_le.1 (near M m)).1, (o.irr_le h m).2, o.nonneg]
  induction h with
  | @nil M z =>
    obtain ⟨ρ', near', sub⟩ := o.minus
    have : ρ' M ≤ ρ' M + ρ' M := sub (.mk (𝟙 M) (𝟙 M) (z.eq_of_src ..)) { exact := ShortComplex.exact_of_isZero_X₂ _ z } m m m
    have l := add_le_add (abs_le.1 (near _ m)).2 (abs_le.1 (near' _ m)).2
    rw [(o.zero z).2] at l
    rw [total, (o.zero (isZero_zero _)).2, List.map_nil, List.sum_nil]; linarith
  | cons t h ih =>
    obtain ⟨x, z⟩ := (o.closed t).1 m
    rw [total, o.sum (o.irr_le h x).1 z, List.map_cons, List.sum_cons]; linarith [sub _ t x m z, ih x, (abs_le.1 (near _ z)).2]

theorem layers (h : Layers M l) (m : P M) : |t M - (l.map t).sum| ≤ 2 * C * irr (total l) := by
  have e : (l.map (-t ·)).sum = -(l.map t).sum := by rw [List.sum_neg, List.map_map]; rfl
  exact abs_le.2 ⟨by linarith [o.neg.le_sum h m], by linarith [o.le_sum h m]⟩

theorem graded (h : Layers M l) (m : P M) : |t M - t (total l)| ≤ 4 * C * irr (total l) := by
  have a := abs_le.1 (o.layers h m)
  have b := abs_le.1 (o.layers (layers_total l) (o.irr_le h m).1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem biprod (m : P M) (n : P N) : |t (M ⊞ N) - t M - t N| ≤ 2 * C * (irr M + irr N) := by
  suffices ∀ {t : 𝓜 → ℝ}, HasRanks P irr t C → t (M ⊞ N) - t M - t N ≤ 2 * C * (irr M + irr N) from abs_le.2 ⟨by linarith [this o.neg], this o⟩
  intro t o
  obtain ⟨ρ, near, sub⟩ := o.plus
  have e := (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact
  have p : P (M ⊞ N) := (o.closed e).2 ⟨m, n⟩
  have : ρ (M ⊞ N) ≤ ρ M + ρ N := sub _ e m p n
  linarith [(abs_le.1 (o.sum m n ▸ near _ p)).1, (abs_le.1 (near _ m)).2, (abs_le.1 (near _ n)).2]

end HasRanks
end FormsAsCovers.Blur.Letters
