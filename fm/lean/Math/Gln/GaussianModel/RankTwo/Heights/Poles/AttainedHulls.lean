import Gln.GaussianModel.MaassForms.Variety.Divisor.Petridis
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Fractions

variable {Ω : Lin} [Tensor Ω] {k₀ k F : SubField Ω} {N N' A C : Ω.Sub Unit} {S : Set Site} {Λ c c' d d' : ℝ} {X Y Z P : Sys Ω}

variable (k₀ k) in
structure Cost where
  le : ℝ → Ω.Sub Unit → Prop
  mem {c R} : le c R → k R
  perm {c R} (g) : le c R → le c (GaussianFoundations.perm g R)
  sup {c c' R R'} : le c R → le c' R' → le (c + c') (R ⊔ R')
  inf {c : ℝ} {S} {R G : Ω.Sub Unit} : le c R → k₀ G → On S R → On Sᶜ G → le (c * rk G) (R ⊓ G)

variable {𝒞 : Cost k₀ k}

variable (𝒞) in
def Cost.Hull (X : Sys Ω) (Λ c d : ℝ) : Prop :=
  ∃ N A R, sys N A = X ∧ R ≤ N ∧ 𝒞.le (c * X.rank) R ∧ exc N R + Λ * exc R A ≤ d * X.rank

theorem Cost.hull_sys : 𝒞.Hull (sys N A) Λ c d ↔ ∃ R ≤ N, 𝒞.le (c * exc N A) R ∧ exc N R + Λ * exc R A ≤ d * exc N A := by
  simp only [Cost.Hull, Sys.rank_sys]
  refine ⟨fun ⟨M, B, R, e, l, c, h⟩ => ?_, fun ⟨R, h⟩ => ⟨N, A, R, rfl, h⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  exact ⟨_, (GaussianFoundations.perm g).mono l, 𝒞.perm g c, by simpa only [Emb.excess_hom_eq] using h⟩

structure IsSection (k : SubField Ω) (P : Sys Ω) : Prop where
  «over» : P.Over k ⊤
  size : P.size = P.rank

theorem IsSection.one : IsSection k (1 : Sys Ω) := ⟨.one, by simp⟩

theorem IsSection.mul (x : IsSection k X) (y : IsSection k Y) : IsSection k (X * Y) := ⟨x.over.mul y.over, by simp [x.size, y.size]⟩

namespace Cost.Hull

theorem exists_off (h : 𝒞.Hull X Λ c d) (s : S.Countable) :
    ∃ N A R, On Sᶜ N ∧ On Sᶜ A ∧ On Sᶜ R ∧ sys N A = X ∧ R ≤ N ∧ 𝒞.le (c * X.rank) R ∧ exc N R + Λ * exc R A ≤ d * X.rank := by
  obtain ⟨N, A, R, e, l, c, h⟩ := h
  obtain ⟨T, t, n, a, r⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on R)))
  obtain ⟨g, d⟩ := Site.exists_disjoint t s
  exact ⟨_, _, _, On.compl (On.image n g) d, On.compl (On.image a g) d, On.compl (On.image r g) d, by simpa, (GaussianFoundations.perm g).mono l, 𝒞.perm g c,
    by simpa only [Emb.excess_hom_eq] using h⟩

theorem mul (h : 𝒞.Hull X Λ c d) (p : IsSection k₀ P) : 𝒞.Hull (P * X) Λ c d := by
  obtain ⟨G, B, rfl⟩ := P.exists_rep
  obtain ⟨S, s, g, b⟩ := Sys.exists_sites G B
  obtain ⟨N, A, R, n, a, r, rfl, l, c, h⟩ := h.exists_off s
  have e : exc G B = rk G := by simpa using p.size.symm
  rw [Sys.rank_sys] at c h
  rw [mul_comm, sys_mul n a (by sites) (by sites), hull_sys, excess_inf_sup_of_on_compl₂ n a (by sites) (by sites), e]
  refine ⟨R ⊓ G, inf_le_inf_right _ l, by rw [← mul_assoc]; exact 𝒞.inf c (Sys.over_sys.1 p.over).1 r (by sites), ?_⟩
  rw [excess_inf_sup_of_on_compl₂ r a (by sites) (by sites), e, inf_comm R, excess_inf_right_of_le₂ inf_le_right, excess_inf_eq_mul_rk₂ n r (by sites)]
  linarith [mul_le_mul_of_nonneg_right h (rk_nonneg G)]

theorem sup (h : 𝒞.Hull (sys N A) Λ c d) (h' : 𝒞.Hull (sys N' A) Λ c' d') (l : 0 ≤ Λ) (i : C ≤ N ⊓ N') (p : 0 < exc C A)
    (e : exc (N ⊔ N') A ≤ exc C A) : 𝒞.Hull (sys (N ⊔ N') A) Λ (c + c') (d + d' - (sys C A).hull k Λ) := by
  have eq {M} (a : C ≤ M) (b : M ≤ N ⊔ N') : exc M A = exc C A := ((excess_mono₃ b le_rfl).trans e).antisymm (excess_mono₃ a le_rfl)
  rw [hull_sys, eq (by order) (by order)] at h h' ⊢
  obtain ⟨⟨R, a, b, f⟩, R', a', b', f'⟩ := And.intro h h'
  refine ⟨_, sup_le_sup a a', add_mul c c' _ ▸ 𝒞.sup b b', ?_⟩
  have x := (unnormalisedHull_mono l le_rfl i (le_refl A)).trans (rawHull_le l (k.inf (𝒞.mem b) (𝒞.mem b')))
  have y := excess_submodular₄ R A R' A
  rw [sup_idem, inf_idem] at y
  rw [Sys.hull_sys, sub_mul, div_mul_cancel₀ _ p.ne']
  linear_combination f + f' + x + Λ * y + excess_submodular₄ N R N' R'

end Cost.Hull

variable [Complete Ω]

theorem IsSection.hull_mul (p : IsSection k₀ P) (h : k.Rich) (up : k₀ ≤ k) (x : k X.source) (l : 0 ≤ Λ) : (P * X).hull k Λ = X.hull k Λ := by
  obtain ⟨N, A, G, B, S, -, n, a, g, b, rfl, rfl⟩ := Sys.exists_pair X P
  have e : exc G B = rk G := by simpa using p.size.symm
  have ⟨m, _, r⟩ := Sys.over_sys.1 p.over
  rw [mul_comm]
  refine le_antisymm ?_ (Sys.hull_le_mul h x (p.over.mono up le_rfl) l)
  rw [sys_mul n a g b, Sys.hull_sys, Sys.hull_sys, excess_inf_sup_of_on_compl₂ n a g b, ← mul_div_mul_right (rawHull k Λ N A) _ r.ne', e,
    ← unnormalisedHull_inf_const h l (by simpa using x) (up m) n a g]
  exact div_le_div_of_nonneg_right (unnormalisedHull_mono l le_rfl le_rfl le_sup_left) (mul_nonneg (exc_nonneg ..) (rk_nonneg _))

omit [Complete Ω] in
theorem _root_.Maass.Fractions.Gen.isSub (g : Gen k₀ X Y) (up : k₀ ≤ k) : X.IsSub k Y :=
  let ⟨_, _, _, g, e, e'⟩ := g; ⟨_, _, _, up g.lo, g.le, e, e'⟩

omit [Complete Ω] in
theorem gen_iff : Gen k X Y ↔ X.IsSub k Y ∧ X.rank = Y.rank ∧ Y.Over k ⊤ := by
  constructor
  · rintro ⟨_, _, _, g, rfl, rfl⟩
    exact ⟨g.gen.isSub le_rfl, by simpa using g.eq, Sys.over_sys.2 ⟨g.hi, trivial, g.pos⟩⟩
  · rintro ⟨⟨C, N, A, c, l, rfl, rfl⟩, e, o⟩
    exact Generates.gen ⟨c, (Sys.over_sys.1 o).1, l, by simpa using e, (Sys.over_sys.1 o).2.2⟩

theorem _root_.Maass.Fractions.Gen.tail_le (g : Gen k₀ X Y) (up : k₀ ≤ k) (l : 0 ≤ Λ) : tail k X Λ ≤ tail k Y Λ := by
  have ⟨_, e, o⟩ := gen_iff.1 g
  simp only [tail, Sys.hull_eq_div, ← sub_div, e]
  grw [(g.isSub up).unnormalisedHull_sub_le (up o.source) (by positivity) (half_le_self l)]
  exact Y.rank_nonneg

end RankTwoForms.Heights.Poles
