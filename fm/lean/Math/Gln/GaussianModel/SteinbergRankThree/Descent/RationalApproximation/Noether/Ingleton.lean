import Gln.GaussianModel.MaassForms.Variety.Divisor.GeneralSection
import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Hulls Filter Topology

theorem ingleton {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b a₁ b₁ a₂ b₂ c : α} (l₁ : a ≤ a₁) (l₂ : a ≤ a₂) (m₁ : b ≤ b₁) (m₂ : b ≤ b₂)
    (l : c ≤ a₁ ⊓ b₁ ⊔ a₂ ⊓ b₂) (j : α) :
    exc a j + exc b j + exc c j + exc (a₁ ⊔ b₁) j + exc (a₂ ⊔ b₂) j ≤ exc (a ⊔ b) j + exc a₁ j + exc b₁ j + exc a₂ j + exc b₂ j := by
  have m (x y : α) := sup_sup_distrib_right x y j ▸ rk_sup_add_inf (x ⊔ j) (y ⊔ j)
  have p : (a ⊔ j) ⊓ (b ⊔ j) ≤ (a₁ ⊔ j) ⊓ (b₁ ⊔ j) ⊓ ((a₂ ⊔ j) ⊓ (b₂ ⊔ j)) := by apply le_inf <;> gcongr
  have q : c ⊔ j ≤ (a₁ ⊔ j) ⊓ (b₁ ⊔ j) ⊔ (a₂ ⊔ j) ⊓ (b₂ ⊔ j) := sup_le (l.trans (by gcongr <;> simp)) (le_sup_of_le_left (by simp))
  simp only [exc]
  linarith [m a b, m a₁ b₁, m a₂ b₂, rk_mono p, rk_mono q, rk_sup_add_inf ((a₁ ⊔ j) ⊓ (b₁ ⊔ j)) ((a₂ ⊔ j) ⊓ (b₂ ⊔ j))]

section
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {S₀ S₁ S₂ W C P Q M : Sys Ω} {R : Set Site} {Λ : ℝ}

def IsSquare (k : SubField Ω) (S₀ S₁ S₂ W : Sys Ω) : Prop := ∃ C P Q A : Ω.Sub Unit, (k C ∧ k P ∧ k Q ∧ C ≤ P ∧ C ≤ Q) ∧
  sys C A = S₀ ∧ sys P A = S₁ ∧ sys Q A = S₂ ∧ sys (P ⊔ Q) A = W

namespace IsSquare
variable (h : IsSquare k S₀ S₁ S₂ W)
include h

theorem symm : IsSquare k S₀ S₂ S₁ W := by
  obtain ⟨C, P, Q, A, h, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨C, Q, P, A, by tauto, rfl, rfl, rfl, by rw [sup_comm]⟩

theorem isSub : S₀.IsSub k S₁ ∧ S₁.IsSub k W := by
  obtain ⟨C, P, Q, A, ⟨c, p, -, l, -⟩, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨Sys.isSub_sys c l A, Sys.isSub_sys p le_sup_left A⟩

theorem exists_off (r : R.Countable) : ∃ (C P Q A : Ω.Sub Unit) (T : Set Site), T.Countable ∧ Disjoint R T ∧ (On T C ∧ On T P ∧ On T Q ∧ On T A) ∧
    (k C ∧ k P ∧ k Q ∧ C ≤ P ∧ C ≤ Q) ∧ sys C A = S₀ ∧ sys P A = S₁ ∧ sys Q A = S₂ ∧ sys (P ⊔ Q) A = W := by
  obtain ⟨C, P, Q, A, h, e⟩ := h
  obtain ⟨T, t, o⟩ := Site.exists_large ((eventually_on C).and ((eventually_on P).and ((eventually_on Q).and (eventually_on A))))
  obtain ⟨g, d⟩ := Site.exists_disjoint t r
  exact ⟨perm g C, perm g P, perm g Q, perm g A, _, t.image g, d, by simpa only [on_image_perm] using o, by simpa using h,
    by simpa only [← Hom.map_sup, sys_perm] using e⟩

theorem mul_left (m : k M.source) : IsSquare k (M * S₀) (M * S₁) (M * S₂) (M * W) := by
  obtain ⟨N, B, rfl⟩ := M.exists_rep
  obtain ⟨R, r, n, b⟩ := Sys.exists_sites N B
  obtain ⟨C, P, Q, A, T, -, d, ⟨oC, oP, oQ, oA⟩, ⟨c, p, q, l, l'⟩, rfl, rfl, rfl, rfl⟩ := h.exists_off r
  rw [Sys.source_mem_sys] at m
  have e {Y} (o : On T Y) := (sys_mul_of_disjoint d n b o oA).symm
  exact ⟨_, _, _, _, ⟨k.inf m c, k.inf m p, k.inf m q, by gcongr, by gcongr⟩, e oC, e oP, e oQ,
    by rw [← Indep.inf_sup (by sites) (by sites), e (by sites)]⟩

theorem raw_add_raw_le (l : 0 ≤ Λ) : W.raw k Λ + S₀.raw k Λ ≤ S₁.raw k Λ + S₂.raw k Λ := by
  obtain ⟨C, P, Q, A, ⟨-, -, -, p, q⟩, rfl, rfl, rfl, rfl⟩ := h
  simp only [Sys.raw_sys_eq_unnormalisedHull]
  grw [← unnormalisedHull_submodular l P A Q A, sup_idem, inf_idem, le_inf p q]

theorem ingleton [Complete Ω] (h' : IsSquare k C P Q M) (l : 0 ≤ Λ) :
    (S₀ * P).raw k Λ + (S₀ * Q).raw k Λ + (W * C).raw k Λ + (S₁ * M).raw k Λ + (S₂ * M).raw k Λ ≤
      (S₀ * M).raw k Λ + (S₁ * P).raw k Λ + (S₁ * Q).raw k Λ + (S₂ * P).raw k Λ + (S₂ * Q).raw k Λ + 10 * ((W * M).raw k Λ - (W * M).raw k (Λ / 2)) := by
  obtain ⟨S₀, S₁, S₂, B, R, r, -, ⟨o₀, o₁, o₂, oB⟩, ⟨s₀, s₁, s₂, l₁, l₂⟩, rfl, rfl, rfl, rfl⟩ := h.exists_off Set.countable_empty
  obtain ⟨C, P, Q, A, T, -, d, ⟨oC, oP, oQ, oA⟩, ⟨c, p, q, lP, lQ⟩, rfl, rfl, rfl, rfl⟩ := h'.exists_off r
  have oW := Class.sup _ o₁ o₂; have oM := Class.sup _ oP oQ; have w : k (S₁ ⊔ S₂) := Class.sup _ s₁ s₂; have m : k (P ⊔ Q) := Class.sup _ p q
  have e {X Y} (x : On R X) (y : On T Y) := sys_mul_of_disjoint d x oB y oA
  simp only [e, o₀, o₁, o₂, oW, oC, oP, oQ, oM, Sys.raw_sys_eq_unnormalisedHull]
  obtain ⟨J, j⟩ : ∃ J, IsMinimiser k Λ ((S₁ ⊔ S₂) ⊓ (P ⊔ Q)) (B ⊔ A) J := ⟨_, isMinimiser (k.inf w m) l _⟩
  have lo {X Y : Ω.Sub Unit} (x : k X) (y : k Y) (a : X ≤ S₁ ⊔ S₂ := by order) (b : Y ≤ P ⊔ Q := by order) := j.excess_le_rawHull (k.inf x y) (inf_le_inf a b)
  have hi (X) := (rawHull_le (N := X) (A := B ⊔ A) l j.mem).trans (add_le_add_right (Fractions.share_le j) _)
  have split {X : Ω.Sub Unit} (x : On R X) : X ⊓ P ⊔ X ⊓ Q = X ⊓ (P ⊔ Q) := (Indep.inf_sup (by sites) (by sites)).symm
  have key := Noether.ingleton (c := (S₁ ⊔ S₂) ⊓ C) (inf_le_inf_right P l₁) (inf_le_inf_right P l₂) (inf_le_inf_right Q l₁) (inf_le_inf_right Q l₂)
    (by rw [Indep.sup_inf (by sites) (by sites)]; gcongr ?_ ⊔ ?_ <;> apply le_inf <;> gcongr) J
  rw [split o₀, split o₁, split o₂] at key
  simp only [Fractions.unnormalizedTail] at hi
  linarith [lo s₀ m (by order) le_rfl, lo s₁ p le_sup_left le_sup_left, lo s₁ q le_sup_left le_sup_right, lo s₂ p le_sup_right le_sup_left,
    lo s₂ q le_sup_right le_sup_right, hi (S₀ ⊓ P), hi (S₀ ⊓ Q), hi ((S₁ ⊔ S₂) ⊓ C), hi (S₁ ⊓ (P ⊔ Q)), hi (S₂ ⊓ (P ⊔ Q))]

end IsSquare
end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {S₀ S₁ S₂ W C P Q M X : ∀ n, Sys (Ω n)} {Λ : ℝ}

variable (𝓕) in
structure Alike (X W : ∀ n, Sys (Ω n)) : Prop where
  left : 𝓕.Over X
  right : 𝓕.Over W
  share : Tendsto (fun n => (X n).rank / (W n).rank) 𝓕.𝒰 (𝓝 1)

theorem Alike.refl (x : 𝓕.Over X) : Alike 𝓕 X X := ⟨x, x, tendsto_const_nhds.congr' (x.mono fun _ x => (div_self x.pos.ne').symm)⟩

theorem Alike.mul (a : Alike 𝓕 X W) (b : Alike 𝓕 P M) : Alike 𝓕 (X * P) (W * M) :=
  ⟨a.left.mul b.left, a.right.mul b.right, by simpa [mul_div_mul_comm] using a.share.mul b.share⟩

theorem Alike.tendsto [∀ n, Complete (Ω n)] (a : Alike 𝓕 X W) (l : 0 ≤ Λ) : Tendsto (fun p : 𝓕.Pad × I =>
    (p.1.sys p.2 * X p.2).raw (𝓕.const p.2) (Λ * p.1.κ p.2) / ((p.1.sys p.2 * W p.2).rank * p.1.κ p.2)) ((𝓕.late .univ).curry 𝓕.𝒰) (𝓝 (𝓕.hull X Λ)) := by
  have := Stable.Piece.tendsto_curry ⟨a.share, a.left.mono fun _ => .inr⟩ .univ l
  rw [one_mul, hullOver_univ a.left l] at this
  refine this.congr' (eventually_curry_iff.2 (.of_forall fun T => a.left.mono fun n x => ?_))
  have := x.pos
  simp only [Sys.hull_eq_div, Sys.rank_mul, Pad.unit_univ]; field_simp

variable (𝓕) in
structure Square (S₀ S₁ S₂ W : ∀ n, Sys (Ω n)) : Prop where
  bot : Alike 𝓕 S₀ W
  terms : ∀ᶠ n in 𝓕.𝒰, IsSquare (𝓕.const n) (S₀ n) (S₁ n) (S₂ n) (W n)

namespace Square
variable (h : Square 𝓕 S₀ S₁ S₂ W)
include h

theorem symm : Square 𝓕 S₀ S₂ S₁ W := ⟨h.bot, h.terms.mono fun _ => .symm⟩
theorem top : Alike 𝓕 W W := .refl h.bot.right

theorem side : Alike 𝓕 S₁ W := by
  refine ⟨?_, h.bot.right, tendsto_of_tendsto_of_tendsto_of_le_of_le' h.bot.share h.top.share ?_ ?_⟩ <;>
    filter_upwards [h.terms, h.bot.left, h.bot.right] with n h s w
  exacts [h.isSub.2.over w (s.pos.trans_le h.isSub.1.rank_le), div_le_div_of_nonneg_right h.isSub.1.rank_le w.pos.le,
    div_le_div_of_nonneg_right h.isSub.2.rank_le w.pos.le]

theorem mul_left (m : 𝓕.Over M) : Square 𝓕 (M * S₀) (M * S₁) (M * S₂) (M * W) :=
  ⟨(Alike.refl m).mul h.bot, by filter_upwards [h.terms, m] with n h m using h.mul_left m.source⟩

variable [∀ n, Complete (Ω n)]

theorem hull_le (l : 0 ≤ Λ) : 𝓕.hull W Λ + 𝓕.hull S₀ Λ ≤ 𝓕.hull S₁ Λ + 𝓕.hull S₂ Λ := by
  refine le_of_tendsto_of_tendsto ((h.top.tendsto l).add (h.bot.tendsto l)) ((h.side.tendsto l).add (h.symm.side.tendsto l))
    (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [h.terms, T.over] with n h o
  simpa only [add_div] using div_le_div_of_nonneg_right ((h.mul_left o.source).raw_add_raw_le (mul_nonneg l (T.κ_pos n).le))
    (mul_nonneg (T.sys n * W n).rank_nonneg (T.κ_pos n).le)

theorem ingleton (g : Square 𝓕 C P Q M) (l : 0 ≤ Λ) :
    𝓕.hull (S₀ * P) Λ + 𝓕.hull (S₀ * Q) Λ + 𝓕.hull (W * C) Λ + 𝓕.hull (S₁ * M) Λ + 𝓕.hull (S₂ * M) Λ ≤ 𝓕.hull (S₀ * M) Λ +
      𝓕.hull (S₁ * P) Λ + 𝓕.hull (S₁ * Q) Λ + 𝓕.hull (S₂ * P) Λ + 𝓕.hull (S₂ * Q) Λ + 10 * (𝓕.hull (W * M) Λ - 𝓕.hull (W * M) (Λ / 2)) := by
  have t {X Y} (a : Alike 𝓕 X W) (b : Alike 𝓕 Y M) := (a.mul b).tendsto l
  refine le_of_tendsto_of_tendsto (((((t h.bot g.side).add (t h.bot g.symm.side)).add (t h.top g.bot)).add (t h.side g.top)).add (t h.symm.side g.top))
    ((((((t h.bot g.top).add (t h.side g.side)).add (t h.side g.symm.side)).add (t h.symm.side g.side)).add (t h.symm.side g.symm.side)).add
      (((t h.top g.top).sub ((h.top.mul g.top).tendsto (by positivity))).const_mul 10)) (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [h.terms, g.terms, T.over] with n h g o
  have := div_le_div_of_nonneg_right ((h.mul_left o.source).ingleton g (mul_nonneg l (T.κ_pos n).le))
    (mul_nonneg (T.sys n * (W n * M n)).rank_nonneg (T.κ_pos n).le)
  simpa only [Pi.mul_apply, mul_assoc, add_div, mul_div_assoc (10 : ℝ), sub_div, mul_div_right_comm Λ] using this

end Square
end SteinbergRankThree.Descent.Noether
