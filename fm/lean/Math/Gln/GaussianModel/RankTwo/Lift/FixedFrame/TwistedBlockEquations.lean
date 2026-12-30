import Gln.GaussianModel.RankTwo.Lift.FixedFrame.UnitSolution
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.Equations

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights Fixed

theorem Fixed.Inside.part_le {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N Q V : Space K P} {X θ Θ} (v : Weight P) [v.IsMean] (h : Inside Q V)
    (r : Q.rank = V.rank) (n : N.Valid) (d : Disjoint N.sites Q.sites) (t : θ ∈ Set.Icc 0 Θ) (x : X ≤ (N * Q).lat) :
    (N * Q).part v θ X ≤ (N * V).part v θ X + (Θ - V.part v Θ Q.lat) := by
  obtain ⟨⟨A, _, a⟩, ⟨B, _, b⟩, C, _, c⟩ := And.intro (exists_valid_ambientSystem n) (And.intro (exists_valid_ambientSystem h.valid) h.const.exists_isConst_ambient)
  have _ := And.intro a.2 (And.intro b.2 (And.intro c.2 h.subset))
  have l : C.source ≤ B.source := by rw [b.3, c.3]; exact lat_mono h.le
  rw [← (a.mul c).3] at x
  grw [← (a.mul c).share, ← (a.mul b).share, ← b.share, ← c.3, ← Amb.deficit_eq, A.share_const_le v B C θ X (by rw [c.5, b.5, r]),
    B.deficit_mono v t.2 (le_refl C.source)]

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

namespace Cheap.Fits
variable {c : Cheap 𝓛} {F : Form 𝓛} {P : Set Site} {s : ℝ} (h : c.Fits F P s)
include h

theorem wide {s'} (l : s ≤ s') : 𝓛.Scalar (P \ c.R) s' c.Z :=
  ⟨h.1.mono Set.sdiff_subset, by sites, h.scalar.3, h.scalar.4.mono (mul_le_mul_of_nonneg_left l (sub_pos.2 h.scalar.3).le)⟩

theorem is_modulo (f : F.Valid) (u) : ((F.amb u).modulo ((F.sites ∪ P) \ c.R) (𝓛.emb u c.Z)).Is ((F * Form.scalar 𝓛 (P \ c.R) c.Z).space u) :=
  ⟨(f.mul (Form.valid_scalar (h.wide le_rfl)) (by rw [Form.scalar_sites]; sites)).space u,
    show (F.sites ∪ P) \ c.R = F.sites ∪ P \ c.R by apply subset_antisymm <;> sites, by simp [f.lat, Space.lat, lat_emb f.neutral],
    rfl, by simp⟩

theorem rk_eq (z : c.N ⊓ c.Z = ⊥) (u) : 𝓛.emb 0 c.N ⊓ 𝓛.emb u c.Z = ⊥ ∧ rk c.N = (1 - rk c.Z) * rk (span (c.at u)) := by
  have : 𝓛.emb 0 c.N ⊓ 𝓛.emb u c.Z = ⊥ := by simpa [𝓛.emb_neutral u h.neutral] using congrArg (𝓛.emb u ·) z
  exact ⟨this, by simpa [Cheap.at] using (h.down u).rk_of_disjoint this⟩

end Cheap.Fits

namespace Fixed

theorem const_is {T : Set Site} {Γ : E.Sub Unit} (c : T.Countable) (n : 𝓛.neutral Γ) (p : 0 < rk Γ) (u) (o : On T Γ := by sites) :
    ((Form.const 𝓛 T Γ).space u).IsConst ∧ (Amb.const T (neutralLat 𝓛 Γ)).Is ((Form.const 𝓛 T Γ).space u) ∧
      (Amb.const T (neutralLat 𝓛 Γ) : Amb 𝓛.K 𝓛.Q.P).IsConst :=
  have v := Form.Valid.const c n o p
  ⟨⟨v.space u, Space.ext rfl rfl rfl (by simp)⟩, v.amb_is_space u, v.amb u, rfl⟩

variable (𝓛) in
structure Stage (Λ Θ θ₀ e L : ℝ) extends Window 𝓛 Λ Θ θ₀ e where
  B : Form 𝓛
  c : Cheap 𝓛
  P : Set Site
  ν : Numbers
  bounds : ν.Θ = Θ ∧ 1 ≤ ν.n ∧ M ≤ L
  valid : B.Valid
  fits : c.Fits B P L
  misses : c.N ⊓ c.Z = ⊥
  made : Made H base rod 2 11 B.sys
  size (i) : 𝓛.HasSize i L B.sys
  twisted {u 𝒦} : At u 𝒦 → 𝒦.Late (B.amb u) ∧ B.gen = 2 ∧ (B.amb u).size ≤ H / 4 ∧
    ∃ C, 𝒦.H ^ C * 𝒦.η ≤ Θ⁻¹ ∧ 𝒦.Twisted ν C (B.amb u) (B.sites ∪ P) (c.at u)

structure IsBlock (𝒦 : Kit 𝓛.K 𝓛.Q.P) (Θ θ₀ e σ κ ρ : ℝ) (N Q : Space 𝓛.K 𝓛.Q.P) (R : Set Site) (J : 𝓛.K.Sub Unit) : Prop where
  const : Q.IsConst
  robust : ∃ B B' Q' n, 𝒦.HasExpectedMultiplicities Θ (e * θ₀) B' Q' R ∧ Q'.IsMatrix B' n ∧ B'.Is B ∧ Q'.Is Q ∧
    ∀ θ ∈ Set.Icc 0 Θ, ∀ X ≤ (N * Q).lat, (N * B).part 𝓛.Q.w θ X ≤ 13 * σ * Θ + len X (sub J ⊔ ball θ) / ρ
  len_le : len (N * Q).lat (sub J ⊔ ball Θ) ≤ (2 + 100 * σ) * Θ * κ * (N * Q).rank

namespace Stage
variable {Λ Θ θ₀ e σ L : ℝ} {u : MainLog} (𝒲 : Stage 𝓛 Λ Θ θ₀ e L) {U : Set Site} {𝒦 : Kit 𝓛.K 𝓛.Q.P}

theorem facts (k : 𝒲.At u 𝒦) : 𝒦.H = 𝒲.H ∧ 99 * (𝒲.μ ^ 9 * 𝒲.ζ) ≤ e ∧ 999 ≤ e * θ₀ * Θ ∧ rk 𝒲.c.N = (1 - rk 𝒲.c.Z) * (𝒲.ν.n * 𝒲.B.rank) := by
  obtain ⟨⟨𝒦₀, g, h⟩, -, -, -, C, -, t⟩ := And.intro (𝒲.good k) (𝒲.twisted k)
  obtain ⟨_, _, _, _, _, _⟩ := 𝒲.numbers
  refine ⟨h ▸ (𝒲.parametersEq g).2.2.1, ?_, by grw [← (𝒲.fine k).large, ← ‹1 ≤ Λ›]; simp, by rw [(𝒲.fits.rk_eq 𝒲.misses u).2, t.rank]; rfl⟩
  grw [𝒲.pow_le 9, show 𝒲.η = 𝒦.η by rw [h], 𝒦.η_le 5, (𝒲.fine k).small, ‹θ₀ ≤ 1›, mul_one]

theorem len_le {N : Form 𝓛} {R} (k : 𝒲.At u 𝒦) (r : 𝒲.Relations (N * 𝒲.B) (𝒲.κ 3) R) (n : N.Valid) (l : 𝒦.Late (N.amb u))
    (a : N.gen = 3 ∧ N.count = 15 ∧ ∀ i, N.deg i ∈ Set.Icc 2 (2 + 3 * e)) (d : Disjoint N.sites (𝒲.B.sites ∪ 𝒲.P)) :
    len (lat ((N.space u).source ⊓ 𝓛.emb u 𝒲.c.N)) (sub (𝓛.emb u R ⊔ 𝓛.emb u 𝒲.c.Z) ⊔ ball Θ) ≤ (2 + 5 * e) * Θ * 𝒲.κ 3 * N.rank * rk 𝒲.c.N := by
  obtain ⟨⟨𝒦₀, g, h⟩, b, b₁, _, C, -, t⟩ := And.intro (𝒲.good k) (𝒲.twisted k)
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨eΘ, n₁, -⟩, _, z, _, eΓ⟩ := And.intro 𝒲.numbers (And.intro 𝒲.bounds (𝒲.facts k))
  have ⟨v, c, _, _, _⟩ := And.intro 𝒲.valid (And.intro 𝒲.fits (And.intro r.on_sites (And.intro r.pos (𝒲.fits.lies u))))
  have ⟨_, _, _, _⟩ := And.intro n.rank_pos (And.intro v.rank_pos (And.intro 𝒲.μ_pos (𝒦.unit_pos 3)))
  have _ : 0 < Θ := by linarith
  have _ : (N.amb u).size ≤ 25 := by simp only [Amb.size_eq, Amb.tot_def, Form.amb_deg, Form.amb_count, a.2.1]; grind [a.2.2 true, a.2.2 false]
  have f : 𝒦.Frame (N.amb u * 𝒲.B.amb u) := (l.mul b.plain (by simp [a.1, b₁]) (by sites)).frame (by degs)
  have x : N.L * 𝒲.c.at u ≤ (N.amb u * 𝒲.B.amb u).source := mul_le_mul_of_apart (I' := N.L) le_rfl (c.at_le v u)
  have h₁ := t.equations (θ := Θ) (X := N.L * 𝒲.c.at u) l (by simp [a.1]) d (fun i => by rw [Form.amb_deg]; grind [a.2.2 i]) (by simp [a.2.1]; linarith) (by grind) le_rfl
  have s (i) := mul_le_mul_of_nonneg_right (a.2.2 !i).2 ((N.amb u * 𝒲.B.amb u).share_nonneg (𝒦.page i) θ₀ (N.L * 𝒲.c.at u) |>.trans
    ((N.amb u * 𝒲.B.amb u).share_mono _ (show θ₀ ≤ Θ by linarith) le_rfl))
  simp only [Form.amb_deg] at h₁
  grw [Finset.sum_le_sum fun i _ => s i, ← Finset.mul_sum, Fintype.sum_bool, ← Bool.not_true, 𝒦.share_page_add_share_page_not, Amb.share_le_depth 𝒦.w _ Θ (N.L * 𝒲.c.at u), eΘ,
    show Θ⁻¹ ≤ e * Θ from (inv_le_one_of_one_le₀ (by linarith)).trans (by nlinarith [mul_pos ‹0 < e› ‹0 < Θ›]), Kit.Data.dim, Kit.Data.length,
    div_le_iff₀ (𝒦.scale_pos f.valid), show (N.amb u * 𝒲.B.amb u).gen = 3 by simp [a.1, b₁], Amb.mul_rank, Form.amb_rank, Form.amb_rank,
    (𝒲.unit_mem k (by simp)).1.2] at h₁
  have y := Kit.Data.zero_le (𝒦 := 𝒦.toData) (N := N.amb u * 𝒲.B.amb u) ‹0 < Θ›.le
  have h₂ := r.len_le (θ := Θ) g (by grind) y
  have : ((N * 𝒲.B).amb u).share 𝓛.Q.w Θ (𝒦.zero (N.amb u * 𝒲.B.amb u) Θ) ≤ 𝒲.ζ := by
    obtain ⟨e₁, -, e₂, e₃⟩ := 𝒲.parametersEq g
    rw [h] at f ⊢
    exact e₁ ▸ e₃ ▸ Kit.Data.Frame.share_zero (𝒦 := 𝒦₀) ⟨f.1, f.2⟩ Θ (by linarith)
  have _ : 0 < (N * 𝒲.B).rank := f.valid.rank_pos
  have _ := y.trans f.valid.integral
  have _ := x.trans f.valid.integral
  grw [this, ← len_mono_right _ (show twist Θ (N * 𝒲.B).L ⊔ sub (𝓛.emb u R) ≤ sub (𝓛.emb u R) ⊔ ball Θ from
    sup_le (le_sup_of_le_right (by simpa using (twist Θ).mono f.valid.integral)) le_sup_left) ⟨Θ, le_sup_of_le_left ((twist Θ).mono y)⟩, Form.mul_rank] at h₂
  have h₃ := (c.down u).len_off (N.L * neutralLat 𝓛 𝒲.c.N) (sub (𝓛.emb u R) ⊔ ball Θ) (by rw [n.lat, ← neutralLat_inf]; within)
  have p := sub_pos.2 c.scalar.3
  rw [(c.down u).mul N.L _, n.lat, ← neutralLat_inf, ← lat_emb (Class.inf _ n.neutral c.neutral) u, ← n.lat, sup_right_comm, ← Hom.map_sup, Hom.map_inf,
    Emb.rk_eq, eq_div_iff p.ne', ← Cheap.at] at h₃
  grw [Form.space_source, ← h₃, len_triangle _ (𝒦.zero (N.amb u * 𝒲.B.amb u) Θ) (sub (𝓛.emb u R) ⊔ ball Θ) (Kit.Data.within_zero x), h₁, h₂, eΓ]
  have : 2 * (𝒲.μ * 𝒲.ζ) ≤ e * Θ * 𝒲.ν.n := by
    have := 𝒲.ζ_pos
    grw [← n₁, ← show 1 ≤ Θ by linarith, ← z, ← le_self_pow₀ (by linarith [𝒲.le_μ]) (by simp)]
    linarith [mul_pos 𝒲.μ_pos 𝒲.ζ_pos]
  linarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 𝒲.κ 3 * N.rank * 𝒲.B.rank * (1 - rk 𝒲.c.Z))]

theorem exists_block {M : Form 𝓛} {F : Bool → Form 𝓛} {Λ'} (s : SmallErrorBounds σ Λ e) (v : U.Countable) (m : 𝒲.IsModel 3 0 0 M) (f : ∀ i, 𝒲.Tamed 1 (halfFrameDegree σ i) (F i))
    (_ : Disjoint (F true).sites (F false).sites) (_ : Disjoint M.sites (F true * F false).sites) (_ : (M * (F true * F false)).sites ⊆ U)
    (_ : Disjoint U (𝒲.B.sites ∪ 𝒲.P)) (price : Λ' ∈ Set.Ioc 0 (𝒲.H ^ 9))
    (h : ∀ P : Form 𝓛, P.Is (𝒲.both σ).D (𝒲.both σ).s → Disjoint U P.sites → letI A := M * (F true * F false * P)
      𝒲.Tamed 3 (fun _ => 4) A ∧ (∀ i, 𝓛.HasSize i (L ^ 36) A.whole) ∧ (A.whole * 𝒲.B.sys).hull (surface S j).const (Λ' * 𝒲.κ 3) ≤ 14 * e * (Λ' * 𝒲.κ 3)) :
    ∃ (Q : Form 𝓛) (R : Set Site) (J : E.Sub Unit), ∃ ρ > 0, (Q.sites ∪ R).Countable ∧ Disjoint U (Q.sites ∪ R) ∧ Disjoint Q.sites R ∧ 𝓛.neutral Q.N ∧
      On Q.sites Q.N ∧ On (M * (F true * F false) * Q).sites J ∧ 𝓛.Likely (3 / 𝒲.M + 3 / 𝒲.M) fun u => ∀ 𝒦, 𝒲.At u 𝒦 →
        𝓛.BothSizesLeCost (L ^ 47 * (𝒲.κ 3 * (M * (F true * F false)).rank * rk Q.N)) J ∧
          IsBlock 𝒦 Θ θ₀ e σ (𝒲.κ 3) ρ ((M * (F true * F false)).space u) (Q.space u) R (𝓛.emb u J) := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨eΘ, n₁, lM⟩, _, _⟩ := And.intro 𝒲.numbers (And.intro 𝒲.bounds price)
  have ⟨b, γ, _, _⟩ := And.intro 𝒲.valid (And.intro 𝒲.fits (And.intro m.is (𝒲.κ_pos (g := 3) (by simp))))
  obtain ⟨P, Q, c, T, p, q, q₁, _, _, fits, z, made, a, likely⟩ :=
    𝒲.exists_bridge (U := U ∪ (𝒲.B.sites ∪ 𝒲.P)) s (v.union (b.countable.union γ.1)) m f ‹_› ‹_› (by sites)
  replace f := (f true).1.mul (f false).1 ‹_›
  generalize F true * F false = G at *
  obtain ⟨t, size, hull⟩ := h P p (by sites)
  obtain ⟨R, r, tight, cost⟩ := t.exists_rel (L ^ 37)
  obtain ⟨R', r'⟩ := 𝒲.relations (F := M * P * 𝒲.B) (made.mul 𝒲.made (by simp)) (by simp) (by simp) (by valid) (.inl rfl)
  have ⟨_, lH⟩ : 999 ≤ L ∧ 𝒲.H ≤ L := by constructor <;> linarith [𝒲.le_M']
  have e₀ : M * (G * P) = M * P * G := by ac_rfl
  have z₁ := fits.wide (s' := L ^ 37) (by have := 𝒲.M_pos; grw [lM]; nlinarith only [show 0 ≤ L ^ 36 by positivity, ‹999 ≤ L›])
  have z₂ := γ.wide (le_self_pow₀ (n := 37) (by linarith) (by simp))
  replace cost := cost fun i => (size i).mono (pow_le_pow_right₀ (by linarith) (by simp))
  replace size (i) := ((size i).mul (𝒲.size i)).mono (H' := L ^ 37) (by nlinarith only [le_self_pow₀ (a := L) (n := 36) (by linarith) (by simp), ‹999 ≤ L›])
  rw [e₀] at r cost size hull
  obtain ⟨J, j₁, j₂, j₃, j₄, j₅⟩ := exists_equations (Γ := 𝒲.c.N) ⟨by valid, f, b, q⟩ q₁ z₁ z₂
    ⟨by sites, by sites, by sites, by sites, by sites, by sites, r'.on_sites⟩ γ.neutral γ.le r ((mul_assoc _ (L ^ 37) _).symm ▸ cost) r'.le r'.share size
    (by positivity) hull
  have linked := @t.linked
  clear h r cost size hull t
  have ⟨v₁, v₂, _, _⟩ := And.intro (Form.valid_scalar z₁) (And.intro (Form.valid_scalar z₂)
    (And.intro (Form.scalar_sites 𝓛 (T \ c.R) c.Z) (Form.scalar_sites 𝓛 (𝒲.P \ 𝒲.c.R) 𝒲.c.Z)))
  have cB := b.countable.union γ.1
  have cP := (by valid : (P * Q).sites.Countable).union fits.1
  have e₁ : M * P * G * Form.scalar 𝓛 (T \ c.R) c.Z * (𝒲.B * Form.scalar 𝓛 (𝒲.P \ 𝒲.c.R) 𝒲.c.Z) * Q =
    M * G * (𝒲.B * Form.scalar 𝓛 (𝒲.P \ 𝒲.c.R) 𝒲.c.Z) * (P * Q * Form.scalar 𝓛 (T \ c.R) c.Z) := by ac_rfl
  rw [e₁] at j₁ j₂ j₃ j₄ j₅
  have A : (M * G * (𝒲.B * Form.scalar 𝓛 (𝒲.P \ 𝒲.c.R) 𝒲.c.Z) * (P * Q * Form.scalar 𝓛 (T \ c.R) c.Z)).Valid := by valid
  refine ⟨Form.const 𝓛 ((𝒲.B.sites ∪ 𝒲.P) \ 𝒲.c.R) 𝒲.c.N * Form.const 𝓛 (((P * Q).sites ∪ T) \ c.R) c.N, 𝒲.c.R, J, _, A.rank_pos, (cB.union cP).mono (by sites),
    by sites, by sites, Class.inf _ γ.neutral fits.neutral, by sites, by sites, likely.mono fun u h 𝒦 k => ?_⟩
  obtain ⟨late, h⟩ := h 𝒦 k
  obtain ⟨eH, lζ, lΘ, eΓ⟩ := 𝒲.facts k
  obtain ⟨const, unit, bridge⟩ := h R (by simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using tight k) (linked k fun _ => by linarith [s.2.2.1, s.2.2.2.1])
  have eu := (fits.rk_eq z u).2
  rw [unit.rank, Form.space_rank, Form.mul_rank] at eu
  have eQ : rk Q.N = Q.rank := by simpa using const.rk_source
  have ⟨_, _, _, _, _, _, _⟩ := And.intro m.is.1.rank_pos (And.intro f.rank_pos (And.intro p.1.rank_pos (And.intro q.rank_pos (And.intro b.rank_pos
    (And.intro (sub_pos.2 z₁.3) (sub_pos.2 z₂.3))))))
  have ⟨pΓ, pu⟩ : 0 < rk 𝒲.c.N ∧ 0 < rk c.N := by rw [eΓ, eu]; constructor <;> positivity
  have lA : (M * G * (𝒲.B * Form.scalar 𝓛 (𝒲.P \ 𝒲.c.R) 𝒲.c.Z) * (P * Q * Form.scalar 𝓛 (T \ c.R) c.Z)).rank ≤ M.rank * G.rank * (rk 𝒲.c.N * rk c.N) := by
    grw [eΓ, ← n₁, eu]
    exact le_of_eq (by simp only [Form.mul_rank, Form.scalar_rank]; ring)
  obtain ⟨c₁, i₁, a₁⟩ := const_is (cB.mono (Set.sdiff_subset (t := 𝒲.c.R))) γ.neutral pΓ u
  obtain ⟨c₂, i₂, a₂⟩ := const_is (cP.mono (Set.sdiff_subset (t := c.R))) fits.neutral pu u
  refine ⟨j₃.mono ?_, by rw [Form.space_mul]; exact c₁.times c₂, ?_, ?_⟩
  · have : 288 / e * L ^ 37 + 16 * (1 + e) * L ^ 37 + 27 / 2 * Λ' * L ^ 37 ≤ L ^ 47 := by
      have o : L ≤ L ^ 9 := le_self_pow₀ (by linarith) (by simp)
      have : 288 / e ≤ L := by rw [div_le_iff₀ ‹_›]; grw [‹θ₀ ≤ 1›, show Θ ≤ L by linarith] at lΘ <;> linarith
      have _ : Λ' ≤ L ^ 9 := by have := 𝒲.H_pos; grw [← lH]; assumption
      rw [← add_mul, ← add_mul, pow_add L 10 37]
      gcongr
      nlinarith only [o, this, ‹Λ' ≤ L ^ 9›, ‹999 ≤ L›, ‹e ≤ 1›]
    grw [lA, Form.mul_N, rk_times .., Form.const_N, Form.const_N, Form.mul_rank M G, ← this, eu, eQ]
    exact le_of_eq (by simp only [Form.mul_rank]; ring)
  · obtain ⟨l, b₁, _, C, small, t⟩ := 𝒲.twisted k
    have fine := 𝒲.fine k
    have y := γ.at_le b u
    have i := γ.is_modulo b u
    have _ := 𝒦.η_pos
    have _ : 0 < Θ := by linarith
    have o := eΘ ▸ t.hasExpectedMultiplicities_const ⟨Amb.isConst_const cB (γ.lies u) (y.trans b.integral) (by rw [t.rank, Form.amb_rank]; positivity), b.amb u, Set.subset_union_left, y, t.rank⟩
      l.plain b₁.le (by linarith)
    have y : neutralLat 𝓛 𝒲.c.N ≤ 𝒲.B.L := b.lat ▸ lat_mono ((𝓛.emb 0).mono γ.le)
    replace o := (o.of_down (γ.down u) (γ.rk_eq 𝒲.misses u).1 (by simpa) (b.amb u) y cB (by sites) (by sites) (by sites) (by linarith)).mul a₂ (by sites)
    have w : ((𝒲.B.amb u).modulo ((𝒲.B.sites ∪ 𝒲.P) \ 𝒲.c.R) (𝓛.emb u 𝒲.c.Z)).Valid := i.valid_of_deg_nonneg (b.amb u).deg_nonneg
    have _ := Amb.modulo_sites (𝒲.B.amb u) ((𝒲.B.sites ∪ 𝒲.P) \ 𝒲.c.R) (𝓛.emb u 𝒲.c.Z)
    rw [Form.space_mul (.const ..)]
    refine ⟨_, _, _, 𝒲.ν.n, o.mono ?_, ⟨a₁.mul a₂ (by sites), w.mul a₂.1 (by sites), subset_rfl, mul_le_mul_of_apart y (le_refl (neutralLat 𝓛 c.N)),
      by simp [eΓ]; ring⟩, i.mul i₂, i₁.mul i₂, fun θ t X x => ?_⟩
    · have : 999 * Θ⁻¹ ≤ e * θ₀ := by rwa [mul_inv_le_iff₀ ‹_›]
      linarith [fine.tiny 2, mul_le_mul_of_nonneg_right ‹1 ≤ Λ› (by positivity : 0 ≤ 𝒦.H ^ 2 * 𝒦.η), show 0 ≤ e * θ₀ by positivity]
    have n : ((M * G).space u * (𝒲.B * Form.scalar 𝓛 (𝒲.P \ 𝒲.c.R) 𝒲.c.Z).space u).Valid := by valid
    have m := fits.is_modulo (by valid) u
    have le := (𝓛.emb u).mono (le_inf fits.le (le_top (a := c.N)))
    replace x := x.trans (Space.lat_mono _ (M := (𝒲.B * Form.scalar 𝓛 (𝒲.P \ 𝒲.c.R) 𝒲.c.Z).space u * (Form.const 𝓛 (((P * Q).sites ∪ T) \ c.R) c.N).space u)
      (inf_le_inf_right _ ((𝓛.emb u).mono (le_inf γ.le le_top))))
    rw [← mul_assoc] at x ⊢
    have h₁ := Inside.part_le 𝓛.Q.w ⟨c₂, m.1, by sites, le⟩ (by simp [eu, mul_comm]) n (by sites) t x
    have h₂ := unit.part
    rw [← ((by valid : (P * Q).Valid).amb_is_space u).share, Cheap.at, (fits.down u).share_modulo (by valid)
      (by rw [Form.amb_source, (by valid : (P * Q).Valid).lat]; exact lat_mono ((𝓛.emb 0).mono fits.le)) (by sites) (by sites) (((P * Q).sites ∪ T) \ c.R), m.share] at h₂
    have h₃ := (A.space u).part_le_len 𝓛.Q.w (𝓛.emb u J) t.1 (X := X) (by rw [Form.space_mul, Form.space_mul]; exact x.trans (Space.lat_mono _ le))
      ((𝓛.emb u).mono j₁)
    have _ := t.1
    have := A.rank_pos
    grw [A.share_space, Form.space_rank, j₄, mul_div_cancel_right₀ _ this.ne', Form.space_mul (M * G * _), Form.space_mul (M * G)] at h₃
    rw [← i₂.3, Amb.const_source] at h₁
    linarith [mul_le_mul_of_nonneg_right s.2.2.2.2.2.2.1 ‹0 < Θ›.le, mul_pos ‹0 < e› ‹0 < Θ›, mul_le_mul_of_nonneg_right t.2 ‹0 < e›.le]
  · have _ : 0 < Θ := by linarith
    have _ := (tight k).on_sites
    have _ := r'.on_sites
    have h₁ := j₅ u Θ ‹_› (𝓛.emb u (c.N ⊓ ((M * G).N ⊓ 𝒲.c.N))) ((𝓛.emb u).mono (by
      grw [fits.le, γ.le, inf_comm]; simp only [Form.mul_N, Form.scalar_N, inf_top_eq, le_refl]))
    have h₂ := bridge (Γ := 𝓛.emb u 𝒲.c.N) (Z := 𝓛.emb u R' ⊔ 𝓛.emb u 𝒲.c.Z) (by sites) (by sites)
    have e₂ : c.at u ⊓ sub ((M * G).space u).source ⊓ sub (𝓛.emb u 𝒲.c.N) = c.d u (lat (𝓛.emb u (c.N ⊓ ((M * G).N ⊓ 𝒲.c.N)))) := by
      have := fits.lies u
      rw [inf_comm c.N, Hom.map_inf, ← lat_mul_lat, (fits.down u).mul (lat _) (lat _), lat_emb fits.neutral, ← Cheap.at, mul_comm (lat _), mul_lat]
      simp [inf_assoc]
    grw [e₂, (fits.down u).len_off (lat _) _, Emb.rk_eq, div_le_iff₀ ‹_›, Form.mul_rank G, 𝒲.len_le k r' (by valid) late a (by sites)] at h₂
    have : Λ' * 𝒲.ζ ≤ e := by
      have ⟨_, _⟩ := And.intro 𝒲.ζ_pos 𝒲.H_pos
      grw [‹Λ' ≤ 𝒲.H ^ 9›, 𝒲.le_μ]
      linarith
    have _ := 𝒲.ζ_pos
    grw [h₂, lA] at h₁
    refine le_trans (le_of_eq ?_) (h₁.trans ?_)
    · simp only [Space.lat, Space.mul_source, Form.space_source, Form.mul_N, Form.const_N, Hom.map_inf]
      congr 2
      ac_rfl
    have := mul_le_mul_of_nonneg_right (show 99 * σ + (2 + 5 * e) + Λ' * 𝒲.ζ ≤ 2 + 100 * σ by linarith [s.2.2.2.2.2.2.1])
      (by positivity : 0 ≤ Θ * 𝒲.κ 3 * M.rank * G.rank * rk 𝒲.c.N * rk c.N)
    simp only [Space.mul_rank, Form.space_rank, Form.mul_rank, Form.const_rank, span_lat, Emb.rk_eq, eu] at this ⊢
    linarith

end Stage
end Fixed
end RankTwoForms.Lift
