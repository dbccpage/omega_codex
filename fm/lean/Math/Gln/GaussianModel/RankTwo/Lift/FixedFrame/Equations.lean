import Gln.GaussianModel.RankTwo.Lift.FixedFrame.FrameCopies
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.GeneralEquations
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights Fixed

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {N F G B Q : Form 𝓛} {X Y : Sys (Fun E)} {T T' : Set Site} {R R' Z Z' Γ : E.Sub Unit} {s s' e ξ ζ μ H Λ : ℝ}

namespace Form

variable (𝓛) in
@[simps] def scalar (T : Set Site) (Z : E.Sub Unit) : Form 𝓛 :=
  ⟨T, ⊤, Fun.const E Z, neutralLat 𝓛 ⊤, fun u _ => 𝓛.emb u Z, Maass.sys (Fun.const E ⊤) (Fun.const E Z), 1 - rk Z, 0, 0, 0⟩

theorem valid_scalar (z : 𝓛.Scalar T s Z) : (scalar 𝓛 T Z).Valid :=
  ⟨fun u => ⟨z.1, show Lies T (neutralLat 𝓛 ⊤) by sites, fun _ => (𝓛.emb u).on z.2, inf_le_right, by simp [excess_eq_rank_sub_rank_inf₂], sub_pos.2 z.3, fun _ => le_rfl⟩, Class.top _, by simp, Class.top _,
    (Fun.const E).on z.2, rfl, fun _ => .const Z, ⊤, Class.top _, by rw [Lax.map_top]; exact (mul_one _).symm⟩

theorem share_times (F G : Form 𝓛) (R) (f : F.Valid := by valid) (g : G.Valid := by valid) (d : Disjoint F.sites G.sites := by sites)
    (o : On G.sitesᶜ R := by sites) : exc (Fun.const E (R ⊓ G.N)) (F * G).A = exc (Fun.const E R) F.A * G.rank := by
  rw [← (f.mul g d).share_space 0, ← f.share_space 0]
  simpa using (f.space 0).share_times (g.space 0) 𝓛.Q.w (𝓛.emb 0 R)

def Scales (F : Form 𝓛) (X : Sys (Fun E)) (s : ℝ) : Prop :=
  F.Valid ∧ ∃ Y, Y.Over (surface S j).const (surface S j).const ∧ (∀ i, 𝓛.HasSize i s Y) ∧ F.whole = X * Y

theorem Valid.scales (f : F.Valid) : F.Scales F.sys 0 := by
  obtain ⟨Γ, n, e⟩ := f.sys
  have p : 0 < rk Γ := pos_of_mul_pos_right (by simpa [← f.rank_eq] using f.rank_pos.trans_eq (f.rank_eq.symm.trans (by simpa using congrArg Sys.rank e))) F.sys.rank_nonneg
  exact ⟨f, _, Sys.over_sys.2 ⟨by simp, Class.bot _, by simpa⟩, fun _ => .const n p, e⟩

theorem Valid.scales_whole (f : F.Valid) : F.Scales F.whole 0 := ⟨f, 1, .one, fun _ => .one, (mul_one _).symm⟩

theorem scales_scalar (z : 𝓛.Scalar T s Z) : (scalar 𝓛 T Z).Scales 1 s :=
  have e : exc (Fun.const E ⊤) (Fun.const E Z) = 1 - rk Z := (valid_scalar z).rank_eq
  ⟨valid_scalar z, _, Sys.over_sys.2 ⟨const_mem .., const_mem .., e ▸ sub_pos.2 z.3⟩,
    fun i => Sizes.hasSize_sys.2 ⟨Class.top _, by simp, e ▸ sub_pos.2 z.3, by rw [e]; simpa [mul_comm] using z.4 i⟩, (one_mul _).symm⟩

theorem Scales.mul (f : F.Scales X s) (g : G.Scales Y s') (d : Disjoint F.sites G.sites := by sites) : (F * G).Scales (X * Y) (s + s') := by
  obtain ⟨⟨f, _, a, b, e⟩, g, _, a', b', e'⟩ := And.intro f g
  exact ⟨f.mul g d, _, a.mul a', fun i => (b i).mul (b' i), by rw [f.whole_mul g, e, e', mul_mul_mul_comm]⟩

theorem Scales.exists_small (f : F.Scales X s') (z : ∀ i, 𝓛.HasSize i s X) (p : 0 < Λ) (h : X.hull (surface S j).const Λ ≤ ξ * Λ) :
    ∃ J ≤ F.N, On F.sites J ∧ 𝓛.BothSizesLeCost (9 * (Λ / 2) * ((s + s') * F.rank)) J ∧ exc (Fun.const E J) F.A ≤ 2 * ξ * F.rank ∧
      ∀ W ≤ F.N, exc W J ≤ Λ * exc (Fun.const E W) F.A := by
  obtain ⟨f, Y, y, k, e⟩ := f
  obtain ⟨Λ', ⟨a, b⟩, J, l, m, o, c⟩ := 𝓛.exists_minimiser f.neutral
    (fun i => (Sizes.hasSize_sys.1 (e ▸ (z i).mul (k i) : 𝓛.HasSize i _ F.whole)).2.2.2) (half_pos p)
  have _ := f.rank_pos
  replace b : Λ' ≤ Λ := by linarith
  refine ⟨J, l, o _ f.source_on f.kernel_on, f.rank_eq ▸ c, le_of_mul_le_mul_left ?_ p, fun W w => ?_⟩
  · have := m.mul_share_le
    grw [f.rawHull_eq m.nonneg, Sys.hull_mono m.nonneg b, e, Sys.hull_mul_const (surface S j).rich (z 0).isOver.source y p.le, h, ← a] at this
    linarith
  · have := m.exc_le_mul_exc_sup (const_mem S j W) ((Fun.const E).mono w)
    grw [b, ← le_sup_left] at this
    simpa using this

end Form

theorem Fixed.exists_equations (v : N.Valid ∧ F.Valid ∧ B.Valid ∧ Q.Valid) (q : Q.sys = 1) (z : 𝓛.Scalar T s Z) (z' : 𝓛.Scalar T' s Z')
    (d : Disjoint N.sites F.sites ∧ Disjoint (N * F).sites T ∧ Disjoint B.sites T' ∧ Disjoint ((N * F).sites ∪ T) (B.sites ∪ T') ∧
      Disjoint ((N * F).sites ∪ T ∪ (B.sites ∪ T')) Q.sites ∧ On (B.sites ∪ T') Γ ∧ On (N * B).sites R')
    (γ : 𝓛.neutral Γ) (l : Γ ≤ B.N) (r : (N * F).HasRel R e μ) (c : 𝓛.BothSizesLeCost (H * (N * F).rank) R) (l' : R' ≤ (N * B).N)
    (r' : exc (Fun.const E R') (N * B).A ≤ ζ * (N * B).rank) (size : ∀ i, 𝓛.HasSize i s ((N * F).whole * B.sys)) (p : 0 < Λ)
    (h : ((N * F).whole * B.sys).hull (surface S j).const Λ ≤ ξ * Λ) : letI A := N * F * Form.scalar 𝓛 T Z * (B * Form.scalar 𝓛 T' Z') * Q
    ∃ J ≤ A.N, On A.sites J ∧ 𝓛.BothSizesLeCost (rk Q.N * rk Γ * (1 - rk Z) * (N * F).rank * (H + (1 + e) * μ * s) + 27 / 2 * Λ * s * A.rank) J ∧
      exc (Fun.const E J) A.A ≤ (e + 2 * ξ) * A.rank ∧ ∀ u, ∀ θ > 0, ∀ X ≤ 𝓛.emb u A.N, len (lat X) (sub (𝓛.emb u J) ⊔ ball θ) ≤
        len (lat X) (sub (𝓛.emb u R ⊓ 𝓛.emb u Γ ⊔ (𝓛.emb u R' ⊔ 𝓛.emb u Z')) ⊔ ball θ ⊔ sub (𝓛.emb u Z)) + Λ * ζ * A.rank * θ := by
  obtain ⟨⟨n, f, b, v⟩, _, _, _, _, _, _, _⟩ := And.intro v d
  have ⟨_, _, _, _, _⟩ := And.intro r.2 (And.intro z.2 (And.intro z'.2 (And.intro (Form.valid_scalar z) (Form.valid_scalar z'))))
  have ⟨_, _⟩ := And.intro (Form.scalar_sites 𝓛 T Z) (Form.scalar_sites 𝓛 T' Z')
  have a := (((n.mul f ‹_›).scales_whole.mul (Form.scales_scalar z)).mul (b.scales.mul (Form.scales_scalar z'))).mul v.scales
  rw [q, mul_one, mul_one, mul_one] at a
  obtain ⟨J, j₁, _, j₂, j₃, j₄⟩ := a.exists_small size p h
  have ⟨_, _, _, _⟩ := And.intro b.rank_pos (And.intro v.rank_pos (And.intro (sub_pos.2 z.3) (sub_pos.2 z'.3)))
  have _ := f.rank_pos
  refine ⟨(R ⊔ (N * F).N ⊓ Z) ⊓ Γ ⊓ Q.N ⊔ J, sup_le ?_ j₁, by sites, ?_, ?_, fun u θ t X x => ?_⟩
  · exact inf_le_inf_right _ (inf_le_inf (le_inf (sup_le r.le inf_le_left) le_top) (le_inf l le_top))
  · have k : 𝓛.BothSizesLeCost ((1 - rk Z) * (N * F).rank * (H + (1 + e) * μ * s)) (R ⊔ (N * F).N ⊓ Z) := fun i => by
      have k := (c i).mul_pow (T := (N * F).sites) (z.4 i) (n.mul f ‹_›).neutral (Class.top _) ((Fun.const E).mono r.le) (by simp) (by sites) (by sites)
        (by sites) (by sites)
      refine Sizes.Sized.mono (H := (1 - rk Z) * (H * (N * F).rank) + exc (N * F).N R * ((1 - rk Z) * s)) (by rw [excess_of_ge₂ r.le]; simpa using k) ?_
      linarith [mul_le_mul_of_nonneg_right r.exc_le z.4.nonneg]
    have := ((k.inf_pow_neutral (T := (N * F).sites ∪ T) γ (by sites) (by sites)).inf_pow_neutral (T := Q.sitesᶜ) v.neutral (by sites) (by sites)).sup j₂
    simp only [Lin.Sub.pow_unit] at this
    exact this.mono (by linarith)
  · have k := Form.share_times (N * F) (Form.scalar 𝓛 T Z) R
    have : exc (Fun.const E (R ⊔ (N * F).N ⊓ Z)) (N * F * Form.scalar 𝓛 T Z).A ≤ e * (N * F).rank * (1 - rk Z) := by
      grw [← r.share_le, ← Form.scalar_rank 𝓛 T Z, ← k, inf_le_right (b := Z), Hom.map_sup, excess_sup_le₂]
      simp [excess_eq_zero₂.2]
    grw [Hom.map_sup, excess_sup_le₂, j₃, Form.share_times _ Q _, show Γ ≤ (B * Form.scalar 𝓛 T' Z').N from le_inf l le_top, Form.share_times (N * F * Form.scalar 𝓛 T Z) (B * Form.scalar 𝓛 T' Z') (R ⊔ (N * F).N ⊓ Z),
      Form.mul_rank B, Form.scalar_rank, this]
    exact le_of_eq (by simp only [Form.mul_rank, Form.scalar_rank]; ring)
  have w : exc ((R' ⊔ (Z' ⊔ Z) ⊓ (N * B).N) ⊓ F.N ⊓ Q.N) J ≤ Λ * ζ * (N * F * Form.scalar 𝓛 T Z * (B * Form.scalar 𝓛 T' Z') * Q).rank := by
    rw [show N * F * Form.scalar 𝓛 T Z * (B * Form.scalar 𝓛 T' Z') * Q = N * B * (Form.scalar 𝓛 T' Z' * Form.scalar 𝓛 T Z) * F * Q by ac_rfl] at j₄ ⊢
    have k := Form.share_times (N * B) (Form.scalar 𝓛 T' Z' * Form.scalar 𝓛 T Z) R'
    have : exc (Fun.const E (R' ⊔ (Z' ⊔ Z) ⊓ (N * B).N)) (N * B * (Form.scalar 𝓛 T' Z' * Form.scalar 𝓛 T Z)).A ≤ ζ * (N * B).rank * ((1 - rk Z') * (1 - rk Z)) := by
      rw [Form.mul_rank, Form.scalar_rank, Form.scalar_rank] at k
      grw [← r', ← k, inf_le_left (b := (N * B).N), Hom.map_sup, excess_sup_le₂]
      simp [excess_eq_zero₂.2, -sup_le_iff]
    grw [j₄ _ (inf_le_inf_right _ (inf_le_inf_right _ (le_inf (sup_le l' inf_le_right) (by simp)))), Form.share_times _ Q _, Form.share_times _ F _, this]
    exact le_of_eq (by simp only [Form.mul_rank, Form.scalar_rank]; ring)
  have i := (𝓛.emb u).mono (inf_le_inf r.le l)
  replace l' := (𝓛.emb u).mono l'
  simp only [Form.mul_N, Form.scalar_N, inf_top_eq, Hom.map_inf, le_inf_iff] at x i l'
  have y {A} (l : X ≤ A) : lat X ≤ sub A := inf_le_of_left_le (sub.mono l)
  rw [sup_right_comm _ (ball θ), ← Hom.map_sup, ← sup_assoc, sup_assoc _ (𝓛.emb u Z'),
    ← len_project (N := 𝓛.emb u N.N ⊓ 𝓛.emb u B.N) (y (le_inf x.1.1.1 x.1.2)) (sup_le (le_inf i.1.1 i.2) (le_inf l'.1 l'.2)) θ, sup_assoc,
    ← len_project (y x.1.1.2) i.1.2 θ, ← bot_sup_eq (𝓛.emb u R ⊓ _ ⊔ _), ← len_project (y x.2) bot_le θ, bot_sup_eq, Indep.sup_inf (Q := 𝓛.emb u Q.N) (by sites) (by sites)]
  have k (A B : 𝓛.K.Sub Unit) : len (lat X) (sub B ⊔ ball θ) ≤ len (lat X) (sub A ⊔ ball θ) + exc A B * θ := by
    have := (excMod_triangle X A B t).trans (add_le_add le_rfl (reducedExcess_le_excess A B t))
    rwa [excMod, excMod, div_add' _ _ _ t.ne', div_le_div_iff_of_pos_right t] at this
  refine (k _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_trans ?_ w) t.le))
  grw [Hom.map_sup, excess_sup_sup, excess_eq_zero₂.2 (by simp only [Hom.map_inf, Hom.map_sup]; gcongr; exact le_sup_left)]
  simp [← (𝓛.emb u).excess_hom_eq _ J, -Emb.excess_hom_eq]

end RankTwoForms.Lift
