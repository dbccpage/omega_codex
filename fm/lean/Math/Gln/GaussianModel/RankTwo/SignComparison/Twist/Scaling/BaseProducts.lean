import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.StableHullBlocks
import Gln.GaussianModel.RankTwo.Points.Ruled.GenericCuts
import Gln.GaussianModel.RankTwo.Points.Legs.Twist

namespace RankTwoForms.Same.Twist.Scale
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Heights
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {O O' X Y : Sys Ω} {Λ η σ σ' : ℝ}

def Agree (X Y : Sys Ω) : Prop := ∃ N A B, N ⊓ A = N ⊓ B ∧ sys N A = X ∧ sys N B = Y

namespace Agree

theorem mul_right (h : Agree X Y) (Z : Sys Ω) : Agree (X * Z) (Y * Z) := by
  obtain ⟨N, A, B, e, rfl, rfl⟩ := h
  obtain ⟨T, c, n, a, b⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on B)))
  obtain ⟨M, C, U, -, d, m, o, rfl⟩ := Z.exists_off c
  replace m := On.compl m d; replace o := On.compl o d
  exact ⟨_, _, _, by rw [← inf_inf_sup n a m o, e, inf_inf_sup n b m o], (sys_mul n a m o).symm, (sys_mul n b m o).symm⟩

theorem map {Ω' : Lin} [Tensor Ω'] (h : Agree X Y) (σ : SitedFieldEmbedding Ω Ω') : Agree (σ.sysMap X) (σ.sysMap Y) := by
  obtain ⟨N, A, B, e, rfl, rfl⟩ := h
  exact ⟨σ N, σ A, σ B, by rw [← Hom.map_inf, e, Hom.map_inf], by simp, by simp⟩

theorem rank_eq (h : Agree X Y) : X.rank = Y.rank := by
  obtain ⟨N, A, B, e, rfl, rfl⟩ := h
  simp only [Sys.rank_sys, exc]; linarith [rk_sup_add_inf N A, rk_sup_add_inf N B, congrArg rk e]

theorem «over» (h : Agree X Y) (y : Y.Over k ⊤) : X.Over k ⊤ := by
  have p := y.pos.trans_eq h.rank_eq.symm
  obtain ⟨N, A, B, e, rfl, rfl⟩ := h
  exact Sys.over_sys.2 ⟨(Sys.over_sys.1 y).1, trivial, by simpa using p⟩

theorem hull_eq (h : Agree X Y) (y : Y.Over k F) (l : 0 ≤ Λ) : X.hull k Λ = Y.hull k Λ := by
  have r := h.rank_eq
  obtain ⟨N, A, B, e, rfl, rfl⟩ := h
  simp only [Sys.rank_sys] at r
  rw [Sys.hull_sys, Sys.hull_sys, r, unnormalisedHull_congr (Sys.over_sys.1 y).1 l e]

theorem tilt_eq (h : Agree X Y) (H : Height k ⊤) (Λ) : H.tilt X Λ = H.tilt Y Λ := by
  have r := h.rank_eq
  obtain ⟨N, A, B, e, rfl, rfl⟩ := h
  simp only [Sys.rank_sys] at r
  rw [H.tilt_sys trivial trivial, H.tilt_sys trivial trivial, r, ← H.emb.map_inf trivial trivial, e, H.emb.map_inf trivial trivial]

end Agree

theorem exists_piece (h : IsPieceOf k O X) (h' : IsPieceOf k O' Y) : ∃ Z, IsPieceOf k Z (X * Y) ∧ Agree Z (O * O') := by
  obtain ⟨C', C, N, A, c', c, lo, hi, rfl, rfl⟩ := h
  obtain ⟨T, t, n, a, o, o'⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on C).and (eventually_on C'))))
  obtain ⟨D', D, M, B, d', d, lo', hi', rfl, rfl, m, b, p, p'⟩ : ∃ D' D M B, k D' ∧ k D ∧ D' ≤ D ∧ D ≤ M ∧ sys M B = Y ∧ sys D (B ⊔ D') = O' ∧
      On Tᶜ M ∧ On Tᶜ B ∧ On Tᶜ D ∧ On Tᶜ D' := by
    obtain ⟨D', D, M, B, d', d, lo, hi, rfl, rfl⟩ := h'
    obtain ⟨U, u, m, b, p, p'⟩ := Site.exists_large ((eventually_on M).and ((eventually_on B).and ((eventually_on D).and (eventually_on D'))))
    obtain ⟨g, e⟩ := Site.exists_disjoint u t
    have f {Z : Ω.Sub Unit} (z : On U Z) : On Tᶜ (perm g Z) := On.compl (On.image z g) e
    exact ⟨_, _, _, _, k.perm_mem g d', k.perm_mem g d, (perm g).mono lo, (perm g).mono hi, sys_perm .., by rw [← Hom.map_sup, sys_perm], f m, f b, f p, f p'⟩
  have x := Class.sup _ a o'; have y := Class.sup _ b p'
  refine ⟨_, ⟨C ⊓ D ⊓ (C' ⊔ D'), C ⊓ D, _, _, k.inf (k.inf c d) (Class.sup _ c' d'), k.inf c d, inf_le_left, inf_le_inf hi hi', (sys_mul n a m b).symm, rfl⟩,
    _, _, _, le_antisymm (inf_le_inf_left _ ?_) (le_inf inf_le_left ?_), rfl, (sys_mul o x p y).symm⟩
  · grw [sup_sup_sup_comm A, inf_le_right]
  rw [← inf_inf_sup o x p y, inf_right_comm, inf_comm C (_ ⊔ _), sup_inf_assoc_of_le _ inf_le_left, sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans inf_le_left)]
  have u := (On.indep_compl o b).inf_sup (On.indep_compl o p')
  have v := (On.indep_compl a p).symm.inf_sup (On.indep_compl o' p).symm
  refine sup_le ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (u.trans_le ?_)) ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (v.trans_le ?_))
  · exact sup_le_sup (inf_le_right.trans le_sup_right) (le_inf (inf_le_inf_left _ lo') (inf_le_right.trans le_sup_right))
  · exact sup_le_sup (inf_le_right.trans le_sup_left) (le_inf (inf_comm C D ▸ inf_le_inf_left _ lo) (inf_le_right.trans le_sup_left))

variable [GaussianFoundations.Complete Ω] (S : GenericSurface Ω)

theorem exists_mul_base (e : 0 < η) (p : 0 < σ) (p' : 0 < σ') : ∃ τ > 0, ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∀ ⦃z t t' O O' κ s⦄, 0 < z → Sys.Over O S.const ⊤ →
    IsPieceOf S.const O (S.prod s) → σ * (S.prod s).rank ≤ O.rank → Member.total s ≤ σ * (c * z) → (∀ X ∈ t, O * X ∈ t') →
      IsPieceBase S t' σ' (c * z) (η / 2) O' κ → ∃ Z, Agree Z (O * O') ∧ IsPieceBase S t τ z η Z κ := by
  obtain ⟨δ, δ0, drop⟩ := Bases.hull_mul_le_hull S.variety (half_pos e)
  obtain ⟨c, ⟨c0, c1⟩, -, c2⟩ := ((Exact.small δ0).and (Exact.small one_half_pos)).exists
  obtain ⟨τ, ⟨τ0, τ1⟩, -, τ2⟩ := ((Exact.small (mul_pos p p')).and (Exact.small (mul_pos p' c0))).exists
  refine ⟨τ, τ0, c, ⟨c0, by linarith⟩, fun z t t' O O' κ s z0 o piece share total sub ⟨b, s', piece', share', total'⟩ => ?_⟩
  obtain ⟨Z, h, g⟩ := exists_piece piece piece'
  have := o.pos; have := b.pos; have := (S.over_prod s).pos; have := (S.over_prod s').pos
  have tilt (i Λ) (l : Λ ≥ 0) : (S.height i).tilt O Λ ≤ c * z := by
    refine le_trans (by simpa using (ScaledDeg.piece piece o).tilt 1 i Λ l) (?_ : Member.degree s i * (S.prod s).rank / O.rank ≤ _)
    grw [div_le_iff₀ o.pos, ← share, Member.degree_le_total, total]; linarith
  have one : O.rank ≤ (S.prod s).rank := by
    obtain ⟨C', C, N, A, -, -, -, l, e, rfl⟩ := piece
    simp only [← e, Sys.rank_sys]; gcongr; simp
  refine ⟨Z, g, ⟨g.over (o.mul b.over), b.pos, b.one_le.trans (by gcongr; nlinarith), fun i Λ l => ?_, fun {X a Λ} x h l => ?_, fun {X a Λ} m x h l => ?_⟩,
    s + s', S.prod_add .. ▸ h, ?_, ?_⟩
  · exact (g.tilt_eq ..).trans_le ((Descent.Image.tilt_mul_le o b.over (tilt i) (b.tilt i) l).trans (by nlinarith))
  · rw [(g.mul_right X).hull_eq (k := S.variety.const) ((o.mul b.over).mul x) (by positivity), mul_comm O, mul_assoc]
    linarith [b.lower (o.mul x) (fun i => ⟨(h i).1, (h i).2.trans (by nlinarith)⟩) l, hull_le_mul (V := S.variety) o x (fun i => (h i).1) l, mul_nonneg e.le l]
  · rw [(g.mul_right X).hull_eq (k := S.variety.const) ((o.mul b.over).mul x) (by positivity), mul_comm O, mul_assoc]
    have le (i) : c * z ≤ δ * a i := by gcongr; exact h i
    linarith [b.upper (sub X m) (o.mul x) (fun _ => le_rfl) l, drop x o (fun i => ⟨mul_pos c0 z0, le i⟩) (fun i Λ l => (tilt i Λ l).trans (le i)) l]
  · grw [g.rank_eq, S.prod_add, Sys.rank_mul, Sys.rank_mul, ← share', ← share, τ1]; linarith
  · grw [Member.total_add, total, total', show σ ≤ 1 by nlinarith]; nlinarith

end RankTwoForms.Same.Twist.Scale
