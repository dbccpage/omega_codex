import Gln.GaussianModel.SteinbergForms.Descent.Transport.Mixing.FrameValues
import Gln.GaussianModel.SteinbergForms.Descent.Transport.Mixing.MeanConvergenceSample
import Gln.GaussianModel.SteinbergForms.Descent.Transport.Curve.Cover

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Maass Filter Topology Finset
open SteinbergRankThree.Constants (Enlargement)

variable {L k K : Lin} [World L] [Tensor k] [Tensor K] {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {r ε : ℝ}

theorem le_rk_inf {α : Type*} {X : α → K.Sub Unit} (h : ∀ a, 1 - rk (X a) = r) (s : Finset α) : 1 - #s * r ≤ rk (s.inf X) := by
  have := excess_finsetInf_le₁₀ ⊤ s X
  simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, h, sum_const, nsmul_eq_mul] at this; linarith

theorem exists_points {i : SitedFieldEmbedding k K} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)} (diag : ∀ X : k.Sub Unit, e (i X) = ulim 𝒰 fun _ => X) {N} (s : Semistable i N)
    {x : I → k.Sub Unit} [HasLim x] (lim : e N = ulim 𝒰 x) (h : ∀ y, rk (x y) = rk N) {U} (u : U ∈ 𝒰) (R : ℕ) :
    ∃ y : Fin R → I, (∀ a, y a ∈ U) ∧ rk (univ.inf fun a => x (y a)) ≤ 1 - R * (1 - rk N) + (R * (1 - rk N)) ^ 2 := by
  induction R with
  | zero => exact ⟨finZeroElim, finZeroElim, by simp⟩
  | succ R ih =>
    obtain ⟨y, m, l⟩ := ih
    set C := univ.inf fun a => x (y a)
    have a := s.le C
    rw [pow_unit_eq, ← e.excess_hom_eq, diag, lim] at a
    obtain ⟨z, b, n⟩ := (((tendsto_exc_ultralimit 𝒰 (fun _ => C) x).eventually_const_le ((sub_lt_self _ (pow_pos s.pos 2)).trans_le a)).and u).exists
    refine ⟨Fin.cons z y, Fin.cases n m, ?_⟩
    rw [show (univ.inf fun a => x ((Fin.cons z y : Fin (R + 1) → I) a)) = C ⊓ x z by ext; simp [C, Fin.forall_fin_succ, and_comm]]
    have := s.pos; have := rk_nonneg N
    push_cast; linear_combination b + (rk N) * l + excess_eq_rank_sub_rank_inf₂ C (x z) + (by positivity : 0 ≤ R * (1 - rk N) ^ 2 + R ^ 2 * (1 - rk N) ^ 3)

variable [Integers.Large L] {Θ : Integers.Theta L} {G : GaussianFoundations.Flow} {N : Integers.Cover Θ G} [Complete k] [IsRich k] [Complete K]

structure IsValues (𝓔 : Enlargement N k K) (ξ : I → PartialFieldEmb N.field k) (e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)) : Prop where
  point (y) : 𝓔.Over (ξ y)
  const {ι : Type} [Finite ι] (X : k.Sub ι) : e (𝓔.const X) = udiag 𝒰 k X
  old {ι : Type} [Finite ι] {A : L.Sub ι} : N.field A → e (𝓔.old A) = ulim 𝒰 fun y => ξ y A

namespace IsValues
variable {𝓔 : Enlargement N k K} {ξ : I → PartialFieldEmb N.field k} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)} (v : IsValues 𝓔 ξ e) {P S Z : Set Site} {B : L.Sub Unit}
include v

omit [Integers.Large L] [IsRich k] [Complete K] in
theorem diag (X : k.Sub ι) : e (𝓔.const X) = ulim 𝒰 fun _ => X := (v.const X).trans (ultralimit_eq_diagonal_iff.2 tendsto_const_nhds).symm

theorem isPlain {X : K.Sub ι} (p : P.Infinite) (o : On Pᶜ X) : plain (e.comp 𝓔.const) (On Pᶜ) P (e X) :=
  plain_of_absorbs v.diag p o fun _ pos => let ⟨_, t, _, h⟩ := exists_absorbs 𝓔 X pos; ⟨_, semistable_const_of_tiles 𝓔 t, h⟩

theorem agree (p : P.Infinite) (b : N.field B) (o : On Pᶜ B) : Tendsto (fun s : Sample k I P =>
    dist (((s.m true).map 𝓔.const).of fun a => 𝓔.const (ξ (s.y a) B)) (((s.m false).map 𝓔.const).of fun a => 𝓔.const (ξ (s.y a) B))) (samples k 𝒰 P) (𝓝 0) := by
  have := HasLim.partialFieldEmb_apply (X := fun _ => B) ξ fun _ => b
  simp only [← Mean.map_of, Emb.dist_eq]
  exact tendsto_agree (j := e.comp 𝓔.const) v.diag (fun y => ξ y B) (v.old b ▸ v.isPlain p (𝓔.old.on b o))

variable [Laurent.Products k] (sep : HardSubspace₂.Separating (⊤ : Class k)) (b : N.field B) (framed : (ofCover N).Framed B) (o : On S B) (cP : P.Countable) (p : P.Infinite)
include sep b framed o cP p

theorem frequently_stage (sub : S ⊆ Z) (cZ : Z.Countable) (d : Disjoint P Z) (pos : 0 < ε) :
    ∃ᶠ s in samples k 𝒰 P, ∃ t : Stage (𝓔.old B) S Z, t.err = 6 * ε ∧ t.Fits (fun c => (s.m c).map 𝓔.const) fun a => 𝓔.const (ξ (s.y a) B) := by
  have := 𝓔.isRich_holds
  obtain ⟨N', H, tiles, oN', frame⟩ := framed.exists_off (copious_cover N) pos (cZ.union cP) o
  have off {X : L.Sub Unit} (o : On (S ∪ (Z ∪ P)ᶜ) X) : On Pᶜ X := On.mono o (by clear * - sub d; sites)
  have r0 := (semistable_const_of_tiles 𝓔 tiles).pos
  rw [𝓔.old.rk_eq tiles.1] at r0
  refine frequently_iff.2 fun mem => ?_
  obtain ⟨ι, _, x, n, ox, η, η0, U, u, E, big, late⟩ := Eventually.and mem <| ((v.agree p b (off (On.inl o))).eventually_le_const pos).and
    (((v.agree p tiles.1 (off oN')).mul_const H).eventually_le_const (u := ε * (1 - rk N')) (by simpa using mul_pos pos r0))
  obtain ⟨R, means⟩ := exists_means sep ι η0
  obtain ⟨δ, δ0, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
    ((tendsto_id.const_mul (R ^ 2 : ℝ)).eventually_le_const (by simpa : _ * 0 < ε)).and ((tendsto_id.const_mul (1 + H + R)).eventually_le_const (by simp : _ * 0 < (1 : ℝ)))
  obtain ⟨f, oN, oT, oΓ, oΔ⟩ := frame δ δ0
  have a := f.tiles.1; have a' := tiles.1; have t := f.alg; have γ := N.act.constants_le f.const.1; have δ := N.act.constants_le f.const.2
  have stable := semistable_const_of_tiles 𝓔 f.tiles
  have m0 := stable.pos
  have := HasLim.partialFieldEmb_apply (X := fun _ => f.N) ξ fun _ => a
  obtain ⟨y, inU, crt⟩ := exists_points v.diag stable (v.old a) (fun y => by rw [(ξ y).rk_eq a, 𝓔.old.rk_eq a]) u R
  rw [𝓔.old.rk_eq a] at m0 crt
  rw [← 𝓔.const.rk_eq, Hom.map_finsetInf] at crt
  obtain ⟨s₁, s₂⟩ := small (x := 1 - rk f.N) (by simpa [abs_of_pos m0] using f.small)
  have rank {A : L.Sub Unit} (a : N.field A) (c) : 1 - rk (𝓔.const (ξ (y c) A)) = 1 - rk A := by rw [Emb.rk_eq, (ξ _).rk_eq a]
  have on {A : L.Sub Unit} {S} (a : N.field A) (o : On S A) (c) := 𝓔.const.on ((ξ (y c)).on a o)
  have const {A : L.Sub Unit} (a : Neutral A) (c) : 𝓔.old A = 𝓔.const (ξ (y c) A) := by rw [𝓔.eq_const_base a, v.point _ a]
  have far (y) := sup_eq_top_of_far (v.point y) (t 0) a f.far
  have h₁ := shared_diagonal (Y := f.sites) cP (on a (On.inter f.on_N (off (On.inr oN)))) (𝓔.old.on (t 0) (On.inter (f.on_T 0) (off (On.inr (oT 0)))))
    (on a' (On.inter f.off.2 (off oN'))) (𝓔.old.on δ (off oΔ))
    (fun c => by rw [const f.const.2 c, ← Hom.map_sup, ← (ξ _).map_sup a a']; exact 𝓔.const.mono ((ξ _).mono δ (N.field.sup a a') f.diagonal))
    ⟨r0.le, by simp⟩ (rank a') fun c => 𝓔.old.map_inf (t 0) δ ▸ one_sub_rk_mul_le_quotRank_of_tiles (v.point _) (N.field.inf (t 0) δ) tiles
  have h₂ (s) := shared_stage (ε := ε) (q := f.q) s cZ cP sub d (𝓔.old.on b o) (on b o) (on a oN) (fun j => 𝓔.old.on (t j) (oT j)) (𝓔.old.on γ oΓ)
    (fun _ _ l => 𝓔.old.mono (t _) (t _) (f.mono l)) (by simp [f.top]) m0 (rank a) (fun _ => far _)
    (by obtain ⟨z, h⟩ := f.far.exists; have := rk_sup_le (N.act z (f.T 0)) f.N; rw [h, (N.act z).rk_eq (t 0)] at this; simpa [𝓔.old.rk_eq (t 0)] using this)
    (by grw [← le_rk_inf (rank a), card_le_univ, Fintype.card_fin, 𝓔.old.rk_eq (t 0), f.rk_le]; simp only [id] at s₂; linarith only [s₂])
    (fun c => by rw [const f.const.1 c, ← Hom.map_sup, ← (ξ _).map_sup b a, Emb.excess_hom_eq, (ξ _).exc_apply_apply γ (N.field.sup b a)]; exact f.values)
    (le_of_eq_of_le (sum_congr rfl fun j _ => by
      rw [← 𝓔.old.map_inf b (t _), ← 𝓔.old.map_sup γ (t _), 𝓔.old.exc_apply_apply (N.field.inf b (t _)) (N.field.sup γ (t _))]) f.leading) pos.le fun c n => by
      refine le_trans ?_ (excess_mono₃ (inf_mono (subset_erase.2 ⟨subset_univ s, n⟩)) le_rfl)
      have := le_rk_inf (rank a) (univ.erase c)
      rw [cast_card_erase_of_mem (mem_univ c), card_fin] at this
      rw [← insert_erase (mem_univ c), inf_insert, inf_comm] at crt
      rw [excess_eq_rank_sub_rank_inf₂]; simp only [id] at s₁; linear_combination this + crt + (1 - rk f.N) * s₁
  obtain ⟨Y, dY, cY, h⟩ := h₁.and ((eventually_all.2 h₂).and big)
  obtain ⟨h₁, h₂, big⟩ := h Y le_rfl
  obtain ⟨m, apart, near⟩ := means (fun c => x (y c)) cP cY (Set.subset_compl_iff_disjoint_left.1 dY) fun _ => ox _
  obtain ⟨mem, l₁, l₂⟩ := late ⟨n, R, y, Y, m⟩ le_rfl inU big near
  classical
  refine ⟨_, mem, h₂ {c | (m true).Q c = ⊥} (fun c => (m c).map 𝓔.const) (by simp +contextual [Mean.map])
    (fun c h => by simp [Mean.map, (apart c).resolve_left (by simpa using h)]) ((excess_le_dist₂ ..).trans (dist_comm .. |>.trans_le l₁)) ?_⟩
  have h := h₁ ((m true).map 𝓔.const) ((m false).map 𝓔.const)
  rw [← 𝓔.old.map_inf (t 0) δ, 𝓔.old.rk_eq (N.field.inf (t 0) δ), 𝓔.old.rk_eq (t 0)] at h
  have := rk_nonneg (f.T 0)
  grw [excess_le_dist₂, f.rk_le] at h
  rw [𝓔.old.rk_eq (t 0)]
  exact le_of_mul_le_mul_left (by linear_combination h + (1 - rk f.N) * l₂ + (1 - rk N') * (f.exc_le - excess_eq_rank_sub_rank_inf₂ (f.T 0) f.Δ)) r0

theorem mixing (cS : S.Countable) (d : Disjoint P S) : Nonempty (Mixing 𝓔.const e (𝓔.old B) S P) := by
  let W := Σ (s : Sample k I P) (Z : Set Site), {t : Stage (𝓔.old B) S Z // t.Fits (fun c => (s.m c).map 𝓔.const) fun a => 𝓔.const (ξ (s.y a) B)}
  let f (w : W) := (w.1, w.2.1, w.2.2.1.err)
  have t := tendsto_comap (f := f) (x := samples k 𝒰 P ×ˢ shared P ×ˢ 𝓝 0)
  have : (Filter.comap f (samples k 𝒰 P ×ˢ shared P ×ˢ 𝓝 0)).NeBot := comap_neBot fun _ h => by
    obtain ⟨⟨F, E, ε⟩, ⟨m, ⟨A, off, c, big⟩, pos⟩, l⟩ := ((basis_sets _).prod ((basis_sets _).prod Metric.nhds_basis_closedBall)).mem_iff.1 h
    obtain ⟨s, m, t, err, fits⟩ := frequently_iff.1 (v.frequently_stage sep b framed o cP p Set.subset_union_left (cS.union c)
      (d.union_right (Set.subset_compl_iff_disjoint_left.1 off)) (div_pos pos (by simp : (0 : ℝ) < 6))) m
    exact ⟨⟨s, _, t, fits⟩, l ⟨m, big _ Set.subset_union_right, by simp [f, err, mul_div_cancel₀, abs_of_pos pos]⟩⟩
  have := HasLim.partialFieldEmb_apply (X := fun _ => B) ξ fun _ => b
  refine ⟨W, _, track t.fst 𝓔.const true, _, (·.2.2.1), t.snd.fst, t.snd.snd, fun X => ?_, ?_, fun {_ _ X} o => (v.diag X).symm ▸ track_const _ _ _ o, fun c o => ?_⟩
  · obtain ⟨r, _, rfl⟩ := exists_ultralimit_eq X; exact ⟨_, track_val _ _ _ r⟩
  · rw [v.old b]; convert track_val t.fst 𝓔.const true fun y => ξ y B with w; exact w.2.2.2.value.trans (Mean.map_of ..).symm
  obtain ⟨r, _, k, rfl⟩ := exists_ultralimit_on o
  refine ⟨fun w => 𝓔.const (w.1.val c r), ?_, fun w => by simpa only [Sample.val, Mean.map_of] using w.2.2.2.priv c fun a => 𝓔.const.on (k (w.1.y a))⟩
  cases c
  exacts [⟨r, ‹_›, rfl, ((tendsto_agree (j := e.comp 𝓔.const) v.diag r (plain_of_on o)).comp t.fst).congr fun _ => by simp [f, dist_comm]⟩, track_val _ _ _ r]

end IsValues
end SteinbergForms.Descent.Transport
