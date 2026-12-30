import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.GenericJets
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FamilyValue
import Gln.GaussianModel.SteinbergForms.Variety.Stars.SubspaceJetBound
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Lin.Sub Stars Finset

variable {K : Lin} [Tensor K] {m : Type} [Finite m] {U A : Set Site} {ρ σ ε : ℝ} {R : K.Sub m} {X Z : K.Sub Unit}

theorem pow_inf (X Z : K.Sub Unit) : (X ⊓ Z).pow m = X.pow m ⊓ Z.pow m := ShareLe.pow_inf ..

@[gcongr] theorem pow_mono (l : X ≤ Z) : X.pow m ≤ Z.pow m := inf_eq_left.1 (by rw [← pow_inf, inf_eq_left.2 l])

theorem excess_le_of_inf {B C : K.Sub m} (l : R ⊓ B ≤ C) : exc R C ≤ exc R B := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (le_inf inf_le_left l)) _

theorem exists_hall [Complete K] [IsRich K] {J : K.Sub m} (a : A.Countable) (u : U.Countable) (d : Disjoint A U) (o : On A R) (x : On U X) (j : On (A ∪ U) J)
    (z : 0 < ρ) (l : ρ ≤ rk R) (p : 0 < ε) : ∃ Z ≤ X, On U Z ∧ (∀ C, On Aᶜ C → exc (R ⊓ Z.pow m) (C.pow m ⊔ J) ≤ ρ * exc Z C) ∧
      ∃ W ≤ R, On Uᶜ W ∧ rk W = ρ ∧ ρ * exc X Z ≤ exc (W ⊓ X.pow m) J + ε := by
  have n : (0 : ℝ) < Nat.card m := (z.trans_le l).trans_le (rk_le_card R)
  have := (Nat.card_pos_iff.1 (Nat.cast_pos.1 n)).1
  obtain ⟨Φ, h, -⟩ := (rich_top (Ω := K)).packings m
  obtain ⟨g, off⟩ := exists_on_compl (a.union u) Φ
  replace h := h.perm g
  generalize perm g Φ = Φ at *
  obtain ⟨S, sub, s, off⟩ := On.exists_countable off
  have oN : On (A ∪ S) (pack Φ R) := Class.pack _ (On.inr off) (On.inl o)
  have hi : ρ / Nat.card m ≤ rk (pack Φ R) := by grw [h.rk_pack (by sites), l]
  obtain ⟨Q, G, P, -, e, dq, hall, near⟩ := exists_isHall (J := fun _ : Unit => pack Φ J) rich_top (a.union s) u trivial oN (by positivity) hi
    (half_pos (div_pos p n)) fun _ => auxiliaryOperator_top
  obtain ⟨-, J', mem, near⟩ := near ()
  have e₁ {C : K.Sub Unit} (c : On Sᶜ C) : exc (C ⊓ (pack Φ R).pow Unit) (pack Φ J) = exc (R ⊓ C.pow m) J / Nat.card m := by
    rw [← h.excess_pack_eq_div_card (by sites) (by sites), h.packs.pack_inf_pow (by sites), inf_comm]; simp
  have oz := hallSub_on (r := ρ / Nat.card m) (J := pack Φ J) oN x (Class.pack _ (by sites) (by sites))
  have min {C} := hallRank_le (X := X) (X' := C) (J := pack Φ J) oN (by sites) hi
  have big := hall.near (X := X) (by sites) mem (pack Φ J)
  have le := hallSub_le (S := A ∪ S) (N := pack Φ R) (r := ρ / Nat.card m) (X := X) (J := pack Φ J)
  simp only [hallRank, e] at min big
  generalize hallSub _ _ _ X _ = Z at *
  refine ⟨Z, le, oz, fun C c => ?_, ?_⟩
  · wlog k : On Sᶜ C generalizing C
    · obtain ⟨V, v, k⟩ := exists_on C
      obtain ⟨g, fix, d⟩ := exists_perm_disjoint (a.union u) v s (Set.subset_compl_iff_disjoint_right.1 sub)
      have := this (perm g C) (by simpa [Set.image_compl_eq g.bijective, Site.image_of_fix fun t m => fix t (.inl m)] using On.image c g) (On.compl (On.image k g) d)
      rw [← (perm g).excess_hom_eq, ← (perm g).excess_hom_eq Z]
      simpa [-Emb.excess_hom_eq, On.fixed (On.inl o) fix, On.fixed (On.inr oz) fix, On.fixed j fix] using this
    have := min (C := Z ⊓ C) (by sites [On.inter c k]) (inf_le_of_left_le le)
    rw [e₁ (by sites), e₁ (by sites)] at this
    refine (excess_mono₃ le_rfl (sup_le_sup_right (show R ⊓ (Z ⊓ C).pow m ≤ C.pow m by grw [inf_le_right, inf_le_right]) J)).trans ?_
    rw [exc, ← sup_assoc, sup_eq_left.2 (show R ⊓ (Z ⊓ C).pow m ≤ R ⊓ Z.pow m by gcongr; simp), excess_eq_rank_sub_rank_inf₂ Z]
    simp only [exc] at this
    field_simp at this; linarith
  obtain ⟨κ, q⟩ := exists_cancel (bot_lt_iff_ne_bot.2 h.base_ne_bot) s (Class.bot _) (Class.packBase _ off) ((a.union u).union (hall.countable.union s))
  have on : On (A ∪ S ∪ Q) (unpack Φ G) := Class.unpack _ (by sites) hall.on_sites
  refine ⟨κ.down (unpack Φ G), by grw [h.packs.gc _ _ |>.2 hall.le, κ.down_off (by sites)], by sites [κ.on_down on], ?_, ?_⟩
  · rw [κ.rk_down_of_le (by sites) (by simp) (h.packs.unpack_le _), h.packs.rk_unpack, e, h.rk_base]; simp [rk_bot, n.ne']
  have e₂ : exc (X ⊓ G.pow Unit) (pack Φ J) = exc (unpack Φ G ⊓ X.pow m) J := by
    rw [← h.packs.unpack_inf_pow (by sites), ← Twigs.excess_inf_eq_of_le₂ (h.packs.unpack_le _), ← h.packs.unpack_pack, h.packs.exc_unpack_unpack, inf_comm]; simp
  rw [← κ.down_inf_off (by sites) (by simp), κ.excess_down_left_eq_div (by sites) (by sites), inf_eq_left.2 (inf_le_of_left_le (h.packs.unpack_le _)), h.rk_base]
  grw [← excess_of_ge₂ le, ← exc_nonneg _ (pack Φ J), e₂, rk_le_one X, near] at big
  simp only [pow_bot, sup_bot_eq, rk_bot, sub_zero, div_inv_eq_mul]
  field_simp at big; linarith

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] [ValuedField K] {Y : Fibre n K} {P ι : Type} [Fintype ι] {G : DimGroup} [MulAction G P] {S : Variety K G P}
  {N M T : Frame K G P} {L : ι → Frame K G P} {β χ : ι → Cell G} {α ψ : Cell G} {J Q : K.Sub Unit} {pt : Y.Pt → P} {w : Width}

theorem excess_mul_excess_kernels_le (gen : Tendsto pt Y.gauss.mean.ae S.generic) (s : S.IsStar N L β) (f : S.Fits N α) (mar : ∀ i, (β i).Margin α (χ i)) (u : U.Countable)
    (on : ∀ i, (L i).sites ⊆ U) (d : Disjoint Y.sites U) (d' : Disjoint N.sites (Y.sites ∪ U)) (q : Reads Y (fun y => N.K (pt y) α) Q) {B} (j : Reads Y B J)
    (b : ∀ y, B y ≤ spaces L ⊓ kernels L χ (pt y)) (r : On Y.sites R) (z : On U Z) (p : 0 ≤ ρ)
    (min : ∀ C, On Y.sitesᶜ C → exc (R ⊓ Z.pow m) (C.pow m ⊔ J.pow m) ≤ ρ * exc Z C) (x) :
    exc (R ⊓ N.space.pow m) (Q.pow m) * exc Z (kernels L β x) ≤ ρ * exc (N.space ⊓ Z) (starRelations N L β) := by
  have ok (β x) : On U (kernels L β x) := Class.finsetSup _ fun i _ => On.mono (Frame.on_K ..) (on i)
  have os : On U (spaces L) := Class.finsetInf _ fun i _ => On.mono (L i).on_space (on i)
  have ot : On (N.sites ∪ U) (starRelations N L β) := Class.finsetSup _ fun i _ => On.mono (N.on_D ..) (by gcongr; exact on i)
  have oN := N.on_space
  have oq := q.on N.countable fun _ => N.on_K ..
  obtain ⟨N', -, off, compl⟩ := rich_top.exists_isCompl_off (X := N.space) auxiliaryOperator_top (Y.countable.union u) (by sites)
  have split {X : K.Sub Unit} (o : On U X) : X ≤ N.space ⊓ X ⊔ N' := by
    have := Indep.inf_sup (R := X) (Q := N.space) (Q' := N') (by sites) (by sites)
    rw [compl.sup_eq_top, inf_top_eq] at this
    exact this.le.trans (sup_le_sup (inf_comm ..).le inf_le_right)
  obtain ⟨X, l, o, zero, e⟩ : ∃ X ≤ Z, On (Y.sites ∪ N.sites)ᶜ X ∧ X ⊓ kernels L β x = ⊥ ∧ rk X = exc Z (kernels L β x) := by
    obtain ⟨X, -, l, zero, -, e⟩ := rich_top.exists_compl_in (X := kernels L β x) (N := Z) auxiliaryOperator_top trivial
    obtain ⟨V, v, k⟩ := exists_on X
    obtain ⟨g, fix, d⟩ := exists_perm_disjoint u v (Y.countable.union N.countable) (d.union_left (d'.mono_right (by simp)))
    rw [← On.fixed z fix, ← On.fixed (ok β x) fix]
    exact ⟨perm g X, by simpa, On.compl (On.image k g) d, by rw [← Hom.map_inf, inf_comm, zero]; simp, by simpa⟩
  have key : N.space ⊓ X ⊓ (starRelations N L β ⊔ N' ⊔ J) ≤ Q := by
    refine ((Reads.const (by sites)).inf ((Reads.const (by sites)).sup j)).le_of_tendsto q (squeeze_zero (fun _ => exc_nonneg ..)
      (fun y => excess_mono₃ ?_ le_rfl) ((tendsto_excess_diagonalSum s f (by sites) zero).comp gen))
    have t : starRelations N L β ⊔ N.K (pt y) α ≤ N.space := sup_le (Finset.sup_le fun _ _ => N.D_le_left ..) (N.K_le ..)
    have k : N.space ⊓ kernels L χ (pt y) ≤ starRelations N L β ⊔ N.K (pt y) α := by
      have := finsetSup_inf_pow (s := univ) (Q := N.space) fun i _ => On.indep ((L i).on_K (pt y) (χ i)) oN (s.root i).symm
      simp only [Generation.pow_unit] at this
      rw [inf_comm, kernels, this]
      refine Finset.sup_le fun i _ => le_trans ?_ (sup_le_sup (le_sup (f := fun i => N.D (L i) (β i)) (mem_univ i)) (inf_le_left (b := (L i).space)))
      simpa only [N.K_zero, inf_comm] using S.le_D_sup (A := 0) (Twigs.fits_root s i) (s.fits i) (s.root i) f (pt y) (by simpa using mar i)
    refine le_inf inf_le_left (le_trans (b := (starRelations N L β ⊔ N.K (pt y) α ⊔ N') ⊓ N.space) (le_inf ?_ (inf_le_of_left_le inf_le_left)) ?_)
    · grw [inf_le_right, b y, inf_le_right, split (ok χ _), k]; order
    · rw [sup_inf_assoc_of_le _ t, compl.symm.inf_eq_bot, sup_bot_eq]
  calc _ = exc (R ⊓ (N.space ⊓ X).pow m) (Q.pow m) := by
        rw [← e, ← excess_inf_pow₃ (by sites) (by sites), Twigs.excess_inf_eq_of_le₂ inf_le_right, pow_inf, inf_assoc]
    _ ≤ exc (R ⊓ (N.space ⊓ X).pow m) ((starRelations N L β ⊔ N' ⊔ J).pow m) := excess_le_of_inf (by grw [inf_le_right (a := R), ← pow_inf, key])
    _ ≤ exc (R ⊓ Z.pow m) ((starRelations N L β ⊔ N').pow m ⊔ J.pow m) :=
      excess_mono₃ (by gcongr; exact inf_le_of_right_le l) (sup_le (pow_mono le_sup_left) (pow_mono le_sup_right))
    _ ≤ _ := (min _ (by sites)).trans (mul_le_mul_of_nonneg_left ((excess_mono₃ (split z) le_rfl).trans (excess_sup_right_le ..)) p)

variable (S pt) in
def Grows (R : K.Sub m) (U : Set Site) (w : Width) (σ ρ : ℝ) (α : Cell G) : Prop := On Y.sites R ∧ 0 < ρ ∧ ∃ N β Q g, S.Fits N β ∧ β.Inside α ∧
  Disjoint N.sites (Y.sites ∪ U) ∧ w ≤ N.width ∧ Reads Y (fun y => N.K (pt y) β) Q ∧ ρ * (N.unit * g) ≤ exc (R ⊓ N.space.pow m) (Q.pow m) ∧
    G.vol (N.width + (w + w)) < g ∧ G.vol (N.width + (w + w)) - G.vol N.width ≤ σ * (g - G.vol (N.width + (w + w)))

variable (gen : Tendsto pt Y.gauss.mean.ae S.generic) (u : U.Countable) (d : Disjoint Y.sites U)
include gen u d

theorem Grows.exists_general (h : Grows S pt R U w σ ρ α) (on : ∀ i, (L i).sites ⊆ U) (apart : Pairwise fun i j => Disjoint (L i).sites (L j).sites)
    (sum : ∑ i, (L i).width = w) {B} (j : Reads Y B J) (b : ∀ y, B y ≤ spaces L ⊓ kernels L χ (pt y)) (o : ∀ y, On U (B y)) (p : 0 < ε) :
    ∃ γ : Cell G, γ.Inside α ∧ ∃ Z ≤ spaces L,
      (∀ β : ι → Cell G, (∀ i, S.Fits (L i) (β i) ∧ (β i).Margin γ (χ i)) → ∀ x, exc Z (kernels L β x) ≤ σ * jets L β) ∧
      ∃ W ≤ R, On Uᶜ W ∧ rk W = ρ ∧ ρ * exc (spaces L) Z ≤ exc (W ⊓ (spaces L).pow m) (J.pow m) + ε := by
  obtain ⟨r, pos, N, γ, Q, g, f, i, d', wide, q, grow, lt, small⟩ := h
  have un := N.unit_pos
  have w₀ : 0 ≤ w := sum ▸ sum_nonneg fun i _ k => ((L i).width_pos k).le
  have N₀ : 0 ≤ N.width := fun k => (N.width_pos k).le
  have v : G.vol N.width ≤ G.vol (N.width + (w + w)) := G.vol_mono N₀ (le_add_of_nonneg_right (add_nonneg w₀ w₀))
  have v₀ := G.vol_pos N.width_pos
  have le : ρ ≤ rk R := by
    refine le_of_mul_le_mul_right (grow.trans ((excess_le_rk₂ ..).trans ?_)) (mul_pos un (by linarith))
    have := rk_nonneg R
    grw [rk_inf_pow (On.indep r N.on_space (d'.mono_right (by simp)).symm), N.rk_space, v, lt]
  obtain ⟨Z, l, z, min, W⟩ := exists_hall (X := spaces L) (J := J.pow m) Y.countable u d r (Class.finsetInf _ fun i _ => On.mono (L i).on_space (on i))
    (Class.pow _ (j.on u o)) pos le p
  refine ⟨γ, i, Z, l, fun β k x => ?_, W⟩
  have peak : ∑ i, S.bound • (β i).peak ≤ w := sum ▸ sum_le_sum fun i _ => (k i).1.wide
  have peak₀ : 0 ≤ ∑ i, S.bound • (β i).peak := sum_nonneg fun i _ => smul_nonneg S.bound_pos.le (β i).peak_nonneg
  have s : S.IsStar N L β := ⟨f.mem, by grw [smul_sum, peak, wide], (k · |>.1), fun i => d'.mono_right ((on i).trans (by simp)), apart⟩
  have bdd : BddAbove (.range fun x => exc Z (kernels L β x)) := ⟨rk Z, Set.forall_mem_range.2 fun _ => excess_le_rk₂ ..⟩
  have : Nonempty P := ⟨x⟩
  have hi := excess_starRelations_le s rfl rfl l (by sites) (le_ciSup bdd)
  have lo : ⨆ x, exc Z (kernels L β x) ≤ exc (N.space ⊓ Z) (starRelations N L β) / (N.unit * g) := ciSup_le fun x => by
    have := exc_nonneg Z (kernels L β x)
    rw [le_div_iff₀' (mul_pos un (by linarith)), ← mul_le_mul_iff_right₀ pos, ← mul_assoc]
    grw [grow, excess_mul_excess_kernels_le gen s f (k · |>.2) u on d d' q j b r z pos.le min]
  have c := le_ciSup bdd x
  generalize ⨆ x, exc Z (kernels L β x) = t at *
  have := (exc_nonneg ..).trans c
  have j := jets_nonneg L β
  rw [sum_add_distrib, sum_sub_distrib, sum] at hi
  grw [G.vol_mono (add_nonneg N₀ (add_nonneg w₀ peak₀)) (show _ ≤ N.width + (w + w) by gcongr),
    ← G.vol_mono N₀ (le_add_of_nonneg_right (sub_nonneg.2 peak))] at hi
  rw [le_div_iff₀' (mul_pos un (by linarith)), mul_assoc] at lo
  refine c.trans (le_of_mul_le_mul_right ?_ (sub_pos.2 lt))
  linear_combination le_of_mul_le_mul_left (lo.trans hi) un + jets L β * small

theorem Grows.exists_free (h : Grows S pt R U M.width σ ρ α) (mem : M ∈ S.frames) (on : M.sites ⊆ U) (j : Reads Y (fun y => M.K (pt y) α) J) (p : 0 < σ) :
    ∃ W ≤ R, On Uᶜ W ∧ rk W = ρ ∧ ρ * rk M.space * (1 - 2 * σ) ≤ exc (W ⊓ M.space.pow m) (J.pow m) := by
  obtain ⟨γ, i, Z, l, thin, W, le, o, r, k⟩ := h.exists_general gen u d (L := fun _ : Unit => M) (χ := fun _ => α) (fun _ => on) Subsingleton.pairwise (by simp) j
    (by simp [spaces, kernels]) (fun _ => On.mono (M.on_K ..) on) (mul_pos h.2.1 (mul_pos p M.rk_pos))
  simp only [spaces, univ_unique, inf_singleton] at l k
  have := S.rk_le_of_thin mem l p.le <| ((S.thin_fits mem).and i.margin_left).mono fun β h => by simpa [kernels, jets] using thin (fun _ => β) fun _ => h
  rw [excess_of_ge₂ l] at k
  exact ⟨W, le, o, r, by have := h.2.1; linear_combination k + ρ * ‹rk Z ≤ _›⟩

theorem eventually_mul_le_excess_of_reads_box (f : S.Fits M ψ) (f' : S.Fits T ψ) (on : M.sites ∪ T.sites ⊆ U) (apart : Disjoint M.sites T.sites) {c}
    (lt : c < exc (M.space ⊓ T.space) (M.D T ψ)) : ∃ σ > 0, ∀ᶠ α in G.thin, ∀ {m : Type} [Finite m] {R : K.Sub m} {ρ J},
      Grows S pt R U (M.width + T.width) σ ρ α → Reads Y (fun y => M.box T (pt y) α ψ) J → ρ * c ≤ exc (R ⊓ (M.space ⊓ T.space).pow m) (J.pow m) := by
  obtain ⟨δ, q, lt⟩ := ((((continuous_excess₃ (continuous_const (y := M.space ⊓ T.space)) continuous_id).tendsto _).comp
    (M.tendsto_D_lower T ψ)).eventually_const_lt lt).exists_gt
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) 3
  obtain ⟨C, bound⟩ := exists_thin_bound (f.lower δ) (f'.lower δ) apart p
  obtain ⟨σ, s, less⟩ := exists_pos_mul_lt p (C * (M.unit * (T.unit * (ψ.lower δ).area)))
  refine ⟨σ, s, (ψ.inside_lower q).margin_right.mono fun α mar m _ R ρ J h j => ?_⟩
  have e : spaces (Option.elim · M fun _ : Unit => T) = M.space ⊓ T.space := by rw [spaces_option]; simp [spaces]
  have e' (α ψ x) : kernels (Option.elim · M fun _ : Unit => T) (Option.elim · α fun _ => ψ) x = M.K x α ⊔ T.K x ψ := by rw [kernels_option]; simp [kernels]
  obtain ⟨γ, i, Z, l, thin, W, le, -, -, k⟩ := h.exists_general gen u d (L := (Option.elim · M fun _ : Unit => T)) (χ := (Option.elim · α fun _ => ψ))
    (by simpa [Option.forall] using on) (by rintro (_ | _) (_ | _) <;> simp [apart, apart.symm]) (by simp) j
    (fun y => by rw [e, e']; exact le_inf (M.box_le ..) (sup_le_sup inf_le_left inf_le_right)) (fun _ => On.mono (M.on_box ..) on) (mul_pos h.2.1 p)
  rw [e] at l k
  obtain ⟨β, bound, fit, margin⟩ := (bound.and ((S.thin_fits f.mem).and i.margin_left)).exists
  replace bound := bound Z (l.trans inf_le_left) (σ * (M.unit * (T.unit * (ψ.lower δ).area))) fun x => by
    grw [← e', thin _ (by rintro (_ | _); exacts [⟨fit, margin⟩, ⟨f'.lower δ, mar.mono le_rfl i.le le_rfl⟩])]; simp [jets]; linarith
  have := h.2.1
  grw [← excess_mono₃ (inf_le_inf_right _ le) le_rfl]
  dsimp at small
  linear_combination k + ρ * (bound + less.le + small.le + excess_triangle₄ (M.space ⊓ T.space) Z (M.D T (ψ.lower δ)))

theorem eventually_mul_le_excess_of_reads_translate (g : G) (f : S.Fits M ψ) (f' : S.Fits T ψ) (on : M.sites ∪ T.sites ⊆ U) (apart : Disjoint M.sites T.sites) {c}
    (lt : c < exc (M.space ⊓ T.space) (M.D T (ψ.about g))) : ∃ σ > 0, ∀ᶠ α in G.thin, ∀ {m : Type} [Finite m] {R : K.Sub m} {ρ J},
      Grows S pt R U (M.width + T.width) σ ρ α → Reads Y (fun y => M.box T (pt y) α (ψ.about g)) J → ρ * c ≤ exc (R ⊓ (M.space ⊓ T.space).pow m) (J.pow m) := by
  obtain ⟨σ, p, h⟩ := eventually_mul_le_excess_of_reads_box (M := M.translate g⁻¹) (c := c) ((S.tendsto_smul_generic g).comp gen) u d ⟨S.translate_mem f.mem _, f.small, f.wide⟩ f' on apart
    (by rwa [Frame.D_translate_left, inv_inv])
  have e (M : Frame K G P) (x) (α : Cell G) : (M.translate g⁻¹).K (g • x) ((g • α).about g⁻¹) = M.K x α := by rw [Frame.K_smul]; simp [Cell.about_about]
  obtain ⟨W, w, η, q, h⟩ := Cell.eventually_thin.1 (h.and (S.thin_fits f.mem))
  refine ⟨σ, p, Cell.eventually_thin.2 ⟨_, (by fun_prop : Continuous (g * · * g⁻¹)).tendsto' 1 1 (by simp) w, η, q, fun α z s l m _ R ρ J k j => ?_⟩⟩
  obtain ⟨h, fit⟩ := h ((g • α).about g⁻¹) (Cell.area_pos.1 (by simpa using Cell.area_pos.2 z))
    (fun x m => by simpa using s (a := g⁻¹ * (x * g)) (by simpa [Cell.supp_about_eq, Cell.supp_translate_eq] using m)) (by simpa using l)
  obtain ⟨r, pos, N, β, Q, t, b, i, o, wide, q, k⟩ := k
  replace i := (i.translate g).about g⁻¹
  exact h ⟨r, pos, N.translate g⁻¹, _, Q, t, ⟨S.translate_mem b.mem _, (fit.mono i.le).small, by simpa using b.wide⟩, i, o, wide, by simpa only [Function.comp, e], k⟩
    (by simpa only [Function.comp, Frame.box, e, T.K_smul] using! j)

end SteinbergForms.Cover.Lengths
