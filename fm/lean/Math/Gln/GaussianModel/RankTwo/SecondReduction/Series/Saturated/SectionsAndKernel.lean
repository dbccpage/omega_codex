import Gln.GaussianModel.RankTwo.SecondReduction.Series.Saturated.SubspaceSections
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Saturated.Profiles
import Gln.GaussianModel.RankTwo.Square.Margins.Main
import Gln.GaussianModel.RankTwo.Square.Margins.Basic
import Gln.GaussianModel.RankTwo.Square.Kernels.SharpLiouville
import Gln.GaussianModel.RankTwo.Square.Crossings.DepthUnit

noncomputable section
namespace RankTwoForms.Square.Saturated
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} (F : Q.Factor) {H : Q.Factor} {ι : Type} [Finite ι]
  {A B N X Y : L.Sub ι} {α β ρ χ ψ : Posn → ℝ} {a b ε : ℝ}

@[gcongr] theorem between_mono (l : X ≤ Y) : F.between χ ψ X ≤ F.between χ ψ Y := sup_le_sup_right (inf_le_inf_right _ l) _

theorem rk_between (X : L.Sub ι) (l : F.K ψ ≤ F.K χ) : rk (F.between χ ψ X) = rk ((F.K ψ).pow ι) + exc X ((F.K ψ).pow ι) - exc X ((F.K χ).pow ι) := by
  have := rk_sup_add_inf (X ⊓ (F.K χ).pow ι) ((F.K ψ).pow ι)
  rw [inf_assoc, inf_of_le_right (b := (F.K ψ).pow ι) (pow_mono l)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, Factor.between]; linarith

theorem rk_layer (p : Profile χ) (q : Profile α) (l : mass χ + mass α ≤ F.width) : F.width * (rk (F.K χ) - rk (F.K (χ + α))) = mass α := by
  linarith [F.rk_K p (by linarith [q.mass_nonneg]), F.rk_K (p.add q) (mass_add p q ▸ l), mass_add p q]

theorem rk_between_off (o : On F.sitesᶜ X) (l : F.K ψ ≤ F.K χ) : rk (F.between χ ψ X) = rk ((F.K ψ).pow ι) + rk X * (rk (F.K χ) - rk (F.K ψ)) := by
  rw [Factor.between, sup_comm, rk_layer_pow (F.indep_K o _) (F.indep_K o _) l, rk_pow]

theorem excess_between_eq_mul_sub_rank (x : On F.sitesᶜ X) (y : On F.sitesᶜ Y) (l : F.K ψ ≤ F.K χ) :
    exc (F.between χ ψ X) (F.between χ ψ Y) = exc X Y * (rk (F.K χ) - rk (F.K ψ)) := by
  simpa only [Factor.between, sup_comm] using exc_pow_sup_inf_pow (F.indep_K x _) (F.indep_K x _) (F.indep_K y _) (F.indep_K y _) l

theorem between_sup (x : On F.sitesᶜ X) (y : On F.sitesᶜ Y) : F.between χ ψ (X ⊔ Y) = F.between χ ψ X ⊔ F.between χ ψ Y := by
  rw [Factor.between, sup_inf_pow (F.indep_K x _) (F.indep_K y _), sup_sup_distrib_right]; rfl

theorem tr_K_pow (p : Profile ρ) (u) : Θ.tr u ((F.K ρ).pow ι) = (F.K (shift u ρ)).pow ι := by rw [PHom.map_pow _ (F.K_mem ρ), F.tr_K p]

theorem slopes_K (m : Q.Margin ρ a b) (l : a ≤ F.width) : SlopesGe 0 ⊥ (F.K ρ) (-b) := by simpa using m.slopes F l le_rfl

variable {F}

theorem off_K (d : Disjoint H.sites F.sites) (ρ) : On F.sitesᶜ ((H.K ρ).pow ι) := Class.pow _ (On.compl (H.on_K ρ) d.symm)

theorem full_D (d : Disjoint H.sites F.sites) (t : Q.Tame ρ) : Full F ((H.D F ρ).pow ι) ((H.K ρ).pow ι) := by
  have o := On.compl (H.on_K ρ) d.symm
  refine ⟨Class.pow _ (H.neutral_D F ρ), Class.pow _ (H.bundle_K t), off_K d ρ, fun ε e => ?_, ?_⟩
  · obtain ⟨δ, p, small⟩ := exists_pos_mul_lt e (Nat.card ι * F.width)
    obtain ⟨η, q, h⟩ := F.raw.values (H.alg_K ρ) o δ p
    filter_upwards [eventually_thin q] with α t
    have h : exc (H.D F ρ) (F.K α ⊔ H.K ρ) ≤ _ := h _ t.raw
    have := F.width_pos; have := t.pos
    rw [mass_comp_out] at h
    rw [Factor.jets, ← pow_sup, excess_pow, div_le_iff₀ t.pos, sup_comm]
    linear_combination Nat.card ι * F.width * h + mass α * small
  have r : F.width * rk (H.D F ρ) = h0 ⊥ _ F.width := F.raw.rk_Γ (H.K ρ) ⟨H.raw.reg_K _, o⟩
  rw [← pow_bot, (alike_pow ι (isSubbundlePair_bot (H.bundle_K t))).h0_eq, rk_pow, ← r, mul_left_comm]

theorem fills_D (m : Q.Margin ρ H.width b) (e : 0 < ε) : ∀ᶠ α in thin, ∀ (F : Q.Factor) χ u, Disjoint H.sites F.sites → Profile χ → mass χ + mass α ≤ F.width - b →
    F.width * exc (F.between χ (χ + shift u α) (H.K (shift u ρ))) (F.between χ (χ + shift u α) (H.D F ρ)) ≤ ε * mass α := by
  have o := m.tame.isOpen; have b₀ := o.profile.comass_nonneg.trans m.comass_le
  obtain ⟨φ, within, big, -⟩ := o.raw.exists_within (mul_pos H.width_pos e)
  obtain ⟨δ, pos, lead⟩ := Rules.Factor.leading Q.curve.square within.adj (adj_comp_out ▸ o.adj.raw)
  rw [← real_pos φ] at within big lead
  generalize φ ∘ posFlow.of = φ at *
  have f := isProfile_comp_out.1 within.profile
  have le : φ ≤ ρ := fun σ => within.le o.raw (posFlow.of σ)
  filter_upwards [eventually_thin pos] with α t F χ u d p l
  have q := t.1.shift u; have k := F.K_add_le_left p q; have w := F.width_pos
  have unit (X : L.Sub Unit) : X.pow Unit = X := by ext; simp
  have off ρ := On.compl (H.on_K ρ) d.symm
  have h := lead (F := F.raw) (G := H.raw) d.symm (t.raw.shift (posFlow.of u)) p.raw Profile.zero.raw
  simp only [one_mul, ← adj_comp_out, ← shift_comp_out, adj_adj] at h
  replace h : F.D H (adj ρ) ⊓ F.K χ ⊓ H.K 0 ≤ F.K (χ + shift u α) ⊔ H.K (0 + shift u φ) := h
  rw [← Factor.D_symm d o, H.K_zero, inf_top_eq, zero_add] at h
  replace h : F.between χ (χ + shift u α) (H.D F ρ) ≤ F.between χ (χ + shift u α) (H.K (shift u φ)) := by
    simp only [Factor.between, unit]
    exact sup_le (by rw [sup_comm, ← sup_inf_assoc_of_le _ k]; exact le_inf h inf_le_right) le_sup_right
  have x := (excess_mono₃ (between_mono F (H.K_anti (f.shift u) (o.profile.shift u) (shift_mono le))) le_rfl).trans_eq (excess_of_ge₂ h)
  have r := m.uniform le_rfl le_rfl d le_rfl χ _ p q (by simpa using l)
  simp only [Factor.T_width, inf_top_eq, zero_mul, abs_nonpos_iff, mass_shift, exc] at r
  have s := rk_layer F p q (by rw [mass_shift]; linarith)
  rw [rk_between_off F (off _) k, ← H.tr_K f, (Θ.tr u).rk_eq (H.K_mem _)] at x
  have y : H.width * (rk (H.K φ) - rk (H.K ρ)) ≤ H.width * ε := by
    rw [mass_comp_out, mass_comp_out] at big
    linarith [H.rk_K o.profile m.mass_le, H.rk_K f ((mass_mono f o.profile le).trans m.mass_le)]
  have := t.pos
  rw [mass_shift] at s
  unfold Factor.between at x ⊢
  linear_combination F.width * x - r + rk (H.K φ) * s + mass α * le_of_mul_le_mul_left y H.width_pos

variable (Q ι) in
structure Model where
  H : Q.Factor
  ρ : Posn → ℝ
  b : ℝ
  margin : Q.Margin ρ H.width b
  C : L.Sub ι
  neutral : Neutral C

namespace Model
variable (M : Model Q ι)

def sum : L.Sub ι := M.C ⊔ (M.H.K M.ρ).pow ι

def sec (F : Q.Factor) : L.Sub ι := M.C ⊔ (M.H.D F M.ρ).pow ι

structure Off (F : Q.Factor) : Prop where
  disjoint : Disjoint M.H.sites F.sites
  on : On F.sitesᶜ M.C

theorem b_nonneg : 0 ≤ M.b := M.margin.tame.profile.comass_nonneg.trans M.margin.comass_le
theorem bundle_sum : Bdl M.sum := Bdl.sup M.neutral.1 (Class.pow _ (M.H.bundle_K M.margin.tame))
theorem mem : Θ.field M.sum := Class.sup _ (Θ.neutral_mem M.neutral) (Class.pow _ (M.H.K_mem _))
theorem neutral_sec (F) : Neutral (M.sec F) := Class.sup _ M.neutral (Class.pow _ (M.H.neutral_D F _))

theorem tr_sum (u) : Θ.tr u M.sum = M.C ⊔ (M.H.K (shift u M.ρ)).pow ι := by
  rw [sum, PHom.map_sup _ (Θ.neutral_mem M.neutral) (Class.pow _ (M.H.K_mem _)), Θ.tr_neutral u M.neutral, tr_K_pow _ M.margin.tame.profile]

theorem slopes (l : M.b ≤ b) : SlopesGe 0 ⊥ M.sum (-b) := by
  have k := isSubbundlePair_bot (M.H.bundle_K M.margin.tame); have c := isSubbundlePair_bot M.neutral.1
  have h := h1_sup_sup c (isSubbundlePair_bot (Class.pow _ k.2)) b
  have e := (alike_pow ι k).h1_eq b
  rw [pow_bot, (slopes_K M.H M.margin le_rfl).h1_eq k (by linarith)] at e
  rw [e, (slopesGe_neutral M.neutral ⊥).h1_eq c (by linarith [M.b_nonneg])] at h
  exact (slopesGe_iff (isSubbundlePair_bot M.bundle_sum)).2 (by simpa [sum] using h)

variable {M} in
theorem Off.sum (o : M.Off F) : On F.sitesᶜ M.sum := Class.sup _ o.on (off_K o.1 _)

variable {M} in
theorem Off.into (o : M.Off F) : Into F (M.sec F) M.sum := (Into.of_le le_rfl).sup (full_D o.1 M.margin.tame).into

theorem fills_layer (e : 0 < ε) : ∀ᶠ α in thin, ∀ F χ u, M.Off F → Profile χ → mass χ + mass α ≤ F.width - M.b →
    F.width * exc (F.between χ (χ + shift u α) (Θ.tr u M.sum)) (F.between χ (χ + shift u α) (M.sec F)) ≤ ε * mass α := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (Nat.card ι)
  filter_upwards [fills_D M.margin d, eventually_thin d] with α h t F χ u o p l
  have pow ψ (X : L.Sub Unit) : F.between χ ψ (X.pow ι) = (F.between χ ψ X).pow ι := by
    simp only [Factor.between, pow_sup, pow_inf, show ∀ X : L.Sub Unit, X.pow Unit = X from fun X => by ext; simp]
  have := F.width_pos; have := t.pos
  rw [M.tr_sum, between_sup F o.on (off_K o.1 _)]
  grw [sec, ← sup_le (between_mono F (le_sup_left (a := M.C))) (between_mono F le_sup_right), excess_sup_sup, excess_self₃, pow, pow, excess_pow]
  linear_combination (Nat.card ι : ℝ) * h F χ u o.1 p l + mass α * small

variable {M}

theorem Off.fills (o : M.Off F) (p : Profile β) (l : mass β ≤ F.width - M.b) : rk M.sum * mass β ≤ F.width * exc (M.sec F) ((F.K β).pow ι) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (rk M.sum + mass β)
  obtain ⟨ψ, le, q, h, m⟩ := thin_induction .zero p p.nonneg d (P := fun ψ => (rk M.sum - δ) * mass ψ ≤ F.width * exc (M.sec F) ((F.K ψ).pow ι)) (by simp [exc]) (by
    filter_upwards [M.fills_layer d, eventually_thin d] with α h t ψ u q le ih
    have a := t.1.shift u; have k := F.K_add_le_left q a
    have m := mass_mono (q.add a) p le
    rw [mass_add q a] at m ⊢
    have s := rk_layer F q a (by linarith [M.b_nonneg])
    rw [mass_shift] at m s ⊢
    have h := h F ψ u o q (m.trans l)
    have r := rk_le_rk_add_excess (F.between ψ (ψ + shift u α) (Θ.tr u M.sum)) (F.between ψ (ψ + shift u α) (M.sec F))
    rw [rk_between_off F (Θ.on_tr u M.mem o.sum) k, rk_between F _ k, (Θ.tr u).rk_eq M.mem] at r
    have := F.width_pos
    linear_combination ih + h + F.width * r - rk M.sum * s)
  have := F.width_pos; have := rk_nonneg M.sum
  grw [F.K_anti q p le]
  linear_combination h + rk M.sum * m + δ * mass_mono q p le + small

variable [HasCopies L]

theorem Off.exists_saturation (o : M.Off F) (t : Q.Tame β) (l : mass β < F.width - M.b) :
    ∃ N ≤ M.sec F ⊔ (F.K β).pow ι, Neutral N ∧ h0 ⊥ M.sum F.width ≤ F.width * rk N :=
  o.into.exists_saturation (M.neutral_sec F) M.bundle_sum o.sum (M.slopes (by linarith [t.profile.mass_nonneg])) t (by linarith [M.b_nonneg]) (o.fills t.profile l.le)

theorem Off.exists_full (o : M.Off F) (l : M.b + 3 ≤ F.width) : ∃ N, M.sec F ≤ N ∧ Full F N M.sum := by
  have t : Q.Tame (strip (-1, 0) 2 1) := Q.tame_strip zero_le_one
  obtain ⟨N, le, n, r⟩ := o.exists_saturation t (by rw [mass_strip zero_le_two]; linarith)
  refine ⟨M.sec F ⊔ N, le_sup_left, Class.sup _ (M.neutral_sec F) n, M.bundle_sum, o.sum, fun ε e => ?_,
    r.trans (mul_le_mul_of_nonneg_left (rk_mono le_sup_right) F.width_pos.le)⟩
  filter_upwards [o.into ε e, eventually_thin one_half_pos] with α h a
  refine (F.jets_mono a.1 (sup_le le_sup_left (le.trans (sup_le_sup_left (pow_mono (F.K_anti a.1 t.profile fun σ => ?_)) _))) le_rfl).trans (F.sup_K_jets.trans_le h)
  have := a.le σ; have := a.near (σ := σ); have := σ.abs_fst_le; have := norm_snd_le σ
  simp only [strip_apply, sideOf_of_one_le one_le_two, dist_zero_right]; grind

end Model

def drop (v : L.Place) (X Y : L.Sub ι) : ℝ := exc (val v (X ⊔ Y)) (val v X ⊔ val v Y)

theorem drop_eq (v : L.Place) (X Y : L.Sub ι) : drop v X Y = rk (X ⊔ Y) - rk (val v X ⊔ val v Y) := (excess_of_ge₂ ((val v).sup_le X Y)).trans (by rw [Spec.rk_eq])

theorem drop_le (v : L.Place) (X Y Y' : L.Sub ι) : drop v X Y ≤ drop v X Y' + dist Y Y' := by
  rw [drop_eq, drop_eq, dist_eq_excess_add_excess]
  linarith [rk_le_rk_add_excess (X ⊔ Y) (X ⊔ Y'), rk_le_rk_add_excess (val v X ⊔ val v Y') (val v X ⊔ val v Y), excess_sup_sup X Y X Y', excess_self₃ X,
    excess_sup_sup (val v X) (val v Y') (val v X) (val v Y), excess_self₃ (val v X), (val v).excess_spec_le Y' Y]

theorem drop_eq_zero (x : Bdl X) (y : Bdl Y) (h : ht X + ht Y ≤ ht (X ⊓ Y) + ht (X ⊔ Y)) (v : L.Place) : drop v X Y = 0 := by
  suffices exc X Y ≤ exc (val v X) (val v Y) from le_antisymm (α := ℝ) (by simpa [drop_eq, exc, Spec.rk_eq] using this) (by apply exc_nonneg)
  refine (isClosed_le continuous_const (continuous_exc_val_val X Y)).mem_of_tendsto (s := {v | exc X Y ≤ exc (val v X) (val v Y)}) (b := 𝓝 v ⊓ ae volume)
    (tendsto_id.mono_left inf_le_left) (.filter_mono inf_le_right ?_)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (colength_nonneg X Y) (integrable_colength X Y)).1
    (le_antisymm (by linarith [integral_colength_le x y]) (integral_nonneg (colength_nonneg X Y))), ae_le_excTo x y, ae_excAt_zero X Y] with v z l e
  refine le_of_le_of_eq (ge_of_tendsto ((continuousWithinAt_excessAtDepth X Y v 0).mono Set.Ioi_subset_Ici_self) (eventually_mem_nhdsWithin.mono fun a (p : 0 < a) => ?_)) e
  exact le_of_mul_le_mul_left (by simpa [z] using (l a p.le).trans (excessUpToDepth_le_mul X Y v p.le)) p

variable [HasCopies L]

theorem Full.drop_eq {a' b' : ℝ} (h : Full F N A) (m : Q.Margin ψ F.width b) (m' : Q.Margin (adj ψ) a' b') (s : SlopesGe 0 ⊥ A (b' - F.width))
    (l : b' ≤ F.width) (v : L.Place) : drop v N ((F.K ψ).pow ι) = 0 := by
  obtain ⟨S, c, o, o'⟩ := Site.exists_large ((eventually_on A).and (eventually_on N))
  obtain ⟨G, wide, d⟩ := Q.exists_factor (c.union F.countable) (max a' (b + mass (adj ψ) + 1))
  rw [Set.disjoint_union_left] at d; rw [max_le_iff] at wide
  let M : Model Q ι := ⟨F, ψ, b, m, N, h.neutral⟩
  have off : M.Off G := ⟨d.2, On.compl o' d.1.symm⟩
  have lb : b ≤ G.width := by linarith [m'.tame.profile.mass_nonneg, wide.2]
  have b₀ := m'.tame.profile.comass_nonneg.trans m'.comass_le
  obtain ⟨Z, le, n, r⟩ := off.exists_saturation m'.tame (show _ < _ - b by linarith [wide.2])
  have D := full_D (ι := ι) d.2 m.tame; have D' := full_D (ι := ι) d.2.symm m'.tame
  rw [← Factor.D_symm d.2 m.tame.isOpen] at D'
  have i := G.indep_K (On.compl o d.1.symm) (adj ψ)
  have k := G.bundle_K m'.tame; have sK := slopes_K G m' wide.1
  have sD : SlopesGe 0 ⊥ ((F.K ψ).pow ι) (-b) := by simpa using (alike_pow ι (isSubbundlePair_bot (F.bundle_K m.tame))).ge (slopes_K F m le_rfl)
  have r₁ := (((h.into.sup D'.into).sup (.of_le (le_refl ((G.K (adj ψ)).pow ι)))).mono le (sup_le le_rfl le_sup_right)).rk_le n
    (Bdl.sup h.bdl D'.bdl) (Class.sup _ h.off D'.off)
  have r₂ := (h.into.inf D'.into h.off D'.off).rk_le (Class.inf _ h.neutral D.neutral) (Bdl.inf h.bdl D'.bdl) (Class.inf _ h.off D'.off)
  have r₃ := (Full.const G h.neutral off.on).inf D
  have r₄ := D.into.rk_le D.neutral D.bdl D.off
  have z : GaussianFoundations.rk Z + GaussianFoundations.rk (N ⊓ (F.D G ψ).pow ι) ≤ GaussianFoundations.rk N + GaussianFoundations.rk ((F.D G ψ).pow ι) := by
    have x := (adds_pow_sub (isSubbundlePair_bot h.bdl) k (G.indep_K (Class.prod _ (Class.bot _) (On.compl o d.1.symm)) _)).ge s sK
    rw [bot_inf_eq] at x
    rw [x.h0_eq (isSubbundlePair_bot (Bdl.inf h.bdl D'.bdl)) (by linarith)] at r₂
    have y := h1_sup_sup (isSubbundlePair_bot h.bdl) (isSubbundlePair_bot D'.bdl) F.width
    have e (X : L.Sub ι) := h0_sub_h1 ⊥ X F.width
    simp only [ht_bot, rk_bot, sup_idem] at e y r₂
    refine le_of_mul_le_mul_left ?_ F.width_pos
    linear_combination r₁ + r₂ + h.rk + D'.rk + y + e (A ⊔ (G.K (adj ψ)).pow ι) - e A - e ((G.K (adj ψ)).pow ι) +
      F.width * rk_sup_add_inf A ((G.K (adj ψ)).pow ι) - ht_inf_pow h.bdl k i - ht_sup_pow h.bdl k i + ht_pow (ι := ι) k
  rw [(M.slopes lb).h0_eq (isSubbundlePair_bot M.bundle_sum) (by simp)] at r
  rw [sD.h0_eq (isSubbundlePair_bot D.bdl) (by linarith)] at r₄
  refine drop_eq_zero h.neutral.1 D.bdl ?_ v
  have := G.width_pos
  simp only [ht_bot, rk_bot, Model.sum, M] at r r₄
  linear_combination r + r₃ + r₄ + G.width * (z - rk_sup_add_inf N ((F.K ψ).pow ι)) + h.neutral.2

theorem eventually_drop (p : Profile χ) (b : ℝ) (e : 0 < ε) : ∀ᶠ F in Q.wide, ∀ N A : L.Sub ι, Full F N A → (∀ x ≥ b, SlopesGe 0 ⊥ A (-x)) →
    ∀ v, F.width * drop v N ((F.K χ).pow ι) ≤ ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (Nat.card ι)
  obtain ⟨ψ, R, M, M', g, g', near⟩ := exists_gentle_adj p d
  obtain ⟨C, -, m⟩ := Q.exists_margin R
  filter_upwards [Q.wide_le (C * M), Q.wide_le (C * M'), Q.wide_le (b + C * M')] with F l l' k N A h s v
  have x := drop_le v N ((F.K χ).pow ι) ((F.K ψ).pow ι)
  rw [h.drop_eq ((m g).mono l le_rfl) (m g') (by simpa using s (F.width - C * M') (by linarith)) l', dist_pow] at x
  have := F.width_pos
  linear_combination F.width * x + (Nat.card ι : ℝ) * (F.dist_K_le p g.profile).trans near + small

end RankTwoForms.Square.Saturated
