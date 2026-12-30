import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Defs
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.Variety.Divisor.GeneralSection
import Gln.GaussianModel.MaassForms.Variety.Hull.Main

namespace Maass.General
open GaussianFoundations GaussianFoundations.Galois Hulls Fractions

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A G G' P B J Y : Ω.Sub Unit} {X T : Sys Ω} {S R : Set Site} {r s t δ ε θ θ' Λ : ℝ}
  {α : Type} [Finite α]

def Ratio (k : SubField Ω) (S : Set Site) (t δ : ℝ) (P N J : Ω.Sub Unit) : Prop :=
  ∀ Y, k Y → Y ≤ P → On Sᶜ Y → exc (P ⊓ N) (J ⊔ Y ⊓ N) ≤ t * (rk P - rk Y) + δ

theorem _root_.Maass.IsPetridis.ratio [Complete Ω] (p : IsPetridis k S t Y N J P) : Ratio k S t 0 P N J := fun Z z l o => by
  rw [exc_sup_eq_sub_of_le (inf_le_inf_right N l)]; linarith [p.min z (l.trans p.le) o]

def HasRatioModuloSubsystem (k : SubField Ω) (S : Set Site) (s θ : ℝ) (X : Sys Ω) (N A : Ω.Sub Unit) : Prop := ∃ P B J, On Sᶜ P ∧ On Sᶜ B ∧ sys P B = X ∧ k P ∧ k J ∧
  Ratio k S (s * exc N A) 0 P N J ∧ exc J (A ⊔ B) ≤ θ * (exc N A * exc P B) ∧ 0 < exc P B

theorem Fills.mono (f : Fills k θ X N A G) (l : θ ≤ θ') : Fills k θ' X N A G :=
  have ⟨S, P, B, Z, o, e, z, c, s⟩ := f
  ⟨S, P, B, Z, o, e, z, c, s.trans (mul_le_mul_of_nonneg_right l (mul_nonneg (exc_nonneg ..) (exc_nonneg ..)))⟩

theorem Fills.copy (f : Fills k θ X N A G) (g : Equiv.Perm Site) : Fills k θ X (perm g N) (perm g A) (perm g G) :=
  have ⟨S, P, B, Z, ⟨n, a, o, p, b⟩, e, z, c, s⟩ := f
  ⟨g '' S, perm g P, perm g B, perm g Z, ⟨On.image n g, On.image a g, On.image o g, g.image_compl S ▸ On.image p g, g.image_compl S ▸ On.image b g⟩,
    by rwa [sys_perm], k.perm_mem g z, by simpa only [Hom.map_inf, Hom.map_sup] using (perm g).mono c,
    by simpa only [← Hom.map_sup, (perm g).excess_hom_eq] using s⟩

theorem Fills.exists_off (f : Fills k θ X N A G) (x : k X.source) (n : k N) (l : G ≤ N) (s : S.Countable) (c : R.Countable) (d : Disjoint S R)
    (oN : On S N) (oA : On S A) (oG : On S G) : ∃ P B Z, On (S ∪ R)ᶜ P ∧ On (S ∪ R)ᶜ B ∧ On Rᶜ Z ∧ sys P B = X ∧ k Z ∧ G ⊓ P ⊔ Z = N ⊓ P ∧
      exc Z (A ⊔ B) ≤ θ * (exc N A * exc P B) := by
  obtain ⟨U, P, B, Z, ⟨uN, uA, uG, uP, uB⟩, rfl, z, cover, small⟩ := f
  obtain ⟨T, t, tP, tB, tZ⟩ := Site.exists_large ((eventually_on P).and ((eventually_on B).and (eventually_on Z)))
  obtain ⟨g, fix, far⟩ := exists_perm_disjoint (S := S ∩ U) (A := (S ∪ R) \ (S ∩ U)) (s.mono Set.inter_subset_left) t
    ((s.union c).mono Set.sdiff_subset) Set.disjoint_sdiff_left
  have same {Y : Ω.Sub Unit} (a : On S Y) (b : On U Y) : perm g Y = Y := On.fixed (On.inter a b) fix
  have off {Y : Ω.Sub Unit} (a : On Uᶜ Y) : On (S ∩ U)ᶜ (perm g Y) := by
    have := On.image (show On (S ∩ U)ᶜ Y by sites) g
    rwa [g.image_compl, Set.EqOn.image_eq_self fix] at this
  replace cover := (perm g).mono cover
  rw [← (perm g).excess_hom_eq, ← (perm g).excess_hom_eq P] at small
  simp only [Hom.map_inf, Hom.map_sup, same oN uN, same oA uA, same oG uG] at cover small
  have p := k.perm_mem g (Sys.source_mem_sys.1 x)
  replace z := k.perm_mem g z
  replace uP := off uP; replace uB := off uB
  replace tP := On.image tP g; replace tB := On.image tB g; replace tZ := On.image tZ g
  rw [← sys_perm g]
  clear same off
  generalize perm g P = P, perm g B = B, perm g Z = Z, g '' T = T at *
  refine ⟨P, B, Z ⊓ (N ⊓ P), by sites, by sites, by sites, rfl, k.inf z (k.inf n p), ?_, (excess_mono₃ inf_le_left le_rfl).trans small⟩
  rw [← sup_inf_assoc_of_le _ (inf_le_inf_right P l), inf_eq_right.2 cover]

theorem Fills.le_excess_of_fills (f : Fills k θ X N A G) (x : 0 < X.rank) : (1 - θ) * exc N A ≤ exc G A := by
  obtain ⟨S, P, B, Z, ⟨n, a, g, p, b⟩, rfl, -, c, s⟩ := f
  have := (excess_mono₃ c (le_refl (A ⊔ B))).trans (excess_sup_le₂ ..)
  rw [excess_inf_sup_of_on_compl₂ n a p b, excess_inf_sup_of_on_compl₂ g a p b] at this
  exact le_of_mul_le_mul_right (by linarith) (Sys.rank_sys P B ▸ x)

variable [Complete Ω] (h : k.Rich)
include h

theorem exists_cover (p : k P) (y : k Y) : ∃ D, k D ∧ P ≤ Y ⊔ D ∧ rk D = exc P Y :=
  have ⟨D, d, l, r, e, _⟩ := exists_exact h p (le_baseConstantPart y) (Class.bot _) bot_le
  ⟨D, d, excess_eq_zero₂.1 (by rw [exc_sup_eq_sub_of_le l, e, sub_self]), r⟩

theorem Fills.move (f : Fills k θ X N A G) (x : k X.source) (n : k N) (l : G ≤ N) (g : k G) (g' : k G') (near : exc G G' ≤ δ * exc N A) :
    Fills k (θ + δ) X N A G' := by
  obtain ⟨D, d, le, r⟩ := exists_cover h g g'
  obtain ⟨S, s, ⟨oN, oA⟩, oG, oG', oD⟩ := Site.exists_large (((eventually_on N).and (eventually_on A)).and
    ((eventually_on G).and ((eventually_on G').and (eventually_on D))))
  obtain ⟨P, B, Z, p, b, -, rfl, z, e, small⟩ := f.exists_off x n l s Set.countable_empty (by simp) oN oA oG
  rw [Set.union_empty] at p b
  refine ⟨S, P, B, D ⊓ P ⊔ Z, ⟨oN, oA, oG', p, b⟩, rfl, Class.sup _ (k.inf d (Sys.source_mem_sys.1 x)) z, ?_, ?_⟩
  · rw [← e, ← sup_assoc, ← (On.indep_compl oG' p).sup_inf (On.indep_compl oD p)]; gcongr
  · grw [excess_sup_le₂, excess_inf_sup_of_on_compl₂ oD oA p b]
    linarith [mul_le_mul_of_nonneg_right ((excess_le_rk₂ D A).trans (r ▸ near)) (exc_nonneg P B)]

omit h in
theorem Ratio.hall {Q C} (q : Ratio k S (rk G + t) δ P N J) (hall : IsHall S Q N G ε C) (n : k N) (p : k P) (j : k J) (off : On (S ∪ Q)ᶜ P) (t0 : 0 ≤ t)
    (nearJ : ∃ J', C J' ∧ dist J J' < ε) (nearN : ∃ N', C N' ∧ dist N N' < ε) : Ratio k (S ∪ Q) t (δ + 3 * ε) P N (J ⊔ P ⊓ G) := fun Y y l oY => by
  obtain ⟨J', j', dJ⟩ := nearJ
  obtain ⟨N', n', dN⟩ := nearN
  have oN := hall.on_base
  have b := hall.near off (Class.sup _ j' (Class.inf _ (hall.off oY) n')) (J ⊔ Y ⊓ N)
  have w := hallSub_mem (S := S) (r := rk G) n p (Class.sup _ j (k.inf y n))
  have oW := hallSub_off (S := S) (N := N) (r := rk G) (J := J ⊔ Y ⊓ N) (On.mono off (by simp))
  have lW : hallSub S N (rk G) P (J ⊔ Y ⊓ N) ≤ P := hallSub_le
  simp only [hallRank, pow_unit] at b
  generalize hallSub S N (rk G) P (J ⊔ Y ⊓ N) = W at b w oW lW
  have oY' : On Sᶜ Y := On.mono oY (by simp)
  replace q := q (Y ⊔ W) (Class.sup _ y w) (sup_le l lW) (Class.sup _ oY' oW)
  rw [(On.indep_compl oN oY').symm.sup_inf (On.indep_compl oN oW).symm, ← sup_assoc, exc_sup_eq_sub_of_le (inf_le_inf_right N lW)] at q
  rw [sup_right_comm, exc_sup_eq_sub_of_le (inf_le_inf_left _ hall.le)]
  have e := mul_le_of_le_one_right (dist_nonneg.trans dJ.le) (rk_le_one P)
  simp only [dist_eq_excess_add_excess] at b dJ dN
  linarith [excess_sup_sup J (Y ⊓ N) J' (Y ⊓ N'), excess_sup_sup J' (Y ⊓ N') J (Y ⊓ N), excess_inf_inf Y N Y N', excess_inf_inf Y N' Y N, excess_self₃ Y,
    mul_le_mul_of_nonneg_left (rk_mono (le_sup_left : Y ≤ Y ⊔ W)) t0, mul_le_mul_of_nonneg_left (rk_mono (le_sup_right : W ≤ Y ⊔ W)) (rk_nonneg G)]

variable (c : S.Countable) (n : k N) (oN : On S N) (oA : On S A)
include c n oN oA

theorem Ratio.exists_cover (q : Ratio k S t δ P N J) (p : k P) (j : k J) (oP : On Sᶜ P) (oB : On Sᶜ B) (t0 : 0 ≤ t) (e : 0 < ε) :
    ∃ Z, k Z ∧ P ⊓ N ≤ J ⊔ Z ∧ exc Z (A ⊔ B) ≤ t * exc P B + δ + 3 * ε := by
  obtain hi | hi := le_total (rk N) t
  · refine ⟨N ⊓ P, k.inf n p, by order, ?_⟩
    rw [excess_inf_sup_of_on_compl₂ oN oA oP oB]
    linarith [(exc_nonneg ..).trans (q P p le_rfl oP), mul_le_mul_of_nonneg_right ((excess_le_rk₂ N A).trans hi) (exc_nonneg P B)]
  obtain ⟨V, v, vP, vB⟩ := Sys.exists_sites P B
  obtain ⟨Q, G, C, g, rfl, d, hall, near⟩ := exists_isHall (J := ![J, N]) h c v n oN t0 hi e (Fin.forall_fin_two.2 ⟨le_baseConstantPart j, le_baseConstantPart n⟩)
  have off : On (S ∪ Q)ᶜ P := by clear near; sites
  have last := Ratio.hall (t := 0) (by rwa [add_zero]) hall n p j off le_rfl (near 0).2 (near 1).2 ⊥ (Class.bot _) bot_le (Class.bot _)
  clear near
  obtain ⟨D, kD, cover, rD⟩ := General.exists_cover h (k.inf p n) (Class.sup _ j (k.inf p g))
  refine ⟨G ⊓ P ⊔ D, Class.sup _ (k.inf g p) kD, by rwa [← sup_assoc, inf_comm G], ?_⟩
  grw [excess_sup_le₂, excess_inf_sup_of_on_compl₂ hall.on_sites (On.inl oA) off (by sites), excess_le_rk₂ D]
  rw [bot_inf_eq, sup_bot_eq] at last
  linarith [mul_le_mul_of_nonneg_right (excess_le_rk₂ G A) (exc_nonneg P B)]

variable (w : 0 < exc N A)
include w

theorem HasRatioModuloSubsystem.fills (host : HasRatioModuloSubsystem k S (r + t) θ X N A) (t0 : 0 ≤ t) (lt : θ + t < θ') : ∃ (J : Ω.Sub Unit) (R : Set Site), k J ∧ R.Countable ∧
    ∀ᶠ ε in nhdsWithin 0 (.Ioi 0), ∀ ⦃Q G C⦄, IsHall S Q N G ε C → Disjoint R Q → k G → rk G = r * exc N A → (∃ J', C J' ∧ dist J J' < ε) →
      (∃ N', C N' ∧ dist N N' < ε) → Fills k θ' X N A G := by
  obtain ⟨P, B, J, oP, oB, same, p, j, ratio, small, pos⟩ := host
  obtain ⟨V, v, vP, vB⟩ := Sys.exists_sites P B
  refine ⟨J, V, j, v, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos (sub_pos.2 lt) (mul_pos w pos)) (show (0 : ℝ) < 6 by simp))] with ε e Q G C hall d g rG nearJ nearN
  have off : On (S ∪ Q)ᶜ P := by sites
  have off' : On (S ∪ Q)ᶜ B := by sites
  have t' := mul_nonneg t0 w.le
  rw [add_mul, ← rG] at ratio
  obtain ⟨Z, z, cover, le⟩ := (ratio.hall hall n p j off t' nearJ nearN).exists_cover h (c.union hall.countable) n (On.inl oN) (On.inl oA) p
    (Class.sup _ j (k.inf p g)) off off' t' e.1
  refine ⟨S ∪ Q, P, B, J ⊔ Z, ⟨On.inl oN, On.inl oA, hall.on_sites, off, off'⟩, same, Class.sup _ j z, ?_, ?_⟩
  · simp only [inf_comm _ P]; exact cover.trans_eq (by ac_rfl)
  · linarith [excess_sup_le₂ J Z (A ⊔ B), e.2]

theorem exists_fills {X : α → Sys Ω} {θ θ' : α → ℝ} (r0 : 0 ≤ r) (lt : ∀ a, θ a < θ' a) (host : ∀ a, HasRatioModuloSubsystem k S r (θ a) (X a) N A) :
    ∃ G, (k G ∧ G ≤ N ∧ rk G ≤ r * exc N A) ∧ ∀ a, Fills k (θ' a) (X a) N A G := by
  obtain hi | hi := le_total (rk N) (r * exc N A)
  · refine ⟨N, ⟨n, le_rfl, hi⟩, fun a => ?_⟩
    obtain ⟨P, B, J, oP, oB, same, -, j, -, small, -⟩ := host a
    exact Fills.mono ⟨S, P, B, J, ⟨oN, oA, oN, oP, oB⟩, same, j, le_sup_left, small⟩ (lt a).le
  choose J R j cR small using fun a => HasRatioModuloSubsystem.fills (r := r) (t := 0) (θ' := θ' a) h c n oN oA w (by simpa using host a) le_rfl (by simpa using lt a)
  obtain ⟨ε, small, e⟩ := ((Filter.eventually_all.2 small).and self_mem_nhdsWithin).exists
  obtain ⟨Q, G, C, g, rG, d, hall, near⟩ := exists_isHall (α := Option α) (J := fun a => a.elim N J) h c (Set.countable_iUnion cR) n oN
    (mul_nonneg r0 w.le) hi e fun a => le_baseConstantPart (by cases a; exacts [n, j _])
  exact ⟨G, ⟨g, hall.le, rG.le⟩, fun a => small a hall (Set.disjoint_iUnion_left.1 d a) g rG (near (some a)).2 (near none).2⟩

theorem exists_hasRatioModuloSubsystem (x : T.Over k F) (l : 0 < Λ) (s1 : 1 < s) (full : Λ / 5 ≤ T.hull k Λ)
    (growth : (sys N A * T).hull k Λ - T.hull k Λ ≤ (s - 1) * Λ / 20)
    (tail : (sys N A * T).hull k Λ - (sys N A * T).hull k (Λ / 2) ≤ θ * Λ / 16) :
    ∃ X : Sys Ω, (X.IsSub k T ∧ 1 / 8 * T.rank ≤ X.rank) ∧ HasRatioModuloSubsystem k S s θ X N A := by
  obtain ⟨Y, B, U, -, d, oY, oB, rfl⟩ := T.exists_off c
  replace oY := On.compl oY d; replace oB := On.compl oB d
  obtain ⟨y, -, v⟩ := Sys.over_sys.1 x
  have j := isMinimiser (k.inf n y) l.le (A ⊔ B)
  generalize minimiser k Λ (N ⊓ Y) (A ⊔ B) = J at j
  obtain ⟨P, p, -⟩ := exists_isPetridis (t := s * exc N A) k (by positivity) c oN Y J
  simp only [sys_mul oN oA oY oB, Sys.hull_sys, excess_inf_sup_of_on_compl₂ oN oA oY oB] at full growth tail
  rw [le_div_iff₀ v] at full
  rw [← mul_div_mul_left (rawHull k Λ Y B) _ w.ne'] at growth
  rw [← sub_div, div_le_iff₀ (mul_pos w v)] at growth tail
  have a := p.min y le_rfl oY
  have b := (le_unnormalisedHull_inf_sup (A := B) (B := A) h l.le p.mem n p.off oB (by rwa [compl_compl]) (by rwa [compl_compl])).trans (rawHull_le l.le j.mem)
  have e := rawHull_le_add_excess (k := k) l.le Y P B
  rw [excess_of_ge₂ p.le] at e
  rw [inf_comm Y] at a
  rw [sup_comm] at b
  have corank : rk Y - rk P ≤ Λ / 20 * exc Y B :=
    le_of_mul_le_mul_left (by linarith [j.eq, mul_le_mul_of_nonneg_right e w.le]) (mul_pos (sub_pos.2 s1) w)
  have share : 1 / 8 * exc Y B ≤ exc P B := le_of_mul_le_mul_left (by linarith [unnormalisedHull_le_mul (A := B) p.mem l.le, mul_pos l v]) l
  have small : exc J (A ⊔ B) ≤ θ * (exc N A * (1 / 8 * exc Y B)) := le_of_mul_le_mul_left (by have := share_le j; rw [unnormalizedTail] at this; linarith) l
  have θ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans small) (by positivity)
  exact ⟨sys P B, ⟨Sys.isSub_sys p.mem p.le B, by simpa only [Sys.rank_sys]⟩, P, B, J, p.off, oB, rfl, p.mem, j.mem, p.ratio,
    small.trans (by gcongr), by linarith⟩

end Maass.General
