import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.LinearRelationLattices
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.DirectSumInvariance
import Gln.GaussianModel.RankTwo.Heights.Frames.Space
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.BalancedLattices

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField ValuedField.Hall
variable {E K : Lin} [Tensor E] [Complete E] [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {γ : Weight P} [γ.IsMean] {Q T : Set Site}
  {c d e θ μ Λ r : ℝ} {N Z : Space K P} {R : K.Sub Unit} {V V' X G : K.Mod Unit}

theorem Nearly.lenLe_inf {Y G G' : K.Mod ι} (h : Nearly d e G' G) (k : twist θ Y ≤ G) (g : gens Y G ≤ r) (p : 0 ≤ θ := by positivity) :
    LenLe (d * r + θ * e) (Y ⊓ G') G := (h.of_le_left inf_le_right).lenLe inf_le_left k g

theorem Nearly.len_le {Y G G' : K.Mod ι} (h : Nearly d e G' G) (k : twist θ Y ≤ G) (g : gens Y G ≤ r) (w : Y ≲ G' := by within) (p : 0 ≤ θ := by positivity) :
    len Y G ≤ len Y G' + (d * r + θ * e) := ((LenLe.mk w le_rfl).inf_self.trans (h.lenLe_inf k g)).le

namespace Limit

theorem len_packed_left {m : ℕ} {Φ : K.Sub (Fin m ⊕ Unit)} (pk : IsPacking Φ) (un : Unimodular Φ) (a : Apart V (sub Φ)) (w : V ⊓ sub (packBase Φ) ≲ G) :
    len V (packed Φ (G.left (Fin m))) = m * len (lat (packBase Φ) • V) G := by
  have e : (V ⊓ sub (packBase Φ)).left (Fin m) = V.left (Fin m) ⊓ (sub (packBase Φ)).pow _ := by rw [left_inf]; congr 1; ext; simp [Unique.forall_iff]
  conv_lhs => rw [← packed_left pk un a, packed, ← ((pk.hom sub).along Unit).pack_inf_base, ← Hom.map_packBase, ← e, ← packed]
  rw [len_packed' pk _ _ w.left, e, inf_right_idem, ← e, len_left _ _ w, lat_smul (by unfold packBase; sites)]; simp

variable (γ) in
structure Absorbs (N Z : Space K P) (R : K.Sub Unit) (d e μ : ℝ) : Prop where
  valid : N.Valid
  valid' : Z.Valid
  disjoint : Disjoint N.sites Z.sites
  depth : 0 < d
  pos : 0 < μ
  balanced : γ.Balanced d e μ Z.lat Z.kernel
  corank : exc (N.source ⊓ Z.source) R ≤ (1 + e) * (μ * Z.rank) * N.rank
  share : γ.share (N * Z).kernel R ≤ e * (N.rank * Z.rank)

namespace Absorbs
variable (h : Absorbs γ N Z R d e μ) (t : d ≤ θ) (k : twist θ V ≤ V') (l : V' ≤ V) (b : V ≲ ball 0) (s : span V = N.source)
  (o : Lies Z.sitesᶜ V) (o' : Lies Z.sitesᶜ V')
include h t k l b s o o'

theorem le_len : μ * Z.rank * (γ.lenShare (fun z => V' ⊔ sub (N.kernel z)) V - 2 * θ * e * N.rank) ≤ len (V ⊓ sub Z.source) (V' ⊓ sub Z.source ⊔ sub R) := by
  obtain ⟨⟨-, n, a, r, r0⟩, ⟨cZ, n', a', r', r0'⟩, dj, d0, μ0, bal, -, sh⟩ := h
  have := HasLim.of_on cZ a'
  have p := d0.trans_le t
  replace bal := (Weight.balanced_iff d0 (Within.trans (Y := Z.lat) smul_within (lat_within_ball _ 0))).1
    (bal.smul (N := V) (A' := N.kernel) (y := N.rank) a' (fun z => by sites [a z]) (by simp [s, r]))
  rw [γ.share_span_smul a' (fun z => by sites [a z]) (by sites) o] at bal
  simp only [← mul_eq_smul, mul_lat (I := V) (Q := Z.source), s, r, r', span_lat, pow_unit, sup_comm (Z.kernel _), γ.const, Weight.IsMean.mass_eq] at bal
  have k' : twist θ (V ⊓ sub Z.source) ≤ V' ⊓ sub Z.source := by rw [Hom.map_inf, twist_sub]; gcongr
  have w : V ≲ V' := ⟨θ, k⟩
  have m := γ.mul_exponent_le μ (fun z => N.kernel z ⊔ Z.kernel z) t (le_sup_of_le_left (b := sub R) k')
  have u : (γ fun z => Z.rank * len V (V' ⊔ sub (N.kernel z))) ≤
      γ fun z => len (V ⊓ sub Z.source) (V' ⊓ sub Z.source ⊔ sub R ⊔ sub (N.kernel z ⊔ Z.kernel z)) + θ * exc R (N.kernel z ⊔ Z.kernel z) := by
    refine γ.mono (fun z => ?_) ((Bdd.const _).mul (bdd_len ..)) ((bdd_len ..).add (by fun_prop))
    have x := len_smul_target_right (S := Z.sitesᶜ) (A := N.kernel z) (A' := Z.kernel z) (by sites [a z]) (by sites [a' z]) Z.lat V V'
    rw [lat_smul, lat_smul, span_lat, r'] at x
    simp only [pow_unit] at x
    rw [← x, sup_assoc]
    simpa using (((Nearly.nearly_zero_excess R (N.kernel z ⊔ Z.kernel z)).sup (.refl _)).sup_left _).len_le (le_sup_of_le_left k') le_rfl
  simp only [γ.map_add, γ.const_mul] at u
  simp only [Weight.lenShare, Weight.share, Space.mul_kernel] at *
  linarith [mul_le_mul_of_nonneg_left u μ0.le, mul_le_mul_of_nonneg_left sh (mul_pos μ0 p).le, mul_le_mul_of_nonneg_left bal p.le]

theorem len_le : len (V ⊓ sub Z.source) (V' ⊓ sub Z.source ⊔ sub R) ≤ μ * Z.rank * (γ.lenShare (fun z => V' ⊔ sub (N.kernel z)) V + 3 * θ * e * N.rank) := by
  have p := h.depth.trans_le t
  have x := h.le_len t ((twist θ).mono l) k (by within) ((le_antisymm (span.mono l) (Within.span_le ⟨θ, k⟩)).trans s) o' (by sites)
  have y := γ.lenShare_target_add N.kernel k l
  have z := len_eq_of_le_left (inf_le_inf_right (sub Z.source) l) (twist θ (V ⊓ sub Z.source) ⊔ sub R)
  rw [len_target _ _ p.le] at z
  simp only [Hom.map_inf, twist_sub, span_sub, s] at z
  rw [← sup_assoc, sup_of_le_left (inf_le_inf_right _ k)] at z
  rw [γ.lenShare_def (fun z => twist θ V ⊔ _) V] at y
  simp only [fun C => len_target V C p.le, s, h.valid.rank_eq, γ.const, Weight.IsMean.mass_eq] at y
  linarith [mul_le_mul_of_nonneg_left h.corank p.le, congr(μ * Z.rank * $y)]

omit t k l b s o o' in
theorem excess_inf_source_le {J : K.Sub Unit} (o : On Z.sitesᶜ J) (l : J ≤ N.source) (s : γ.share N.kernel J ≤ e * N.rank) : exc (J ⊓ Z.source) R ≤ μ * Z.rank * (4 * e * N.rank) := by
  obtain ⟨⟨-, n, a, r, r0⟩, ⟨cZ, n', a', r', r0'⟩, dj, d0, μ0, bal, cork, sh⟩ := h
  have := HasLim.of_on cZ a'
  replace bal := (Weight.balanced_iff d0 (Within.trans (Y := Z.lat) smul_within (lat_within_ball _ 0))).1
    (bal.smul (N := N.lat) (A' := N.kernel) (y := N.rank) a' (fun z => by sites [a z]) (by simp [r]))
  replace bal := (γ.deficit_le_deficitAt d μ _ _ d0 (Within.trans (Y := Z.lat) smul_within (lat_within_ball _ 0))).trans bal
  rw [Weight.deficit, γ.share_span_smul a' (fun z => by sites [a z]) (by sites) (by sites)] at bal
  simp only [span_smul, r, r', span_lat, pow_unit, sup_comm (Z.kernel _), inf_comm Z.source, γ.const, Weight.IsMean.mass_eq] at bal
  have x := γ.hull_le μ (N.source ⊓ Z.source) (fun z => N.kernel z ⊔ Z.kernel z) (J ⊓ Z.source ⊔ R)
  have y := γ.share_sup_le (fun z => N.kernel z ⊔ Z.kernel z) (J ⊓ Z.source) R
  have z (z) : exc (J ⊓ Z.source) (N.kernel z ⊔ Z.kernel z) = exc J (N.kernel z) * Z.rank := by rw [excess_inf_sup_of_on_compl₂ o (by sites [a z]) (by sites) (by sites [a' z]), r']
  have w : exc (N.source ⊓ Z.source) (J ⊓ Z.source ⊔ R) + exc (J ⊓ Z.source) R = exc (N.source ⊓ Z.source) R := by
    simp only [exc, ← sup_assoc, sup_of_le_left (inf_le_inf_right _ l)]; ring
  simp only [Weight.share, z, γ.mul_const, Space.mul_kernel] at x y s sh
  linarith [mul_le_mul_of_nonneg_left (y.trans (add_le_add (mul_le_mul_of_nonneg_right s r0'.le) sh)) μ0.le]

end Absorbs

variable (γ) in
structure Sees (T : Set Site) (N : Space K P) (Λ θ e : ℝ) (G : K.Mod Unit) : Prop where
  le : N.lat ≤ G
  relations ⦃J⦄ : On Tᶜ J → J ≤ N.source → γ.share N.kernel J ≤ e * N.rank → Nearly 0 (7 * e * (Λ * N.rank)) (sub J) G
  out ⦃X : K.Mod Unit⦄ : Lies Tᶜ X → X ≲ N.lat → γ.lenShare (N.vanish fun _ => 0) X ≤ θ * e * (e * N.rank) → Nearly (θ * e) (7 * e * (Λ * N.rank)) X G ∧
    ∀ ⦃V G'⦄, V ≤ X → Lies Tᶜ V → twist θ (G ⊔ V) ≤ G' → Nearly (θ * e) (14 * e * (Λ * N.rank)) G' (twist θ G) →
      |len V G' - γ.lenHull Λ V (N.vanish fun _ => θ)| ≤ 26 * θ * e * (Λ * N.rank)

section
variable {m : ℕ} (h : Absorbs γ N Z R (θ * e) e μ) (p : 0 < θ) (e0 : 0 < e) (e1 : e ≤ 1 / 2) (Λ0 : 0 < Λ) (hm : m * (μ * Z.rank) ∈ Set.Icc Λ ((1 + e) * Λ))
include h p e0 e1 Λ0 hm

theorem Absorbs.abs_len_sub {t} (t₁ : θ * e ≤ t) (k : twist t V ≤ V') (b : V' ≲ N.lat) (s : N.lat ≲ V') (o : Lies Z.sitesᶜ V) (o' : Lies Z.sitesᶜ V') :
    |m * len (V ⊓ sub Z.source) (V' ⊓ sub Z.source ⊔ sub R) - Λ * γ.lenShare (fun z => V' ⊔ sub (N.kernel z)) V| ≤ 6 * t * e * (Λ * N.rank) := by
  have ⟨⟨_, n, a, r, r0⟩, ⟨_, n', _, _, r0'⟩, _, _, μ0, _, _, _⟩ := h
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left (Λ0.trans_le hm.1) (by positivity)
  have t0 := (mul_pos p e0).trans_le t₁
  have w : V ≲ V' := ⟨t, k⟩
  have k' : twist t (V ⊔ V') ≤ V' := by rw [Hom.map_sup]; exact sup_le k (twist_le _ t0.le)
  have s : span (V ⊔ V') = N.source := by rw [← span_lat N.source]; exact le_antisymm (Within.span_le (by within)) (Within.span_le (by within))
  have x := h.le_len t₁ k' le_sup_right (by within) s (by sites) o'
  have y := h.len_le t₁ k' le_sup_right (by within) s (by sites) o'
  have z : γ.lenShare (fun z => V' ⊔ sub (N.kernel z)) (V ⊔ V') ≤ γ fun _ => t * N.rank :=
    γ.mono (fun z => by simpa only [s, r] using len_le_of_sub_le (Z := V' ⊔ sub (N.kernel z)) t0.le (le_sup_of_le_left k') le_sup_right) (bdd_len ..)
  rw [γ.lenShare_sup_of_le fun _ => le_sup_left] at x y z
  rw [← mul_lat (I := V ⊔ V'), sup_mul_eq, mul_lat, mul_lat, len_sup_of_le le_sup_left] at x y
  simp only [γ.const, Weight.IsMean.mass_eq, one_mul] at z
  have σ := γ.lenShare_nonneg (fun z => V' ⊔ sub (N.kernel z)) V
  have u : 0 ≤ t * e * N.rank := by positivity
  have v := mul_le_mul_of_nonneg_right (hm.2.trans (show _ ≤ 3 / 2 * Λ by nlinarith)) u
  rw [abs_le]; constructor
  · linarith [mul_le_mul_of_nonneg_left x m0.le, mul_le_mul_of_nonneg_right hm.1 σ, mul_nonneg u Λ0.le]
  · linarith [mul_le_mul_of_nonneg_left y m0.le, mul_le_mul_of_nonneg_right hm.2 σ, mul_nonneg u Λ0.le, mul_le_mul_of_nonneg_left z (mul_pos e0 Λ0).le]

theorem Absorbs.abs_len_sub_hull {U : K.Sub Unit} (rU : rk U = (m : ℝ)⁻¹) (oU : On (Z.sites ∪ Q) U) (lΦ : U ≤ Z.source) (dQ : Disjoint N.sites Q) (o : Lies (Z.sites ∪ Q)ᶜ X)
    (oV : Lies (Z.sites ∪ Q)ᶜ V) (b : X ≲ N.lat) (l : V ≤ X) (σ : γ.lenShare (fun z => N.lat ⊔ sub (N.kernel z)) X ≤ θ * e * (e * N.rank))
    (hall : hallLen Z.sites Z.lat (m : ℝ)⁻¹ V (twist θ (X ⊔ N.lat) ⊓ sub Z.source ⊔ sub R) ≤
      len (lat U • V) (twist θ (X ⊔ N.lat) ⊓ sub Z.source ⊔ sub R) + e * (Λ * N.rank) / m * θ) :
    |m * len (lat U • V) (twist θ (X ⊔ N.lat) ⊓ sub Z.source ⊔ sub R) - γ.lenHull Λ V fun z => twist θ N.lat ⊔ sub (N.kernel z)| ≤ 8 * θ * e * (Λ * N.rank) := by
  have ⟨⟨cN, n, a, _, r0⟩, ⟨cZ, n', _, _, r0'⟩, dj, _, μ0, _, _, _⟩ := h
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left (Λ0.trans_le hm.1) (by positivity)
  have σ' := mul_le_mul_of_nonneg_left σ Λ0.le
  have key {Y} (k : Y ≤ V) (o') := abs_le.1 (h.abs_len_sub p e0 e1 Λ0 hm (V' := twist θ (X ⊔ N.lat)) (mul_le_of_le_one_right p.le (by linarith))
    ((twist θ).mono (le_sup_of_le_left (k.trans l))) (by within) (by within) o' (by sites))
  have pen : IsPencil Z.sites Z.lat V (twist θ (X ⊔ N.lat) ⊓ sub Z.source ⊔ sub R) := { countable := cZ, within := by rw [lat_smul, pow_unit]; within }
  have ee : θ * e * (e * N.rank) * Λ ≤ θ * e * N.rank * Λ := by gcongr; nlinarith
  have : 0 ≤ θ * e * (Λ * N.rank) := by positivity
  rw [abs_le]; constructor
  · have : (γ.lenHull Λ V (fun z => twist θ N.lat ⊔ sub (N.kernel z)) - 7 * θ * e * (Λ * N.rank)) / m ≤ _ := (pen.le_hallLen fun Y l w o => by
      have x : γ.lenShare (fun z => twist θ N.lat ⊔ sub (N.kernel z)) Y ≤ γ fun z => len Y (twist θ (X ⊔ N.lat) ⊔ sub (N.kernel z)) + len X (N.lat ⊔ sub (N.kernel z)) := by
        refine γ.mono (fun z => ((LenLe.mk (by within) le_rfl).trans ?_).le) (bdd_len ..) ((bdd_len ..).add (bdd_len ..))
        simpa [sup_assoc] using ((LenLe.mk (Y := X) (Z := N.lat ⊔ sub (N.kernel z)) (by within) le_rfl).sup (.of_le le_rfl)).twist θ
      rw [γ.map_add] at x
      rw [div_le_iff₀' m0, mul_add, mul_inv_cancel_left₀ m0.ne', lat_smul, pow_unit]
      have y := γ.lenHull_le Λ (fun z => twist θ N.lat ⊔ sub (N.kernel z)) l
      have z := (key l o).1
      simp only [Weight.lenShare] at x y z σ'
      linarith [mul_le_mul_of_nonneg_left x Λ0.le]).trans hall
    rw [div_le_iff₀' m0, mul_add, ← mul_assoc (m : ℝ) (_ / _), mul_div_cancel₀ _ m0.ne'] at this
    linarith
  · obtain ⟨S, lS, cS, oS⟩ := Lies.exists_countable oV
    have J := γ.isLenMinimiser Λ V fun z => twist θ N.lat ⊔ sub (N.kernel z)
    have oJ := γ.lies_lenMinimiser (M := V) (B := fun z => twist θ N.lat ⊔ sub (N.kernel z)) Λ (cS.union cN) (by sites) fun z => by sites [a z]
    generalize γ.lenMinimiser Λ V _ = Y at J oJ
    have := J.le
    have x := mul_le_mul_of_nonneg_left (len_product_le (X := V) (Y := Y) (G := lat U) (J := (twist θ (X ⊔ N.lat) ⊓ sub Z.source ⊔ sub R).left Unit)
      (Hall.within_unit (by rw [lat_smul, pow_unit]; within)) J.within) m0.le
    rw [Hall.len_product_unit (by rw [lat_smul, pow_unit]; within), Hall.len_product_unit (by rw [lat_smul, pow_unit]; within), span_lat, rU,
      mul_add, mul_inv_cancel_left₀ m0.ne', lat_smul (Y := Y), pow_unit] at x
    have y := len_mono_left (inf_le_inf_left Y (sub.mono lΦ)) (twist θ (X ⊔ N.lat) ⊓ sub Z.source ⊔ sub R)
    have z : γ.lenShare (fun z => twist θ (X ⊔ N.lat) ⊔ sub (N.kernel z)) Y ≤ γ.lenShare (fun z => twist θ N.lat ⊔ sub (N.kernel z)) Y :=
      γ.lenShare_mono (fun z => sup_le_sup_right ((twist θ).mono le_sup_right) _) le_rfl
    linarith [J.eq, (key J.le (by sites)).2, mul_le_mul_of_nonneg_left y m0.le, mul_le_mul_of_nonneg_left z Λ0.le]

theorem Absorbs.sees {Φ : K.Sub (Fin m ⊕ Unit)} (pk : IsPacking Φ) (un : Unimodular Φ) (oΦ : On (Z.sites ∪ Q) Φ) (lΦ : packBase Φ ≤ Z.source) (dQ : Disjoint N.sites Q)
    (hall : ∀ V Y, Lies (Z.sites ∪ Q)ᶜ V → Lies (Z.sites ∪ Q)ᶜ Y → twist θ V ≤ Y →
      hallLen Z.sites Z.lat (m : ℝ)⁻¹ V (Y ⊓ sub Z.source ⊔ sub R) ≤ len (lat (packBase Φ) • V) (Y ⊓ sub Z.source ⊔ sub R) + e * (Λ * N.rank) / m * θ) :
    Sees γ (Z.sites ∪ Q) N Λ θ e (packed Φ ((N.lat ⊓ sub Z.source ⊔ sub R).left (Fin m))) := by
  have ⟨⟨cN, n, a, r, r0⟩, ⟨cZ, n', _, _, r0'⟩, dj, _, μ0, _, cork, _⟩ := h
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Fin.pos_iff_nonempty.2 pk.nonempty)
  have oU := (On _).packBase oΦ
  let G (Y : K.Mod Unit) := packed Φ ((Y ⊓ sub Z.source ⊔ sub R).left (Fin m))
  have mono {Y Y'} (l : Y ≤ Y') : G Y ≤ G Y' := packed_mono fun _ x => mem_left.2 fun k => sup_le_sup_right (inf_le_inf_right _ l) _ (mem_left.1 x k)
  have tw (t Y) : twist t (G Y) = G (twist t Y) := by simp only [G, packed_eq, Hom.map_relImage, twist_sub, Lax.map_left, Hom.map_sup, Hom.map_inf]
  have self {Y : K.Mod Unit} (o : Lies (Z.sites ∪ Q)ᶜ Y) : packed Φ ((Y ⊓ sub Z.source).left (Fin m)) = Y := by
    refine .trans ?_ (packed_left pk un)
    refine ((pk.hom sub).along Unit).pack_eq fun x y r => .trans ?_ (((pk.hom sub).along Unit).mem_pack_iff r).symm
    have := (((pk.hom sub).along Unit).source x).1 ⟨y, r⟩
    rw [← Hom.map_packBase] at this
    rw [left_inf]; exact and_iff_left (mem_left.2 fun k => sub.mono lΦ (mem_pow.1 this ((), k)))
  have down {d x} {Y Y' : K.Mod Unit} (k : Nearly d x Y Y') : Nearly d (m * x) (packed Φ (Y.left (Fin m))) (packed Φ (Y'.left (Fin m))) := by
    simpa only [packed_eq, Nat.card_eq_fintype_card, Fintype.card_fin] using (k.left (Fin m)).relImage _
  have le {Y} (o : Lies (Z.sites ∪ Q)ᶜ Y) : Y ≤ G Y := (self o).ge.trans (packed_mono (by rw [left_sup]; exact le_sup_left))
  have oN : Lies (Z.sites ∪ Q)ᶜ N.lat := by sites
  refine ⟨le oN, fun J o l σ => ?_, fun X o b σ => ?_⟩
  · have := down ((Nearly.nearly_zero_excess (J ⊓ Z.source) R).trans_le (le_sup_right (a := N.lat ⊓ sub Z.source)))
    rw [Hom.map_inf, self (lies_sub.2 o)] at this
    refine this.mono le_rfl ?_
    linarith [mul_le_mul_of_nonneg_left (h.excess_inf_source_le (by sites) l σ) m0.le, mul_pos e0 (mul_pos Λ0 r0),
      mul_le_mul_of_nonneg_right (hm.2.trans (show _ ≤ 3 / 2 * Λ by nlinarith)) (mul_pos e0 r0).le]
  simp only [Space.vanish, vanish_def, twist_zero] at σ ⊢
  have σ' := mul_le_mul_of_nonneg_left σ Λ0.le
  have near : Nearly (θ * e) (7 * e * (Λ * N.rank)) (G (X ⊔ N.lat)) (G N.lat) := by
    have x := (abs_le.1 (h.abs_len_sub p e0 e1 Λ0 hm (V := X) (V' := N.lat ⊔ twist (θ * e) X) le_rfl le_sup_right (by within) (by within) (by sites) (by sites))).2
    have y : γ.lenShare (fun z => N.lat ⊔ twist (θ * e) X ⊔ sub (N.kernel z)) X ≤ γ.lenShare (fun z => N.lat ⊔ sub (N.kernel z)) X :=
      γ.lenShare_mono (fun z => sup_le_sup_right le_sup_left _) le_rfl
    rw [← mul_lat (I := _ ⊔ _), sup_mul_eq, mul_lat, mul_lat, sup_right_comm] at x
    have : Nearly (θ * e) (7 * e * (Λ * N.rank) / m) (X ⊓ sub Z.source) (N.lat ⊓ sub Z.source ⊔ sub R) := .of_len_sup (by positivity) (Within.core_le (by within)) <| by
      rw [Hom.map_inf, twist_sub, mul_div_assoc', le_div_iff₀' m0]; linarith [mul_le_mul_of_nonneg_left y Λ0.le]
    refine (down (this.sup_self.of_le_left ?_)).mono le_rfl (mul_div_cancel₀ _ m0.ne').le
    rw [← mul_lat (I := _ ⊔ _), sup_mul_eq, mul_lat, mul_lat]; order
  have lX : X ≤ G (X ⊔ N.lat) := le_sup_left.trans (le (by sites))
  refine ⟨near.of_le_left lX, fun V G' l oV k near' => ?_⟩
  have kV : twist θ V ≤ twist θ (X ⊔ N.lat) := (twist θ).mono (le_sup_of_le_left l)
  have g {G'} (k : twist θ (G N.lat) ≤ G') : gens V G' ≤ 3 * (Λ * N.rank) := by
    have := down (((Nearly.nearly_zero_excess (N.source ⊓ Z.source) R).trans_le (le_sup_right (a := twist θ N.lat ⊓ sub Z.source))).of_le_left (X := V ⊓ sub Z.source)
      (by rw [Hom.map_inf]; exact inf_le_inf_right _ (within_sub_iff.1 (by within))))
    rw [self oV] at this
    have := (this.trans_le ((tw ..).ge.trans k)).gens_le
    rw [twist_zero] at this
    nlinarith [mul_le_mul_of_nonneg_left cork m0.le, mul_le_mul_of_nonneg_right hm.2 (show 0 ≤ (1 + e) * N.rank by positivity),
      mul_le_mul_of_nonneg_right (show (1 + e) * (1 + e) ≤ 3 by nlinarith) (mul_pos Λ0 r0).le]
  rw [Hom.map_sup, sup_le_iff] at k
  have c₁ := ((near.twist θ).trans_le k.1).len_le k.2 (g k.1)
  have c₂ := (near'.trans_le ((twist θ).mono (mono (le_sup_right (a := X))))).len_le ((twist θ).mono (l.trans lX)) (g ((twist θ).mono (mono le_sup_right))) ⟨θ, k.2⟩
  have c₃ : len V (twist θ (G (X ⊔ N.lat))) = m * len (lat (packBase Φ) • V) (twist θ (X ⊔ N.lat) ⊓ sub Z.source ⊔ sub R) := by
    rw [tw]; exact len_packed_left pk un (Lies.apart oV (lies_sub.2 oΦ) disjoint_compl_left) ⟨θ, le_sup_of_le_left (by rw [Hom.map_inf, twist_sub]; exact inf_le_inf kV (sub.mono lΦ))⟩
  have := abs_le.1 (h.abs_len_sub_hull p e0 e1 Λ0 hm (by simp [pk.rk_base]) oU lΦ dQ o oV b l σ (hall V _ oV (by sites) kV))
  rw [abs_le]; constructor <;> linarith [show 0 ≤ θ * e * (Λ * N.rank) by positivity]

end

theorem Family.exists_sees (F : Family E K) {N Z R : E.Sub Unit} {B : Set Site} {ρ : ℝ} (n : F.neutral N) (z : F.neutral Z) (cost : F.Costs (c * (μ * ρ)) R) (oN : On B N)
    (oZ : On Q Z) (oR : On (B ∪ Q) R) (lB : B ⊆ T) (dQ : Disjoint T Q) (cT : T.Countable) (cQ : Q.Countable) (p : 0 < θ) (e0 : 0 < e) (e1 : e ≤ 1 / 2) (big : 2 ≤ e * Λ)
    (c0 : 0 ≤ c) (μ0 : 0 < μ * ρ) (r0 : 0 < r) (room : μ * ρ ≤ 2 * rk Z) :
    ∃ (S : Set Site) (G : _), S.Countable ∧ Q ⊆ S ∧ Disjoint T S ∧ F.IsBoundedRelationImage (2 * Λ * c) (B ∪ S) G ∧
      ∀ u U A a, Disjoint U S → Absorbs γ ⟨U, F.emb u N, A, r⟩ ⟨Q, F.emb u Z, a, ρ⟩ (F.emb u R) (θ * e) e μ → Sees γ S ⟨U, F.emb u N, A, r⟩ Λ θ e (G u) := by
  have Λ2 : 2 ≤ Λ := by by_contra! h; nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m * (μ * ρ) ∈ Set.Icc Λ ((1 + e) * Λ) := ⟨⌈Λ / (μ * ρ)⌉₊, (div_le_iff₀ μ0).1 (Nat.le_ceil _), by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (a := Λ / (μ * ρ)) (by positivity)).le μ0.le
    rw [add_mul, div_mul_cancel₀ _ μ0.ne'] at this
    linarith [show rk Z ≤ 1 by simpa using rk_le_card Z]⟩
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left (by linarith [hm.1]) μ0.le
  obtain ⟨U, Q', cQ', d, nU, oU, lU, rU, hall⟩ := exists_hall_uniform (K := K) (r := (m : ℝ)⁻¹) (ε := e * (Λ * r) / m) F.rich F.all z oZ cQ cT (by positivity)
    (by rw [inv_le_iff_one_le_mul₀ m0]; nlinarith [hm.1]) (by positivity) fun _ : Unit => relOfMat (1 : Mat Unit Unit) ⊓ Z.comap .fst ⊔ (⊥ : E.Sub Unit).prod R
  obtain ⟨Φ, pk, nΦ, oΦ, rfl⟩ := exists_packing_base (μ := Fin m) F.rich cT nU (by sites) (by simp [rU, m0.ne'])
  obtain ⟨S, lS, cS, oΦ⟩ := On.exists_countable oΦ
  refine ⟨Q ∪ (Q' ∪ S), fun u => packed (F.emb u Φ) ((lat (F.emb u N) ⊓ sub (F.emb u Z) ⊔ sub (F.emb u R)).left (Fin m)), cQ.union (cQ'.union cS), by simp, by sites, ?_,
    fun u U A a dU h => h.sees (Q := Q' ∪ S) p e0 e1 (by positivity) hm (pk.hom (F.emb u).toHom) ((F.trivial u).unimodular nΦ) ((F.emb u).on (by dsimp only; sites))
      (by rw [← Hom.map_packBase]; exact (F.emb u).mono lU) (by dsimp only; sites) fun V Y oV oY k => ?_⟩
  · simp only [packed_eq, ← Hom.map_packAlong (F.emb _).toHom]
    exact (((((F.relationLattice_lat_emb (S := B ∪ (Q ∪ (Q' ∪ S))) (F.of_neutral n) (by sites)).inf (F.relationLattice_sub_emb (F.of_neutral z) (by sites))).sup (F.relationLattice_sub_emb cost (by sites))).left (Fin m)).relImage
      (F.of_neutral (Class.packAlong _ nΦ)) (Class.packAlong _ (by sites))).mono
      (by simp; nlinarith [mul_le_mul_of_nonneg_left (hm.2.trans (show _ ≤ 2 * Λ by nlinarith)) c0])
  · dsimp only at oV oY
    rw [← Hom.map_packBase]
    refine hall (F.emb u) () V Y _ θ (F.trivial u) (by sites) (by sites) ?_ p.le ?_
    · simp only [Hom.map_sup, Lax.map_prod, Lax.map_bot, relImage_sup_prod]; congr 1; ext; simp
    · rw [lat_smul (by sites [(F.emb u).on oZ]), pow_unit, Hom.map_inf, twist_sub]; exact le_sup_of_le_left (inf_le_inf_right _ k)

end Limit
end RankTwoForms.Heights
