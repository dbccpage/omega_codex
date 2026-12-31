import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.GeneralGenerators
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.GaussPointLattice
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.StandardFrameTransport

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {w : Weight P} [w.IsMean] {d h η σ x μ μ' Λ Θ : ℝ} {N N' : Space K P}
  {B B' R R' Q : K.Sub Unit} {D X : K.Mod Unit} {e t : P → ℝ}

theorem Nearly.of_poles {Y Z : K.Mod ι} (p : 0 < d) (s : Y ≤ sub (span Z)) (l : len ((Y ⊔ Z) ⊓ twist (-d) Z) Z ≤ d * x) : Nearly d x Y Z := by
  obtain ⟨E, -, ⟨b⟩⟩ := exists_basis Z
  have k := mul_rk_lead_le (b.down (Y ⊔ Z)) (neg_nonpos.2 p.le)
  rw [← b.down_inf_twist, b.len_down_ball _ _, twist_zero, lead, neg_neg, zero_sub, neg_neg] at k
  have := (((Limit.nearly_ball _).mono le_rfl (le_of_mul_le_mul_left (k.trans l) p)).of_twist_left p.le).relImage (sub b.rel)
  rw [b.image, ← Basis.up, b.up_down] at this
  exact this.of_le_left (le_sup_of_le_left (le_inf le_sup_left s))

namespace Limit

variable (w) in
structure Full (N : Space K P) (B R : K.Sub Unit) (d μ η : ℝ) : Prop where
  valid : N.Valid
  depth : 0 < d
  pos : 0 < μ
  le : B ≤ N.source
  hull : d * (μ * N.rank - η) ≤ w.lenHull μ (lat B) (N.vanish fun _ => d)
  corank : exc N.source R ≤ μ * N.rank + η
  share : μ * w.share N.kernel R ≤ η

theorem lenShare_inf_sup (l : X ≤ N.lat) (R : K.Sub Unit) {a} (k : ∀ z, t z ∈ Set.Icc a Θ) (p : 0 ≤ Θ) :
    w.lenShare (N.vanish t) (N.lat ⊓ (X ⊔ sub R)) ≤ w.lenShare (N.vanish t) X + Θ * w.share N.kernel R := by
  have b := Bdd.of_mem k
  rw [Weight.share, ← w.const_mul, Weight.lenShare, Weight.lenShare, ← w.map_add]
  refine w.mono (fun z => ?_) (bdd_len ..) ((bdd_len ..).add (by fun_prop))
  have := ((((Nearly.nearly_zero_excess R (N.kernel z)).trans_le (Z := N.vanish t z) le_sup_right).sup_left X).lenLe_inf (le_sup_of_le_right (twist_le_vanish (k z).2)) le_rfl).trans
    ((LenLe.mk (Y := X) (Z := N.vanish t z) (by unfold Space.vanish vanish; within) le_rfl).sup (.of_le le_rfl))
  linarith [this.le]

namespace Full
variable (f : Full w N B R d μ η)
include f

theorem nonneg : 0 ≤ η := (mul_nonneg f.pos.le (w.nonneg fun _ => exc_nonneg ..)).trans f.share

theorem hull_le {Y} (i : Y ≤ N.lat) (l : X ≤ N.lat) (p : 0 ≤ Θ) :
    w.lenHull μ Y (N.vanish fun _ => Θ) ≤ len Y (X ⊔ (twist Θ N.lat ⊔ sub R)) + μ * w.lenShare (N.vanish fun _ => Θ) X + Θ * η := by
  have μ0 := f.pos
  have a := lenShare_inf_sup (w := w) (t := fun _ => Θ) (sup_le l (twist_le _ p)) R (fun _ => ⟨p, le_rfl⟩) p
  rw [w.lenShare_sup_of_le fun _ => le_sup_left, sup_assoc] at a
  have b := w.lenShare_le_lenShare (N.vanish fun _ => Θ) (inf_le_inf_right (X ⊔ (twist Θ N.lat ⊔ sub R)) i)
  linarith [w.lenHull_le_inf μ Y (N.vanish fun _ => Θ) (X ⊔ (twist Θ N.lat ⊔ sub R)), mul_le_mul_of_nonneg_left (b.trans a) μ0.le, mul_le_mul_of_nonneg_left f.share p]

theorem len_le (l : X ≤ N.lat) (p : d ≤ Θ) : len X (twist Θ N.lat ⊔ sub R) ≤ μ * w.lenShare (N.vanish fun _ => Θ) X + 3 * Θ * η := by
  have μ0 := f.pos; have d0 := f.depth
  have q := d0.trans_le p
  have a := len_eq_of_le_left l (twist Θ N.lat ⊔ sub R)
  rw [len_target _ _ q.le, span_lat] at a
  have b := f.hull.trans (w.lenHull_mono le_rfl (lat_mono f.le) fun _ => le_rfl)
  rw [← w.mul_hullAt ..] at b
  have c := mul_le_mul_of_nonneg_left ((le_of_mul_le_mul_left b d0).trans (w.hullAt_mono p le_rfl ..)) q.le
  rw [w.mul_hullAt ..] at c
  linarith [f.hull_le le_rfl l q.le, mul_le_mul_of_nonneg_left f.corank q.le]

theorem fills : Nearly d (3 * η) N.lat (lat B ⊔ sub R) := .of_len_sup f.depth (by simp) <| by
  have q := f.depth.le
  have a := len_eq_of_le_left (lat_mono f.le) (twist d N.lat ⊔ sub R)
  have b := f.hull_le (lat_mono f.le) bot_le q
  rw [len_target _ _ q, span_lat, ← sup_assoc, sup_right_comm] at a
  rw [bot_sup_eq, w.lenShare_bot] at b
  linarith [f.hull, mul_le_mul_of_nonneg_left f.corank q]

theorem spans : exc N.source (B ⊔ R) ≤ 3 * η := by simpa using f.fills.excess_span_le

theorem mul_rank_sub_le_excess : μ * N.rank - 2 * η ≤ exc B R := by
  have b := f.hull_le (lat_mono f.le) bot_le f.depth.le
  have a := len_le_of_sub_le (Y := lat B) (C := R) (Z := twist d N.lat ⊔ sub R) f.depth.le (le_sup_of_le_left ((twist d).mono (lat_mono f.le))) le_sup_right
  rw [bot_sup_eq, w.lenShare_bot] at b
  rw [span_lat] at a
  exact le_of_mul_le_mul_left (by linarith [f.hull]) f.depth

end Full

variable (w) in
structure Embeds (N N' : Space K P) (e : P → ℝ) (h σ : ℝ) : Prop where
  le : N.source ≤ N'.source
  kernel (z) : N.kernel z ≤ N'.kernel z
  rank : N.rank = N'.rank
  mem (z) : e z ∈ Set.Icc (-h) h
  sound : w.lenShare (N'.vanish e) N.lat ≤ σ
  complete : (w fun z => len (twist (e z) N'.lat) (N.lat ⊔ N'.vanish (fun z => h + e z) z)) ≤ σ

theorem Embeds.lenShare_le (g : Embeds w N N' e h σ) (n : N.Valid) (n' : N'.Valid) (l : X ≤ N.lat) (k : ∀ z, t z ∈ Set.Icc 0 h) :
    w.lenShare (N'.vanish fun z => t z + e z) X ≤ w.lenShare (N.vanish t) X + σ ∧ w.lenShare (N.vanish t) X ≤ w.lenShare (N'.vanish fun z => t z + e z) X + 2 * σ := by
  have bt := Bdd.of_mem k; have be := Bdd.of_mem g.mem
  have i : N.lat ≤ N'.lat := lat_mono g.le
  have a (z) : LenLe (len N.lat (N'.vanish e z)) (N.vanish t z) (N'.vanish (fun z => t z + e z) z) := by
    simpa [vanish, twist_twist] using ((LenLe.mk (Y := N.lat) (Z := twist (e z) N'.lat ⊔ sub (N'.kernel z)) (by within) le_rfl).twist (t z)).sup_sup (.of_le (sub.mono (g.kernel z)))
  constructor
  · have := w.mono (fun z => ((LenLe.mk (Y := X) (by unfold Space.vanish vanish; within) le_rfl).trans (a z)).le) (bdd_len ..) ((bdd_len ..).add (bdd_len ..))
    rw [w.map_add] at this
    exact this.trans (add_le_add le_rfl g.sound)
  · have b (z) : len X (N.vanish t z) ≤ len X (N'.vanish (fun z => t z + e z) z) +
        (len N.lat (N'.vanish e z) + len (twist (e z) N'.lat) (N.lat ⊔ N'.vanish (fun z => h + e z) z)) := by
      have a := ((a z).of_le_left (inf_le_right (a := N.lat))).le
      simp only [Space.vanish, vanish] at a ⊢
      refine (((LenLe.mk (by within) le_rfl).inf_self.trans_le (inf_le_inf_right _ l)).trans ⟨by within, ?_⟩).le
      have x := len_inf_eq N.lat (twist (t z) N.lat ⊔ sub (N.kernel z)) (twist (t z + e z) N'.lat ⊔ sub (N'.kernel z))
      rw [inf_comm, len_inf_eq _ _ _, len_target N.lat _ (k z).1, span_lat, n.rank_eq, g.rank] at x
      have y := (((LenLe.mk (Y := twist (e z) N'.lat) (Z := N.lat ⊔ (twist (h + e z) N'.lat ⊔ sub (N'.kernel z))) (by within) le_rfl)).trans
        ((LenLe.mk (Z := twist (t z + e z) N'.lat ⊔ sub (N'.kernel z)) (by within) le_rfl).sup (.of_le (by gcongr; exact (k z).2)))).le
      have u := len_target (twist (e z) N'.lat) (N'.kernel z) (k z).1
      rw [twist_twist, span_twist, span_lat, n'.rank_eq] at u
      linarith
    have := w.mono b (bdd_len ..) ((bdd_len ..).add ((bdd_len ..).add (bdd_len_twist ..)))
    rw [w.map_add, w.map_add] at this
    exact this.trans (add_le_add le_rfl ((add_le_add g.sound g.complete).trans (two_mul σ).ge))

theorem Embeds.divide {H} (g : Embeds w N N' e H σ) (hm : ∀ z, h - e z ∈ Set.Icc 0 H) (hH : h ≤ H) {d₀} (f : Full w N B R d₀ μ η) (f' : Full w N' B' R' d₀ μ' η) (dd : d₀ ≤ d)
    (k : Deep w (N.vanish fun z => h - e z) Λ x N.lat D) (lD : D ≤ N.lat)
    (wD : N.lat ≲ D) (lB : B ≤ B') (lR : R ≤ R') (lQ : Q ≤ B' ⊓ R') (rQ : exc B' Q ≤ μ' * N'.rank + η) (dh : d ≤ h) (lμ : μ ≤ Λ) (lμ' : μ' ≤ Λ) (small : Λ * σ ≤ x)
    (small' : Λ * (H * w.share N'.kernel R') ≤ x) (hη : H * η ≤ x) :
    Nearly (2 * d) (17 * (x / d)) (twist h (sub B ⊓ (lat B' ⊔ sub Q))) (D ⊔ sub R) ∧ Nearly (2 * d) (18 * (x / d)) D (twist h (sub B ⊓ (lat B' ⊔ sub Q)) ⊔ sub R) := by
  have d0 := f.depth.trans_le dd
  have h0 := d0.trans_le dh
  have Λ0 := f.pos.trans_le lμ
  replace hη := (mul_le_mul_of_nonneg_right hH f.nonneg).trans hη
  replace small' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH (w.share_nonneg ..)) Λ0.le).trans small'
  have x0 := (mul_nonneg h0.le f.nonneg).trans hη
  have dη := (mul_le_mul_of_nonneg_right dh f.nonneg).trans hη
  have ηx := (le_div_iff₀' d0).2 dη
  have := div_nonneg x0 d0.le
  have dx := mul_div_cancel₀ x d0.ne'
  have be := Bdd.of_mem g.mem
  have i : N.lat ≤ N'.lat := lat_mono g.le
  have m {X} (l : X ≤ N.lat) := g.lenShare_le (t := fun z => h - e z) f.valid f'.valid l hm
  simp only [sub_add_cancel] at m
  simp only [Hom.map_inf, Hom.map_sup, twist_sub]
  have top : sub B ⊓ (twist h (lat B') ⊔ sub Q) ⊔ sub R ≤ twist h N'.lat ⊔ sub R' :=
    sup_le (inf_le_of_right_le (sup_le_sup ((twist h).mono (lat_mono f'.le)) (sub.mono (lQ.trans inf_le_right)))) (le_sup_of_le_right (sub.mono lR))
  constructor
  · have lY : sub B ⊓ (twist h (lat B') ⊔ sub Q) ≤ sub N.source := inf_le_of_left_le (sub.mono f.le)
    generalize sub B ⊓ (twist h (lat B') ⊔ sub Q) = Y at top lY
    have a : Nearly d (9 * (x / d)) Y (N.lat ⊔ sub R) := .of_poles d0 (lY.trans (sub.mono (by simp))) <| by
      have b := lenShare_inf_sup (w := w) (t := fun z => d + e z) (Θ := 2 * h) (sup_le ((twist_le _ d0.le).trans i) (twist_le _ (add_pos d0 h0).le)) R'
        (a := -H) (fun z => ⟨by linarith [(g.mem z).1], by linarith [(hm z).1]⟩) (by positivity)
      rw [w.lenShare_sup_of_le fun z => twist_le_vanish (by linarith [(hm z).1])] at b
      have c := (g.lenShare_le (t := fun _ => d) f.valid f'.valid (twist_le _ d0.le) fun _ => ⟨d0.le, dh.trans hH⟩).1
      rw [w.lenShare_eq_zero (B := N.vanish _) fun _ => le_sup_left] at c
      generalize hZ : twist d N.lat ⊔ twist (d + h) N'.lat ⊔ sub R' = Z at b
      have s := (g.lenShare_le (t := fun _ => d) f.valid f'.valid (inf_le_left (b := Z)) fun _ => ⟨d0.le, dh.trans hH⟩).2
      have s' := w.lenShare_le_lenShare (N'.vanish fun z => d + e z) (inf_le_inf_right Z i)
      have l := ((LenLe.mk (by within) (f.len_le (inf_le_left (b := Z)) dd)).sup (.of_le le_sup_right)).twist (-d)
      simp only [Hom.map_sup, twist_twist, neg_add_cancel, twist_zero, twist_sub] at l
      refine (l.of_le_left ?_).le.trans ?_
      · simp only [← hZ, Hom.map_sup, Hom.map_inf, twist_twist, neg_add_cancel, neg_add_cancel_left, twist_zero, twist_sub]
        rw [inf_comm (twist (-d) N.lat), inf_sup_assoc_of_le _ (le_sup_of_le_right (sub.mono lR))]; order
      · nlinarith [mul_le_mul_of_nonneg_right lμ (w.lenShare_nonneg (N.vanish fun _ => d) (N.lat ⊓ Z)),
          mul_le_mul_of_nonneg_left (show w.lenShare (N.vanish fun _ => d) (N.lat ⊓ Z) ≤ 3 * σ + 2 * h * w.share N'.kernel R' by linarith) Λ0.le]
    have b : Nearly d (8 * (x / d)) (N.lat ⊓ (Y ⊔ sub R)) D := .of_len d0 <| by
      have b := lenShare_inf_sup (w := w) (t := fun _ => h) (twist_le N'.lat h0.le) R' (fun _ => ⟨h0.le, le_rfl⟩) h0.le
      rw [w.lenShare_eq_zero (B := N'.vanish _) (Y := twist h N'.lat) fun _ => le_sup_left] at b
      have s := (m (inf_le_left (b := Y ⊔ sub R))).2.trans (add_le_add ((w.lenShare_le_lenShare _ (inf_le_inf i top)).trans b) le_rfl)
      linarith [w.lenHull_le Λ (N.vanish fun z => h - e z) (sup_le (inf_le_left (b := Y ⊔ sub R)) lD), len_eq_of_le_left (inf_le_left (a := N.lat) (b := Y ⊔ sub R)) D, k.share, k.len,
        mul_le_mul_of_nonneg_left ((w.lenShare_sup_le _ _ D).trans (add_le_add s le_rfl)) Λ0.le]
    refine ((a.inf_self.trans_le ?_).trans (b.sup_right _)).mono
    rw [inf_comm N.lat, inf_sup_assoc_of_le _ le_sup_right]; order
  · have a : Nearly d (5 * (x / d)) D (twist h N'.lat ⊔ sub R') := .of_len d0 <| by
      linarith [f'.len_le (lD.trans i) (dd.trans dh), mul_le_mul lμ' (m lD).1 (w.lenShare_nonneg ..) Λ0.le, k.share]
    replace a := a.trans ((f'.fills.twist h).sup_right _)
    have q : Nearly 0 (3 * η) (sub (B' ⊓ R')) (sub Q) := (Nearly.nearly_zero_excess ..).mono le_rfl <| by
      have := f'.mul_rank_sub_le_excess
      rw [excess_of_ge₂ (lQ.trans inf_le_left)] at rQ
      rw [excess_eq_rank_sub_rank_inf₂] at this
      rw [excess_of_ge₂ lQ]; linarith
    replace a := ((((a.sup_right (sub R')).inf_right (sub B')).trans_le (by
      rw [Hom.map_sup, twist_sub, sup_right_idem, sup_right_idem, sup_inf_assoc_of_le _ (twist_le_sub.2 (lat_le_sub _)), Hom.map_inf, inf_comm])).trans
        (q.sup_left (twist h (lat B')))).inf_left (sub B)
    refine (((((Nearly.nearly_zero_excess N.source (B ⊔ R)).mono le_rfl f.spans).of_le_left (lD.trans (lat_le_sub _))).inf_self.trans_le ?_).trans (a.sup_right _)).mono
    rw [inf_comm _ (sub B'), ← inf_assoc, inf_of_le_left (sub.mono lB), inf_comm (sub B), inf_sup_assoc_of_le _ (le_sup_of_le_right (sub.mono lR)), Hom.map_sup]
    exact inf_le_inf_right _ le_sup_left

end Limit
end RankTwoForms.Heights
