import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.MinimiserKernelSum
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.DirectSumInvariance
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Hull
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.ChangeOfBasis

noncomputable section
namespace RankTwoForms.Heights.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField ValuedField.Hall FinModule
variable {K : Lin} [Tensor K] [ValuedField K] {P α μ : Type} [Finite μ] {γ : Weight P} {T U : Set Site} {e ε η σ x u v θ t Λ : ℝ} {M M' D S Y W Z : K.Mod Unit}
  {B B' : Option α → P → K.Mod Unit} {C : α → K.Sub Unit} {J : α → K.Mod Unit} {Λ' : α → ℝ} {c : ℝ}

@[simps] def moduleOf (θ : ℝ) (D S : K.Mod Unit) (J : α → K.Mod Unit) (u : ℝ) : FinModule K (Option α) Unit := ⟨D ⊓ twist (-θ) S, (·.elim S (J · ⊔ S)), u⟩

structure Deep (γ : Weight P) (B : P → K.Mod Unit) (Λ x : ℝ) (M D : K.Mod Unit) : Prop where
  share : Λ * γ.lenShare B D ≤ x
  len : len M D ≤ γ.lenHull Λ M B + x

structure Sharp (γ : Weight P) (B : Option α → P → K.Mod Unit) (C : α → K.Sub Unit) (Λ : ℝ) (Λ' : α → ℝ) (θ c ε x v : ℝ) (M D S : K.Mod Unit) (J : α → K.Mod Unit) :
    Prop where
  le : S ≤ D
  le_frame : D ≤ M
  within : M ≲ S
  withinAll (b) : M ≲ᵤ B b
  short : len (D ⊓ twist (-θ) S) S ≤ v * (θ + ε)
  big : v * (θ - ε) ≤ len (D ⊓ twist (-(3 * θ)) S) (twist (-(2 * θ)) S)
  flat : Deep γ (B none) Λ (v * ε) (D ⊓ twist (-θ) S) S
  tight (i) : Tight γ (Λ' i) c (v * x) (D ⊓ twist (-θ) S ⊓ sub (C i)) (B (some i)) (J i)

theorem Deep.mono {B} (h : Deep γ B Λ x M D) (l : x ≤ e) : Deep γ B Λ e M D := ⟨h.1.trans l, by linarith [h.2]⟩

theorem Sharp.mono (h : Sharp γ B C Λ Λ' θ c ε x v M D S J) (l : ε ≤ e) (k : x ≤ η) (p : 0 ≤ v) : Sharp γ B C Λ Λ' θ c e η v M D S J :=
  have l := mul_le_mul_of_nonneg_left l p
  { h with short := by linarith [h.short], big := by linarith [h.big], flat := h.flat.mono l, tight i := (h.tight i).mono (by gcongr) }

theorem Deep.congr {B B' : P → K.Mod Unit} (h : Deep γ B Λ x M D) (l : D ≤ M) (k : ∀ z, M ⊓ B z = M ⊓ B' z) : Deep γ B' Λ x M D :=
  ⟨by simpa only [← γ.lenShare_inf_kernel l B, k, γ.lenShare_inf_kernel l B'] using h.1, γ.lenHull_congr k ▸ h.2⟩

theorem Sharp.congr (h : Sharp γ B C Λ Λ' θ c ε x v M D S J) (k : ∀ b z, M ⊓ B b z = M ⊓ B' b z) : Sharp γ B' C Λ Λ' θ c ε x v M D S J :=
  have e {Y} (l : Y ≤ D) (b z) : Y ⊓ B b z = Y ⊓ B' b z := by rw [← inf_of_le_left (l.trans h.le_frame), inf_assoc, inf_assoc, k]
  { h with
    withinAll b := let ⟨t, p, l⟩ := (h.withinAll b).exists_pos; ⟨t, fun z => ((le_inf (twist_le M p.le) (l z)).trans (k b z).le).trans inf_le_right⟩
    flat := ⟨γ.lenShare_congr (e h.le _) ▸ h.flat.1, γ.lenHull_congr (e inf_le_left _) ▸ h.flat.2⟩
    tight i := (h.tight i).congr (e (inf_le_of_left_le inf_le_left) _) }

theorem sup_inf_pad {C : K.Sub Unit} (a : Apart Y (sub C) := by sites) (b : Apart Z (sub C) := by sites) : (Y ⊔ Z) ⊓ sub C = Y ⊓ sub C ⊔ Z ⊓ sub C := by
  rw [← mul_lat, sup_mul_eq, mul_lat, mul_lat]

theorem lenHull_carry {B B' : P → K.Mod Unit} {Y'} (w : M ≲ᵤ B) (s : ∀ Y' ≤ M', ∀ Y ≤ M ⊓ (Y' ⊔ Z), γ.lenShare B Y ≤ γ.lenShare B' Y' + σ) (q : 0 ≤ Λ) (l : Y ≤ M)
    (l' : Y' ≤ M') (k : LenLe η Y (Y' ⊔ Z)) : γ.lenHull Λ Y B - (η + Λ * σ) ≤ γ.lenHull Λ Y' B' := γ.le_lenHull fun I i j => by
  have k := k.trans ((LenLe.mk j le_rfl).sup_right Z)
  linarith [γ.lenHull_le_inf Λ Y B (I ⊔ Z) k.within, k.le, mul_le_mul_of_nonneg_left (s I (i.trans l') _ (inf_le_inf_right _ l)) q]

theorem Deep.carry {B B' : P → K.Mod Unit} (h : Deep γ B Λ x M D) (l : D ≤ M) (j : M ≲ D) (w : M ≲ᵤ B) (fill : LenLe η M (M' ⊔ Z)) (fill' : LenLe η M' (M ⊔ Z))
    (s : ∀ Y ≤ M, ∀ Y' ≤ M' ⊓ (Y ⊔ Z), γ.lenShare B' Y' ≤ γ.lenShare B Y + σ) (s' : ∀ Y' ≤ M', ∀ Y ≤ M ⊓ (Y' ⊔ Z), γ.lenShare B Y ≤ γ.lenShare B' Y' + σ)
    (q : 0 ≤ Λ) (small : Λ * σ ≤ η) : Deep γ B' Λ (x + 3 * η) M' (M' ⊓ (D ⊔ Z)) :=
  ⟨by linarith [mul_le_mul_of_nonneg_left (s D l _ le_rfl) q, h.share, fill.nonneg],
    by linarith [(fill'.trans ((LenLe.mk j h.len).sup_right Z)).inf_self.le, lenHull_carry w s' q le_rfl le_rfl fill]⟩

set_option maxHeartbeats 600000 in
theorem Sharp.carry (h : Sharp γ B C Λ Λ' θ c ε x v M D S J) (fill : LenLe (v * η) M (M' ⊔ Z)) (null : LenLe (v * η) (M ⊓ Z) S) (w : M ⊔ M' ≲ Z) (w' : ∀ b, M' ≲ᵤ B' b)
    (s : ∀ b, ∀ Y ≤ M, ∀ Y' ≤ M' ⊓ (Y ⊔ Z), γ.lenShare (B' b) Y' ≤ γ.lenShare (B b) Y + σ)
    (s' : ∀ b, ∀ Y' ≤ M', ∀ Y ≤ M ⊓ (Y' ⊔ Z), γ.lenShare (B b) Y ≤ γ.lenShare (B' b) Y' + σ) (Λ0 : 0 ≤ Λ) (small : Λ * σ ≤ v * η)
    (small' : ∀ i, 0 ≤ Λ' i ∧ Λ' i * σ ≤ v * η) (c0 : 0 < c) (c1 : c ≤ 1)
    (p : 0 < θ) (u0 : 0 < u) (oC : ∀ i, On T (C i)) (oD : ValuedField.Lies Tᶜ D) (oS : ValuedField.Lies Tᶜ S) (oM : ValuedField.Lies Tᶜ M')
    (oZ : ValuedField.Lies Tᶜ Z) :
    Sharp γ B' C Λ Λ' θ c (ε + 3 * η) (x + 6 * η / c) v M' (M' ⊓ (D ⊔ Z)) (M' ⊓ (S ⊔ Z)) (fun i => M' ⊓ (J i ⊔ Z) ⊓ sub (C i)) ∧
      Alike T (2 * (v * η) / u) (moduleOf θ D S J u) (moduleOf θ (M' ⊓ (D ⊔ Z)) (M' ⊓ (S ⊔ Z)) (fun i => M' ⊓ (J i ⊔ Z) ⊓ sub (C i)) u) := by
  obtain ⟨lS, lD, wS, wB, short, big, flat, tight⟩ := h
  have η0 := fill.nonneg
  let f (Y : K.Mod Unit) := M' ⊓ (Y ⊔ Z)
  have fwd {e Y W} (h : LenLe e Y W) : LenLe e (f Y) (f W) := (h.sup_right Z).inf_left M'
  have mod (Y M' Z : K.Mod Unit) : Y ⊓ (M' ⊔ Z) ≤ M' ⊓ (Y ⊔ Z) ⊔ Z := by rw [inf_comm M', inf_sup_assoc_of_le _ le_sup_right]; order
  have back {Y} (l : Y ≤ M) : LenLe (v * η) Y (f Y ⊔ Z) := (fill.of_le_left l).inf_self.trans_le (mod ..)
  have drop {W} (a : S ≤ W) (l : W ≤ M) : LenLe (v * η) (M ⊓ (W ⊔ Z)) W := by
    rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm]; exact (null.sup_left W).trans_le (sup_le le_rfl a)
  have a₁ {t} (p : 0 ≤ t) : f (D ⊓ twist (-t) S) ≤ f D ⊓ twist (-t) (f S) := le_inf (inf_le_inf_left _ (sup_le_sup_right inf_le_left _)) <| twist_le_iff.1 <| by
    simp only [f]; rw [Hom.map_inf, Hom.map_sup]; exact inf_le_inf (twist_le _ p) (sup_le_sup (twist_le_iff.2 inf_le_right) (twist_le _ p))
  have a₂ {t} (p : 0 ≤ t) : LenLe (v * η) (f D ⊓ twist (-t) (f S)) (f (D ⊓ twist (-t) S)) := (fwd (((drop le_rfl (lS.trans lD)).twist (-t)).inf_left D)).of_le_left <| by
    have l := le_twist Z (neg_nonpos.2 p)
    simp only [f, Hom.map_inf, Hom.map_sup]
    rw [← inf_assoc D, inf_of_le_left (lD.trans (le_twist M (neg_nonpos.2 p))), inf_comm D, inf_sup_assoc_of_le _ (le_sup_of_le_right l)]; order
  set L := D ⊓ twist (-θ) S with hL
  have lL : L ≤ M := inf_le_left.trans lD
  have oL : ValuedField.Lies Tᶜ L := Class.inf _ oD (lies_twist.2 oS)
  have oL' : ValuedField.Lies Tᶜ (f D ⊓ twist (-θ) (f S)) := Class.inf _ (Class.inf _ oM (Class.sup _ oD oZ)) (lies_twist.2 (Class.inf _ oM (Class.sup _ oS oZ)))
  have ap (i) {Y : K.Mod Unit} (o : ValuedField.Lies Tᶜ Y) : Apart Y (sub (C i)) := Apart.symm ⟨T, lies_sub.2 (oC i), o⟩
  have hull (b) {Λ Y Y'} := lenHull_carry (Λ := Λ) (Y := Y) (Y' := Y') (η := v * η) (wB b) (s' b)
  have len' := ((a₂ p.le).trans (fwd (LenLe.mk (Y := L) (Z := S) (by within) le_rfl))).le
  have bL := (back lL).trans_le (sup_le_sup_right (a₁ p.le) _)
  have lL' : f D ⊓ twist (-θ) (f S) ≤ M' := inf_le_of_left_le inf_le_left
  refine ⟨⟨inf_le_inf_left _ (sup_le_sup_right lS _), inf_le_left, by within, w', by linarith, ?_, ⟨?_, ?_⟩, fun i => ?_⟩, ?_⟩
  · have k := (LenLe.mk (Y := f D ⊓ twist (-(3 * θ)) (f S)) (Z := twist (-(2 * θ)) (f S)) (by simp only [f]; within) le_rfl).inf_self.trans_le (inf_le_inf_right _ inf_le_left)
    replace k := (back (inf_le_of_left_le lD)).trans (((k.trans (a₂ (by positivity))).of_le_left (a₁ (by positivity))).sup_right Z)
    replace k := (k.inf_self.trans_le (inf_le_inf (inf_le_of_left_le lD) (sup_le inf_le_right le_sup_right))).trans (drop (le_inf lS (le_twist _ (by linarith))) (inf_le_of_left_le lD))
    linarith [(k.trans_le inf_le_right).le]
  · linarith [mul_le_mul_of_nonneg_left (s none S (lS.trans lD) _ le_rfl) Λ0, flat.share]
  · linarith [hull none Λ0 lL lL' bL, flat.len]
  · obtain ⟨l, j, cost⟩ := tight i
    have k := ((a₂ p.le).inf_right (sub (C i))).trans (((fwd (LenLe.mk j le_rfl)).inf_right (sub (C i))).of_le_left (by
      simp only [f]; rw [inf_assoc, sup_inf_pad (ap i oL) (ap i oZ)]; order))
    refine ⟨inf_le_inf_right _ (le_trans (inf_le_inf_left _ (sup_le_sup_right (l.trans inf_le_left) _)) (a₁ p.le)), k.within, fun t a => ?_⟩
    have ⟨t₁, t₂⟩ := abs_le.1 a.le
    have t0 : 0 ≤ 1 + t := by linarith
    have q := mul_nonneg t0 (small' i).1
    have h := hull (some i) (Y' := f D ⊓ twist (-θ) (f S) ⊓ sub (C i)) q (inf_le_of_left_le lL) (inf_le_of_left_le lL') ((bL.inf_right (sub (C i))).trans_le (by
      rw [sup_inf_pad (ap i oL') (ap i oZ)]; exact sup_le_sup_left inf_le_left _))
    have : c * (v * (x + 6 * η / c)) = c * (v * x) + 6 * (v * η) := by field_simp
    linarith [cost a, k.le, mul_le_mul_of_nonneg_left (s (some i) (J i) (l.trans (inf_le_of_left_le lL)) _ (inf_le_left (b := sub (C i)))) q,
      mul_le_mul_of_nonneg_left (small' i).2 t0, mul_le_of_le_one_left η0 (t₂.trans c1)]
  have rel (x y) : ((Z.comap (.fst - .snd : Mat (Unit ⊕ Unit) Unit)) ⊓ L.prod (f D ⊓ twist (-θ) (f S))).Rel x y ↔ x - y ∈ Z ∧ x ∈ L ∧ y ∈ f D ⊓ twist (-θ) (f S) := by
    rw [rel_inf, rel_prod]; simp [Lin.Sub.Rel]
  refine Matches.alike (ε := 2 * (v * η)) (Γ := Z.comap (.fst - .snd) ⊓ L.prod (f D ⊓ twist (-θ) (f S))) ⟨inf_le_right, ?_, ?_, fun i => ?_, fun i => ?_⟩ (Class.inf _ (Class.comap _ oZ) (Class.prod _ oL oL')) u0 rfl
    (div_mul_cancel₀ _ u0.ne').ge
  · refine (bL.inf_self.trans_le fun x ⟨a, b⟩ => ?_).mono
    obtain ⟨y, b', z, m, rfl⟩ := mem_sup.1 b
    exact mem_map_fst.2 ⟨y, (rel ..).2 ⟨by simpa, a, b'⟩⟩
  · refine ((a₂ p.le).inf_self.trans_le fun x ⟨a, b⟩ => ?_).mono
    obtain ⟨y, b', z, m, rfl⟩ := mem_sup.1 b.2
    exact mem_map_snd.2 ⟨y, (rel ..).2 ⟨by simpa, b', a⟩⟩
  · have k : LenLe (2 * (v * η)) (i.elim S (J · ⊔ S)) (i.elim (f S) (fun i => f (J i) ⊓ sub (C i) ⊔ f S) ⊔ Z) := by
      obtain _ | i := i
      · exact (back (lS.trans lD)).mono
      have k := ((fill.inf_right (sub (C i))).of_le_left ((tight i).1.trans (inf_le_inf_right _ lL))).inf_self
      rw [sup_inf_pad (ap i oM) (ap i oZ)] at k
      exact (((k.trans_le (mod ..)).sup_sup (back (lS.trans lD))).trans_le (by simp only [Option.elim, f]; order)).mono
    refine ((fwd k).trans_le ?_).of_le_left fun y m => ?_
    · change M' ⊓ _ ≤ _
      rw [sup_right_idem, inf_comm, sup_inf_assoc_of_le _ (by cases i <;> simp only [Option.elim, f] <;> order)]
      cases i <;> simp only [Option.elim, f, moduleOf_rel] <;> order
    obtain ⟨x, a, r⟩ := mem_relImage.1 m
    rw [rel] at r
    exact ⟨lL' r.2.2, mem_sup.2 ⟨x, a, _, neg_mem r.1, by simp⟩⟩
  · have k := drop (W := i.elim S (J · ⊔ S)) (by cases i <;> simp) (i.rec (lS.trans lD) fun i => sup_le ((tight i).1.trans (inf_le_of_left_le lL)) (lS.trans lD))
    refine (k.of_le_left fun x m => ?_).mono
    obtain ⟨y, a, r⟩ := mem_relPreimage.1 m
    rw [rel] at r
    have l : i.elim (f S) (fun i => f (J i) ⊓ sub (C i) ⊔ f S) ⊔ Z ≤ i.elim S (J · ⊔ S) ⊔ Z := by cases i <;> simp only [Option.elim, f] <;> order
    exact ⟨lL r.2.1, l (mem_sup.2 ⟨y, a, _, r.1, by simp⟩)⟩

theorem graphIso_packAlong {Φ : K.Sub (μ ⊕ Unit)} (p : IsPacking Φ) : GraphIso (packAlong Unit Φ) ⊥ ((packBase Φ).pow _) ⊥ ⊤ :=
  have q := p.along Unit
  ⟨q.map_fst, eq_bot_iff.2 fun _ m => mem_bot.2 ((q.zero_iff (y := 0) (by simpa using m)).2 rfl), q.map_snd,
    eq_bot_iff.2 fun _ m => mem_bot.2 ((q.zero_iff (x := 0) (by simpa using m)).1 rfl)⟩

theorem withinAll_left {B : P → K.Mod Unit} (w : Y ≲ᵤ B) : Y.left μ ≲ᵤ fun z => (B z).left μ :=
  w.imp fun _ h z => by rw [Lax.map_left]; exact fun _ m => mem_left.2 fun k => h z (mem_left.1 m k)

theorem lenHull_left [Nonempty μ] {B : P → K.Mod Unit} (c : U.Countable) (y : ValuedField.Lies U Y) (b : ∀ z, ValuedField.Lies U (B z)) (w : Y ≲ᵤ B) (l : 0 ≤ Λ) :
    γ.lenHull Λ (Y.left μ) (fun z => (B z).left μ) = Nat.card μ * γ.lenHull Λ Y B := by
  obtain ⟨Φ, h, n, f⟩ : ∃ Φ : K.Sub (μ ⊕ Unit), IsPacking Φ ∧ Unimodular Φ ∧ On Uᶜ Φ := by
    obtain ⟨Φ, h, n⟩ := (const_isRich (K := K)).1 μ
    obtain ⟨g, -, f⟩ := exists_perm_off (X := (⊤ : K.Sub Unit)) c (Class.top _) Φ
    exact ⟨_, h.perm g, unimodular_const (Data.const.perm_mem g n), f⟩
  have o := (On _).packBase f
  have w := withinAll_left (μ := μ) w
  have a := γ.lenHull_relImage (graphIso_packAlong h) Λ (M := Y.left μ ⊓ (sub (packBase Φ)).pow _) (by rw [Lax.map_pow]; exact inf_le_right) fun z => (B z).left μ
  have e (z) := packed_left (Y := B z) h n (by sites [b z])
  simp only [← packed_eq, e] at a
  rw [packed, Hom.map_packBase, ((h.hom sub).along Unit).pack_inf_base, ← packed, packed_left h n, ← Hom.map_packBase] at a
  have k := γ.lenHull_smul c Λ (lat (packBase Φ)) (Y.left μ) (fun z => (B z).left μ) (b := fun z => Class.left _ (b z))
  rw [span_lat, h.rk_base, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), lat_smul] at k
  rw [a, ← k, γ.lenHull_congr (C := fun z => (B z).left μ) fun z => by rw [lat_smul (by sites [b z])]; order]

def IsIntegral (Φ : K.Sub (μ ⊕ Unit)) : Prop := ∀ Y : K.Mod Unit, Apart Y (sub Φ) → packed Φ (Y.left μ) = Y

theorem IsIntegral.packed_left {Φ : K.Sub (μ ⊕ Unit)} (h : IsIntegral Φ) (a : Apart Y (sub Φ) := by sites) : packed Φ (Y.left μ) = Y := h Y a

theorem exists_isIntegral {G : K.Sub Unit} (c : U.Countable) (o : On Uᶜ G) (r : Nat.card μ * rk G = 1) :
    ∃ Φ : K.Sub (μ ⊕ Unit), IsPacking Φ ∧ IsIntegral Φ ∧ On Uᶜ Φ ∧ packBase Φ = G := by
  obtain ⟨b, f⟩ := exists_basis_off (M := (ball 0 : K.Mod Unit)) (E := G.pow μ) (by simpa using r) c (by simp) (Class.pow _ o)
  have : Nonempty μ := (Nat.card_ne_zero.1 fun z => by simp [z] at r).1
  obtain ⟨p, e⟩ := isPacking_of_graphIso (Φ := b.rel) (U := G) (by simpa using b.iso)
  have q := (p.hom sub).packs
  have k {x y} (r : (sub b.rel).Rel x y) : x ∈ lat (G.pow μ) ↔ y ∈ (ball 0 : K.Mod Unit) :=
    ⟨fun m => b.image.le (mem_relImage.2 ⟨x, m.2, r⟩), fun m => b.down_self.le (mem_relPreimage.2 ⟨y, m, r⟩)⟩
  refine ⟨_, p, fun Y a => ?_, f, e⟩
  have h := packed_product (Y := Y) p (lat_le_sub _) ((map_le_ball _ (lat_le_ball _)).antisymm fun y m =>
    let ⟨x, r⟩ := q.target y; mem_map_snd.2 ⟨x, r, (ball_prod 0).le (rel_prod.2 ⟨((k r).2 m).2, m⟩)⟩)
  have : (lat b.rel).map .fst = lat (G.pow μ) := ((lat_map_le ..).trans_eq (by rw [b.source])).antisymm fun x m =>
    let ⟨y, n, r⟩ := mem_relPreimage.1 (b.down_self.ge m); mem_map_fst.2 ⟨y, r, (ball_prod 0).le (rel_prod.2 ⟨m.2, n⟩)⟩
  rw [this, product_lat (by rw [← b.source]; sites)] at h
  refine .trans ?_ h
  rw [packed, ← ((p.hom sub).along Unit).pack_inf_base, ← Hom.map_packBase, e]; congr 2; ext; simp [mem_pow]

def down (Φ : K.Sub (μ ⊕ Unit)) (t : ℝ) (Y : K.Mod Unit) : K.Mod Unit := twist t (packed Φ (Y.left μ))

section
variable {Φ : K.Sub (μ ⊕ Unit)}

theorem twist_down (Φ : K.Sub (μ ⊕ Unit)) (t s Y) : twist s (down Φ t Y) = down Φ t (twist s Y) := by
  rw [down, down, twist_comm]; congr 1; simp only [packed_eq, Hom.map_relImage, twist_sub, Lax.map_left]

theorem down_mono (l : Y ≤ W) : down Φ t Y ≤ down Φ t W := (twist t).mono (packed_mono fun _ m => mem_left.2 fun k => l (mem_left.1 m k))
theorem lies_down (o : On T Φ) (y : ValuedField.Lies T Y) : ValuedField.Lies T (down Φ t Y) := lies_twist.2 (lies_packed o (by sites))
theorem left_le_pow {C : K.Sub Unit} (l : Y ≤ sub C) : Y.left μ ≤ (sub C).pow _ := fun _ m => mem_pow.2 fun k => l (mem_left.1 m k.2)

variable (pk : IsPacking Φ)
include pk

theorem len_down (l : Y ≤ sub (packBase Φ)) (w : Y ≲ W) : len (down Φ t Y) (down Φ t W) = Nat.card μ * len Y W := by
  rw [down, down, len_twist _ _ _ (packed_within w.left), len_packed' pk _ _, inf_of_le_left (left_le_pow l), len_left _ _]

variable (un : IsIntegral Φ) (oΦ : On Uᶜ Φ)
include un oΦ

theorem down_inf_base (o : ValuedField.Lies U M) : down Φ t (M ⊓ sub (packBase Φ)) = twist t M := by
  conv_rhs => rw [← un.packed_left (Y := M), packed, ← ((pk.hom sub).along Unit).pack_inf_base]
  rw [down, packed, left_inf, Hom.map_packBase]; congr 3; ext; simp [Unique.forall_iff]

variable {B : P → K.Mod Unit} (oB : ∀ z, ValuedField.Lies U (B z))
include oB

theorem lenShare_down (l : Y ≤ sub (packBase Φ)) (w : Y ≲ᵤ B) : γ.lenShare (fun z => twist t (B z)) (down Φ t Y) = Nat.card μ * γ.lenShare B Y := by
  have e (z) : twist t (B z) = down Φ t (B z) := by rw [down, un.packed_left (by sites [oB z])]
  simp only [Weight.lenShare, e, len_down pk l (w.within _), γ.const_mul]

theorem lenHull_down (cU : U.Countable) (l : Y ≤ sub (packBase Φ)) (w : Y ≲ᵤ B) (p : 0 ≤ Λ) :
    γ.lenHull Λ (down Φ t Y) (fun z => twist t (B z)) = Nat.card μ * γ.lenHull Λ Y B := by
  obtain ⟨V, cV, o⟩ := exists_lies Y
  have := pk.nonempty
  have k := γ.lenHull_relImage (graphIso_packAlong pk) Λ (M := Y.left μ) (by rw [Lax.map_pow]; exact left_le_pow l) _ (withinAll_left w)
  have e (z) := un.packed_left (Y := B z) (by sites [oB z])
  simp only [← packed_eq, e] at k
  rw [down, γ.lenHull_twist _ _ _ _ (w.imp fun s h z => by simpa [down, twist_zero, e] using (twist_down Φ 0 s Y).trans_le (down_mono (h z))), k,
    lenHull_left (cU.union cV) (ValuedField.Lies.inr o) (fun z => ValuedField.Lies.inl (oB z)) w p]

theorem Deep.down (h : Deep γ B Λ x M D) (cU : U.Countable) (i : M ≤ sub (packBase Φ)) (l : D ≤ M) (j : M ≲ D) (w : M ≲ᵤ B) (p : 0 ≤ Λ) :
    Deep γ (fun z => twist t (B z)) Λ (Nat.card μ * x) (Limit.down Φ t M) (Limit.down Φ t D) := by
  constructor
  · rw [lenShare_down pk un oΦ oB (l.trans i) (by within_all), mul_left_comm]; grw [h.share]
  · rw [len_down pk i j, lenHull_down pk un oΦ oB cU i w p, ← mul_add]; grw [h.len]

end

theorem Sharp.down [Countable α] {Φ : K.Sub (μ ⊕ Unit)} (h : Sharp γ B C Λ Λ' θ c ε x v (M ⊓ sub (packBase Φ)) D S J) (pk : IsPacking Φ) (un : IsIntegral Φ) (t : ℝ)
    (cU : U.Countable) (lT : T ⊆ U) (oΦ : On Uᶜ Φ) (oM : ValuedField.Lies U M) (oB : ∀ b z, ValuedField.Lies U (B b z)) (oC : ∀ i, On U (C i)) (w : ∀ b, M ≲ᵤ B b)
    (oD : ValuedField.Lies Tᶜ D) (oS : ValuedField.Lies Tᶜ S) (Λ0 : 0 ≤ Λ) (Λ1 : ∀ i, 0 ≤ Λ' i) (c1 : c ≤ 1) (p : 0 ≤ θ) (u0 : 0 < u) :
    Sharp γ (fun b z => twist t (B b z)) C Λ Λ' θ c ε x (Nat.card μ * v) (twist t M) (down Φ t D) (down Φ t S) (down Φ t <| J ·) ∧
      Alike T 0 (moduleOf θ D S J u) (moduleOf θ (down Φ t D) (down Φ t S) (down Φ t <| J ·) (Nat.card μ * u)) := by
  obtain ⟨lS, lD, wS, -, short, big, flat, tight⟩ := h
  have := pk.nonempty
  have m0 : (0 : ℝ) < Nat.card μ := Nat.cast_pos.2 Nat.card_pos
  have q := (pk.hom sub).along Unit
  set f := Limit.down Φ t
  have hf (Y) : f Y = twist t (packed Φ (Y.left μ)) := rfl
  have inf (Y W) : f Y ⊓ f W = f (Y ⊓ W) := by simp only [hf, packed, left_inf, q.pack_inf, Hom.map_inf]
  have tw (s Y) : twist s (f Y) = f (twist s Y) := twist_down ..
  have mono {Y W} (l : Y ≤ W) : f Y ≤ f W := down_mono l
  have wi {Y W} (l : Y ≲ W) : f Y ≲ f W := l.imp fun _ l => (tw ..).trans_le (mono l)
  have fix {Y} (o : ValuedField.Lies U Y) : twist t Y = f Y := by rw [hf, un.packed_left]
  have le {Y} (l : Y ≤ D) : Y ≤ sub (packBase Φ) := (l.trans lD).trans inf_le_right
  have base {Y} (l : Y ≤ D) := left_le_pow (μ := μ) (le l)
  have ln {Y W} (l : Y ≤ D) (w : Y ≲ W) : len (f Y) (f W) = Nat.card μ * len Y W := len_down pk (le l) w
  have deep (b) {Y W} (l : Y ≤ D) (i : W ≤ Y) (j : Y ≲ W) (h : Deep γ (B b) Λ (v * ε) Y W) : Deep γ (fun z => twist t (B b z)) Λ (Nat.card μ * v * ε) (f Y) (f W) :=
    mul_assoc _ v ε ▸ h.down pk un oΦ (oB b) cU (le l) i j ((w b).of_within (by within)) Λ0
  have eM : twist t M = f (M ⊓ sub (packBase Φ)) := (down_inf_base pk un oΦ oM).symm
  refine ⟨⟨mono lS, eM ▸ mono lD, eM ▸ wi wS, fun b => ((w b).twist (.const t)).of_within (by within), ?_, ?_, ?_, fun i => ?_⟩, ?_⟩
  · rw [tw, inf, ln inf_le_left (by within), mul_assoc]; gcongr
  · rw [tw, tw, inf, ln inf_le_left (by within), mul_assoc]; gcongr
  · rw [tw, inf]; exact deep _ inf_le_left (le_inf lS (le_twist _ (neg_nonpos.2 p))) (by within) flat
  · obtain ⟨l, j, cost⟩ := tight i
    rw [← twist_sub t (C i), fix (lies_sub.2 (oC i)), tw, inf, inf]
    have l' : D ⊓ twist (-θ) S ⊓ sub (C i) ≤ D := inf_le_of_left_le inf_le_left
    have w := (w (some i)).of_within ((l'.trans lD).trans inf_le_left).within
    refine ⟨mono l, wi j, fun s a => ?_⟩
    rw [ln l' j, lenShare_down pk un oΦ (oB _) (le (l.trans l')) (w.of_within l.within), lenHull_down pk un oΦ (oB _) cU (le l') w (mul_nonneg (by linarith [abs_le.1 a.le]) (Λ1 i))]
    linarith [mul_le_mul_of_nonneg_left (cost a) m0.le]
  have sup (Y) : f Y ⊔ f S = f (Y ⊔ S) := (sup_le (mono le_sup_left) (mono le_sup_right)).antisymm <| by
    simp only [hf, ← Hom.map_sup, twist_le_twist_iff, packed_eq, left_sup]
    rw [sup_comm, sup_comm (relImage ..)]; exact relImage_sup_le (by rw [Hom.map_packAlong, q.map_fst, ← Hom.map_packBase]; exact base lS) _
  have k {x y} (r : ((sub (scalarRel t)).relComp (packAlong Unit (sub Φ))).Rel x y) (Y) : x ∈ Y.left μ ↔ y ∈ f Y := by
    obtain ⟨z, a, b⟩ := rel_relComp.1 r
    rw [← rel_scalarRel.1 b, hf, mem_twist]; exact (q.mem_pack_iff a).symm
  have o (Y) (y : ValuedField.Lies Tᶜ Y) : ValuedField.Lies Tᶜ (f Y) := lies_twist.2 (lies_packed (by sites) (by sites))
  refine ((alike_left (cU.mono lT) (by rw [moduleOf_lattice]; sites) u0 μ).symm.trans ((matches_of_iff _ ((sub (scalarRel t)).relComp (packAlong Unit (sub Φ)))
    (fun x m => ?_) (fun y _ => ?_) fun x y r => ⟨?_, fun i => ?_⟩).alike (ε' := 0) ?_ (mul_pos m0 u0) rfl (by simp)) (cU.mono lT)).mono (by simp)
  · obtain ⟨y, r⟩ := (q.source x).2 (sub.map_packBase (Ψ := Φ) ▸ base inf_le_left m)
    exact mem_map_fst.2 ⟨_, rel_relComp.2 ⟨y, r, rel_scalarRel.2 rfl⟩⟩
  · obtain ⟨x, r⟩ := q.target fun i => (scalar t).symm (y i)
    exact mem_map_snd.2 ⟨x, rel_relComp.2 ⟨_, r, by simp⟩⟩
  · simpa only [left_lattice, moduleOf_lattice, tw, inf] using k r _
  · cases i <;> simpa only [left_rel, moduleOf_rel, Option.elim, sup] using k r _
  · exact Class.inf _ (Class.relComp _ (by simp) (Class.packAlong _ (by sites))) (by simp only [left_lattice, moduleOf_lattice]; exact Class.prod _ (by sites) (Class.inf _ (o D oD) (lies_twist.2 (o S oS))))

end RankTwoForms.Heights.Limit
