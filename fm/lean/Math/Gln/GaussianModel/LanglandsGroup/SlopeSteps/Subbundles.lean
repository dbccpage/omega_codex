import Gln.GaussianModel.LanglandsGroup.SlopeSteps.SmallFields
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.HeightPreservingCopies
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.ThinKernels

namespace LanglandsGroupTheory.Steps
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rigid GaussianFoundations.Rules GaussianFoundations.Sheaf Lin.Sub Filter Topology
open SteinbergRankThree (SmallField)
open SteinbergRankThree.Constants.Small (turnEmb bundle_neutralAut_iff ht_turn)
open RankTwoForms (finitary)

variable {L L' : Lin} [World L] [World L'] {ι κ : Type} [Finite ι] [Finite κ] {f : Mat κ Unit} {Y : L.Sub κ} {A : L.Sub Unit} {b c w ε η : ℝ}

theorem h0_turn_le {T} (p : IsPacking T) (n : Neutral T) {X' X : L.Sub ι} (h : IsSubbundlePair X' X) (w) : h0 (turn T X') (turn T X) w ≤ h0 X' X w := by
  refine h0_le ⟨Bdl.turn n.1 h.1, Bdl.turn n.1 h.2, (turnEmb p).mono h.3⟩ fun U u l' l => ?_
  obtain ⟨U, rfl⟩ : ∃ V, turn T V = U := by
    obtain ⟨θ, e⟩ := SteinbergRankThree.Constants.exists_addEquiv p (SteinbergRankThree.Constants.map_fst_eq_top p)
    refine ⟨turn (T.comap (.pull Sum.swap)) U, Lin.Sub.ext fun x => ?_⟩
    rw [SteinbergRankThree.Constants.Small.mem_turn_equiv e, SteinbergRankThree.Constants.Small.mem_turn_equiv (θ := θ.symm) fun x => by simp [e, θ.eq_symm_apply, eq_comm]]
    simp
  rw [bundle_neutralAut_iff p n] at u
  rw [ht_turn p n u, ht_turn p n h.1, rk_turn p, rk_turn p]
  exact le_h0 h u ((turnEmb p).le_iff.1 l') ((turnEmb p).le_iff.1 l) w

structure Collects (b w c ε : ℝ) (f : Mat κ Unit) (Y : L.Sub κ) (A : L.Sub Unit) : Prop where
  indep : Indep Y A
  bdl : Bdl Y
  isBundleCondition : Bdl A
  le_rk : 1 - ε ≤ rk (Y.map f)
  ht_le : ht Y - ht (Y ⊓ Lin.Sub.ker f) ≤ |b| + ε
  h0_le : h0 (Y.prod A ⊓ Lin.Sub.ker (f.comp .fst + .snd)) (Y.prod A) w ≤ c

theorem h0_lattice [Sheaves L] (y : Bdl Y) (a : Bdl A) (w) :
    h0 (Y.prod A ⊓ Lin.Sub.ker (f.comp .fst + .snd)) (Y.prod A) w = H0 ⊥ (sheaf A ⊔ (sheaf Y).map f) w := by
  rw [← H0_map_sheaf _ (X := Y.prod A) (Class.prod Bdl y a), sheaf_prod y a, sup_comm]
  congr 1
  ext x; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup, Lin.Sub.mem_prod]
  exact ⟨fun ⟨z, h, e⟩ => ⟨_, ⟨_, h.1, rfl⟩, _, h.2, by simpa using e⟩, fun ⟨_, ⟨u, h, e⟩, v, k, s⟩ => ⟨Sum.elim u v, ⟨h, k⟩, by simpa [e] using s⟩⟩

namespace Collects

theorem hp_le (h : Collects b w c ε f Y A) : hp b A w ≤ c + ε * (1 + ht A + |w|) := Rules.hp_le fun X x => by
  obtain ⟨S, T, s, -, d, y, a⟩ := h.indep.exists_countable
  replace a := On.compl a d
  obtain ⟨g, e, o⟩ := Maass.exists_perm_off s a X
  have i : Lies S ((sheaf Y).map f) := Class.map _ (lies_sheaf y)
  obtain ⟨G, -, -, le, -, low⟩ := exists_induced (b := b) (ε := ε) ((subbundle_perm_iff g).2 x) h.isBundleCondition (Lies.apart_compl i (lies_sheaf o))
    (Lies.apart_compl i (lies_sheaf a)) (by rw [Hom.map_map, sat_sheaf h.bdl]; exact h.le_rk) ((height_map_sheaf f h.bdl).trans_le h.ht_le)
  have := (le_H0 bot_le le w).trans ((h0_lattice h.bdl h.isBundleCondition w).ge.trans h.h0_le)
  replace low := low w
  rw [show exc (perm g X) A = exc X A by rw [← (perm g).excess_hom_eq X, e], ht_perm g x, Emb.rk_eq] at low
  simp only [height_bot, Lax.map_bot, rk_bot] at this; linarith

theorem map (h : Collects b w c ε f Y A) {P : Class L} (φ : PartialRankEmbedding P L') (y : P Y) (a : P A) (i : Indep (φ Y) (φ A))
    (k : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → Bdl X → Bdl (φ X) ∧ ht (φ X) = ht X)
    (s : ∀ {X' X : L.Sub (κ ⊕ Unit)}, P X' → P X → IsSubbundlePair X' X → h0 (φ X') (φ X) w ≤ h0 X' X w) : Collects b w c ε f (φ Y) (φ A) := by
  have e {ι : Type} [Finite ι] {X : L.Sub ι} (x : P X) (f : Mat ι Unit) : φ X ⊓ Lin.Sub.ker f = φ (X ⊓ Lin.Sub.ker f) := by
    rw [φ.map_inf x (P.comap P.bot), φ.map_comap _ P.bot, φ.map_bot]
  have u := h.bdl; have v := h.isBundleCondition
  refine ⟨i, (k y u).1, (k a v).1, ?_, ?_, ?_⟩
  · rw [← φ.map_map f y, φ.rk_eq (P.map y)]; exact h.le_rk
  · rw [e y, (k y u).2, (k (by in_class) (by in_class)).2]; exact h.ht_le
  · rw [← φ.map_prod y a, e (P.prod y a)]
    exact (s (by in_class) (P.prod y a) ⟨by in_class, Bdl.prod u v, inf_le_left⟩).trans h.h0_le

theorem of_ext (φ : Ext L L') (h : Collects b w c ε f (φ Y) (φ A)) : Collects b w c ε f Y A := by
  have e {ι : Type} [Finite ι] (X : L.Sub ι) (f : Mat ι Unit) : φ X ⊓ Lin.Sub.ker f = φ (X ⊓ Lin.Sub.ker f) := by simp
  obtain ⟨i, y, a, r, t, s⟩ := h
  rw [φ.bdl_iff] at y a
  have q : IsSubbundlePair (Y.prod A ⊓ Lin.Sub.ker (f.comp .fst + .snd)) (Y.prod A) := ⟨by in_class, Bdl.prod y a, inf_le_left⟩
  rw [← φ.map_map, φ.rk_eq] at r; rw [e, φ.ht_eq y, φ.ht_eq (by in_class)] at t; rw [← φ.map_prod, e] at s
  refine ⟨i.imp fun _ o => ⟨φ.on_iff.1 o.1, φ.on_iff.1 o.2⟩, y, a, r, t, GaussianFoundations.h0_le q fun X x l' l => le_trans ?_ s⟩
  simpa only [φ.ht_eq x, φ.ht_eq q.1, φ.rk_eq] using le_h0 (subquotient_map_iff.2 q) (φ.bdl_iff.2 x) (φ.mono l') (φ.mono l) w

end Collects

theorem exists_collects [Sheaves L] [Places L] {Z : Flow} (C : Curve L Z) (a : Bdl A) (b w : ℝ) (e : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (f : Mat κ Unit) (Y : L.Sub κ), C.Alg Y ∧ Collects b w (hp b A w + ε) ε f Y A := by
  obtain ⟨_, ⟨κ, _, Y, f, m, y, rfl⟩, r, t, up⟩ := (hasManyDisjointDivisors_sheaves C).collect a b e
  obtain ⟨g, i⟩ := exists_indep A Y
  have y' := (subbundle_perm_iff g).2 y
  have k : (sheaf (perm g Y)).map f = move g ((sheaf Y).map f) := by simp [move_sheaf]
  rw [Hom.map_map, sat_sheaf y] at r
  exact ⟨κ, _, f, _, C.alg_perm.2 (C.reg_le_alg m), i.symm, y', a, by rwa [← Hom.map_map, Emb.rk_eq],
    by rwa [← height_map_sheaf f y', k, height_move], by rw [h0_lattice y' a, k]; exact up g w⟩

variable [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

open Motives.GaloisCurveConstruction in
theorem exists_collects_cover (N : Cover Θ Z) (a : Bdl A) (b w : ℝ) (e : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (f : Mat κ Unit) (Y : L.Sub κ), N.field Y ∧ Collects b w (hp b A w + ε) ε f Y A := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨κ, _, f, Y, y, h⟩ := exists_collects R.curve (R.ext.bdl_iff.2 a) b w e
  have le : hp b (R.ext A) w ≤ hp b A w := Rules.hp_le fun X x => by
    have := R.keeps (D := 0) (w := w) (m := hp b A w) (R' := ⊥) (R := A) (abs_nonneg b) (fun X x => by
      simp [excess_eq_zero₂.2 (bot_le (a := X))]; linarith [le_hp x b A w]) X x
    rw [show (fun i => R.ext.div ((0 : Unit → L.Div) i)) = 0 from funext fun _ => map_zero _] at this
    simp [excess_eq_zero₂.2 (bot_le (a := X))] at this; linarith
  replace h : Collects b w (hp b A w + ε) ε f Y (R.ext A) := { h with h0_le := by linarith [h.h0_le] }
  have := neBot_spans R.ext R.keeps R.swaps
  obtain ⟨s, ⟨-, X, x, rel⟩, -, ⟨B, u, v⟩, -⟩ := ((eventually_algebraic R y).and (eventually_spans R.ext ⟨0, ⊥⟩ A 0)).exists
  obtain ⟨V, u', v'⟩ := rel 1
  rw [R.curve.tr_one] at u'; rw [N.act.one_apply x] at v'
  rw [← u, ← u'] at h
  replace h := h.of_ext s.i
  refine ⟨κ, _, f, X, x, ?_⟩
  simpa [v, v'] using h.map (s.j.toEmb.toPartialRankEmbedding ⊤) trivial trivial (h.indep.imp fun _ o => ⟨s.j.on_iff.2 o.1, s.j.on_iff.2 o.2⟩)
    (fun _ b => ⟨s.j.bdl_iff.2 b, s.j.ht_eq b⟩) fun _ _ q => (h0_ext s.keeps q w).le

theorem eventually_hp_le (m : N.field A) (fin : finitary A) (b w : ℝ) (e : 0 < η) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃L' : Lin⦄ [World L'] (j : PartialFieldEmb 𝔽.field L'), Scales j.toPartialRankEmbedding 1 → hp b (j A) w ≤ hp b A w + η := by
  wlog a : Bdl A generalizing A η
  · obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (half_pos e) |b|
    obtain ⟨B, x, bdl, near⟩ := SteinbergRankThree.Constants.Small.exists_bdl_dist_lt₂ N m p
    obtain ⟨R, r, o⟩ := id fin
    obtain ⟨T, n, away, pack, fin'⟩ := exists_turn r fun _ : Unit => B
    rw [← dist_turn pack, turn_eq pack (On.indep_compl o away), dist_eq_excess_add_excess] at near
    replace x := N.act.turn_mem n x
    filter_upwards [this x (fin' ()) (half_pos e) (Bdl.turn n.1 bdl), eventually_mem m fin, eventually_mem x (fin' ())] with 𝔽 h m x L' _ j S
    grw [hp_le_hp_add_mul_exc b _ (j (turn T B)), h j S, hp_le_hp_add_mul_exc b (turn T B) A, j.exc_apply_apply m x]
    nlinarith [abs_nonneg b]
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt e (2 + ht A + |w|)
  obtain ⟨κ, _, f, Y, y, h⟩ := exists_collects_cover N a b w p
  obtain ⟨T, n, pack, fix, i, fin'⟩ := exists_turn_indep fin h.indep fun _ : Unit => Y
  replace h : Collects b w (hp b A w + ε) ε f (turn T Y) (turn T A) := h.map ((turnEmb pack).toPartialRankEmbedding ⊤) trivial trivial i
    (fun _ b => ⟨Bdl.turn n.1 b, ht_turn pack n b⟩) fun _ _ q => h0_turn_le pack n q w
  rw [fix] at h
  filter_upwards [eventually_mem m fin, eventually_mem (N.act.turn_mem n y) (fin' ())] with 𝔽 m y L' _ j S
  have := (h.map j.toPartialRankEmbedding y m (h.indep.imp fun _ o => ⟨j.on y o.1, j.on m o.2⟩) (fun x b => ⟨S.bdl x b, (S.ht_eq x b).trans (one_mul _)⟩)
    fun x' x q => by simpa using (S.h0_eq x' x q w).le).hp_le
  rw [S.ht_eq m a] at this; linarith

theorem eventually_bundle_of_image (𝔼 : SmallField N) : ∀ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃L' : Lin⦄ [World L'] (j : PartialFieldEmb 𝔽.field L'), Scales j.toPartialRankEmbedding 1 →
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, 𝔼.field A → Bdl (j A) → Bdl A := by
  have := eventually_dense (P := fun (𝔽 : SmallField N) (A : L.Sub Unit) => 𝔽.field A ∧ ∀ b w : ℕ, ∀ ⦃L' : Lin⦄ [World L'] (j : PartialFieldEmb 𝔽.field L'),
      Scales j.toPartialRankEmbedding 1 → hp b (j A) w ≤ hp b A w + 1)
    (fun 𝔽 g A h => ⟨𝔽.field.perm_mem g h.1, fun b w L' _ j S => by rw [j.map_perm g h.1, hp_perm, hp_perm]; exact h.2 b w j S⟩)
    (fun A m fin => (eventually_mem m fin).and <| eventually_countable_forall.2 fun _ => eventually_countable_forall.2 fun _ =>
      eventually_hp_le m fin _ _ one_pos) 𝔼
  filter_upwards [this, eventually_ge_atTop 𝔼] with 𝔽 dense le L' _ j S ι _ A m h
  cases isEmpty_or_nonempty ι
  · rw [show A = ⊥ from le_bot_iff.1 fun x _ => Subsingleton.elim x 0]; exact Bdl.bot
  obtain ⟨Φ, p, ⟨c, (n : Neutral Φ)⟩, i⟩ := exists_packing (P := (𝔼.field ⊓ constants L).toClass)
    ⟨SubField.copious _, fun ι _ _ => (𝔼.packings ι).imp fun _ h => by tauto⟩ ι A
  refine bundle_of_bundle_pack p n.1 i ?_
  replace h := map_pack j.toPartialRankEmbedding (le c) (le m) ▸ Bdl.pack (S.bdl (le c) n.1) h
  replace m := 𝔼.field.toClass.pack c m
  generalize pack Φ A = A at *
  refine (subbundle_of_h0_bound (c := ht (j A) + 4) ((eventually_ge_atTop 0).mono fun w w0 => ?_)).1
  obtain ⟨a, k⟩ := exists_hp_le A ⌊w⌋₊ one_pos
  obtain ⟨b, big⟩ := exists_nat_ge |a|
  have anti : hp b A ⌊w⌋₊ ≤ hp a A ⌊w⌋₊ := Rules.hp_le fun X x => le_trans (by rw [Nat.abs_cast]; gcongr; simp) (le_hp x ..)
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt one_pos |(b : ℝ)|
  obtain ⟨B, ⟨x, all⟩, near⟩ := dense A m ε e
  have h₁ := hp_le_hp_add_mul_exc b (j A) (j B) ⌊w⌋₊; have h₂ := le_h0_bot h le_rfl ⌊w⌋₊
  rw [j.exc_apply_apply (le m) x] at h₁; rw [j.rk_eq (le m)] at h₂; rw [dist_eq_excess_add_excess] at near
  linarith [all b ⌊w⌋₊ j S, hp_le_hp_add_mul_exc b B A ⌊w⌋₊, h0_le_hp b (j A) ⌊w⌋₊, h0_bot_mono (le_refl A) (Nat.floor_le w0), rk_le_one A,
    mul_le_mul_of_nonneg_left near.le (abs_nonneg (b : ℝ)), mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one w).le (rk_nonneg A)]

end LanglandsGroupTheory.Steps
