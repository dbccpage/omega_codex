import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.UniformSlowVariation
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Kernels

noncomputable section

namespace SteinbergForms.Sheets.Split
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Sheaf Filter Topology MeasureTheory Set
open GaussianFoundations.Fibres (corank sec)
open Maass.Legs (CoverPoint)

variable {L L' Ω : Lin} [World L] [Tensor Ω] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι] {ε δ r : ℝ} {S T : Set Site}

theorem surplus_map {Ω' : Lin} [Complete Ω] [Tensor Ω'] [Complete Ω'] {F : SubField Ω} (j : PartialFieldEmb F Ω') {X : Ω.Sub ι} (x : F X) :
    Hall.surplus S r (j X) = Hall.surplus S r X := by
  have k {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding F.lin Ω') (X : F.lin.Sub ι) : Hall.surplus S r (j X) = Hall.surplus S r X := by
    simp only [Hall.surplus, Hall.crowd_map, ← Hom.map_inf, Emb.rk_eq]
  obtain ⟨X, rfl⟩ := F.exists_incl x
  exact (k j.toSitedFieldEmbedding X).trans (k F.incl X).symm

theorem excess_pow_sup_pow_eq_corank_mul {K : Ω.Sub ι} {X Y : Ω.Sub Unit} (k : On S K) (x : On Sᶜ X) (y : On Sᶜ Y) : exc (X.pow ι) (K ⊔ Y.pow ι) = corank K * exc X Y := by
  rw [exc, sup_left_comm, ← pow_sup, rk_sup_pow (On.indep_compl k (Class.sup _ x y)), rk_sup_pow (On.indep_compl k y), corank, exc]; ring

theorem excess_sup_pow_le_add {K : Ω.Sub ι} {X Y : Ω.Sub Unit} (k : On S K) (x : On Sᶜ X) (y : On Sᶜ Y) (G) :
    exc G (K ⊔ Y.pow ι) ≤ exc G (K ⊔ X.pow ι) + corank K * exc X Y := by
  grw [excess_triangle₄ G (K ⊔ X.pow ι), excess_sup_le₂ K, excess_eq_zero₂.2 le_sup_left, excess_pow_sup_pow_eq_corank_mul k x y, zero_add]

theorem exists_bdl_on_compl_sites [Sheaves L] [Places L] (c : Curve L Z) {X : L.Sub Unit} (a : c.Alg X) (o : On c.σ.sitesᶜ X) (e : 0 < ε) :
    ∃ Y, c.Alg Y ∧ Bdl Y ∧ On c.σ.sitesᶜ Y ∧ dist Y X ≤ ε := by
  obtain ⟨B, b, t⟩ := Class.closure_iff_seq.1 a
  obtain ⟨n, l⟩ := (Metric.tendsto_nhds.1 t _ e).exists
  obtain ⟨g, f, o⟩ := exists_perm_off c.σ.countable o (B n)
  exact ⟨_, c.alg_perm.2 (c.alg_of_expr (b n)), Invariant.bdl_perm g (c.isBundle_of_expr (b n)), o, by rw [← f, Emb.dist_eq]; exact l.le⟩

variable [Integers.Large L] (N : Cover Θ Z)

theorem exists_realisation (s : S.Countable) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation N L'), Disjoint R.curve.σ.sites S := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨A, m, e⟩ := R.code
  obtain ⟨⟨T, t, o⟩, U, u, o'⟩ := And.intro (exists_on A) (exists_on (Θ.A 0))
  obtain ⟨g, d⟩ := R.curve.σ.exists_copy (s.union (t.union u))
  simp only [disjoint_union_right] at d
  refine ⟨L', _, _, _, { R with
    curve := { R.curve with
      σ := R.curve.σ.copy g
      off z := e z ▸ R.ext.on_iff.2 ((N.act z).toPPoint.on m (On.mono o d.2.1.subset_compl_left)) }
    off t := R.ext.on_iff.2 ?_ }, d.1⟩
  have m : N.field (Θ.A 0) := N.le (SubField.sup_right (SubField.mem_iSup 0 (SubField.single_self _)))
  simpa [N.act_theta] using (N.act (Z.real t)).toPPoint.on m (On.mono o' d.2.2.subset_compl_left)

theorem exists_apart (x : CoverPoint N Ω) {t} (l : Z.HasLength x.periods t) (u : x.Unramified) (s : S.Countable) (d : 0 < δ) (e : 0 < ε) :
    ∃ P Q : L.Sub Unit, N.field P ∧ N.field Q ∧ On Sᶜ P ∧ On Sᶜ Q ∧ rk P < 1 ∧ (∀ g, Z.pos g = 0 → δ ≤ dist g 1 → Q ≤ N.act g P) ∧
      (1 - ε) * (1 - rk P) ≤ exc (x Q) (x P) := by
  obtain ⟨L', _, _, _, R, fresh⟩ := exists_realisation N s
  obtain ⟨r, p, rδ, rt⟩ : ∃ r > 0, r ≤ δ / 2 ∧ r ≤ t / 2 := ⟨_, lt_min (half_pos d) (half_pos l.pos), inf_le_left, inf_le_right⟩
  let U (b : Bool) : Set Z := if b then Metric.ball 1 r else {u | |Z.pos u| < r} \ Metric.ball 1 r
  have low {u : Z} (h : dist u 1 < r) : |Z.pos u| < r := by simpa using (Z.abs_pos_sub_le u 1).trans_lt h
  have band (b) : U b ⊆ {u | |Z.pos u| < r} := by cases b; exacts [sdiff_subset, fun _ => low]
  have meas (b) : MeasurableSet (U b) := by cases b; exacts [(isOpen_abs_pos_lt₂ r).measurableSet.diff measurableSet_ball, measurableSet_ball]
  have bdd (b) := (isBounded_abs_pos_lt r).subset (band b)
  have prof (b) := Maass.Legs.Frozen.isProfile_indicator (meas b) (bdd b) one_pos
  have v : 0 < volume.real (U true) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ p).ne' (bdd true).measure_lt_top.ne
  obtain ⟨k, crt, big⟩ := ((Maass.Legs.Frozen.remainders (R.extend x) meas bdd (fun i j n a ma b mb m => by
    rw [x.extend_periods] at m
    obtain ⟨z, h⟩ := l.dvd _ m
    have : |(z : ℝ)| * t < 1 * t := by
      rw [← abs_of_pos l.pos, ← abs_mul, ← h, abs_of_pos l.pos, Z.pos_mul, Z.pos_inv]
      grw [abs_add_le, abs_neg]; linarith [mem_ofPred.1 (band i ma), mem_ofPred.1 (band j mb)]
    obtain rfl : z = 0 := Int.abs_lt_one_iff.1 (by have := lt_of_mul_lt_mul_right this l.pos.le; exact_mod_cast this)
    obtain rfl := inv_mul_eq_one.1 (u _ m (by simpa using h))
    cases i <;> cases j; exacts [n rfl, ma.2 mb, mb.2 ma, n rfl]) one_pos (mul_pos (half_pos e) v)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (volume.real (U true)))).exists
  let K (b) := R.curve.K k ((U b).indicator fun _ => 1)
  have a (b) : R.curve.Alg (K b) := R.curve.alg_K _ _
  have rank (b) : rk (K b) = max (k - volume.real (U b)) 0 := by simp [K, R.curve.rk_K (prof b), integral_indicator_const _ (meas b)]
  have rP : rk (K true) = k - volume.real (U true) := by rw [rank, max_eq_left (sub_nonneg.2 big)]
  have lt : (1 - ε) * volume.real (U true) < exc (R.extend x (K false)) (R.extend x (K true)) := by
    rw [show (inter fun i => R.extend x (K i)) = R.extend x (K false) ⊓ R.extend x (K true) by ext; simp, corank, Fintype.sum_bool, Nat.card_fin] at crt
    rw [excess_eq_rank_sub_rank_inf₂, (R.extend x).rk_eq (a _), rank]; linarith [le_max_left (k - volume.real (U false)) 0, mul_pos e v]
  obtain ⟨i, lt, eq, tr⟩ := (((tendsto_exc_ultralimit (𝒰 := R.net) (X := R.terms x (K false)) (Y := R.terms x (K true))).eventually_const_lt lt).and
    ((eventually_all.2 fun b => R.terms_eq x (R.algebraic_le_copiedConstants (a b))).and (R.net_forall_tr (a true)))).exists
  rw [(eq _).2.2, (eq _).2.2] at lt
  have pos : (0 : ℝ) < k := v.trans_le big
  have : Nonempty (Fin k) := ⟨0, mod_cast pos⟩
  obtain ⟨Φ, pk, b, z, oΦ⟩ := exists_fresh_packing L (Fin k) (R.curve.σ.countable.union s)
  have n : Neutral Φ := ⟨b, z⟩
  have mΦ := N.act.constants_le n
  have on (b) : On R.curve.σ.sites (R.netCopy i (K b)) := (Integers.Absolute.copyEmb _).toPPoint.on (eq b).1 (R.curve.on_K ..)
  have ind (b) : Indep (R.netCopy i (K b)) Φ := On.indep_compl (On.inl (on b)) oΦ
  have off (b) : On Sᶜ (pack Φ (R.netCopy i (K b))) := Class.pack _ (On.mono oΦ (by simp)) (On.mono (on b) fresh.subset_compl_right)
  have co : 1 - rk (pack Φ (R.netCopy i (K true))) = volume.real (U true) / k := by
    rw [pk.rk_pack (ind _), (R.netCopy i).emb.rk_eq (eq _).1, rP, Nat.card_fin]; field_simp; ring
  refine ⟨_, _, Class.pack _ mΦ (eq true).2.1, Class.pack _ mΦ (eq false).2.1, off _, off _, by linarith [div_pos v pos], fun g z far => ?_, ?_⟩
  · have := (eq true).2.1
    have : N.act g (pack Φ (R.netCopy i (K true))) = pack Φ (N.act g (R.netCopy i (K true))) := by
      simp (disch := in_class) only [pack, PHom.map_map, PHom.map_inf, PHom.map_comap, N.act.const g n]
    rw [this, ← (tr.2 g).2]
    refine pack_mono ((R.netCopy i).emb.mono (eq _).1 (tr.2 g).1 ?_)
    rw [← R.curve.K_shift (prof _)]
    refine R.curve.K_anti ((prof _).shift g) (prof _) (fun y => indicator_apply_le' (fun (m : dist _ _ < r) => ?_) fun _ => (prof _).nonneg _) k
    rw [indicator_of_mem]
    refine ⟨by simpa [Z.pos_mul, z] using low m, fun (h : dist _ _ < r) => ?_⟩
    rw [← dist_mul_right _ _ g] at m
    simp at m; linarith [dist_triangle_left g 1 y]
  · have i (b) : Indep (x (R.netCopy i (K b))) (x Φ) := x.toPPoint.indep (eq _).2.1 mΦ (ind _)
    rw [co, x.map_pack n pk (eq _).2.1 (ind _), x.map_pack n pk (eq _).2.1 (ind _),
      (x.isPacking n pk).excess_pack_eq_div_card (i _) (i _), Nat.card_fin, ← mul_div_assoc]
    gcongr

structure Wide (S : Set Site) {w : ℕ} (K₀ : L.Sub (Fin w)) (X C A D : L.Sub Unit) (η : ℝ) where
  k : ℕ
  le : w ≤ k
  (K Γ₀ Γ : L.Sub (Fin k))
  mem : N.field K
  on : On S K
  corank_eq : corank K = corank K₀
  comap : K.comap (.widen le) = K₀
  neutral₀ : Neutral Γ₀
  neutral : Neutral Γ
  top : Γ₀ ⊔ C.pow _ ⊔ Lin.Sub.map (.widen le) ⊤ = ⊤
  values₀ : exc Γ₀ (K ⊔ X.pow _) ≤ η
  values : exc Γ (K ⊔ D.pow _) ≤ η
  fills {Ω : Lin} [Tensor Ω] [Complete Ω] (x : CoverPoint N Ω) : exc ((x A).pow _) (x Γ ⊔ x K) ≤ η

theorem exists_wide {X C A Y P Q : L.Sub Unit} {φ : ℕ → Z} (t : T.Countable) (x : Θ.field X) (n : Neutral C) (top : X ⊔ C = ⊤) (bdl : Bdl X)
    (mem : ∀ B ∈ [X, C, A, Y, P, Q], N.field B ∧ On T B) (pos : ∀ j, 0 ≤ Z.pos (φ j))
    (low : ∀ j g, Z.pos g = 0 → A ⊓ N.act (φ j) Q ≤ N.act g (Y ⊔ N.act (φ j) P)) (e : 0 < ε) :
    ∃ (S : Set Site) (w : ℕ) (K₀ : L.Sub (Fin w)), S.Countable ∧ Disjoint S T ∧ Θ.field K₀ ∧ On S K₀ ∧ 0 < corank K₀ ∧
      ∀ j, Nonempty (Wide N S K₀ X C (A ⊓ N.act (φ j) Q) (Y ⊔ N.act (φ j) P) (8 * ε * corank K₀)) := by
  obtain ⟨L', _, _, _, R, fresh⟩ := exists_realisation N t
  have := R.ext.neBot_copies R.keeps R.swaps
  simp only [List.forall_mem_cons] at mem
  obtain ⟨mX, mC, mA, mY, mP, mQ, -⟩ := mem
  have off {B : L.Sub Unit} (o : On T B) : On R.curve.σ.sitesᶜ (R.ext B) := R.ext.on_iff.2 (On.mono o fresh.subset_compl_left)
  have calm {B : L.Sub Unit} (h : N.field B ∧ On T B) : IsUniformlySlow R.curve fun _ : ℕ => R.ext B := .const (R.alg h.1) (off h.2)
  have tr {B : L.Sub Unit} (h : N.field B ∧ On T B) (u) : N.field (N.act u B) ∧ On T (N.act u B) := ⟨N.act.mem u h.1, (N.act u).toPPoint.on h.1 h.2⟩
  have cD : IsUniformlySlow R.curve fun j => R.ext (Y ⊔ N.act (φ j) P) := by simpa [R.tr_ext mP.1] using (calm mY).sup ((calm mP).tr pos)
  obtain ⟨B, cB, b⟩ := cD.exists_invariant (A := fun j => R.ext (A ⊓ N.act (φ j) Q))
    (fun j g z => by rw [R.tr_ext (Class.sup _ mY.1 (tr mP _).1)]; exact R.ext.le_iff.2 (low j g z)) e
  choose E aE bE oE dE using fun j => exists_bdl_on_compl_sites R.curve (cB.alg j) (cB.off j) e
  obtain ⟨δ, (p : 0 < δ), sB, sX⟩ := (eventually_mem_nhdsWithin.and <| (cB.still e fun j => (b j).2.2).and <| (calm mX).still e fun _ g z => by
    rw [R.tr_ext mX.1, show N.act g X = X from (N.galExt.fixed_iff.1 x).2 ⟨g, z⟩, excess_self₃]; exact e.le).exists
  have prof := isProfile_cell (Z := Z) p
  have v₀ := (sX 0).values (R.alg mX.1) (R.ext.bdl_iff.2 bdl) (off mX.2) p
  have v (j) := ((sB j).of_dist (cB.alg j) (aE j) (dE j)).values (aE j) (bE j) (oE j) p
  have rK := R.curve.rk_K prof
  have μ0 := cell_pos (Z := Z) p
  generalize ∫ u, cell Z δ u = μ at *
  obtain ⟨w, big, h1⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop μ).and
    ((tendsto_H1 (bot_le (a := sheaf (R.ext X)))).eventually_le_const (mul_pos e μ0)))).exists
  choose k le enough using fun j => ((eventually_ge_atTop w).and (Fibres.enough (σ := R.curve.σ) (B := E j) ⟨R.curve.reg_of_alg (aE j), bE j, oE j⟩
    (lt_min e (mul_pos e μ0)))).exists
  have dom {ι : Type} [Finite ι] := R.ext.eventually_dom (ι := ι)
  have fix (B : L.Sub Unit) := (dom (R.ext B)).and (R.ext.eventually_fix B)
  obtain ⟨c, ker, ⟨dX, fX⟩, ⟨dC, fC⟩, all⟩ := ((eventually_countable_forall.2 fun k => (dom (R.curve.K k (cell Z δ))).and
    (R.eventually_forall_tr (R.curve.alg_K k (cell Z δ)))).and <| (fix X).and <| (fix C).and <| eventually_countable_forall.2 fun j =>
    (dom (sec R.curve.σ (k j) (R.ext X))).and <| (dom (sec R.curve.σ (k j) (E j))).and <| (dom (E j)).and <| Eventually.and (R.alg_le_above (aE j)) <|
      (fix (A ⊓ N.act (φ j) Q)).and (fix (Y ⊔ N.act (φ j) P))).exists
  have on {ι : Type} [Finite ι] {S} {B : L'.Sub ι} (d : c.dom B) (o : On S B) : On S (c B) := (Integers.Absolute.copyEmb c).toPPoint.on d o
  have co {k : ℕ} (l : w ≤ k) : corank (c (R.curve.K k (cell Z δ))) = μ := by
    rw [corank, c.emb.rk_eq (ker k).1, rK, max_eq_left (sub_nonneg.2 (big.trans (mod_cast l)))]; simp
  refine ⟨_, w, _, R.curve.σ.countable, fresh, N.fixed (ker w).2.1 fun g z => ?_, on (ker w).1 (R.curve.on_K ..), by rwa [co le_rfl], fun j => ?_⟩
  · rw [← ((ker w).2.2 g).2, ← R.curve.K_shift prof, shift_cell z]
  obtain ⟨d₀, d, d', (m : N.field _), ⟨dA, fA⟩, dD, fD⟩ := all j
  obtain ⟨dK, mK, -⟩ := ker (k j)
  have oK := on dK (R.curve.on_K ..)
  have n₀ := c.neutral d₀ (R.curve.C.neutral (Fibres.const_sec ..))
  have n₁ := c.neutral d (R.curve.C.neutral (Fibres.const_sec ..))
  have copy {G B} (g : c.dom G) (b : c.dom B) : exc (c G) (c (R.curve.K (k j) (cell Z δ)) ⊔ (c B).pow _) = exc G (R.curve.K (k j) (cell Z δ) ⊔ B.pow _) := by
    rw [← c.emb.exc_apply_apply g (by in_class), c.emb.map_sup dK (by in_class), c.emb.map_pow b]
  replace v := (copy d d').trans_le (v j _)
  replace v₀ := (copy d₀ dX).trans_le (v₀ _)
  have gen : exc ⊤ (sec R.curve.σ (k j) (R.ext X) ⊔ (R.ext C).pow _ ⊔ Lin.Sub.map (.widen (le j)) ⊤) ≤ ε * μ := by
    have l : (w : ℝ) ≤ k j := mod_cast le j
    have := R.curve.σ.generation_mod 1 (R.const n) (off mC.2) (R.curve.σ.dom_sheaf (R.curve.reg_of_alg (R.alg mX.1)) (off mX.2)) w.cast_nonneg l le_rfl
    have eq : exc ((R.curve.σ.Γw (k j) (k j) (sheaf (R.ext X))).map (.right _ 1)) ((R.curve.σ.T (k j) w).left Unit ⊔ (R.ext C).right _) =
        exc (sec R.curve.σ (k j) (R.ext X)) (R.curve.σ.T (k j) w ⊔ (R.ext C).pow _) := by
      rw [show ∀ G : L'.Sub (Fin (k j) × Unit), G.map (.right _ 1) = G by intro G; ext; simp, ← excess_reindex (e := .prodPUnit _), reindex_sup]
      congr 2 <;> ext <;> simp [Function.comp_def, Sections.Γw]
    rw [eq, sat_sheaf (R.ext.bdl_iff.2 bdl), Lin.Sub.map_one, Emb.excess_hom_eq, exc, top, exc, rk_sup_pow (On.indep_compl (R.curve.σ.on_T ..) (off mC.2)),
      R.curve.σ.rk_T w.cast_nonneg l, R.curve.σ.T_nat (le j), ← sup_assoc, sup_right_comm] at this
    simp [exc] at this ⊢; linarith
  rw [← c.emb.exc_apply_apply (Class.top _) (by in_class)] at gen
  simp (disch := in_class) only [PHom.map_sup, PHom.map_pow, PHom.map_map, PHom.map_top, show c.emb (R.ext C) = C from fC] at gen
  obtain ⟨G, g, -, -, full, small⟩ := (Integers.rich (L := L) le_rfl).exists_compl_in
    (X := c (sec R.curve.σ (k j) (R.ext X)) ⊔ C.pow _ ⊔ Lin.Sub.map (.widen (le j)) ⊤) (le_baseConstantPart (show Neutral _ by in_class)) (Class.top _)
  have oD := On.mono (Class.sup _ mY.2 (tr mP (φ j)).2) fresh.subset_compl_left
  have oA := On.mono (Class.inf _ mA.2 (tr mQ (φ j)).2) fresh.subset_compl_left
  have εμ := mul_pos e μ0
  rw [co le_rfl]
  refine ⟨k j, le j, _, _ ⊔ G, _, mK, oK, by rw [co (le j), co le_rfl], ?_, Class.sup _ n₀ g, n₁, by rw [inf_top_eq] at full; rw [← full]; order, ?_, ?_,
    fun {Ω} _ _ ξ => ?_⟩
  · rw [← c.emb.map_comap _ dK, R.curve.comap_widen_K]
  · rw [fX] at v₀; grw [excess_sup_le₂, v₀, excess_le_rk₂, small, gen]; linarith
  · have : exc (c (E j)) (Y ⊔ N.act (φ j) P) ≤ ε := by grw [← fD, c.emb.exc_apply_apply d' dD, ← (b j).2.1, excess_le_dist₂, dE]
    grw [excess_sup_pow_le_add oK (on d' (oE j)) oD, v, co (le j), this]; linarith
  have mA' := Class.inf _ mA.1 (tr mQ (φ j)).1
  have near : exc (ξ (A ⊓ N.act (φ j) Q)) (ξ (c (E j))) ≤ ε := by
    grw [ξ.exc_point_le₂ mA' m, ← fA, c.emb.exc_apply_apply dA d', (b j).1, excess_le_dist₂, dist_comm, dE]
  have co' : corank (ξ (c (R.curve.K (k j) (cell Z δ)))) = μ := by rw [← co (le j), corank, corank, ξ.rk_eq mK]
  have fill : (rk (E j) - 2 * ε) * μ ≤ exc (ξ (c (sec R.curve.σ (k j) (E j)))) (ξ (c (R.curve.K (k j) (cell Z δ)))) := by
    have h := Hall.le_surplus (S := R.curve.σ.sitesᶜ) (by simpa using ξ.on mK oK) (rk (E j) - min ε (ε * μ)) (ξ.constEmb (c (sec R.curve.σ (k j) (E j))))
    rw [surplus_map _ n₁] at h
    replace h := h.trans (surplus_map (Integers.Absolute.copyEmb c) d).le
    have o : On R.curve.σ.sites (Hall.crowd R.curve.σ.sitesᶜ (rk (E j) - min ε (ε * μ)) (sec R.curve.σ (k j) (E j))) := 
      On.mono Hall.crowd_off (by simp)
    rw [Hall.surplus] at h
    generalize Hall.crowd _ _ (sec R.curve.σ (k j) (E j)) = W at h o
    have : _ ≤ exc (sec R.curve.σ (k j) (E j)) W := (enough j (P := ⊤) (.ofPEmb ((Emb.id L').toPartialRankEmbedding ⊤) le_top fun _ _ _ => rfl) _ W (oE j) o).trans_eq (by
      rw [← excess_reindex (e := .prodPUnit _)]; congr 1; ext; simp)
    rw [excess_eq_rank_sub_rank_inf₂, ξ.rk_eq (ξ.le n₁), c.emb.rk_eq d]
    rw [excess_eq_rank_sub_rank_inf₂, corank] at this; rw [corank] at co'
    change rk (ξ _ ⊓ _) - _ ≤ _ at h
    rw [← co'] at εμ μ0; nth_rw 1 [← co']
    nlinarith [min_le_left ε (ε * μ), min_le_right ε (ε * μ)]
  have ind := On.indep_compl oK (on d' (oE j))
  replace v := (ξ.exc_point_le₂ (ξ.le n₁) (by in_class)).trans v
  rw [show ξ _ = ξ _ ⊔ (ξ _).pow _ from ξ.toPPoint.map_sup_pow mK m ind] at v
  have one := excess_pow_sup_pow_eq_corank_mul (ξ.on mK oK) (ξ.on mA' oA) (ξ.on m (on d' (oE j)))
  have two := rk_sup_pow (ξ.toPPoint.indep mK m ind)
  simp only [GaussianFoundations.PPoint.toPPoint_apply, ξ.rk_eq m, c.emb.rk_eq d'] at two
  rw [co'] at one; rw [corank] at co'
  generalize ξ (c (sec R.curve.σ (k j) (E j))) = G, ξ (c (R.curve.K (k j) (cell Z δ))) = K, ξ (c (E j)) = V at *
  have := excess_sup_le₂ G K (K ⊔ V.pow _)
  rw [excess_eq_zero₂.2 le_sup_left] at this; rw [exc] at fill
  linarith [congrArg (rk (E j) * ·) co', mul_le_mul_of_nonneg_left near μ0.le, excess_triangle₄ ((ξ (A ⊓ N.act (φ j) Q)).pow _) (K ⊔ V.pow _) (G ⊔ K), excess_swap₂ (G ⊔ K) (K ⊔ V.pow _)]

end SteinbergForms.Sheets.Split
