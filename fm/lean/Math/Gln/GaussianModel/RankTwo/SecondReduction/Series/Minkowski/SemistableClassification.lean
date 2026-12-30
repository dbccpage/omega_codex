import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.DirectLimitRules
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.FactorExchange
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.BoundedPoles
import Gln.GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace RankTwoForms.Integers.Minkowski
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Limit Maass Lin.Sub

variable {L L' : Lin} [World L] [World L'] {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α] {X : L.Sub ι} {Y : L.Sub κ} {Z : L.Sub μ}
  {N N' : L.Sub Unit} {x : ℝ}

def Iso (X : L.Sub ι) (Y : L.Sub κ) : Prop := ∃ R, Between 0 0 R X Y

theorem Iso.symm : Iso X Y → Iso Y X := fun ⟨_, h⟩ => ⟨_, h.symm⟩
theorem Iso.trans : Iso X Y → Iso Y Z → Iso X Z := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, by simpa only [add_zero] using h.trans k⟩

theorem iso_pack {Ψ : L.Sub (ι ⊕ κ)} (p : Packs Ψ N) (n : Neutral Ψ) (b : Bdl X) : Iso (X ⊓ N.pow ι) (pack Ψ X) := by
  have h : Between 0 0 Ψ (N.pow ι) ⊤ := .of_neutral ⟨p.map_fst, bot_unique fun _ m => mem_bot.2 ((p.zero_iff (mem_comap_inl.1 m)).2 rfl), p.map_snd,
    bot_unique fun _ m => mem_bot.2 ((p.zero_iff (mem_comap_inr.1 m)).1 rfl)⟩ n
  rw [← p.pack_inf_base, pack, inf_comm Ψ]; exact ⟨_, h.restrict (Bdl.inf b h.bundle_of_boundedPoles) inf_le_right⟩

theorem iso_map (f : Mat ι κ) (i : ∀ x : ι → L.M, f.app x = 0 ↔ x = 0) (b : Bdl X) : Iso X (X.map f) :=
  have h : Between 0 0 (relOfMat f : L.Sub _) ⊤ (map f ⊤) := .of_neutral (graphIso_iff.2 (by simp [i, eq_comm (a := (0 : κ → L.M))])) (by simp)
  ⟨_, by simpa only [relImage_relOfMat] using h.restrict b le_top⟩

theorem Iso.left (h : Iso X Y) : Iso (X.left α) (Y.left α) := by
  obtain ⟨R, h⟩ := h
  have b := h.mor.bdl
  let R' := (R.left α).reindex (.sumProdDistrib ι κ α)
  have e x y : R'.Rel x y ↔ ∀ a, R.Rel (fun i => x (i, a)) fun k => y (k, a) := by
    simp only [R', Lin.Sub.Rel, mem_reindex, mem_left]; congr! 2; ext (_ | _) <;> rfl
  have t : ht R' = Nat.card α * ht R := by rw [ht_reindex _ (Bdl.left b), ht_left b]
  refine ⟨R', .of_ht ?_ (Bdl.reindex (Bdl.left b)) ?_ ?_⟩
  · obtain ⟨p, q, r, s⟩ := graphIso_iff.1 h.iso
    simp only [graphIso_iff, e, mem_left, ← p, ← r]
    refine ⟨fun _ => ⟨fun ⟨_, m⟩ a => ⟨_, m a⟩, fun m => ⟨fun k => (m k.2).choose k.1, fun a => (m a).choose_spec⟩⟩, fun _ => (forall_congr' fun _ => q _).trans ?_,
      fun _ => ⟨fun ⟨_, m⟩ a => ⟨_, m a⟩, fun m => ⟨fun k => (m k.2).choose k.1, fun a => (m a).choose_spec⟩⟩, fun _ => (forall_congr' fun _ => s _).trans ?_⟩
    all_goals simpa [funext_iff] using forall_comm
  · rw [t, ht_left h.bundle_of_boundedPoles, show ht R = ht X by simpa [← Pi.zero_def] using h.deg_left]
  · rw [t, ht_left h.symm.bundle_of_boundedPoles, (envelope_iff.2 h).ht_eq]

variable [HasCopies L]

theorem iso_cancel (n : Neutral N) (r : Nat.card α * rk N = 1) (b : Bdl X) (i : Indep X N) : Iso ((X ⊓ N.pow ι).left α) X := by
  obtain ⟨Φ, m, h⟩ := (GaussianFoundations.Integers.rich le_rfl).exists_graphIso Neutral.bot (Neutral.pow (κ := α) n) Neutral.bot (Neutral.top (ι := Unit)) bot_le bot_le
    (by simpa [rk_bot])
  obtain ⟨S, T, s, -, d, oX, oN⟩ := i.exists_countable
  obtain ⟨g, e, o⟩ := exists_perm_off s (On.compl oN d) Φ
  replace h := h.hom (perm g).toHom; simp only [Lax.map_pow, e, Lax.map_bot, Lax.map_top] at h
  have z {x y} (m : (perm g Φ).Rel x y) : x = 0 ↔ y = 0 := ⟨fun e => mem_bot.1 (h.mem_slack.2 (e ▸ m)), fun e => mem_bot.1 (h.mem_kernel.2 (e ▸ m))⟩
  have p : IsPacking (perm g Φ) := by
    refine ⟨⟨N, h.source⟩, h.target, bot_unique fun v m => ?_, bot_unique fun v m => ?_⟩
    all_goals have a := z (mem_iff_rel.1 m.1); have b := m.2; clear * - a b; simp_all [funext_iff]
  have := p.nonempty
  have k := iso_pack (p.along ι) (Neutral.packAlong ((neutral_perm g).2 m)) (Bdl.left b)
  rwa [p.pack_left (On.indep_compl oX o), show packBase (perm g Φ) = N by rw [packBase, h.source]; ext; simp, ← pow_left, ← left_inf] at k

theorem iso_perm (g) (b : Bdl N) : Iso N (perm g N) := by
  obtain ⟨A, n, -, p, e⟩ := exists_swap (fun _ : Unit => N) g Set.countable_empty (by simp)
  rw [← e (), show turn A N = pack A N by ext; simp [mem_turn, mem_pack, Unique.forall_iff]]; simpa using iso_pack p.auto n b

theorem Piece.exists_iso (E : Piece L) (X : Bool → L.Sub Unit) (s : ∀ i, Semistable E.x (X i)) (l : ∀ i, X i ≤ E.top) :
    ∃ N : Bool → L.Sub Unit, (∀ i, Neutral (N i) ∧ Indep (X i) (N i) ∧ rk (X !i) = rk E.top * rk (N i)) ∧ Iso (X false ⊓ N false) (X true ⊓ N true) := by
  obtain ⟨S, cS, o⟩ := exists_on_family X
  obtain ⟨b, new⟩ : ∃ b, b ∉ S := not_forall.1 fun h => Set.not_countable_univ (cS.mono fun b _ => h b)
  have st u i : Semistable E.x (along u (X i)) := let ⟨g, e⟩ := exists_perm_eq u (X i); e ▸ (s i).perm g
  have a i : E.At {b} (along (block b) (X !i)) _ := ⟨on_along (on_univ _) (by simp), by simpa [Piece.hi] using l _, rfl⟩
  let P i := along plain (X i) ⊓ along (block b) (X !i)
  have sP i : Semistable _ (P i) := (st ..).inf (st ..) (On.indep_compl (on_plain ∅ _) (on_along (on_univ _) (by simp)))
  have aP i : E.At {b} (P i) (E.ext (X i) ⊓ _) := ⟨Class.inf _ (on_plain ..) (a i).mem, inf_le_right.trans (a i).le, E.π_inf (on_plain ..) (a i).mem⟩
  obtain ⟨R, h⟩ : Iso (P false) (P true) := by
    let f (p : Site × Option Site) := p.2.elim (b, some p.1) fun t => if p.1 = b then (t, none) else p
    have i : f.Involutive := by rintro ⟨s, _ | t⟩; exacts [by simp [f], by by_cases e : s = b <;> simp [f, e]]
    obtain ⟨g, e⟩ := exists_perm_eq (cell.permCongr i.toPerm).toEmbedding (P false)
    rw [Hom.map_inf, along_along (w := block b) (on_univ _) (by simp [f]), along_along (w := plain) (on_univ _) (by simp [f]), inf_comm] at e
    exact (show P true = _ from e) ▸ iso_perm g (sP _).bdl
  obtain ⟨g, f, oR⟩ := exists_perm_on (uncountable_dom _) (Class.prod _ (aP false).mem (aP true).mem) R
  rw [Lax.map_prod, Lin.Sub.prod_inj] at f
  have k := h.iso.hom (perm g).toHom; simp only [f, Lax.map_bot] at k
  have aR : E.At {b} (perm g R) _ := ⟨oR, by
    rw [Lin.Sub.pow_sum]; exact le_inf (map_le_iff.1 (k.source.trans_le (aP _).le)) (map_le_iff.1 (k.target.trans_le (aP _).le)), rfl⟩
  have bR := (subbundle_perm_iff g).2 h.mor.bdl
  have tR := aR.ht_le (w := E.x) bR (by rw [ht_perm g h.mor.bdl, (envelope_iff.2 h).ht_eq, ← rk_relSymm, rk_graphIso k.symm]; simpa using (sP true).ht_le)
  replace bR := aR.bundle_iff_bundle₂.2 bR
  replace k : GraphIso (E.π (perm g R)) ⊥ _ ⊥ _ := ⟨((aR.map _).eq_iff (aP _)).1 k.source, by rw [← E.π_comap _ oR, k.kernel, E.π_bot],
    ((aR.map _).eq_iff (aP _)).1 k.target, by rw [← E.π_comap _ oR, k.slack, E.π_bot]⟩
  obtain ⟨K, _, ⟨Λ⟩⟩ := exists_power E.Direct
  let φ := Λ.emb.comp E.ext; let N i := Λ.emb (E.π (along (block b) (X !i)))
  have := φ.neBot_copies (Λ.keeps.comp E.keeps_ext) (Λ.hasSwaps_neutral fun _ => (E.exactSwaps Minkowski.exactSwaps).hasSwaps)
  replace k : GraphIso (Λ.emb (E.π (perm g R))) ⊥ (φ (X false) ⊓ N false) ⊥ (φ (X true) ⊓ N true) := by
    simpa only [Lax.map_bot, Hom.map_inf, φ, N, Ext.comp_apply] using k.hom Λ.emb.toHom
  rw [← Λ.emb.ht_eq bR, ← Λ.emb.rk_eq] at tR; rw [← Λ.emb.bdl_iff] at bR
  generalize Λ.emb (E.π (perm g R)) = R at k tR bR
  obtain ⟨c, d, m⟩ := ((φ.eventually_dom R).and (Filter.eventually_all.2 fun i =>
    (φ.eventually_dom (N i)).and ((φ.eventually_dom (φ (X i))).and (φ.eventually_fix (X i))))).exists
  have n i : Neutral (c (N i)) := c.neutral (m i).1 (Λ.emb.neutral_iff.2 ((a i).neutral (st ..).bdl (by simpa using (st (block b) !i).ht_le)))
  have ind i : Indep (X i) (c (N i)) := On.indep_compl (o i) (on_copy c (m i).1 (Λ.emb.on_iff.2 (E.on_π (a i).mem (on_along (on_univ _) (by simp [new])))))
  have e i : c (φ (X i) ⊓ N i) = X i ⊓ c (N i) := by rw [c.emb.map_inf (m i).2.1 (m i).1, (m i).2.2]
  replace k : GraphIso (c R) ⊥ (X false ⊓ c (N false)) ⊥ (X true ⊓ c (N true)) := by
    constructor <;> simp only [← c.emb.map_map _ d, ← c.emb.map_comap _ d, k.source, k.target, k.kernel, k.slack, e, PHom.map_bot]
  have t i := ((s i).inf (semistable_neutral (n i)) (ind i)).ht_eq
  replace tR := (c.ht_le d bR).2.trans tR; rw [← c.emb.rk_eq d] at tR
  exact ⟨fun i => c (N i), fun i => ⟨n i, ind i, by rw [c.emb.rk_eq (m i).1]; simpa [N, Piece.hi] using (a i).rk_eq⟩, _,
    .of_ht k (c.ht_le d bR).1 (by rwa [t, add_zero, ← rk_graphIso k]) (by rwa [t, add_zero, ← rk_graphIso k.symm, rk_relSymm])⟩

theorem Semistable.iso (c4 : Splitting.C4 L) (h : Semistable x X) (k : Semistable x Y) (r : rk X = rk Y) : Iso X Y := by
  obtain z | pos := (rk_nonneg X).eq_or_lt
  · obtain rfl : X = ⊥ := by simpa using z.symm
    obtain rfl : Y = ⊥ := by simpa using (z.trans r).symm
    exact ⟨Lin.Sub.prod ⊥ ⊥, .of_neutral (graphIso_iff.2 (by simp only [rel_prod]; simp)) (by in_class)⟩
  have : Nonempty ι := (Nat.card_pos_iff.1 (Nat.cast_pos.1 (pos.trans_le (rk_le_card X)))).1
  let B (i : Bool) : L.Sub (ι ⊕ κ) := cond i (.prod ⊥ Y) (X.prod ⊥)
  have bot {ι : Type} [Finite ι] : Semistable x (⊥ : L.Sub ι) := ⟨Bdl.bot, by simp [rk_bot], by simp +contextual [SlopesLe]⟩
  have sB i : Semistable x (B i) := by cases i; exacts [h.prod bot, bot.prod k]
  obtain ⟨S, cS, oX, oY⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨Φ, p, b, t, off⟩ := exists_fresh_packing L (ι ⊕ κ) cS
  have n : Neutral Φ := ⟨b, t⟩
  have iT := On.indep_compl (Class.prod _ oX oY) off
  have iB i : Indep (B i) Φ := On.indep_compl (by cases i <;> simp only [B, cond] <;> in_class) off
  have st {Z} (s : Semistable x Z) (i : Indep Z Φ) : Semistable x (pack Φ Z) :=
    s.alike (p.packs.pack_bot ▸ p.packs.alike n s.subquotient_bot (by indep) i.base) (Bdl.pack b s.bdl) (by rw [p.packs.rk_pack i.base, mul_comm])
  have c : (0 : ℝ) < Nat.card (ι ⊕ κ) := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨N, m, e⟩ := Piece.exists_iso ⟨_, x, by rw [p.rk_pack iT, rk_prod, ← r]; positivity, st (h.prod k) iT, c4⟩ (fun i => pack Φ (B i))
    (fun i => st (sB i) (iB i)) fun i => pack_mono (by cases i <;> exact Lin.Sub.prod_mono (by simp) (by simp))
  have u i := iso_cancel (α := Bool) (m i).1 (by
    have := (m i).2.2; rw [p.rk_pack iT, p.rk_pack (iB _), rk_prod, ← r, show rk (B !i) = rk X by cases i <;> simp [B, rk_bot, r]] at this
    field_simp at this; simp; linarith) (st (sB i) (iB i)).bdl (m i).2.1
  simp only [pow_unit] at u
  have v i := (iso_pack p.packs n (sB i).bdl).left.symm.trans
    (iso_cancel (α := ι ⊕ κ) (Neutral.packBase n) (by rw [p.rk_base, mul_inv_cancel₀ c.ne']) (sB i).bdl (iB i).base)
  have w := (v false).symm.trans (((u false).symm.trans (e.left.trans (u true))).left.trans (v true))
  have l := iso_map (.inl : Mat ι (ι ⊕ κ)) (by simp [funext_iff]) h.bdl; have r := iso_map (.inr : Mat κ (ι ⊕ κ)) (by simp [funext_iff]) k.bdl
  rw [Lin.Sub.map_inl] at l; rw [Lin.Sub.map_inr] at r
  exact l.trans (w.trans r.symm)

end RankTwoForms.Integers.Minkowski
