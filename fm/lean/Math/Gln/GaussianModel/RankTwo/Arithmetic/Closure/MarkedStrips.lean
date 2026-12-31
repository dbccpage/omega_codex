import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section

namespace RankTwoForms.Arithmetic.Strips
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rules Maass Lin.Sub Filter Topology Finset
open GaussianFoundations.Flow (line)

variable {L L' : Lin} {ι α : Type} [Finite ι] [Fintype α]

section
variable [Tensor L]

omit [Fintype α] in
theorem excess_inf_le_sum₄ (X : L.Sub ι) (s : Finset α) (Y : α → L.Sub ι) : exc X (s.inf Y) ≤ ∑ a ∈ s, exc X (Y a) := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 le_top).le
  | cons a s _ h => rw [inf_cons, sum_cons]; exact (excess_inf_le₂ ..).trans (by linarith)

theorem exists_partition (K : α → L.Sub Unit) (zero : univ.inf K = ⊥) (sum : ∑ a, (1 - rk (K a)) = 1) :
    ∃ Q : Partition L α, (∀ P : Class L, (∀ a, P (K a)) → Q.In P) ∧
      ∀ A : α → L.Sub Unit, (∀ a, Q.Off (A a)) → (univ.inf fun a => K a ⊔ A a) ≤ Q.mix A := by
  classical
  let E (a : α) := (univ.erase a).inf K
  have le {a b} (n : b ≠ a) : E a ≤ K b := inf_le (by simpa)
  have bot a : E a ⊓ K a = ⊥ := by rw [inf_comm, ← inf_insert, insert_erase (mem_univ a), zero]
  have r a : rk (E a) = 1 - rk (K a) := by
    have h := excess_inf_le_sum₄ ⊤ (univ.erase a) K
    have k := rk_sup_add_inf (E a) (K a)
    simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, sum_erase_eq_sub (mem_univ a), sum] at h
    rw [bot, rk_bot] at k; linarith [rk_le_one (E a ⊔ K a)]
  have rs (s : Finset α) : rk (s.sup E) = ∑ a ∈ s, (1 - rk (K a)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s n h =>
      have k := rk_sup_add_inf (E a) (s.sup E)
      rw [le_bot_iff.1 ((inf_le_inf_left (E a) (Finset.sup_le fun b m => le (ne_of_mem_of_not_mem m n).symm)).trans (bot a).le), rk_bot, r] at k
      rw [sup_cons, sum_cons]; linarith
  let Q : Partition L α := ⟨E, eq_of_le_of_rk_le le_top (by rw [rs, sum]; exact rk_le_one _), by simpa only [r]⟩
  refine ⟨Q, fun P h a => P.finsetInf fun b _ => h b, fun A o => ?_⟩
  have e a : (univ.erase a).sup E = K a := eq_of_le_of_rk_le (Finset.sup_le fun b m => le (ne_of_mem_erase m).symm)
    (by rw [rs, sum_erase_eq_sub (mem_univ a), sum]; simp)
  refine le_trans (b := univ.inf fun a => Q.mix fun b => if b = a then A a else ⊤) (Finset.inf_mono_fun fun a _ => sup_le ?_ ?_) ?_
  · exact e a ▸ Finset.sup_le fun b m => le_trans (by simp [ne_of_mem_erase m, Q]) (Q.inf_le_mix _ b)
  · exact (Q.mix_const (o a)).ge.trans (Q.mix_mono fun b => by split <;> simp)
  · rw [← Q.mix_finsetInf]; exact Q.mix_mono fun a => (inf_le (mem_univ a)).trans (by simp)

def push [Ranked L'] {P : Class L} (σ : PartialRankEmbedding P L') (Q : Partition L α) (h : Q.In P) : Partition L' α :=
  ⟨fun a => σ (Q a), by rw [← σ.map_finsetSup fun a _ => h a]; simp, by simp [σ.rk_eq (h _)]⟩

theorem dist_inf_add_sup (X Y V : L.Sub ι) : dist (X ⊓ V) (Y ⊓ V) + dist (X ⊔ V) (Y ⊔ V) ≤ dist X Y := by
  simp only [dist_eq_rk]
  linarith [rk_sup_add_inf (X ⊔ Y) V, rk_sup_add_inf (X ⊓ Y) V, rk_mono (show X ⊓ V ⊔ Y ⊓ V ≤ (X ⊔ Y) ⊓ V by order),
    rk_mono (show X ⊓ Y ⊓ V ≤ X ⊓ V ⊓ (Y ⊓ V) by order), rk_mono (show X ⊔ V ⊔ (Y ⊔ V) ≤ X ⊔ Y ⊔ V by order),
    rk_mono (show X ⊓ Y ⊔ V ≤ (X ⊔ V) ⊓ (Y ⊔ V) by order)]

theorem le_dist_mix [Complete L] {P : SubField L} {Q : Partition L α} (h : Q.In P.toClass) {X : α → L.Sub ι} (o : ∀ a, Q.Off (X a)) {d : ℝ}
    (far : ∀ a Y, P Y → d ≤ dist (X a) Y) {Z : L.Sub ι} (z : P Z) : d ≤ dist Z (Q.mix X) := by
  classical
  suffices ∀ s : Finset α, ∀ Z, P Z → ∑ a ∈ s, rk (Q a) * d ≤ dist Z (Q.mix fun a => if a ∈ s then X a else ⊥) by simpa using this univ Z z
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    intro Z z
    let W := Q.mix fun b => if b = a then (⊥ : L.Sub ι) else ⊤
    have first : d * rk (Q a) ≤ dist (Z ⊓ (Q a).pow ι) (X a ⊓ (Q a).pow ι) := not_lt.1 fun l =>
      have ⟨D, m, l⟩ := P.cancel (o a a) (P.inf z (P.pow (h a))) l; l.not_ge (far a D m)
    have e : ((Q.mix fun b => if b ∈ cons a s n then X b else ⊥) ⊔ (Q a).pow ι) ⊓ W = Q.mix fun b => if b ∈ s then X b else ⊥ := by
      rw [← top_inf_eq ((Q a).pow ι), ← Q.mix_single, ← Q.mix_sup (fun b => by split <;> in_class) (fun b => by split <;> in_class), ← Q.mix_inf]
      exact Q.mix_congr fun b _ => by by_cases e : b = a <;> simp [e, n]
    have rest := ih ((Z ⊔ (Q a).pow ι) ⊓ W) (P.inf (Class.sup _ z (P.pow (h a))) (h.mix fun b => by split <;> in_class))
    grw [← e, dist_inf_inf, dist_self] at rest
    refine le_trans ?_ (dist_inf_add_sup _ _ ((Q a).pow ι))
    simp only [sum_cons, Q.mix_inf_event, mem_cons_self, ite_true]; linarith
end

variable [World L] {R : Set Site} {ε : ℝ}

theorem split {Z : Flow} {C : Rules.Square L Z} (F : Rules.Factor C) {u : ℕ → Z} (apart : Pairwise fun m n => 2 < dist (u m) (u n)) {α : Z → ℝ}
    (short : Thin 1 1 α) {n : ℕ} (mass_eq : n * mass α = F.width) :
    (univ.inf fun i : Fin n => F.K (Z.shift (u i) α)) = ⊥ ∧ ∑ i : Fin n, (1 - rk (F.K (Z.shift (u i) α))) = 1 := by
  have w := F.width_pos
  have prof i := short.1.shift (u i)
  let K (i : ℕ) := F.K (Z.shift (u i) α)
  have near {i σ} (h : Z.shift (u i) α σ ≠ 0) : dist σ (u i) ≤ 1 := by simpa using (short.shift (u i)).near h
  have all (m : ℕ) : ∃ φ, IsProfile φ ∧ mass φ = m * mass α ∧ F.K φ = (range m).inf K ∧ ∀ σ, φ σ ≠ 0 → ∃ i < m, dist σ (u i) ≤ 1 := by
    induction m with
    | zero => exact ⟨0, .zero, by simp⟩
    | succ m ih =>
      obtain ⟨φ, h, e, k, s⟩ := ih
      have sup : Z.shift (u m) α + φ = Z.shift (u m) α ⊔ φ := funext fun σ => by
        by_cases z : φ σ = 0
        · simpa [z] using (prof m).1 σ
        obtain ⟨i, l, s⟩ := s σ z
        have : Z.shift (u m) α σ = 0 := by_contra fun z => by linarith [near z, apart l.ne, dist_triangle_left (u i) (u m) σ]
        simpa only [Pi.add_apply, Pi.sup_apply, this, zero_add, right_eq_sup, Pi.zero_apply] using h.1 σ
      refine ⟨_, (prof m).add h, by rw [mass_add (prof m) h, e]; simp; ring, by rw [sup, F.K_sup (prof m) h, k, range_add_one, inf_insert], fun σ z => ?_⟩
      by_cases z' : φ σ = 0
      · exact ⟨m, by simp, near (by simpa only [Pi.add_apply, z', add_zero] using z)⟩
      · exact (s σ z').imp fun i h => ⟨by omega, h.2⟩
  obtain ⟨φ, h, e, k, -⟩ := all n
  have r i : 1 - rk (K i) = mass α / F.width := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun z => w.ne (by simpa [z] using mass_eq))
    have e := F.rk_K (prof i)
    rw [mass_shift, max_eq_left (by nlinarith [mass_nonneg short.1])] at e
    field_simp; linarith
  refine ⟨le_bot_iff.1 ?_, by simp only [K] at r; simp only [r]; simp [← mul_div_assoc, mass_eq, w.ne']⟩
  rw [← F.K_inf_T_eq_bot h le_rfl (e.trans mass_eq).ge, F.T_width, inf_top_eq, k]
  exact Finset.le_inf fun i m => inf_le (f := fun i : Fin n => K i) (mem_univ ⟨i, mem_range.1 m⟩)

theorem of_square {Z : Flow} {C : Rules.Square L Z} [C.Wide] {A : L.Sub Unit} (a : C.Alg A) (b : Bdl A) {u : ℕ → Z}
    (apart : Pairwise fun m n => 2 < dist (u m) (u n)) (c : R.Countable) (o : On R A) (pos : 0 < ε) :
    ∃ (n : ℕ) (Q : Partition L (Fin n)) (Γ : _), Q.In C.Alg ∧ Q.In (On Rᶜ) ∧ Neutral Γ ∧ dist Γ (Q.mix fun i => C.tr (u i) A) ≤ ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨F, wide, d⟩ := C.exists_factor c (ht A / (ε / 3))
  have w := F.width_pos
  have off := On.compl o d.symm
  obtain ⟨δ, q, values⟩ := F.values a off _ (div_pos p w)
  obtain ⟨α, ⟨n, mass_eq⟩, thin, ⟨short, -⟩⟩ := ((C.frequently_thin w).and_eventually ((C.eventually_diagonal q).and (C.eventually_diagonal one_pos))).exists
  obtain ⟨zero, sum⟩ := split F apart short mass_eq
  obtain ⟨Q, mem, le⟩ := exists_partition _ zero sum
  have on : Q.In (On Rᶜ) := mem _ fun _ => On.compl (F.on_K _) d
  have off' (i : Fin n) := on.off_compl (C.on_tr a o (u i))
  refine ⟨n, Q, F.Γ A, mem _ fun _ => F.alg_K _, on, C.const_neutral (F.const_Γ A), ?_⟩
  have each i : exc (F.Γ A) (F.K (Z.shift (u i) α) ⊔ C.tr (u i) A) ≤ ε / 3 / F.width * mass α := by
    have := values α thin.1
    rwa [← (C.tr (u i)).exc_apply_apply (C.const_alg (F.const_Γ A)) (Class.sup _ (F.alg_K α) a), C.tr_const _ (F.const_Γ A),
      PHom.map_sup _ (F.alg_K α) a, F.tr_K short.1] at this
  have small : exc (F.Γ A) (Q.mix fun i => C.tr (u i) A) ≤ ε / 3 := by
    grw [← le _ off', excess_inf_le_sum₄, sum_le_sum fun (i : Fin n) _ => each i]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_left_comm, mass_eq, div_mul_cancel₀ _ w.ne']
  have large := le_h0_bot b le_rfl F.width
  rw [← F.rk_Γ A ⟨C.alg_reg a, off⟩] at large
  rw [div_le_iff₀ p] at wide
  rw [dist_eq_two_mul_excess, Q.rk_mix_eq off' fun i => (C.tr _).rk_eq a]; nlinarith

variable [HasCopies L] {Θ : Integers.Theta L} {u : ℕ → line} (apart : Pairwise fun m n => 2 < dist (u m) (u n)) (c : R.Countable)
include apart c

theorem of_unit {B : L.Sub Unit} (m : Θ.field B) (pos : 0 < ε) : ∃ (n : ℕ) (Q : Partition L (Fin n)) (Γ : _),
    Q.In Θ.field.toClass ∧ Q.In (On Rᶜ) ∧ Neutral Γ ∧ dist Γ (Q.mix fun i => Θ.cover.act (u i) B) < ε := by
  obtain ⟨A, a, near, _, fin⟩ := Twist.exists_finiteHeight Θ.cover m (half_pos pos)
  obtain ⟨S, cS, oA, oB⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  obtain ⟨L', _, _, _, ⟨ρ⟩⟩ := CoversAreCurves.out Θ.cover
  obtain ⟨n, Q, Γ, alg, on, const, d⟩ := of_square (C := ρ.curve.square) (ρ.alg a) (ρ.ext.bdl_iff.2 (Θ.cover.act.one_apply a ▸ (fin 1).1)) apart
    (c.union cS) (ρ.ext.on_iff.2 (On.inr oA)) (half_pos pos)
  have := ρ.ext.neBot_copies ρ.keeps ρ.swaps
  obtain ⟨j, dΓ, h⟩ := ((ρ.ext.eventually_dom Γ).and (eventually_all.2 fun i : Fin n => ((ρ.ext.eventually_dom (Q i)).and (ρ.alg_le_above (alg i))).and
    ((ρ.ext.eventually_dom (ρ.ext (Θ.cover.act (u i) A))).and (ρ.ext.eventually_fix (Θ.cover.act (u i) A))))).exists
  have dQ : Q.In j.dom := fun i => (h i).1.1
  let σ : PartialFieldEmb ⟨j.dom, j.closed, j.dom_perm⟩ L := ⟨j.emb, j.map_perm⟩
  have on' : (push j.emb Q dQ).In (On (R ∪ S)ᶜ) := fun i => σ.on (dQ i) (on i)
  refine ⟨n, push j.emb Q dQ, j Γ, fun i => (h i).1.2, on'.subset (by simp), j.neutral dΓ const, ?_⟩
  change dist Γ (Q.mix fun i => ρ.curve.tr (u i) (ρ.ext A)) ≤ _ at d
  simp only [ρ.tr_ext a] at d
  rw [← j.emb.dist_eq dΓ (dQ.mix fun i => (h i).2.1), j.emb.map_mix (Q' := push j.emb Q dQ) dQ (fun _ => rfl) fun i => (h i).2.1] at d
  simp only [fun i => (h i).2.2] at d
  have := (push j.emb Q dQ).dist_mix_le (fun i => on'.off_compl (Θ.cover.act.on (u i) a (On.inr oA)))
    (fun i => on'.off_compl (Θ.cover.act.on (u i) m (On.inr oB))) fun i => ((Θ.cover.act (u i)).dist_eq a m).le
  exact (dist_triangle ..).trans_lt ((add_le_add d this).trans_lt (by linarith [dist_comm A B]))

theorem exists_mix {B : L.Sub ι} (m : Θ.field B) (pos : 0 < ε) : ∃ (n : ℕ) (Q : Partition L (Fin n)) (Γ : _),
    Q.In Θ.field.toClass ∧ Q.In (On Rᶜ) ∧ Neutral Γ ∧ dist Γ (Q.mix fun i => Θ.cover.act (u i) B) < ε := by
  cases isEmpty_or_nonempty ι
  · obtain ⟨n, Q, -, h, o, -⟩ := of_unit apart c Θ.field.top pos
    exact ⟨n, Q, ⊥, h, o, Class.bot _, by convert pos; exact dist_eq_zero.2 (le_antisymm bot_le fun x _ => mem_bot.2 (Subsingleton.elim ..))⟩
  obtain ⟨S, cS, oB⟩ := exists_on B
  obtain ⟨Φ, p, (nΦ : Neutral Φ), oΦ⟩ := (Integers.ample (L := L) le_rfl).exists_packing ι cS
  obtain ⟨S, T, cS, cT, dis, oB, oΦ⟩ := (On.indep_compl oB oΦ).exists_countable
  have base : 0 < rk (packBase Φ) := by rw [p.rk_base]; simp
  obtain ⟨n, Q, Γ, h, o, const, d⟩ := of_unit apart (c.union (cS.union cT)) (Class.pack Θ.field.toClass (Θ.constants_le nΦ) m) (mul_pos pos base)
  have oB' i := Θ.cover.act.on (u i) m oB
  have e i : Θ.cover.act (u i) (pack Φ B) = pack Φ (Θ.cover.act (u i) B) := by
    have k : Θ.cover.field Φ := Θ.constants_le nΦ
    have m : Θ.cover.field B := m
    rw [pack, PHom.map_map _ _ (by in_class), PHom.map_inf _ k (by in_class), PHom.map_comap _ _ m, Θ.cover.act.const _ nΦ, pack]
  simp only [e] at d
  rw [Q.mix_pack (o.off_compl (On.inr (On.inr oΦ))) fun i => o.off_compl (On.inr (On.inl (oB' i))), ← p.packs.dist_unpack, p.packs.unpack_pack] at d
  have on : On Tᶜ (Q.mix fun i => Θ.cover.act (u i) B) := (o.subset (by grind)).mix fun i => On.compl (oB' i) dis.symm
  obtain ⟨D, k, l⟩ := (constants L).cancel (On.indep_compl oΦ on).symm.base (Class.unpack Neutral nΦ const) d
  exact ⟨n, Q, D, h, o.subset (by grind), k, by rwa [dist_comm]⟩

end RankTwoForms.Arithmetic.Strips
