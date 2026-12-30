import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.HiddenLength.DensePlaces
import Gln.GaussianModel.QuaternionForms.Length.Packing.Basic

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub MulOpposite Hidden
open GaussianFoundations.Places (val)
variable {Λ : Lin} [World Λ] [Large Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι : Type} [Finite ι] {X Y U : Λ.Sub ι} (M : Model N)
  {L : Type} [CField L] {φ : OpsIn L Λ} {α : Translations L Z}

include M in
theorem Hidden.nearly_unit (p : φ.PresentsCover N α) {X Y U : Λ.Sub Unit} (x : N.field X) (y : N.field Y) (u : N.field U) (l : X ⊔ Y ≤ U) {q : Const L}
    (h : ∀ v, rk U ≤ rk (val v X ⊔ val v Y) + ‖q‖) : ∃ w, ∀ z : Entire L, (φ z).range ≤ U →
      ∃ a b t : Entire L, (φ a).range ≤ X ∧ (φ b).range ≤ Y ∧ z = a + b + w * (entire L).ofConst q * t := by
  obtain ⟨a, -, rfl, ia, -⟩ := exists_range p x
  obtain ⟨b, -, rfl, ib, -⟩ := exists_range p y
  obtain ⟨c, -, rfl, ic, -⟩ := exists_range p u
  have idem {a : Entire L} (i : a * a = a) : φ a * φ a = φ a := by rw [← map_mul, ← CSubring.Ty.coe_mul, i]
  have fix {z : Entire L} (l : (φ z).range ≤ (φ c).range) : c * z = z := CSubring.Ty.ext <| by
    rw [← sub_eq_zero, ← norm_eq_zero, ← φ.rank_map, show φ (↑(c * z) - ↑z) = φ 0 from Op.ext fun m => by
      simp [(Op.mem_range_idem (idem ic)).1 (l (x := fun _ => φ z m) (by simp))], φ.rank_map, norm_zero]
  obtain ⟨k, dvd⟩ := exists_entire_row fun i => ((![a, b, 1 - c] i : Entire L) : L)
  let d := a * (entire L).ofConst (k 0) + b * (entire L).ofConst (k 1) + (1 - c) * (entire L).ofConst (k 2)
  obtain ⟨w, s, t, e⟩ := RankGe.exists_generator M p (d := d) (q := q) fun v f m => by
    obtain ⟨e, _, n⟩ := exists_values p v
    have le i : (e (![a, b, 1 - c] i)).range ≤ f.range := by
      obtain ⟨x, o, r⟩ := dvd i
      rw [m.unique (n d).1, show ![a, b, 1 - c] i = d * .mk x o by ext; simp [r, d, Fin.sum_univ_three], map_mul]; exact Op.range_mul_le
    have r {a : Entire L} (i : a * a = a) := ((n a).1.range_eq (idem i)).symm
    have sub : (e a).range ⊔ (e b).range ≤ (e c).range := by rw [← r ia, ← r ib, ← r ic]; exact sup_le ((val v).mono (by order)) ((val v).mono (by order))
    have i : e c * e c = e c := by rw [← map_mul, ic]
    have bot : ((e a).range ⊔ (e b).range) ⊓ (e c).ker = ⊥ := bot_unique fun x m => by
      simp [unit_fun_eq, ← Op.mem_ker.1 m.2, (Op.mem_range_idem i).1 (sub m.1)]
    have up := rk_mono (show (e a).range ⊔ (e b).range ⊔ (e c).ker ≤ f.range from sup_le (sup_le (le 0) (le 1)) (by simpa [Op.range_one_sub i] using le 2))
    have eq := rk_sup_add_inf ((e a).range ⊔ (e b).range) (e c).ker
    have := h v
    rw [← (val v).rk_eq, r ia, r ib, r ic] at this
    simp only [bot, rk_bot, Op.rk_ker, Op.rk_range] at up eq this; linarith
  refine ⟨c * w, fun z m => ⟨a * ((entire L).ofConst (k 0) * s * z), b * ((entire L).ofConst (k 1) * s * z), t * z, ?_, ?_, ?_⟩⟩
  iterate 2 rw [CSubring.Ty.coe_mul, map_mul]; exact Op.range_mul_le
  have := congrArg (c * · * z) e
  simpa [d, mul_add, add_mul, ← mul_assoc, mul_sub, ic, fix m, fix (le_sup_left.trans l), fix (le_sup_right.trans l)] using this.symm

theorem Model.nearly (p : φ.PresentsCover N α) {X' Y'} (r : M.span.Rel X' X) (s : M.span.Rel Y' Y) (x : M.tame X) (y : M.tame Y) (u : N.field U) (l : X ⊔ Y ≤ U)
    {ε : ℝ} (e : ε ≤ 1) (h : ∀ v : M.Λ'.Place, rk U ≤ rk (val v X' ⊔ val v Y') + ε) : Nearly ε (evecs φ U) (evecs φ X ⊔ evecs φ Y) := by
  classical
  have := Fintype.ofFinite ι
  have le : rk U - ε ≤ rk (X ⊔ Y) := by
    obtain ⟨v⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (placesOver (M.R.ext.weak.primes Θ.primes) default)
    obtain ⟨X, rfl, rfl⟩ := r; obtain ⟨Y, rfl, rfl⟩ := s
    have := rk_mono (sup_le ((val v).mono (le_sup_left (a := M.span.i X) (b := M.span.i Y))) ((val v).mono le_sup_right))
    simp only [Spec.rk_eq, ← Hom.map_sup, Emb.rk_eq] at this ⊢; linarith [h v]
  have pos : 0 ≤ ε := by linarith [rk_mono l]
  cases isEmpty_or_nonempty ι
  · exact ⟨0, 0, by simpa, fun v _ => by simp [Subsingleton.elim v 0]⟩
  replace h := le_rk_val M.span r s (Tame.isBundle_of_tame x) (Tame.isBundle_of_tame y) le fun v => sub_le_iff_le_add.2 (h v)
  obtain ⟨S, c, ox, oy, ou⟩ := Site.exists_large ((eventually_on X).and <| (eventually_on Y).and (eventually_on U))
  obtain ⟨f, sub⟩ : ∃ f : Laurent.Frame, S ⊆ Set.range f := by
    obtain ⟨_⟩ := Set.countable_infinite_iff_nonempty_denumerable.1 ⟨c.union (Set.countable_range M.frame), (Set.infinite_range_of_injective M.frame.injective).mono Set.subset_union_right⟩
    let e := Denumerable.eqv ↑(S ∪ Set.range M.frame)
    exact ⟨⟨_, Subtype.val_injective.comp e.symm.injective⟩, fun s m => ⟨e ⟨s, .inl m⟩, by simp⟩⟩
  obtain ⟨i, P, -, -, full, -, ap⟩ := Mx.exists_full (k := Const L) (ι := ι) f
  have on {a : Const L} (h : a ⫫ f) : On Sᶜ (φ a).graph := Op.lies_iff.1 <| ((apart_frame_iff.1 h).mono (Set.compl_subset_compl.2 sub)).imp
    fun _ t => ⟨t.1, t.2.1, fun g e => (φ.consts.map_smul g a).symm.trans (congrArg _ (t.2.2 g e))⟩
  have orth {B : Type} [Ring B] {e} (P : Mx.Packing e ι) (ρ : Const L →+* B) (x : ι → B) j : ρ (P.proj j) * ∑ l, ρ (P.inj l) * x l = ρ e * x j := by
    rw [Finset.mul_sum, Fintype.sum_eq_single j fun l n => ?_] <;> rw [← mul_assoc, ← map_mul]
    · rw [P.proj_inj]
    · simp [P.proj_inj_of_ne n.symm]
  let Φ : Λ.Sub (ι ⊕ Unit) := inter fun j => (φ (P.proj j)).graph.comap (.pair .snd (.pull fun _ => .inl j))
  have mem v : v ∈ Φ ↔ ∀ j, φ (P.proj j) (v (.inr ())) = v (.inl j) := by simp only [Φ, mem_inter, mem_comap]; simp [mem_iff_rel]
  have pk : IsPacking Φ := by
    refine ⟨⟨(φ i).range, le_antisymm ?_ fun v m => ?_⟩, top_unique fun v _ => ⟨Sum.elim (fun j => φ (P.proj j) (v ())) v, (mem _).2 (by simp), by simp⟩, ?_, ?_⟩
    · rintro _ ⟨v, m, rfl⟩
      refine mem_pow.2 fun j => Op.mem_range.2 ⟨v (.inl j), ?_⟩
      simp [← (mem v).1 m, ← Op.mul_apply, ← map_mul, ← Const.coe_mul]
    · choose w k using fun j => Op.mem_range.1 (mem_pow.1 m j)
      refine ⟨Sum.elim v fun _ => ∑ l, φ (P.inj l) (w l), (mem _).2 fun j => ?_, by simp⟩
      simp only [Sum.elim_inr, map_sum, ← Op.mul_apply, ← map_mul, ← Const.coe_mul]
      rw [Fintype.sum_eq_single j fun l n => by simp [P.proj_inj_of_ne n.symm]]; simp [k]
    · refine bot_unique fun v ⟨m, z⟩ => ?_
      have z : ∀ j, v (.inl j) = 0 := by simpa [funext_iff] using z
      have := congrArg (φ.consts · (v (.inr ()))) full
      simp only [map_sum] at this
      simpa [funext_iff, (mem v).1 m, z, Unique.forall_iff] using this.symm
    · refine bot_unique fun v ⟨m, z⟩ => ?_
      have z : v (.inr ()) = 0 := by simpa [unit_fun_eq] using z
      simp [funext_iff, ← (mem v).1 m, z, Unique.forall_iff]
  have n : Neutral Φ := Neutral.inter fun j => Neutral.comap (p.mem_consts.1 (P.proj j).mem)
  have ind {X : Λ.Sub ι} (o : On S X) : Indep X Φ := On.indep_compl o ((On _).inter fun j => (On _).comap (on (ap j).2))
  have fld {X : Λ.Sub ι} (x : N.field X) := Class.pack N.field.toClass (N.act.constants_le n) x
  let ρ := (entire L).ofConst
  have iff {X : Λ.Sub ι} {a : Entire L} : (φ a).range ≤ GaussianFoundations.pack Φ X ↔ (fun j => ρ (P.proj j) * a) ∈ evecs φ X := by
    have k v := pk.packs.mem_pack_iff (X := X) (x := fun j => φ (P.proj j) (v ())) (y := v) ((mem _).2 (by simp))
    refine ⟨fun l m => by simpa [ρ] using (k fun _ => φ a m).1 (l (by simp)), fun l v m => ?_⟩
    obtain ⟨m, e⟩ := Op.mem_range.1 m
    simpa [k, ρ, e] using l m
  have mul {X : Λ.Sub ι} (o : On S X) {a : Const L} (h : a ⫫ f) {v} (m : v ∈ evecs φ X) : (fun j => ρ a * v j) ∈ evecs φ X := fun t => by
    simpa [ρ] using Op.apply_mem (On.indep_compl o (on h)) (m t)
  have card : (1 : ℝ) ≤ Fintype.card ι := mod_cast Fintype.card_pos
  obtain ⟨q, iq, rq⟩ := exists_idempotent (Const L) (r := ε / Fintype.card ι) (by positivity) ((div_le_self pos card).trans e)
  have nq : Fintype.card ι * ‖q‖ = ε := by rw [rq]; field_simp
  obtain ⟨Q, -⟩ := Mx.exists_packing (ι := ι) iq (nq.trans_le e)
  obtain ⟨w, k⟩ := nearly_unit M p (fld (Tame.field x)) (fld (Tame.field y)) (fld u) (sup_le (pack_mono (by order)) (pack_mono (by order))) (q := q) fun v => by
    rw [rk_val_pack pk n (ind ox) (ind oy), pk.rk_pack (ind ou), rq, Nat.card_eq_fintype_card, ← add_div]; gcongr; linarith [h v]
  refine ⟨fun j => ∑ l, ρ (P.inj l) * ρ (P.proj j) * w * ρ (Q.proj l), ∑ l, Q.inj l * Q.proj l, ?_, fun v m => ?_⟩
  · exact (norm_sum_le_of_le _ fun l _ => by simpa using rank_mul_le_mid (Q.inj l) q (Q.proj l)).trans (by simp [nq])
  have o₁ : ∀ (x : ι → Entire L) j, ρ (P.proj j) * ∑ l, ρ (P.inj l) * x l = ρ i * x j := orth P ρ.toRingHom
  have o₂ : ∀ (x : ι → Entire L) j, ρ (Q.proj j) * ∑ l, ρ (Q.inj l) * x l = ρ q * x j := orth Q ρ.toRingHom
  replace o₁ l j : ρ (P.proj j) * ∑ j, ρ (P.inj j) * (ρ (P.proj l) * v j) = ρ (P.proj l) * v j := by rw [o₁, ← mul_assoc, ← map_mul, P.mul_proj]
  choose a b t ha hb eq using fun l => k (∑ j, ρ (P.inj j) * (ρ (P.proj l) * v j)) (iff.2 (by simpa only [o₁] using mul ou (ap l).2 m))
  convert Submodule.add_mem_sup (sum_mem (t := .univ) fun l _ => Submodule.add_mem_sup (mul ox (ap l).1 (iff.1 (ha l))) (mul oy (ap l).1 (iff.1 (hb l))))
    (Submodule.smul_mem _ (op (∑ l, ρ (Q.inj l) * t l)) (Submodule.mem_span_singleton_self _))
  have fix : ρ (∑ l, Q.inj l * Q.proj l) * ∑ l, ρ (Q.inj l) * t l = ∑ l, ρ (Q.inj l) * t l := by
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc, o₂]; simp only [← mul_assoc, ← map_mul, Q.inj_mul]
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul]
  rw [mul_assoc, fix]
  trans ∑ l, ρ (P.inj l) * (ρ (P.proj j) * ∑ j, ρ (P.inj j) * (ρ (P.proj l) * v j))
  · simp only [o₁]; simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]; rw [full]; simp
  · simp only [eq, Finset.sum_mul, mul_assoc, o₂, mul_add, Finset.sum_add_distrib]; rfl

end QuaternionForms.Global.Export
