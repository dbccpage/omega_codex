import Gln.GaussianModel.RankTwo.BaseChange.Values.FunctionField
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HullAsTest

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Values
open scoped BigOperators

variable {E Ω : Lin} [Tensor E] [Tensor Ω] [Complete E] [Complete Ω] {ι α : Type} [Finite ι] {ε : ℝ} {m : ℕ} {S : Surf E} {j : SitedFieldEmbedding E Ω} {F F' : SubField Ω}

namespace Generic
variable {z z' : PartialFieldEmb S.V.field Ω} (h : S.Generic j F z) {C : Ω.Sub ι}
include h

theorem mem (X : E.Sub ι) : F (j X) := h.le (j.range_self X)

theorem mono (lo : j.range ≤ F') (hi : F' ≤ F) : S.Generic j F' z := ⟨lo, fun c => h.rk_eq (hi c)⟩

theorem const (X : E.Sub ι) : z (Fun.const E X) = j X := by
  have x := S.const_le (SitedFieldEmbedding.range_self _ X)
  have := h.rk_eq (h.mem X) x
  exact (eq_of_le_of_rk_le (excess_eq_zero₂.1 (by simp [excess_eq_rank_sub_rank_inf₂, this])) (by simp [z.rk_eq x])).symm

theorem tendsto {y : ℕ → E.Sub ι} (c : F C) (f : S.V.field (ulim _ y)) : Tendsto (fun n => rk (C ⊓ j (y n))) (hyperfilter ℕ) (𝓝 (rk (C ⊓ z (ulim _ y)))) := by
  simpa [h.rk_eq c f] using tendsto_rk_ultralimit (hyperfilter ℕ) fun n => C ⊓ j (y n)

theorem exists_emb : ∃ τ : PartialFieldEmb (F ⊔ z.range) (Fun Ω), (∀ {ι : Type} [Finite ι] {C : Ω.Sub ι}, F C → τ C = Fun.const Ω C) ∧
    ∀ {ι : Type} [Finite ι] {Y : (Fun E).Sub ι}, S.V.field Y → τ (z Y) = Fun.map j Y := by
  obtain ⟨τ, c, f⟩ := ((Fun.const Ω).toPartialFieldEmb F).exists_sup ((Fun.map j).compPartialFieldEmb z.symm) (by
    rintro ι _ _ C ⟨Y, y, rfl⟩ c
    change rk (Fun.map j (z.symm (z Y)) ⊓ Fun.const Ω C) = rk (z Y ⊓ C)
    rw [z.symm_apply_apply y, inf_comm, ← h.rk_eq c y, inf_comm])
  exact ⟨τ, c, fun y => (f (z.range_self y)).trans (congrArg (Fun.map j ·) (z.symm_apply_apply y))⟩

theorem symm (h' : S.Generic j (F ⊔ z.range) z') : S.Generic j (F ⊔ z'.range) z := by
  obtain ⟨σ, σc, σz⟩ := h.exists_emb
  refine ⟨h.le.trans le_sup_left, fun {ι _ C Y} c f => ?_⟩
  obtain ⟨τ, l, r⟩ := σ.exists_sup ((Fun.const Ω).toPartialFieldEmb z'.range) (by
    rintro ι _ _ C ⟨Y, f, rfl⟩ c
    obtain ⟨x, _, m, e⟩ := range_sup_le (M := F.upow _) σ (fun _ _ _ c => by simpa [σc c]) (by
      rintro ι _ _ ⟨Y, f, rfl⟩
      obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
      exact σz f ▸ by rw [SitedFieldEmbedding.uprod_ultralimit]; exact SubField.uprod_ultralimit (.of_forall fun _ => h.mem _)) (σ.range_self c)
    obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
    change rk (Fun.const Ω (z' _) ⊓ _) = rk (z' _ ⊓ C)
    rw [inf_comm, inf_comm _ C, ← e, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
    refine rk_ultralimit_eq ?_
    simp only [h'.rk_eq (SubField.sup_left (m _)) f]
    refine S.tendsto_rk (f := .id E) (by simpa) (fun n => ?_) (h'.tendsto c f)
    rw [← σ.rk_eq (Class.inf _ c (h'.mem _)), σ.map_inf c (h'.mem _)]
    change Tendsto _ _ (𝓝 (rk (σ C ⊓ σ _)))
    simpa [σc (h.mem _), e] using tendsto_rk_ultralimit (hyperfilter ℕ) fun i => x i ⊓ j (y n))
  have le : F ⊔ z'.range ≤ F ⊔ z.range ⊔ z'.range := sup_le_sup_right le_sup_left _
  have y : (F ⊔ z.range) (z Y) := SubField.sup_right (z.range_self f)
  have e : τ C = Fun.const Ω C := (τ.restrict le).ext_sup ((Fun.const Ω).toPartialFieldEmb _) (fun _ c => (l (SubField.sup_left c)).trans (σc c)) (fun _ => r) c
  rw [← e, ← σz f, ← l y, ← τ.rk_eq (Class.inf _ (le c) (SubField.sup_left y)), τ.map_inf (le c) (SubField.sup_left y)]

end Generic

theorem _root_.RankTwoForms.Values.sup_biSup_le {L β : Type*} [CompleteLattice L] (F : L) (r : α → L) (π : β → α) {p : β → Prop} {q : α → Prop} (h : ∀ b, p b → q (π b)) :
    (F ⊔ ⨆ (b) (_ : p b), r (π b)) ≤ F ⊔ ⨆ (a) (_ : q a), r a := sup_le_sup_left (iSup₂_le fun b l => le_iSup₂ (f := fun a (_ : q a) => r a) (π b) (h b l)) _

theorem Independent.tendsto {z : Fin m → PartialFieldEmb S.V.field Ω} (h : S.Independent j F z) {C : Ω.Sub ι} {y : Fin m → ℕ → E.Sub ι} (c : F C) (f : ∀ a, S.V.field (ulim _ (y a))) :
    Tendsto (fun t : Fin m → ℕ => rk (C ⊓ inter fun a => j (y a (t a)))) (Fun.tuples m) (𝓝 (rk (C ⊓ inter fun a => z a (ulim _ (y a))))) := by
  induction m generalizing C with
  | zero => simp [inter_eq_inf]
  | succ m ih =>
    have e (X : Fin (m + 1) → Ω.Sub ι) : C ⊓ inter X = C ⊓ inter (fun a : Fin m => X a.castSucc) ⊓ X (.last m) := by ext; simp [Fin.forall_fin_succ', and_assoc]
    have le : j.range ≤ F := by simpa using (h 0).le
    have init : S.Independent j F fun a : Fin m => z a.castSucc := fun a => (h a.castSucc).mono (le.trans le_sup_left)
      (sup_biSup_le F (fun a => (z a).range) Fin.castSucc fun _ => Fin.castSucc_lt_castSucc_iff.2)
    have t := S.tendsto_rk (f := .id E) (I := Fin m → ℕ) (l := Fun.tuples m) (σ := fun _ => j) (C := fun t => C ⊓ inter fun a : Fin m => j (y a.castSucc (t a))) (y := y (.last m)) (by simpa using f _)
      (fun n => by simpa only [inf_right_comm C (j _)] using ih init (F.inf c (le (j.range_self (y (.last m) n)))) fun a => f a.castSucc)
      ((h (.last m)).tendsto (C := C ⊓ inter fun a : Fin m => z a.castSucc (ulim _ (y a.castSucc))) (Class.inf _ (SubField.sup_left c) (Class.inter _ fun a =>
        SubField.sup_right (le_iSup₂ (f := fun b (_ : b < Fin.last m) => (z b).range) _ a.castSucc_lt_last (PartialFieldEmb.range_self _ (f _))))) (f _))
    simp only [e]
    refine tendsto_nhds.2 fun s o x => Fun.eventually_tuples.2 ((t.eventually (o.mem_nhds x)).mono fun t x => ?_)
    rw [SitedFieldEmbedding.uprod_ultralimit, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf] at x
    simpa using (tendsto_rk_ultralimit (hyperfilter ℕ) _).eventually (o.eventually_mem x)

theorem Independent.tendsto_pi {z : Fin m → PartialFieldEmb S.V.field Ω} (h : S.Independent j F z) {C} {y : Fin m → ℕ → E.Sub ι} (c : F C) (f : ∀ a, S.V.field (ulim _ (y a))) :
    Tendsto (fun t : Fin m → ℕ => rk (C ⊓ .pi fun a => j (y a (t a)))) (Fun.tuples m) (𝓝 (rk (C ⊓ .pi fun a => z a (ulim _ (y a))))) := by
  have e (X : Fin m → Ω.Sub ι) : .pi X = inter fun a => (X a).comap (.pull (a, ·)) := by ext; simp
  simpa only [e, Hom.map_comap, ultralimit_comap, PHom.map_comap _ _ (f _)] using
    h.tendsto (y := fun a n => (y a n).comap (.pull (a, ·))) c fun a => by rw [ultralimit_comap]; exact Class.comap _ (f a)

variable (S) in
theorem samples_of_independent {Y : (Fun E).Sub ι} (h : S.V.field Y) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding E Ω} {F} {z : Fin m → _}, S.Independent j F z → Fun.Samples ε (Fun.map j Y) fun a => z a Y := by
  have := S.isRich_of_surface
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 2 * (Nat.card ι + 2) * (3 * δ) = ε := ⟨ε / (6 * (Nat.card ι + 2)), by positivity, by field_simp; ring⟩
  obtain ⟨R, c, oY⟩ := exists_on Y
  obtain ⟨A, P, f, flat, -, dis, oA, p⟩ := S.exists_presents (f := .id E) (Y := fun _ : Unit => Y) (by simpa) c d
  obtain ⟨C, p, -⟩ := p ()
  replace p : Fun.Presents (3 * δ) A C Y := by simpa using p.mono (δ' := 3 * δ) (by linarith)
  replace oA := On.compl oA dis
  obtain ⟨a, rfl, r⟩ := Fun.exists_terms c oA
  have ρ := sub_pos.2 flat.pos
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos (pow_pos d 2) ρ)).eventually_gt_atTop 9] with m l Ω _ _ j F z i
  have : NeZero m := ⟨fun e => by norm_num [e] at l⟩
  intro K _ σ X
  refine FlatAt.samples (a := fun b => z b (ulim _ a)) ⟨ρ, fun b => by rw [(z b).rk_eq f], ?_⟩ (fun b => ⟨?_, by simpa [(z b).rk_eq h] using p.2⟩)
    ((flat.map j).mono (by linarith)) (p.emb j) c (fun b => (z b).on f oA) (fun b => (z b).on h oY) (SitedFieldEmbedding.on _ oA) (SitedFieldEmbedding.on _ oY) σ X
  · obtain ⟨U, u, o⟩ := HasLim.exists_on a
    obtain ⟨G, -, oG, g, test⟩ := exists_hullTest (K := E) (Fin m) rich_top u ((one_le_inv₀ ρ).2 (by simp)) d
    have le := hullTest_le (N := ⊤) (by simp) (fun b => (z b).on f (on_ultralimit (.of_forall o))) (j.on oG)
    rw [Emb.rk_eq, g] at le
    have e (A : Fin m → Ω.Sub Unit) : hullTest (j G) ⊤ A = (rk (j (.tens (⊤ : E.Sub Unit) G)) - rk (j ((Lin.Sub.tens ⊤ G).reindex (.prodComm ..)) ⊓ .pi A)) / rk (j G) := by
      rw [hullTest, excess_eq_rank_sub_rank_inf₂, ← rk_reindex (e := .prodComm ..) (_ ⊓ kernels A)]; congr 3 <;> ext <;> simp [kernels]
    refine le_trans (ge_of_tendsto (f := fun t : Fin m → ℕ => hullTest (j G) ⊤ fun b => j (a (t b))) ?_ ((flat.eventually (fun n => (r n).2) d l).mono fun t s => ?_)) le
    · simp only [e]
      exact ((i.tendsto_pi ((show j.range ≤ F by simpa using (i 0).le) (j.range_self _)) fun _ => f).const_sub _).div_const _
    · have := s.3.trans (test (by simp) fun _ => o _)
      rw [← hullTest_emb j.toEmb] at this
      simp at this; linarith
  · have x := S.const_le (SitedFieldEmbedding.range_self _ C)
    have := (z b).exc_apply_apply x (Class.sup _ (Class.pow _ f) h)
    rw [(z b).map_sup (Class.pow _ f) h, (z b).map_pow f] at this
    exact (i b).const C ▸ this.trans_le p.1

end RankTwoForms.Surf
