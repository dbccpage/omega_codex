import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms
import Gln.GaussianModel.Foundations.Classes.LinearRelations
import Gln.GaussianModel.Foundations.Sites.PermutationStableClasses

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub
variable {L : Lin} {ι α : Type} [Finite ι] [Finite α]

theorem _root_.GaussianFoundations.IsPacking.auto [Ranked L] {Θ : L.Sub (Unit ⊕ Unit)} (h : IsPacking Θ) : Packs Θ ⊤ :=
  (rk_eq_card.1 (by simp [h.rk_base]) : packBase Θ = ⊤) ▸ h.packs

def shear (T : L.Sub (ι ⊕ ι)) (C : L.Sub ι) : L.Sub (ι ⊕ ι) :=
  C.comap .fst ⊓ (T.comap (Mat.fst.prod 1) ⊓ C.comap (Mat.snd.comp .fst - .snd) : L.Sub ((ι ⊕ ι) ⊕ ι)).map .fst

theorem rel_shear {T : L.Sub (ι ⊕ ι)} {C : L.Sub ι} {x y} : (shear T C).Rel x y ↔ x ∈ C ∧ ∃ z, T.Rel x z ∧ y - z ∈ C := by
  rw [shear, rel_inf, rel_comap_fst, Lin.Sub.Rel, mem_map_fst]; simp [Lin.Sub.Rel]

private theorem mem_inr {R : L.Sub (ι ⊕ α)} {y} : y ∈ R.comap .inr ↔ R.Rel 0 y := by simp [Lin.Sub.Rel]
private theorem mem_inl {R : L.Sub (ι ⊕ α)} {x} : x ∈ R.comap .inl ↔ R.Rel x 0 := by simp [Lin.Sub.Rel]

theorem rk_inf_shear [Ranked L] {T : L.Sub (ι ⊕ ι)} (h : ∀ z, T.Rel 0 z ↔ z = 0) (X C : L.Sub ι) :
    rk (X.prod X ⊓ shear T C) = rk (X ⊓ C ⊓ T.relPreimage (X ⊔ C)) + rk (X ⊓ C) := by
  rw [← rk_map_fst_add]; congr 2 <;> ext x
  · simp only [mem_map_fst, rel_inf, rel_prod, rel_shear, mem_inf, mem_relPreimage]
    constructor
    · rintro ⟨y, ⟨a, b⟩, c, z, t, d⟩
      exact ⟨⟨a, c⟩, z, Lin.Sub.mem_sup.2 ⟨y, b, _, neg_mem d, by abel⟩, t⟩
    · rintro ⟨⟨a, c⟩, z, m, t⟩
      obtain ⟨y, b, w, d, rfl⟩ := Lin.Sub.mem_sup.1 m
      exact ⟨y, ⟨a, b⟩, c, _, t, by simpa⟩
  · rw [mem_inr]; simp [rel_shear, h]

namespace SubField
variable [Tensor L] {k F : SubField L} {X : L.Sub ι} {S : Set Site} {ε : ℝ}

private theorem ample (p : k.HasPackings) : k.toClass.Ample := ⟨⟨k.closed, k.perm_mem⟩, p⟩

private theorem exists_rank_inf_eq_rank_inf_div_card [Nonempty α] (p : k.HasPackings) {D : L.Sub (ι × α)} (d : k D) (c : S.Countable) :
    ∃ C : L.Sub ι, k C ∧ ∀ X, On S X → rk (X ⊓ C) = rk (X.left α ⊓ D) / Nat.card α := by
  obtain ⟨T, c', o⟩ := exists_on D
  obtain ⟨Φ, h, m, f⟩ := (ample p).exists_packing α (c.union c')
  refine ⟨pack (packAlong ι Φ) D, k.pack (k.packAlong m) d, fun X x => ?_⟩
  rw [← h.rk_packAlong (On.indep_compl ((On _).inf ((On _).left (On.inl x)) (On.inr o)) f), (h.along ι).pack_inf,
    h.pack_left (On.indep_compl (On.inl x) f)]

theorem improve [Nonempty ι] (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) {V C : L.Sub ι} (c : k C) (v : V ⊓ C = ⊥)
    (e : 0 < ε) : ∃ C', k C' ∧ V ⊓ C' = ⊥ ∧ rk C' = rk C ∧
      2 * Nat.card ι * rk (X ⊓ C') ≤ rk (X ⊓ C) * (rk (X ⊔ C) + Nat.card ι) + Nat.card ι * ε := by
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨g, i⟩ := exists_indep (X ⊓ C) (X ⊔ C)
  obtain ⟨Θ, m, -, h, d⟩ := s g ∅ (by simp) (by simp) (F.sup x (l c)) ε e
  let T : L.Sub (ι × ι ⊕ ι × ι) := inter fun q : ι × ι => Θ.comap (.pull (Sum.elim (fun _ => .inr q.swap) fun _ => .inl q))
  have rel x z : T.Rel x z ↔ ∀ a b, Sum.elim (fun _ => z (b, a)) (fun _ => x (a, b)) ∈ Θ := by
    simp only [T, Lin.Sub.Rel, Lin.Sub.mem_inter, Lin.Sub.mem_comap, Mat.pull_app, Prod.forall]
    congr! 3 with a b; ext (_ | _) <;> rfl
  have zero z : T.Rel 0 z ↔ z = 0 :=
    ⟨fun t => funext fun q => congrFun ((h.auto.zero_iff ((rel ..).1 t q.2 q.1)).2 rfl) (), fun t => by simp [t]⟩
  have total : T.relPreimage ⊤ = ⊤ := top_unique fun x _ => by
    choose z t using fun q => h.auto.target fun _ => x q
    exact mem_relPreimage.2 ⟨fun q => z q.swap (), trivial, (rel ..).2 fun a b => t (a, b)⟩
  have pre (Y : L.Sub ι) : T.relPreimage (Y.left ι) ≤ (turn Θ Y).right ι := fun x t => by
    obtain ⟨z, y, t⟩ := mem_relPreimage.1 t
    exact mem_right.2 fun a => mem_turn.2 ⟨_, mem_left.1 y a, (rel ..).1 t a⟩
  obtain ⟨S, cS, oX, oV⟩ := Site.exists_large ((eventually_on X).and (eventually_on V))
  let r := (Equiv.prodSumDistrib ι ι ι).symm
  obtain ⟨C', c', H⟩ := exists_rank_inf_eq_rank_inf_div_card p (D := (shear T (C.left ι)).reindex r) (by unfold shear T; in_class) cS
  replace H (Y) (o : On S Y) :
      2 * Nat.card ι * rk (Y ⊓ C') = rk ((Y ⊓ C).left ι ⊓ T.relPreimage ((Y ⊔ C).left ι)) + Nat.card ι * rk (Y ⊓ C) := by
    rw [H Y o, show Y.left (ι ⊕ ι) = ((Y.left ι).prod (Y.left ι)).reindex r by ext; simp [r], ← reindex_inf, rk_reindex,
      rk_inf_shear zero, ← left_inf, ← left_sup, rk_left, Nat.card_sum]
    push_cast; field_simp; ring
  refine ⟨C', c', ?_, ?_, ?_⟩
  · simpa [v, Nat.card_pos.ne'] using H V oV
  · have := H ⊤ (by simp)
    simp [total] at this; nlinarith
  · have a := (abs_le.1 (abs_rk_sub_le ((X ⊓ C).tens (turn Θ (X ⊔ C))) ((X ⊓ C).tens (perm g (X ⊔ C))))).2
    grw [dist_tens_le_card, d, dist_self, rk_tens i, Emb.rk_eq] at a
    grw [H X oX, pre, ← tens]; linarith

theorem exists_generic (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) {V C : L.Sub ι} (c : k C) (v : V ⊓ C = ⊥)
    (r : rk X + rk C ≤ Nat.card ι) (e : 0 < ε) : ∃ C', k C' ∧ V ⊓ C' = ⊥ ∧ rk C' = rk C ∧ rk (X ⊓ C') ≤ ε := by
  cases isEmpty_or_nonempty ι
  · exact ⟨C, c, v, rfl, (rk_le_card _).trans (by simpa using e.le)⟩
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨δ, d, q⟩ : ∃ δ > 0, 3 * Nat.card ι * δ = ε ^ 2 := ⟨ε ^ 2 / (3 * Nat.card ι), by positivity, by field_simp⟩
  by_contra! H
  have (m : ℕ) : ∃ C', k C' ∧ V ⊓ C' = ⊥ ∧ rk C' = rk C ∧ rk (X ⊓ C') + m * δ ≤ rk (X ⊓ C) := by
    induction m with
    | zero => exact ⟨C, c, v, by simp⟩
    | succ m ih =>
      obtain ⟨D, c, v, a, b⟩ := ih
      obtain ⟨D', c', v', a', b'⟩ := improve l p s x c v d
      have h := H D c v a
      grw [show rk (X ⊔ D) ≤ Nat.card ι - ε by linarith [rk_sup_add_inf X D]] at b'
      · have : rk (X ⊓ D') + δ ≤ rk (X ⊓ D) := le_of_mul_le_mul_left (by nlinarith) n
        exact ⟨D', c', v', a'.trans a, by push_cast; linarith⟩
      · simp
  obtain ⟨m, h⟩ := exists_nat_gt (rk (X ⊓ C) / δ)
  obtain ⟨D, -, -, -, b⟩ := this m
  linarith [(div_lt_iff₀ d).1 h, rk_nonneg (X ⊓ D)]

theorem complement [Complete L] (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) (e : 0 < ε) :
    ∃ C, k C ∧ rk (X ⊓ C) ≤ ε ∧ exc ⊤ (X ⊔ C) ≤ ε := by
  obtain ⟨Q, q, -, r⟩ := (ample p).exists_rk (t := 1 - rk X / Nat.card ι) Set.countable_empty
    (sub_nonneg.2 (div_le_one_of_le₀ (rk_le_card X) (by simp))) (sub_le_self _ (div_nonneg (by simp) (by simp)))
  replace r : rk X + rk (Q.pow ι) = Nat.card ι := by
    rw [rk_pow, r, mul_sub, mul_div_cancel_of_imp' fun h => ((rk_le_card X).trans h.le).antisymm (rk_nonneg X)]; ring
  obtain ⟨C, c, -, a, b⟩ := exists_generic l p s x (k.pow q) (bot_inf_eq _) r.le e
  exact ⟨C, c, b, by rw [excess_of_ge₂ le_top, rk_top]; linarith [rk_sup_add_inf X C]⟩

theorem exists_graph (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) (r : rk X ≤ Nat.card α) (e : 0 < ε) :
    ∃ Γ : L.Sub (ι ⊕ α), k Γ ∧ Γ.map .fst = ⊤ ∧ Γ.comap .inr = ⊥ ∧ rk (X ⊓ Γ.comap .inl) ≤ ε := by
  obtain ⟨Γ, c, v, a, b⟩ := exists_generic l p s (F.prod x (F.bot (ι := α))) (V := .prod ⊥ ⊤) (k.prod k.top k.bot)
    (by simp [← Lin.Sub.prod_inf]) (by simp; linarith) e
  replace v : Γ.comap .inr = ⊥ := bot_unique fun y h => by
    simpa [funext_iff] using v.le (Lin.Sub.mem_inf.2 ⟨by simp [funext_iff], Lin.Sub.mem_comap.1 h⟩)
  have := rk_map_snd_add (X.prod ⊥ ⊓ Γ)
  rw [Lin.Sub.comap_inf, comap_inl_prod] at this
  exact ⟨Γ, c, rk_eq_card.1 (by simpa [v, a] using rk_map_fst_add Γ), v, by linarith [rk_nonneg ((X.prod ⊥ ⊓ Γ).map .snd)]⟩

theorem rescale (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) (n : X ≠ ⊥) (c : S.Countable) (_ : On S X) (e : 0 < ε) :
    ∃ (α : Type) (_ : Finite α) (Ψ : L.Sub (α × ι ⊕ Unit)) (Q : L.Sub Unit), k Ψ ∧ On Sᶜ Q ∧ Ψ.map .fst = Q.pow _ ∧ Ψ.comap .inr = ⊥ ∧
      |Nat.card α * rk Q * rk X - 1| ≤ ε ∧ rk (X.right α ⊓ Ψ.comap .inl) ≤ ε := by
  have r : 0 < rk X := by simpa using rk_strictMono n.bot_lt
  obtain ⟨b, hb⟩ := exists_nat_gt (rk X / ε)
  have b0 : (0 : ℝ) < b := (div_pos r e).trans hb
  have : NeZero b := ⟨(Nat.cast_pos.1 b0).ne'⟩
  obtain ⟨a, lo, hi⟩ : ∃ a : ℕ, a * rk X ≤ b ∧ b < (a + 1) * rk X :=
    ⟨⌊b / rk X⌋₊, (le_div_iff₀ r).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ r).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨Γ, g, total, func, small⟩ := exists_graph (α := Fin b) l p s (F.right (κ := Fin a) x) (by simpa) e
  obtain ⟨T, c', o⟩ := exists_on Γ
  obtain ⟨Φ, h, m, f⟩ := (ample p).exists_packing (Fin b) (c.union c')
  refine ⟨Fin a, inferInstance, ((packBase Φ).pow _).comap .fst ⊓ Φ.relComp Γ, packBase Φ,
    k.inf (k.comap (k.pow (k.packBase m))) (k.relComp m g), (On _).packBase (On.mono f (by simp)), ?_, ?_, ?_, le_trans ?_ small⟩
  · ext v
    simp only [mem_map_fst, rel_inf, rel_comap_fst, rel_relComp, exists_and_left, and_iff_left_iff_imp]
    intro q
    obtain ⟨w, t, q⟩ := mem_map_fst.1 ((map_inf_pow (On.indep_compl (On.inr o) f).base .fst).ge ⟨total.ge trivial, q⟩)
    exact ((h.packs.source w).2 (mem_pow.2 fun i => mem_pow.1 q (.inr i))).imp fun y u => ⟨w, t, u⟩
  · refine bot_unique fun y t => ?_
    obtain ⟨w, t, u⟩ := rel_relComp.1 (mem_inr.1 t).2
    exact (h.packs.zero_iff u).1 (func.le (mem_inr.2 t))
  · rw [div_lt_iff₀ e] at hb
    rw [h.rk_base, Nat.card_fin, Nat.card_fin, abs_le]
    constructor <;> field_simp <;> nlinarith
  · refine rk_mono (inf_le_inf_left _ fun v t => ?_)
    obtain ⟨w, t, u⟩ := rel_relComp.1 (mem_inl.1 t).2
    exact mem_inl.2 ((h.packs.zero_iff u).2 rfl ▸ t)

end SubField
end GaussianFoundations.Galois
