import Gln.GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks

noncomputable section
namespace RankTwoForms.Integers.Pascal.Units
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Reduction Lin.Sub Function
open ValuationRanks.Valuations (HasValue)
variable {L k : Lin} [Tensor L] [Tensor k] {x : Point L k} {ι κ : Type} [Finite ι] [Finite κ] {U U' : L.Map Unit Unit}

def IsSplit (x : Point L k) (a : L.Map ι κ) : Prop := ∃ b, HasValue x.toSpec a b ∧ Injective b

theorem IsSplit.mul : IsSplit x U → IsSplit x U' → IsSplit x (U.comp U') := fun ⟨_, h, i⟩ ⟨_, h', j⟩ => ⟨_, h.comp h', i.comp j⟩

theorem IsSplit.perm {a : L.Map ι κ} (g) : IsSplit x a → IsSplit x ((perm g : Emb L L).onMap a) := fun ⟨b, h, i⟩ =>
  ⟨(Sited.perm g : Emb k k).onMap b, by rw [HasValue, ← Hom.map_graph, ← Hom.map_graph, ← h]; exact x.map_perm .., by
    rw [Lin.Map.injective_iff] at i ⊢; simpa using congr(Sited.perm g $i)⟩

theorem IsSplit.injective {a : L.Map ι κ} : IsSplit x a → Injective a := fun ⟨b, h, i⟩ => by
  have := rk_mono (x.preimage_le h ⊥); rw [Lin.Map.injective_iff] at i ⊢
  exact rk_eq_zero.1 (le_antisymm (by simpa [i, rk_bot] using this) (rk_nonneg _))

theorem exists_isSplit {Z : L.Sub (ι ⊕ κ)} {b : k.Map ι κ} (e : x Z = b.graph) (i : Injective b) : ∃ a : L.Map ι κ, IsSplit x a ∧ a.graph = Z := by
  have z : rk (Z.comap .inr) = 0 := le_antisymm (by simpa [e, rk_bot] using rk_mono (x.comap_le Z .inr)) (rk_nonneg _)
  have r := rk_map_fst_add Z; rw [z, ← x.rk_eq Z, e] at r
  exact ⟨.ofGraph Z (rk_eq_card.1 (by simpa using r)) (rk_eq_zero.1 z), ⟨b, by simpa [HasValue], i⟩, by simp⟩

variable [Complete L] [Complete k] [IsRich k] {C : SubField L} (h : Valuation.HasConstants x C) (onto : Onto x) {S S' : Set Site} {n : ℕ}
  {B B' K : L.Sub Unit} {e : ℝ}
include h onto

theorem exists_basis (c : S.Countable) (o : On Sᶜ B) (l : 1 ≤ n * rk B) :
    ∃ ψ : L.Map Unit (Fin n), IsSplit x ψ ∧ ∀ Y, On S Y → ∀ y ∈ Y, ψ y ∈ (Y ⊓ B).pow (Fin n) := by
  obtain ⟨F, -, -, f, r⟩ := rich_top.exists_between (N := x (B.pow (Fin n))) (t := 1) trivial trivial bot_le (by simp [rk_bot]) (by simpa)
  obtain ⟨b, -, i, rfl⟩ := rich_top.exists_map (E := (⊥ : k.Sub Unit)) (F := F) trivial trivial (by simp [r])
  obtain ⟨X, e⟩ := onto b.graph; obtain ⟨Z, z, v⟩ := h.exists_inf ((B.pow _).comap .snd) X
  rw [e, x.map_comap_snd, inf_eq_right.2 (map_le_iff.1 ((relImage_top _).ge.trans f))] at v
  obtain ⟨a, s, rfl⟩ := exists_isSplit v ((Lin.Map.injective_iff _).2 i)
  obtain ⟨g, fix, off⟩ := exists_perm_off c o a.graph
  replace z := (perm g : Emb L L).mono z; rw [Hom.map_comap, Lax.map_pow, fix] at z; rw [Hom.map_graph] at z off
  refine ⟨_, s.perm g, fun Y o y m => mem_pow.2 fun i => ⟨mem_pow.1 ?_ i, mem_pow.1 ?_ i⟩⟩
  · obtain ⟨_, r⟩ := mem_map_fst.1 ((map_inf_pow (On.indep_compl o off).symm .fst).ge (show y ∈ _ by simpa))
    rw [Lin.Map.rel_graph.1 r.1]; exact mem_pow.2 fun i => mem_pow.1 r.2 (.inr i)
  · exact rel_comap_snd.1 (rel_le_iff.1 z y _ (Lin.Map.rel_graph.2 rfl))

theorem exists_flip (c : S.Countable) (c' : S'.Countable) (o : On S'ᶜ B) (o' : On Sᶜ B') (l : 1 ≤ n * rk B) (l' : 1 ≤ n * rk B')
    (s : n * rk (x B ⊓ x K) ≤ e) (s' : n * rk (x B' ⊓ x K) ≤ e) (top : n * exc (B' ⊔ B) K ≤ 1 + e) :
    ∃ U : L.Map Unit Unit, IsSplit x U ∧ ∀ Y Y', On S Y → On S' Y' →
      n * exc (Y ⊓ B' ⊔ B ⊓ Y') K ≤ (rk Y + rk Y') / 2 + e → dist (U.image Y) Y' ≤ 12 * e := by
  obtain ⟨ψ, ⟨a, va, ia⟩, ma⟩ := exists_basis h onto c o' l'; obtain ⟨φ, ⟨b, vb, ib⟩, mb⟩ := exists_basis h onto c' o l
  let R := (ψ.copair φ).preimage (K.pow _)
  have big {Y Y'} (y : On S Y) (y' : On S' Y') : rk Y + rk Y' - rk (Y.prod Y' ⊓ R) ≤ n * exc (Y ⊓ B' ⊔ B ⊓ Y') K := by
    rw [← rk_prod, ← excess_eq_rank_sub_rank_inf₂]
    refine ((excess_mono₃ (c := (ψ.copair φ).preimage ((Y ⊓ B' ⊔ B ⊓ Y').pow _)) (fun w m => ?_) le_rfl).trans (Lin.Map.excess_preimage_le₄ ..)).trans (by simp)
    rw [Lin.Map.mem_preimage, Lin.Map.copair_apply, inf_comm B]
    exact add_mem (pow_mono le_sup_left (ma Y y _ (mem_prod.1 m).1)) (pow_mono le_sup_right (mb Y' y' _ (mem_prod.1 m).2))
  have rel {u w} (m : (x R).Rel u w) : a u + b w ∈ x (K.pow (Fin n)) := by
    simpa using x.comap_le _ _ (va.rel_map vb m ((K.pow (Fin n)).comap (.fst + .snd)) fun u w => by simp [R, Lin.Sub.Rel])
  have small {ψ : L.Map Unit (Fin n)} {a B X} (v : HasValue x.toSpec ψ a) (i : Injective a) (m : ∀ y ∈ (⊤ : L.Sub Unit), ψ y ∈ (⊤ ⊓ B).pow _)
      (r : ∀ u ∈ X, a u ∈ x (K.pow (Fin n))) : rk (α := k.Sub Unit) X ≤ n * rk (x B ⊓ x K) := by
    rw [← a.rk_image_eq X i]; refine (rk_mono (b := (x B ⊓ x K).pow _) fun _ y => ?_).trans (by simp only [rk_pow]; simp)
    obtain ⟨u, mem, rfl⟩ := Lin.Map.mem_image.1 y
    have p := v.mem (u := u) (by simp) m; have q := r u mem; rw [Lax.map_pow, mem_pow] at p q; rw [top_inf_eq] at p
    exact mem_pow.2 fun i => ⟨p i, q i⟩
  have s₁ := small (X := (x R).comap .inl) va ia (ma ⊤ (Class.top _)) fun u m => by simpa using rel (mem_comap_inl.1 m)
  have s₂ := small (X := (x R).comap .inr) vb ib (mb ⊤ (Class.top _)) fun u m => by simpa using rel (mem_comap_inr.1 m)
  obtain ⟨θ, -, i, d⟩ := rich_top.exists_bijective_near (R := x R) trivial
  obtain ⟨X, v⟩ := onto θ.graph; obtain ⟨Z, z, d'⟩ := h.exists_near R X; obtain ⟨U, u, rfl⟩ := exists_isSplit (z.trans v) i.1
  refine ⟨U, u, fun Y Y' y y' m => ?_⟩
  have r : rk (Y.prod Y' ⊓ U.graph) = rk (U.image Y ⊓ Y') := by
    rw [← rk_map_eq (f := .snd) fun w m z => ?_]
    · congr 1; ext; rw [mem_map_snd]; simp only [rel_inf, rel_prod, Lin.Map.rel_graph, Lin.Sub.mem_inf, Lin.Map.mem_image]; clear * -; aesop
    replace z : (fun i => w (.inr i)) = 0 := by simpa using z
    have := u.injective (((Lin.Map.mem_graph.1 m.2).trans z).trans (map_zero U).symm)
    ext (i | i); exacts [congrFun this i, congrFun z i]
  have t := big (Class.top _) (Class.top _)
  have x₁ := (excess_inf_inf (Y.prod Y') R (Y.prod Y') U.graph).trans (add_le_add (excess_self₃ _).le (excess_le_dist₂ ..))
  simp only [v, rk_top, x.rk_eq, Nat.card_unique, Nat.cast_one, top_inf_eq, inf_top_eq, dist_comm θ.graph] at d d' t
  rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, U.rk_image_eq Y u.injective]
  linarith [big y y', rk_le_rk_add_excess (Y.prod Y' ⊓ R) (Y.prod Y' ⊓ U.graph), rk_mono (inf_le_right : (⊤ : L.Sub Unit).prod ⊤ ⊓ R ≤ R)]

end RankTwoForms.Integers.Pascal.Units
