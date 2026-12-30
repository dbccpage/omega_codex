import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.MatrixTypes

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Lin.Sub Filter Topology MatrixExtension

variable {K L N : Lin} [Tensor K] [Sited L] [Sited N] {α : Type} [Finite α] {R : Set Site}

theorem exists_fEmb_of_good {K : Lin} [Sited K] {φ : Lax L N} (h : Good φ) (j : SitedFieldEmbedding K L) (f : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), Free (j X)) :
    ∃ i : SitedFieldEmbedding K N, ∀ {ι : Type} [Finite ι] (X : K.Sub ι), i X = φ (j X) := by
  obtain ⟨ψ, e⟩ := exists_emb_of_sup (fun X => φ (j X)) (fun X => by simp [h.rk_eq (f X)]) (fun l => φ.le_comap (j.le_comap l))
    fun X Y => by simpa using h.map_sup (f X) (f Y) (by simpa using f (X ⊔ Y)) (by simpa using f (X ⊓ Y))
  exact ⟨⟨ψ, by simp [e, h.map_perm]⟩, e⟩

namespace Amalgam

structure Fine (j : SitedFieldEmbedding K L) (φ : Lax L N) : Prop extends Good φ where
  flat : ∃ i : SitedFieldEmbedding K N, FlatExt i ∧ ∀ {ι : Type} [Finite ι] (X : K.Sub ι), i X = φ (j X)

theorem isCompact (j : SitedFieldEmbedding K L) : IsCompact {x | ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Fine j φ ∧ ranks φ = x} := by
  refine (isCompact_ranks L).of_isClosed_subset (isClosed_of_closure_subset fun x m => ?_) fun _ ⟨N, _, φ, h, e⟩ => ⟨N, _, φ, h.1, e⟩
  obtain ⟨I, 𝒰, -, y, m, t⟩ := exists_ultrafilter_of_closure (closure_mono (Set.image_id _).ge m)
  choose N _ φ h e using m
  choose i flat q using fun i => (h i).flat
  let P := Families.supported N
  obtain ⟨M, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 P
  have p {ι : Type} [Finite ι] (X : L.Sub ι) : P fun i => φ i X := (exists_on X).imp fun _ o => ⟨o.1, fun i => (h i).1.on o.2⟩
  refine ⟨M, ‹_›, ⟨fun X => Λ.lim fun i => φ i X, by simp, by simp,
    fun {_ _ _ _ f X Y} l => (Λ.lim_mono (p X) (P.comap (p Y)) (.of_forall fun i => (φ i).le_comap l)).trans (Λ.lim_comap f (p Y)).le⟩,
    ⟨⟨by simp [(h _).map_perm, p], ?_, fun a => tendsto_nhds_unique (Λ.tendsto_rk (p _)) (by simp [(h _).rk_eq a]),
      fun a b s i => by simp [(h _).map_sup a b s i, p]⟩, _, .ultra Λ flat, fun X => congrArg Λ.lim (funext (q · X))⟩,
    tendsto_nhds_unique (tendsto_pi_nhds.2 fun j => ?_) t⟩
  · rintro ι _ A a κ _ Y ⟨S, x, y⟩
    obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    obtain ⟨g, k, T, e, e', o⟩ := Λ.exists_apart (p A) q x y
    replace p := P.perm_mem g (p A); replace q := P.perm_mem k q
    dsimp only; rw [← e, ← e', ← Λ.lim_tens p q]
    exact tendsto_nhds_unique ((Λ.tendsto_rk (P.tens p q)).congr fun i => ((h i).free a).perm g ⟨T, o i⟩) ((Λ.tendsto_rk p).mul (Λ.tendsto_rk q))
  · rw [ranks, ← Λ.lim_comap _ (p _)]
    exact (Λ.tendsto_rk (P.comap (p _))).congr fun x => congrFun (e x) j

variable [Complete K] (rich : Rich K) {j : SitedFieldEmbedding K L}
include rich

theorem Fine.two_spaces {φ : Lax L N} (f : Fine j φ) {X : N.Sub α} (c : R.Countable) (o : On R X) (hb : X ≠ ⊥) (ht : X ≠ ⊤) :
    ∃ (N₁ N₂ : Lin) (_ : Sited N₁) (_ : Sited N₂) (ψ₁ : Lax N N₁) (ψ₂ : Lax N N₂) (s t : ℝ), Fine j (ψ₁.comp φ) ∧ Fine j (ψ₂.comp φ) ∧ 0 < s ∧ 0 < t ∧
      ∀ {ι : Type} [Finite ι] (C : N.Sub ι), s * rk (ψ₁ C) + t * rk (ψ₂ C) = (s + t) * rk C ∧ (On Rᶜ C → rk (C.tens X) = rk (ψ₁ C) * rk X) := by
  obtain ⟨M, _, i, b, h⟩ := exists_hides N c
  replace o : On ∅ (b X) := h.on (On.inl o)
  have fine (S : Subquot M α) hb ht (e : S.bot = ⊥ ∨ S.top = ⊤) : letI := subquotSited S hb ht; Fine j ((S.lax.comp i.toLax).comp φ) := by
    let _ := subquotSited S hb ht
    obtain ⟨k, flat, q⟩ := f.flat
    exact ⟨((good_subquot S _ _ e).comp (h.good c)).comp f.1, by simpa [q] using (flat.trans (flatExt_of_hides h c)).subquot rich S hb ht⟩
  let S₁ : Subquot M α := ⟨⊥, b X, bot_lt_iff_ne_bot.2 fun e => hb (b.eq_iff.1 (by simpa))⟩
  let S₂ : Subquot M α := ⟨b X, ⊤, lt_top_iff_ne_top.2 fun e => ht (b.eq_iff.1 (by simpa))⟩
  refine ⟨S₁.lin, S₂.lin, subquotSited S₁ (Class.bot _) o, subquotSited S₂ o (Class.top _), _, _, _, _, fine S₁ _ _ (.inl rfl), fine S₂ _ _ (.inr rfl),
    S₁.size_pos, S₂.size_pos, fun C => ?_⟩
  have h₁ : S₁.size * rk (S₁.lax (i C)) = rk ((i C).tens (b X)) - rk ((i C).tens ⊥) := S₁.rk_induce _
  have h₂ : S₂.size * rk (S₂.lax (i C)) = rk ((i C).tens ⊤) - rk ((i C).tens (b X)) := S₂.rk_induce _
  have s₁ : S₁.size = rk X := by simp [Subquot.size, S₁]
  have s₂ : S₂.size = Nat.card α - rk X := by simp [Subquot.size, S₂]
  refine ⟨(congrArg₂ _ h₁ h₂).trans (by simp [s₁, s₂]), fun x => ?_⟩
  rw [mul_comm, ← s₁]; refine .trans ?_ h₁.symm
  rw [← b.rk_eq, ← h.off x]; simp [tens]

theorem exists_degenerate (flat : FlatExt j) :
    ∃ (N : Lin) (_ : Sited N) (φ : Lax L N), Fine j φ ∧ ∀ {ι : Type} [Finite ι] {C : N.Sub ι}, expressions φ C → Free C := by
  obtain ⟨_, ⟨N, _, φ, h, rfl⟩, last⟩ := exists_last (isCompact j) ⟨_, L, _, _, ⟨.id, j, flat, fun _ => rfl⟩, rfl⟩
  refine ⟨N, _, φ, h, ?_⟩
  rintro ι _ _ ⟨α, β, _, _, A, g, f, rfl⟩ κ _ X d
  obtain rfl | hb := eq_or_ne X ⊥; · simp
  obtain rfl | ht := eq_or_ne X ⊤; · simp [mul_comm]
  obtain ⟨S, R, -, c, d, o, x⟩ := d.exists_countable
  obtain ⟨N₁, N₂, _, _, ψ₁, ψ₂, s, t, m₁, m₂, s0, t0, mean⟩ := h.two_spaces rich c x hb ht
  have le j : (s + t) * ranks φ j ≤ s * ranks (ψ₁.comp φ) j + t * ranks (ψ₂.comp φ) j := by
    simp only [ranks, ← (mean _).1]; gcongr <;> exact Lax.comap_le ..
  have e₁ := last _ ⟨_, _, _, m₁, rfl⟩ _ ⟨_, _, _, m₂, rfl⟩ s s0 t t0 le
  have e₂ := last _ ⟨_, _, _, m₂, rfl⟩ _ ⟨_, _, _, m₁, rfl⟩ t t0 s s0 fun j => by linarith [le j]
  have up {K : Lin} [Sited K] {ψ : Lax N K} (e : ranks (ψ.comp φ) = ranks φ) : rk (ψ ((φ A).comap g)) ≤ rk ((φ A).comap g) :=
    (rk_mono (ψ.comap_le ..)).trans (rk_eq_of_ranks e A g).le
  have pair {M : Lin} (Y : M.Sub α) : (Y.prod ⊥).comap (g.pair f) = Y.comap g ⊓ ker f := by ext; simp
  have down {K : Lin} [Sited K] {ψ : Lax N K} (e : ranks (ψ.comp φ) = ranks φ) (l : rk ((φ A).comap g) ≤ rk (ψ ((φ A).comap g))) :
      rk (((φ A).comap g).map f) ≤ rk (ψ (((φ A).comap g).map f)) := by
    have a := rk_eq_of_ranks e A g
    have b := rk_eq_of_ranks e (A.prod ⊥) (g.pair f)
    simp only [Lax.comp_apply, Lax.map_prod, Lax.map_bot, pair] at a b
    refine le_trans ?_ (rk_mono (ψ.map_le ..))
    rw [eq_of_le_of_rk_le (ψ.comap_le (φ A) g) (a.trans_le l)]
    linarith [rk_exact f ((φ A).comap g), rk_exact f ((ψ (φ A)).comap g)]
  have u₁ := up e₁; have u₂ := up e₂; have m := (mean ((φ A).comap g)).1
  have d₁ := down e₁ (le_of_mul_le_mul_left (by linear_combination t * u₂ - m) s0)
  have d₂ := down e₂ (le_of_mul_le_mul_left (by linear_combination s * u₁ - m) t0)
  rw [(mean _).2 (On.compl o d.symm)]; congr 1
  exact d₁.antisymm' (le_of_mul_le_mul_left (by linear_combination t * d₂ + (mean (((φ A).comap g).map f)).1) s0)

end Amalgam

theorem exists_fEmb_class (P : Class L) (st : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X)) :
    ∃ (N : Lin) (_ : Sited N) (σ : SitedFieldEmbedding N L), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X ↔ ∃ Y, σ Y = X :=
  let _ := P.stableClassSited st
  ⟨P.lin, _, ⟨P.emb, P.incl_perm st⟩, ⟨fun x => ⟨P.toLin _ x, rfl⟩, fun ⟨Y, e⟩ => e ▸ P.incl_mem Y⟩⟩

theorem FlatExt.exists_point [Complete K] {j : SitedFieldEmbedding K L} (flat : FlatExt j) : ∃ (E : Extension K) (φ : Lax L E.Ω), Good φ ∧ (Rich K → FlatExt E.j) ∧
    ∀ {ι : Type} [Finite ι] (X : K.Sub ι), E.j X = φ (j X) := by
  by_cases rich : Rich K; swap
  · obtain ⟨Ω, _, _, φ, h⟩ := exists_good_field L
    obtain ⟨i, e⟩ := exists_fEmb_of_good h j flat.free
    exact ⟨⟨Ω, i⟩, φ, h, rich.elim, e⟩
  obtain ⟨N, _, φ, ⟨h, i, flat, q⟩, free⟩ := Amalgam.exists_degenerate rich flat
  obtain ⟨M, s, σ, m⟩ := exists_fEmb_class (expressions φ)
    fun k _ ⟨α, β, _, _, A, g, f, e⟩ => ⟨α, β, ‹_›, ‹_›, perm k A, g, f, by simp [← e, h.map_perm]⟩
  let _ : Tensor M := { toSited := s, rk_tens := fun x y => free_of_fEmb σ (free (m.2 ⟨_, rfl⟩)) ⟨_, x, y⟩ }
  choose f e using fun (ι : Type) [Finite ι] (A : L.Sub ι) => (m (X := φ A)).1 ⟨ι, ι, ‹_›, ‹_›, A, 1, 1, by simp⟩
  let ψ : Lax L M := ⟨f _, σ.eq_iff.1 (by simp [e]), σ.eq_iff.1 (by simp [e]), fun l => σ.le_iff.1 (by simpa [e] using φ.le_comap l)⟩
  replace e {ι : Type} [Finite ι] (A : L.Sub ι) : σ (ψ A) = φ A := e ι A
  obtain ⟨k, rfl⟩ := exists_fEmb_lift σ i fun _ _ X => ⟨_, (e _).trans (q X).symm⟩
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra (hyperfilter ℕ) fun _ => M
  exact ⟨⟨Ω, Λ.diagonal.comp k⟩, Λ.diagonal.toLax.comp ψ, .comp ⟨SitedFieldEmbedding.map_perm _, fun _ _ _ _ => rk_tens, by simp, by simp⟩
    ⟨fun g X => σ.eq_iff.1 (by simp [e, h.map_perm]), fun _ _ _ _ => rk_tens, fun a => by rw [← σ.rk_eq, e, h.rk_eq a],
      fun a b s i => σ.eq_iff.1 (by simp [e, h.map_sup a b s i])⟩, fun _ => (flat.of_comp σ).trans (.diagonal Λ),
    fun X => congrArg (Λ.diagonal ·) (σ.eq_iff.1 ((q X).trans (e _).symm))⟩

theorem FlatExt.specialise [Complete K] {j : SitedFieldEmbedding K N} (flat : FlatExt j) {L : Lin} [Tensor L] (τ : SitedFieldEmbedding L N) :
    ∃ (E : Extension K) (τ' : SitedFieldEmbedding L E.Ω), (Rich K → FlatExt E.j) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {Y}, τ X = j Y → τ' X = E.j Y := by
  have k : IsCommutative ∅ fun {ι} _ (C : N.Sub ι) => ∃ X, τ X = C := by
    refine ⟨fun ⟨_, e⟩ _ => ⟨_, e ▸ τ.map_perm ..⟩, fun ⟨X, e⟩ => e ▸ .of_field (by simp) (τ.toPartialRankEmbedding _) (A := X) (by simp) (by simp), ?_⟩
    rintro ι κ _ _ _ _ S ⟨X, rfl⟩ ⟨Y, rfl⟩; simp only [Set.empty_union, SitedFieldEmbedding.on_iff, Emb.rk_eq]
    intro x y; rw [← Tensor.rk_tens x y, ← τ.rk_eq]; simp [tens]
  obtain ⟨M, _, σ, m⟩ := exists_fEmb_class k.tight fun g _ x _ _ A a i => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (k.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)
  obtain ⟨a, rfl⟩ := exists_fEmb_lift σ τ fun _ _ X => m.1 fun _ _ _ b ⟨_, x, y⟩ => k.rk_tens b ⟨X, rfl⟩ (On.inr x) (On.inr y)
  obtain ⟨b, rfl⟩ := exists_fEmb_lift σ j fun _ _ X => m.1 fun _ _ _ _ i => by rw [← tens_comm, rk_reindex, flat.free X i.symm, mul_comm]
  obtain ⟨E, φ, h, f, e⟩ := (flat.of_comp σ).exists_point
  obtain ⟨τ', q⟩ := exists_fEmb_of_good h a fun X _ _ Y ⟨S, x, y⟩ => by
    rw [← σ.rk_eq]; simpa [tens] using m.2 ⟨Y, rfl⟩ ⟨X, rfl⟩ ⟨S, σ.on x, σ.on y⟩
  exact ⟨E, τ', f, fun h => by rw [q, e, σ.eq_iff.1 h]⟩

theorem FlatExt.amalgam {L Ω : Lin} [Tensor L] [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding K L} (h : FlatExt j) (σ : SitedFieldEmbedding K Ω) :
    ∃ (E : Extension Ω) (τ : SitedFieldEmbedding L E.Ω), τ.comp j = E.j.comp σ ∧ (Rich Ω → FlatExt E.j) := by
  obtain ⟨R, c, r⟩ := exists_infinite_sites
  obtain ⟨_, 𝒰, _, K', _, _, Λ, _, ⟨e⟩⟩ := h.exists_imitation c r
  obtain ⟨τ, q, -⟩ := e.exists_fEmb
  obtain ⟨Ω', _, _, Λ', _⟩ := exists_fUltra 𝒰 fun _ => Ω
  obtain ⟨E, τ', f, e⟩ := (FlatExt.diagonal Λ').flatExt_scalar_comp.specialise ((MatrixExtension.map (Λ.fEmb Λ' fun _ => σ)).comp τ)
  refine ⟨E, τ', SitedFieldEmbedding.ext fun ι _ X => e ?_, f⟩
  simp [show τ (j X) = _ from fEmb_congr q X, SitedUltraproduct.diagonal_apply, SitedUltraproduct.fEmb_lim]

end GaussianFoundations.Nullstellensatz
