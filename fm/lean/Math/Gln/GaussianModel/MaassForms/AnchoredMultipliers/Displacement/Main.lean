import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Basic
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Defs

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub HardSubspace₂ Equiv

namespace Displacement
variable {K Ω : Lin} [Tensor K] [Tensor Ω] {α β : Type} [Fintype α] {N : ℕ} (𝓗 : HardSubspace K N) (e : SitedFieldEmbedding K Ω)

theorem still_graph {S P : Fin 𝓗.R → Set Site} {θ : Fin 𝓗.R → Fin 𝓗.R → Graph Ω} {T : Fin 𝓗.R → Partition Ω α} {φ : Fin 𝓗.R → α → Graph Ω}
    (card : Fintype.card α = 𝓗.m) (S_off : ∀ j, Disjoint 𝓗.S₀ (S j)) (P_off : ∀ i, Disjoint 𝓗.S₀ (P i))
    (S_S : Pairwise fun j j' => Disjoint (S j) (S j')) (P_P : Pairwise fun i i' => Disjoint (P i) (P i')) (S_P : ∀ j i, Disjoint (S j) (P i))
    (cθ : ∀ i j, IsChart (θ i j)) (θ_on : ∀ i j, On (S j ∪ P i) (θ i j)) (T_on : ∀ i, (T i).In (On (P i))) (uniform : ∀ i c c', rk (T i c) = rk (T i c'))
    (cφ : ∀ j c, IsChart (φ j c)) (φ_on : ∀ j c, On (S j) (φ j c)) (near : ∀ i j, dist (θ i j) ((T i).mix (φ j)) ≤ 1 / 𝓗.L) :
    N * Real.log 𝓗.L * displacement (𝓗.Q.image e.toEmb) (e 𝓗.U) θ ≤ 𝓗.η := by
  choose u hu using fun i j => exists_units (cθ i j)
  choose v hv using fun j c => exists_units (cφ j c)
  obtain rfl := funext₂ hu
  obtain rfl := funext₂ hv
  have o i j := (𝓗.Q_on.emb e).off (On.compl (θ_on i j) ((S_off j).union_right (P_off i)))
  obtain ⟨Ψ, h⟩ := exists_mixture (off_prod o)
  rw [displacement, ← graph_eq_total o h]
  refine 𝓗.still e ⟨S, P, S_off, P_off, S_S, P_P, S_P, u, θ_on, T, T_on, fun i c => eq_inv_of_mul_eq_one_right ?_, v, φ_on, fun i j => ?_⟩ Ψ card h
  · simpa [-Partition.sum_rk, fun c' => uniform i c' c] using (T i).sum_rk
  · have o c := (T_on i).off_of_disjoint (S_P j i) (φ_on j c)
    obtain ⟨f, h⟩ := exists_mixture o
    have := near i j
    rw [← (isMixture_iff o).1 h, Op.dist_graph] at this
    exact ⟨f, h, by linarith [show 0 ≤ ‖(u i j).1 - f‖ from rk_nonneg _]⟩

def Near (S : Set Site) (δ : ℝ) (X Y : β → α → Graph Ω) : Prop :=
  ∃ (T : Partition Ω α) (Θ : Graph Ω), (∀ c c', rk (T c) = rk (T c')) ∧ T.In (On Sᶜ) ∧ IsPacking Θ ∧ On Sᶜ Θ ∧
    ∀ b, dist (turn Θ (T.mix (X b))) (T.mix (Y b)) ≤ δ

theorem Near.repeat [Complete Ω] {k : SubField Ω} {S δ} {X Y : β → α → Graph Ω} (h : Near S δ X Y) (p : k.HasPackings) (cS : S.Countable)
    (x : ∀ b c, On S (X b c)) (y : ∀ b c, On S (Y b c)) (γ : Type) [Fintype γ] [Nonempty γ] :
    Near S δ (fun b (c : α × γ) => X b c.1) fun b c => Y b c.1 := by
  obtain ⟨T, Θ, u, t, i, o, h⟩ := h
  obtain ⟨P, cP, t₁⟩ := T.exists_on
  obtain ⟨T', u', -, t'⟩ := p.exists_uniform γ (cS.union cP)
  have s : T'.In (On Sᶜ) := t'.subset (by simp)
  have off : T'.In T.Off := fun c => t₁.off (On.mono (t' c) (by simp))
  refine ⟨T.prod T' off, Θ, fun c c' => ?_, Partition.In.prod t s, i, o, fun b => ?_⟩
  · rw [Partition.rk_prod, Partition.rk_prod, u', u', u c.1 c'.1]
  · simpa only [Partition.prod_mix, T'.mix_const (s.off_compl (x ..)), T'.mix_const (s.off_compl (y ..))] using h b

theorem still_of_near {S : Set Site} {g : Fin 𝓗.R → Perm Site} {X : Fin 𝓗.R → Fin 𝓗.R → α → Graph Ω} {Y : Fin 𝓗.R → α → Graph Ω} {d : ℝ}
    (near : ∀ i, Near S (1 / 𝓗.L) (X i) Y) (card : Fintype.card α = 𝓗.m) (cS : S.Countable) (off : ∀ j, Disjoint 𝓗.S₀ (g j '' S))
    (apart : Pairwise fun j j' => Disjoint (g j '' S) (g j' '' S)) (x : ∀ i j c, IsChart (X i j c) ∧ On S (X i j c))
    (y : ∀ j c, IsChart (Y j c) ∧ On S (Y j c))
    (h : ∀ c : Fin 𝓗.R → α, (displacement (𝓗.Q.image e.toEmb) (e 𝓗.U) fun i j => perm (g j) (X i j (c i))) = d) :
    N * Real.log 𝓗.L * d ≤ 𝓗.η := by
  choose T Θ u t p o near using near
  obtain ⟨P, cP, dP, t, o⟩ : ∃ P : Set Site, P.Countable ∧ Disjoint S P ∧ (∀ i, (T i).In (On P)) ∧ ∀ i, On P (Θ i) := by
    obtain ⟨P, l, c, t⟩ := On.exists_countable_family fun a : _ × α => t a.1 a.2
    obtain ⟨P', l', c', o⟩ := On.exists_countable_family o
    exact ⟨P ∪ P', c.union c', Set.subset_compl_iff_disjoint_left.1 (Set.union_subset l l'), fun i c => On.inl (t (i, c)), fun i => On.inr (o i)⟩
  obtain ⟨k, c, new⟩ := exists_copies (Fin 𝓗.R) cS cP (𝓗.countable.union (Set.countable_iUnion fun j => cS.image (g j))) dP
  have sub j : g j '' S ⊆ 𝓗.S₀ ∪ ⋃ j, g j '' S := fun s m => .inr (Set.mem_iUnion_of_mem j m)
  have S_P j i := (new i).mono_left (sub j)
  have x' i j c := On.image (x i j c).2 (g j)
  have t' i := (t i).copy (k i)
  have p' i := (p i).hom (perm (k i)).toHom
  have o' i := On.image (o i) (k i)
  rw [← displacement_tables ((𝓗.Q_on.emb e).subset Set.subset_union_left) (On.inl (e.on 𝓗.U_on)) (fun i j c => On.mono (x' i j c) (sub j))
    (fun i => (new i).symm) c.pairwise t' p' o' h]
  refine still_graph 𝓗 e card off (fun i => (new i).mono_left Set.subset_union_left) apart c.pairwise S_P
    (fun i j => isChart_turn (p' i) (isChart_mix (fun c => (x i j c).1.map _) fun c => (t' i).off_of_disjoint (S_P j i) (x' ..)))
    (fun i j => turn_mem _ (On.inr (o' i)) (((t' i).subset Set.subset_union_right).mix fun _ => On.inl (x' ..))) t' (by simpa using u)
    (fun j c => (y j c).1.map (perm (g j)).toHom) (fun j c => On.image (y j c).2 (g j)) fun i j => ?_
  obtain ⟨f, fS, fP⟩ := Site.exists_glue₂ cS cP (g j) (k i) dP (S_P j i)
  have a : (T i).image (perm f) = (T i).image (perm (k i)) := Partition.ext fun c => On.congr (t i c) fP
  have := near i j
  rw [← (perm f).dist_eq, map_turn] at this
  simpa only [Partition.map_mix, a, On.congr (o i) fP, On.congr (x ..).2 fS, On.congr (y ..).2 fS] using this

theorem rename_congr {V : Type} {kind : V → Bool} (𝔊 : Geometry Ω kind) {σ τ : Renamings kind} {A} {X : Graph Ω} (d : 𝔊.Dep A X)
    (h : ∀ v ∈ A, σ.1 v = τ.1 v) : 𝔊.rename σ X = 𝔊.rename τ X := by
  rw [← mul_inv_cancel_left τ σ, 𝔊.rename_mul, 𝔊.rename_fix d fun v m => by simp [h v m]]

theorem displacement_rename {J A : Type} [DecidableEq J] {kind : A → Bool} (𝔊 : Geometry Ω fun v : J × A => kind v.2) {R} {j₀ : J}
    {Q : Partition Ω (Perm (Fin R))} {U} {G : Fin R → Graph Ω} {ρ ρ' : Fin R → A → J} (q : ∀ π, 𝔊.Dep ∅ (Q π)) (u : 𝔊.Dep ∅ U)
    (d : ∀ j, 𝔊.Dep {v | v.1 = j₀} (G j)) (r : ∀ a, (ρ · a).Injective) (r' : ∀ a, (ρ' · a).Injective) (g : Fin R → Perm Site) :
    (displacement Q U fun i j => perm (g j) (𝔊.rename (toRows kind j₀ (ρ i)) (G j))) =
      displacement Q U fun i j => perm (g j) (𝔊.rename (toRows kind j₀ (ρ' i)) (G j)) := by
  choose τ h using fun a => Perm.exists_extending_pair _ _ (r a) (r' a)
  rw [← displacement_map (𝔊.rename ⟨prodCongrLeft τ, fun _ => rfl⟩).toEmb (fun π => 𝔊.rename_fix (q π) (by simp)) (𝔊.rename_fix u (by simp))]
  congr 1; funext i j
  rw [SitedFieldEmbedding.map_perm, ← 𝔊.rename_mul]
  refine congrArg _ (rename_congr 𝔊 (d j) ?_)
  rintro ⟨_, a⟩ rfl
  simp [toRows, h]

end Displacement
open Displacement

theorem smallDisplacement : SmallDisplacement := by
  intro K Ω _ _ _ J A β _ _ _ _ kind 𝔊 N 𝓗 e j₀ G n δ S g pos label θ Ψ const hG few small le room cS off apart inj _ hθ hΨ
  obtain ⟨row⟩ : Nonempty (Option (Fin 𝓗.R) × Fin (2 ^ n) ↪ {j // j ≠ j₀}) :=
    Function.Embedding.nonempty_of_card_le (by simp; apply Nat.le_sub_one_of_lt; nlinarith [Nat.zero_le (2 ^ n)])
  obtain ⟨r, card⟩ : ∃ r, (2 ^ n) ^ Fintype.card A * 2 ^ r = 𝓗.m := by
    obtain ⟨r, h⟩ := 𝓗.m_eq
    rw [h, ← pow_mul] at le ⊢
    exact ⟨_, pow_mul_pow_sub _ ((Nat.pow_le_pow_iff_right one_lt_two).1 le)⟩
  let X (ρ : A → J) j := 𝔊.rename (toRows kind j₀ ρ) (G (label j))
  have x ρ j : IsChart (X ρ j) ∧ On S (X ρ j) := ⟨(hG _).1.map _, SitedFieldEmbedding.on _ (hG _).2.2⟩
  have near i : Near S (1 / 𝓗.L) (fun j (c : A → Fin (2 ^ n)) => X (fun a => row (some i, c a)) j) fun j c => X (fun a => row (none, c a)) j := by
    obtain ⟨T, Θ, u, t, p, o, h⟩ := few (fun c => row (some i, c)) (fun c => row (none, c))
      (by rintro (a | a) (b | b) <;> simp [Subtype.val_inj]) (fun _ => ⟨(row _).2, (row _).2⟩) S cS fun b => (hG b).2.2
    exact ⟨T, Θ, u, t, p, o, fun j => (h _).trans small⟩
  rw [graph_eq_total (fun i j => hθ i j ▸ (𝓗.Q_on.emb e).off (On.compl (On.image (x _ j).2 _) (off j))) hΨ]
  refine still_of_near 𝓗 e (fun i => (near i).repeat (𝔊.rich ∅).packings cS (fun _ _ => (x ..).2) (fun _ _ => (x ..).2) (Fin (2 ^ r)))
    (by simpa using card) cS off apart (fun _ _ _ => x ..) (fun _ _ => x ..) fun c => ?_
  simp only [hθ]
  exact displacement_rename 𝔊 (fun _ => const _) (const _) (fun j => (hG _).2.1)
    (fun a i i' h => by simpa using congrArg Prod.fst (row.injective (Subtype.ext h))) (fun _ => inj) g

end Maass.Anchored
