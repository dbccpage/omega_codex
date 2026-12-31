import Gln.GaussianModel.SteinbergForms.Descent.Transport.ExactFunctors.Defs
import Gln.GaussianModel.SteinbergForms.Descent.WildLangton

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Filter Transport

variable {K F Ω : Lin} [Tensor K] [Tensor F] {J α : Type} [Preorder J] [Fintype J] [Finite α]

def Formula.rankOn [Ranked Ω] {K : Lin} (φ : Formula K J) (e : GaussianFoundations.Hom K Ω) (E : Cx Ω J) : ℝ :=
  exc (univ.sup fun j => (e (φ.src j)).tens (E.cycles 0 j)) (Lin.Sub.pi fun p => E.bounds 0 p.1)

theorem Transports.exists_pad {e : SitedFieldEmbedding K F} (T : Transports e) (φ : α → Formula K J) {ε : ℝ} (pos : 0 < ε) : ∃ r > 0,
    ∀ {Y : Set Site} {U : α → J → Set Site}, Y.Countable → (∀ a j, On (U a j) ((φ a).src j)) →
      ∃ (B : _) (S : Set Site), S.Countable ∧ Disjoint S Y ∧ On S B ∧ 1 - rk B = r ∧ Mixes T.const e B ∧ ∀ a, ∃ Γ, Supported Γ ∧ ∀ j, On (U a j ∪ S) (Γ j) ∧
        exc (T.const (Γ j)) ((φ a).src j ⊔ B.pow _) ≤ ε * r ∧ exc ((φ a).src j) (T.const (Γ j) ⊔ B.pow _) ≤ ε * r := by
  classical
  let X := Lin.Sub.sigma fun p : α × J => (φ p.1).src p.2
  obtain ⟨B, Γ, lt, ind, near, mixes⟩ := T.pad X pos
  refine ⟨_, sub_pos.2 lt, fun {Y U} cY o => ?_⟩
  obtain ⟨A, S, cA, cS, d, oA, oS⟩ := ind.exists_countable
  obtain ⟨S₁, c₁, i₁, d₁⟩ := exists_room (cA.union cY)
  obtain ⟨S₂, c₂, i₂, d₂⟩ := exists_room ((cA.union cY).union c₁)
  obtain ⟨g, fix, into⟩ := exists_perm_into cA cS i₁ d (d₁.mono_left Set.subset_union_left)
  rw [← (perm g).dist_eq, Hom.map_sup, Hom.map_sup, On.fixed oA fix, Lax.map_pow, ← T.const.map_perm] at near
  replace oS := On.mono (On.image oS g) into
  refine ⟨_, _, c₁.union c₂, by clear * - d₁ d₂; sites, On.inl oS, by simp, mixes g, fun a => ?_⟩
  suffices ∀ j, ∃ Δ : T.k.Sub (J × (φ a).κ), (∀ (p : J × (φ a).κ), ∀ x ∈ Δ, ¬j ≤ p.1 → x p = 0) ∧ On (U a j ∪ (S₁ ∪ S₂)) Δ ∧
      exc (T.const Δ) ((φ a).src j ⊔ (perm g B).pow _) ≤ ε * (1 - rk B) ∧ exc ((φ a).src j) (T.const Δ ⊔ (perm g B).pow _) ≤ ε * (1 - rk B) by
    choose Δ s h using this; exact ⟨Δ, fun p j => s j p, h⟩
  intro j
  let f : Mat (Σ p : α × J, J × (φ p.1).κ) (J × (φ a).κ) := .pull fun p => ⟨(a, j), p⟩
  have e : X.map f = (φ a).src j := le_antisymm (map_le_iff.2 fun x h => by simpa [f] using Lin.Sub.mem_sigma.1 h (a, j)) fun x h =>
    ⟨fun p => Pi.single (M := fun p : α × J => J × (φ p.1).κ → K.M) (a, j) x p.1 p.2,
      Lin.Sub.mem_sigma.2 fun p => by obtain rfl | n := eq_or_ne p (a, j); exacts [by simpa using h, by simp [n]], by simp [f]⟩
  obtain ⟨V, sub, cV, still⟩ := On.inter (o a j) (e ▸ (On A).map oA)
  obtain ⟨W, cW, oW⟩ := exists_on (perm g Γ)
  obtain ⟨h, fix, into⟩ := exists_perm_into (cV.union c₁) (cW.mono Set.sdiff_subset) i₂ Set.disjoint_sdiff_right (by clear * - sub d₂; sites)
  let k : Mat _ (J × (φ a).κ) := keep (j ≤ ·.1)
  have z (x) (m : x ∈ (φ a).src j) : k.app x = x := by ext p; simp +contextual [k, (φ a).support p m]
  have e' : ((perm h X).map f).map k = (φ a).src j := by
    rw [← Hom.map_map, e, still h fun s m => fix s (.inl m)]
    exact le_antisymm (map_le_iff.2 fun x m => by simpa [z x m]) fun x m => ⟨x, m, z x m⟩
  have l {U V} (p : dist (U ⊔ (perm g B).pow _) (V ⊔ (perm g B).pow _) ≤ ε * (1 - rk B)) :
      exc (((perm h U).map f).map k) (((perm h V).map f).map k ⊔ (perm g B).pow _) ≤ ε * (1 - rk B) := by
    grw [← map_pow_le k, ← map_pow_le f, ← Lin.Sub.map_sup, ← Lin.Sub.map_sup, excess_map_le₃, excess_map_le₃, ← On.fixed oS fun s m => fix s (.inr m), ← Lax.map_pow,
      ← Hom.map_sup, Emb.excess_hom_eq]
    exact (excess_mono₃ le_sup_left le_rfl).trans ((excess_le_dist₂ ..).trans p)
  refine ⟨((perm h (perm g Γ)).map f).map k, by rintro p _ ⟨x, -, rfl⟩ n; simp [k, n], (On _).map ((On _).map (On.mono (On.image oW h) ?_)), ?_⟩
  · rintro _ ⟨s, m, rfl⟩
    by_cases n : s ∈ V ∪ S₁; exacts [(fix s n).symm ▸ n.imp (fun m => (sub m).1) .inl, .inr (.inr (into ⟨s, ⟨m, n⟩, rfl⟩))]
  · rw [← e', Hom.map_map, Hom.map_map, T.const.map_perm]; exact ⟨l near, l (dist_comm .. |>.trans_le near)⟩

theorem Transport.abs_rankMod_sub_le [Tensor Ω] (φ : Formula K J) (e : SitedFieldEmbedding K Ω) {Y : Cx Ω J} {Γ B ε} {U : J → Set Site} (s : Supported Γ)
    (d : ∀ j, Indep (φ.src j) B) (y : Y.In fun j => On (U j)ᶜ)
    (h : ∀ j, On (U j) (φ.src j) ∧ On (U j) B ∧ On (U j) (Γ j) ∧ exc (Γ j) (φ.src j ⊔ Lin.Sub.pow _ B) ≤ ε ∧ exc (φ.src j) (Γ j ⊔ Lin.Sub.pow _ B) ≤ ε) :
    |rankMod Y (e B) (fun j => e (Γ j)) - φ.rankOn e.toHom Y * (1 - rk B)| ≤ ε * ∑ j, Y.h 0 j := by
  have a (j) := (h j).1; have b (j) := (h j).2.1; have c (j) := (h j).2.2.1
  have i {ι : Type} [Finite ι] {X : K.Sub ι} {j} (o : On (U j) X) (n) := (On.indep_compl (e.on o) (y n j)).symm
  have u := rankMod_le (Y := Y) (B := e B) (ε := ε) (s.map e) (Γ' := fun j => e (φ.src j)) (fun n j => ⟨⟨i (c j) n, i (a j) n⟩, i (b j) n⟩) fun j => by
    simpa using (e.excess_hom_eq ..).trans_le (h j).2.2.2.1
  have v := rankMod_le (Y := Y) (B := e B) (ε := ε) (Supported.map (fun p _ _ => φ.support p) e) (Γ' := fun j => e (Γ j))
    (fun n j => ⟨⟨i (a j) n, i (c j) n⟩, i (b j) n⟩) fun j => by simpa using (e.excess_hom_eq ..).trans_le (h j).2.2.2.2
  rw [rankMod_eq (Γ := fun j => e (φ.src j)) (fun n j => i (b j) n) fun j => (d j).imp fun _ h => h.imp e.on e.on, e.rk_eq] at u v
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 u, sub_le_iff_le_add'.2 v⟩

end SteinbergForms.Descent
