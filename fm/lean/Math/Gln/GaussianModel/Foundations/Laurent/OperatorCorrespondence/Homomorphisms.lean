import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Matrix
import Gln.GaussianModel.Foundations.Classes.Extension
import Gln.GaussianModel.Foundations.Galois.Defs

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Op
open Galois (SubField SitedFieldEmbedding PartialFieldEmb)
variable {L L' L'' : Lin} {ι : Type} [Finite ι] {A F : Type} [Ring A] [OpField F] {I : Sort*}

theorem exists_matching [Ranked L] [Ranked L'] (a : A →+* Op L) (b : A →+* Op L')
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : κ → ι → A), rk (null fun k i => b (M k i)) = rk (null fun k i => a (M k i))) :
    ∃ m : Matching L L', ∀ x, m.Rel (a x).graph (b x).graph := by
  classical
  let N {ι : Type} [Fintype ι] (X : L.Sub ι) (X' : L'.Sub ι) :=
    ∃ (κ : Type) (_ : Fintype κ) (M : κ → ι → A), X = null (fun k i => a (M k i)) ∧ X' = null fun k i => b (M k i)
  have inf {ι : Type} [Fintype ι] {X Y : L.Sub ι} {X' Y'} : N X X' → N Y Y' → N (X ⊓ Y) (X' ⊓ Y') := by
    rintro ⟨_, _, M, rfl, rfl⟩ ⟨_, _, M', rfl, rfl⟩
    refine ⟨_, inferInstance, Sum.elim M M', ?_, ?_⟩ <;> ext <;> simp
  have comap {ι κ : Type} [Fintype ι] [Fintype κ] (f : Mat κ ι) {X X'} : N X X' → N (X.comap f) (X'.comap f) := by
    rintro ⟨_, _, M, rfl, rfl⟩
    refine ⟨_, inferInstance, fun k j => ∑ i, M k i * f.row i j, ?_, ?_⟩ <;> ext <;> simp [Mat.app_eq_sum, Finset.sum_comm (γ := κ)]
  have bot {ι : Type} [Fintype ι] : N (ι := ι) ⊥ ⊥ := by
    refine ⟨ι, inferInstance, fun k i => if k = i then 1 else 0, ?_, ?_⟩ <;> ext <;> simp [DFunLike.ite_apply, funext_iff]
  have rank {ι : Type} [Fintype ι] {X : L.Sub ι} {X'} : N X X' → rk X' = rk X := by rintro ⟨_, _, M, rfl, rfl⟩; exact h M
  refine ⟨⟨fun {ι} _ Y Y' => ∃ (α : Type) (_ : Fintype α) (f : Mat α ι) (X X' : _), N X X' ∧ Y = X.map f ∧ Y' = X'.map f,
    ?_, ?_, ?_, ?_, ?_⟩, fun x => ⟨_, inferInstance, 1, _, _, ?_, (Lin.Sub.map_one _).symm, (Lin.Sub.map_one _).symm⟩⟩
  · intro ι _; have := Fintype.ofFinite ι
    exact ⟨ι, _, 1, _, _, comap (0 : Mat ι ι) bot, by simp, by simp⟩
  · rintro ι _ _ _ _ _ ⟨α, _, f, X, X', x, rfl, rfl⟩ ⟨β, _, g, Y, Y', y, rfl, rfl⟩; have := Fintype.ofFinite ι
    refine ⟨_, _, f.comp .fst, _, _, inf (inf (comap .fst x) (comap .snd y)) (comap (g.comp .snd - f.comp .fst) bot), ?_, ?_⟩ <;>
      rw [← map_inf_comap, ← Lin.Sub.map_map] <;> congr 1 <;> ext <;> rw [mem_map_fst] <;> simp [Lin.Sub.Rel, sub_eq_zero, and_assoc]
  · rintro ι κ _ _ g _ _ ⟨α, _, f, X, X', x, rfl, rfl⟩
    exact ⟨α, _, _, X, X', x, Lin.Sub.map_map .., Lin.Sub.map_map ..⟩
  · rintro ι κ _ _ g _ _ ⟨α, _, f, X, X', x, rfl, rfl⟩; have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    refine ⟨_, _, .fst, _, _, inf (comap .snd x) (comap (f.comp .snd - g.comp .fst) bot), ?_, ?_⟩ <;>
      ext <;> rw [mem_map_fst] <;> simp [Lin.Sub.Rel, sub_eq_zero]
  · rintro ι _ _ _ ⟨α, _, f, X, X', x, rfl, rfl⟩; have := Fintype.ofFinite ι
    linarith [rk_exact f X, rk_exact f X', rank x, rank (inf x (comap f bot))]
  · refine ⟨Unit, inferInstance, fun _ => Sum.elim (fun _ => x) fun _ => -1, ?_, ?_⟩ <;> ext <;> rw [mem_null] <;> simp [mem_iff_rel, add_neg_eq_zero]

section
variable [Sited L] {x : I → Op L} {K : SubField L}

def generated (x : I → Op L) : SubField L := ⨆ i, .single (x i).graph

@[simp] theorem generated_le : generated x ≤ K ↔ ∀ i, K (x i).graph := by simp [generated]
@[simp] theorem generated_self (x : I → Op L) (i) : generated x (x i).graph := generated_le.1 le_rfl i

def core (P : Class L) (c : P.Closed) : SubField L :=
  ⟨⨅ g, P.preimage (perm g).toHom, Class.closed_iInf fun _ => c.preimage _, by simp +contextual [← perm_mul]⟩

@[simp] theorem core_apply {P : Class L} {c} {X : L.Sub ι} : core P c X ↔ ∀ g, P (perm g X) := Class.iInf_apply

theorem generated_le_class {P : Class L} (c : P.Closed) (h : ∀ (g : Sym) i, P (g • x i).graph) : (generated x).toClass ≤ P := fun _ _ _ m => by
  simpa using core_apply.1 (generated_le (K := core P c).2 (by simp_all) m) 1

end

variable [Tensor L] [Tensor L'] [Tensor L'']

theorem exists_partialFieldEmb_graph_eq [Complete L'] (a : A →+* Op L) (b : A →+* Op L') (k : F →+* A) (r : ∀ x, ‖b x‖ = ‖a x‖)
    (e : ∀ (g : Sym) x, a (k (g • x)) = g • a (k x) ∧ b (k (g • x)) = g • b (k x)) (c : ∀ (g : Sym) x, ∃ y, g • a x = a y ∧ g • b x = b y) :
    ∃ σ : PartialFieldEmb (generated a) L', ∀ x, σ (a x).graph = (b x).graph := by
  classical
  obtain ⟨m, h⟩ := exists_matching a b fun {ι κ} _ _ M => by
    obtain ⟨E, m, s, n⟩ := exists_matrix_units F (Option (κ ⊕ ι))
    obtain ⟨g, p⟩ := exists_apart_copy (E none none) fun k i => (a (M k i), b (M k i))
    replace p k i := apart_prod.1 ((p.symm.apply k).apply i).symm
    have key {L : Lin} [Tensor L] (a : A →+* Op L) (e : ∀ (g : Sym) x, a (k (g • x)) = g • a (k x)) (p : ∀ k i, g • E none none ⫫ a (M k i)) :
        1 - ‖a (flat (fun i j => k (g • E i j)) M)‖ = (Fintype.card κ + 1 + rk (null fun k i => a (M k i))) * ‖a (k (g • E none none))‖ ∧
          ‖a (k (g • E none none))‖ ≠ 0 := by
      let φ := (a.comp k).comp (MulSemiringAction.toRingHom Sym F g)
      rw [map_flat]
      refine ⟨rank_flat (E := fun i j => φ (E i j)) (fun _ _ _ _ => by simp only [← map_mul, m, apply_ite φ, map_zero])
        (by rw [← map_sum, s, _root_.map_one]) fun j i => ((p j i).of fun _ h => (e ..).symm.trans (congrArg (a ∘ k) h)).symm, fun z => ?_⟩
      have z : φ (E none none) = 0 := let _ := normed (L := L); norm_eq_zero.1 z
      have z i : φ (E i i) = 0 := by rw [show E i i = E i none * E none none * E none i by simp [m], map_mul, map_mul, z]; simp
      simpa [z, ← rk_range] using congrArg (‖φ ·‖) s
    have p₁ := key a (fun g x => (e g x).1) fun k i => (p k i).1
    have p₂ := (key b (fun g x => (e g x).2) fun k i => (p k i).2).1
    simpa [r, p₁.1, p₁.2] using p₂.symm
  obtain ⟨φ, p⟩ := m.exists_pEmb (P := (⊥ : Class L).adjoin fun x => (a x).graph) (Class.adjoin_le.2 ⟨bot_le, fun x => ⟨_, h x⟩⟩)
  have v x : φ.closure (a x).graph = (b x).graph := (φ.closure_apply (Class.adjoin_self _ (fun x => (a x).graph) x)).trans (p (h x))
  choose y c d using c
  have self := Class.span_self ⊥ fun x => (a x).graph
  have l := generated_le_class (x := a) (Class.closed_span ⊥ fun x => (a x).graph) fun g x => c g x ▸ self _
  refine ⟨⟨φ.closure.restrict l, fun g X x => ?_⟩, v⟩
  have s := (Class.Closed.preimage (Class.closed_span ⊥ fun x => (a x).graph) (perm g)).span_le (C := ⊥) (A := fun x => (a x).graph) |>.2
    ⟨bot_le, fun x => by simpa [← c] using self (y g x)⟩
  refine PartialRankEmbedding.ext_span (φ.closure.comp ((perm g).toPartialRankEmbedding _) s) ((perm g).compPEmb φ.closure)
    (fun X h => ((bot_le : ⊥ ≤ PHom.equalizer _ _) h).2) (fun x => ?_) (l x)
  show φ.closure (perm g _) = perm g (φ.closure _)
  rw [v, ← graph_smul, ← graph_smul, c, d, v]

variable [Complete L] [Complete L'] [Complete L''] [Products L] [Products L'] [Products L'']

def OpHom.ofFEmb (σ : SitedFieldEmbedding L L') : Op L →ₒ Op L' :=
  ⟨mapHom σ.toHom, fun _ _ => graph_inj.1 (by simp), fun x => by simp [← rk_range]⟩

@[simp] theorem graph_ofFEmb (σ : SitedFieldEmbedding L L') (x : Op L) : (OpHom.ofFEmb σ x).graph = σ x.graph := graph_map ..
@[simp] theorem range_ofFEmb (σ : SitedFieldEmbedding L L') (x : Op L) : (OpHom.ofFEmb σ x).range = σ x.range := range_map _
@[simp] theorem OpHom.ofFEmb_id : ofFEmb (.id L) = .id _ := OpHom.ext fun _ => graph_inj.1 (by simp)

theorem OpHom.ofFEmb_comp (τ : SitedFieldEmbedding L' L'') (σ : SitedFieldEmbedding L L') : ofFEmb (τ.comp σ) = (ofFEmb τ).comp (ofFEmb σ) :=
  OpHom.ext fun _ => graph_inj.1 (by simp)

omit [Complete L'] [Products L'] in
theorem fEmb_ext {σ τ : SitedFieldEmbedding L L'} (h : ∀ x : Op L, σ x.graph = τ x.graph) : σ = τ :=
  SitedFieldEmbedding.ext fun _ _ => mem_of_graphs (P := .equalizer σ.toHom τ.toHom) h

theorem OpHom.ofFEmb_bijective : Bijective (ofFEmb (L := L) (L' := L')) := by
  refine ⟨fun σ τ h => fEmb_ext fun x => by simp only [← graph_ofFEmb, h], fun φ => ?_⟩
  obtain ⟨σ, h⟩ := exists_partialFieldEmb_graph_eq (.id (Op L)) φ.toRingHom (.id _) φ.rank_map (by simp) fun g x => ⟨g • x, by simp⟩
  have m {ι : Type} [Finite ι] := mem_of_graphs (ι := ι) (generated_self (RingHom.id (Op L)))
  exact ⟨⟨σ.compEmb (.id L) fun _ _ => m, fun g X => σ.map_perm g (m X)⟩, OpHom.ext fun x => graph_inj.1 ((graph_ofFEmb ..).trans (h x))⟩

def OpHom.toSitedFieldEmbedding (φ : Op L →ₒ Op L') : SitedFieldEmbedding L L' := surjInv ofFEmb_bijective.2 φ

@[simp] theorem OpHom.ofFEmb_toFEmb (φ : Op L →ₒ Op L') : ofFEmb φ.toSitedFieldEmbedding = φ := surjInv_eq ..
@[simp] theorem OpHom.toFEmb_ofFEmb (σ : SitedFieldEmbedding L L') : (ofFEmb σ).toSitedFieldEmbedding = σ := ofFEmb_bijective.1 (ofFEmb_toFEmb _)
@[simp] theorem OpHom.toFEmb_graph (φ : Op L →ₒ Op L') (x : Op L) : φ.toSitedFieldEmbedding x.graph = (φ x).graph := by rw [← graph_ofFEmb, ofFEmb_toFEmb]
@[simp] theorem OpHom.toFEmb_range (φ : Op L →ₒ Op L') (x : Op L) : φ.toSitedFieldEmbedding x.range = (φ x).range := by simp [range]
@[simp] theorem OpHom.toFEmb_id : (OpHom.id (Op L)).toSitedFieldEmbedding = .id L := fEmb_ext (by simp)

theorem OpHom.toFEmb_comp (ψ : Op L' →ₒ Op L'') (φ : Op L →ₒ Op L') : (ψ.comp φ).toSitedFieldEmbedding = ψ.toSitedFieldEmbedding.comp φ.toSitedFieldEmbedding := fEmb_ext (by simp)

theorem range_graph_iff (σ : SitedFieldEmbedding L L') {y : Op L'} : σ.range y.graph ↔ ∃ x, OpHom.ofFEmb σ x = y := by
  refine σ.range_apply.trans ⟨fun ⟨Γ, e⟩ => ?_, fun ⟨x, e⟩ => ⟨x.graph, by simp [← e]⟩⟩
  obtain ⟨x, rfl⟩ := (exists_graph (Γ := Γ)).2 ⟨σ.eq_iff.1 (by simp [e]), σ.eq_iff.1 (by simp [e])⟩
  exact ⟨x, graph_inj.1 (by simpa)⟩

end GaussianFoundations.Laurent
