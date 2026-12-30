import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.RestrictionOfPoint
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.ExactSequences

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Module
variable {k : Type} [Field k] [Ground k] {X ι κ V G : Type} [Variety k X] [AddCommGroup V] [Module k V] [Finite ι] [Finite κ]
  [Field G] [LinearOrder G] {R : PrePoint X V} {E : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)}

theorem covers_comp {A B C : QuotientVectorBundle X} {f g} (h : A.Covers B f) (h' : B.Covers C g) : A.Covers C (scalarComp g f) :=
  ⟨fun p => by ext; simp [← h'.top, ← h.top], fun p v => by have := (h.top p).le; simp [h.bot, h'.bot]; exact fun m _ => this ⟨v, m, rfl⟩⟩

theorem exists_graph {A B : QuotientVectorBundle X} (h : A.cls = B.cls) : ∃ (C : QuotientVectorBundle X) (f g : _), C.Covers A f ∧ C.Covers B g := by
  refine (congrArg (Vect.lift (fun A => ∃ (C : QuotientVectorBundle X) (f g : _), C.Covers A f ∧ C.Covers B g) fun A A' f c => ?_) h).mpr
    ⟨B, scalarMatrixOf k fun x => x, scalarMatrixOf k fun x => x, and_self_iff.2 ⟨fun _ => by ext; simp, fun p v => by simpa using (B.le p ·)⟩⟩
  refine propext ⟨fun ⟨C, _, _, a, b⟩ => ⟨C, _, _, covers_comp a c, b⟩, fun ⟨C, g, _, a, b⟩ => ?_⟩
  let T p := submoduleDirectSum (A.top p) (C.top p) ⊓ (actₗ k (f.fromCols (-g))).ker
  have t : Subbundle T := (A.top_bundle.subbundle_directSum C.top_bundle).ker A'.top_bundle _ fun p => by simp [QuotientVectorBundle.map_submoduleDirectSum_fromCols, c.top, a.top]
  have m p v : v ∈ T p ↔ (fun i => v (.inl i)) ∈ A.top p ∧ (fun i => v (.inr i)) ∈ C.top p ∧ (act f fun i => v (.inl i)) = act g fun i => v (.inr i) := by
    simp [T, and_assoc, add_neg_eq_zero]
  have e p : (T p).map (actₗ k (Mat.fst.toK k)) = A.top p := le_antisymm (Submodule.map_le_iff_le_comap.2 fun v => by simp +contextual [m]) fun v h =>
    let ⟨w, h', e⟩ := (a.top p).ge ((c.top p).le ⟨v, h, rfl⟩); ⟨Sum.elim v w, (m ..).2 ⟨h, h', e.symm⟩, by simp⟩
  have e' p : (T p).map (actₗ k (Mat.snd.toK k)) = C.top p := le_antisymm (Submodule.map_le_iff_le_comap.2 fun v => by simp +contextual [m]) fun v h =>
    let ⟨w, h', e⟩ := (c.top p).ge ((a.top p).le ⟨v, h, rfl⟩); ⟨Sum.elim w v, (m ..).2 ⟨h', h, e⟩, by simp⟩
  exact ⟨⟨t, QuotientVectorBundle.comap_bundle t A e, fun _ => inf_le_left⟩, _, _, ⟨e, fun _ _ => .rfl⟩, covers_comp ⟨e', by simp +contextual [m, a.bot, c.bot]⟩ b⟩

omit [Ground k] in
theorem finrank_map_of_inj {A : Submodule k (ι → k)} {f : Matrix κ ι k} (i : ∀ v ∈ A, act f v = 0 → v = 0) : finrank k (A.map (actₗ k f)) = finrank k A := by
  rw [← QuotientVectorBundle.finrank_ker_add A (actₗ k f), show A ⊓ (actₗ k f).ker = ⊥ from eq_bot_iff.2 fun v m => i v m.1 m.2]; simp

theorem subbundle_of_inj (h : Subbundle E) {f : Matrix κ ι k} (i : ∀ p, ∀ v ∈ E p, act f v = 0 → v = 0) : Subbundle fun p => (E p).map (actₗ k f) :=
  h.map f (fun _ => rfl) fun p q => by rw [finrank_map_of_inj (i p), finrank_map_of_inj (i q), h.rank_eq]

variable (R G) in
structure Count where
  χ {ι : Type} [Finite ι] : (X → Submodule k (ι → k)) → G
  bot {ι : Type} [Finite ι] : χ (ι := ι) (fun _ => ⊥) = 0
  dsum {ι κ : Type} [Finite ι] [Finite κ] {E : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)} : Subbundle E → Subbundle F →
    χ (fun p => submoduleDirectSum (E p) (F p)) = χ E + χ F
  le {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {K E : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → (∀ p v, v ∈ K p ↔ v ∈ E p ∧ act f v = 0) → χ K + χ F ≤ χ E
  onto {ι κ : Type} [Finite ι] [Finite κ] {K E : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)} : χ E ≤ χ K + χ F → Onto R K E F
  unit {A : QuotientVectorBundle X} : A.cls = 1 → χ A.bot + χ (ι := Unit) (fun _ => ⊤) ≤ χ A.top

namespace Count
variable (c : Count G R)

omit [Ground k] in
theorem ker_bot {f : Matrix κ ι k} (i : ∀ p, ∀ v ∈ E p, act f v = 0 → v = 0) (p v) : v ∈ (⊥ : Submodule k _) ↔ v ∈ E p ∧ act f v = 0 :=
  ⟨by simp +contextual, fun m => i p v m.1 m.2⟩

theorem le_of_inj (h : Subbundle E) (f : Matrix κ ι k) (i : ∀ p, ∀ v ∈ E p, act f v = 0 → v = 0) (e : ∀ p, (E p).map (actₗ k f) = F p) : c.χ F ≤ c.χ E := by
  simpa [c.bot] using c.le f h ((subbundle_of_inj h i).congr e) e (ker_bot i)

theorem sup_line (h : Subbundle E) {u} (n : ∀ p, u ∉ E p) : c.χ (fun p => E p ⊔ k ∙ u) = c.χ E + c.χ (ι := Unit) fun _ => ⊤ := by
  let g : Matrix ι Unit k := .of fun i _ => u i
  have hg (v : Unit → k) : act g v = v () • u := by ext; simp [g, act_apply, mul_comm]
  have r : Submodule.map (actₗ k g) ⊤ = k ∙ u := by ext; simp [hg, Submodule.mem_span_singleton, (Equiv.funUnique Unit k).exists_congr_left]
  have e p : (Points.submoduleDirectSum (E p) ⊤).map (actₗ k ((scalarMatrixOf k fun x => x).fromCols g)) = E p ⊔ k ∙ u := by rw [QuotientVectorBundle.map_submoduleDirectSum_fromCols, r]; congr; ext; simp
  have i p v (m : v ∈ Points.submoduleDirectSum (E p) ⊤) (z : act ((scalarMatrixOf k fun x => x).fromCols g) v = 0) : v = 0 := by
    simp only [act_fromCols, act_scalarMatrix_of_formula, hg] at z
    have a : v (.inr ()) = 0 := by_contra fun a => n p (((E p).smul_mem_iff a).1 (eq_neg_of_add_eq_zero_right z ▸ neg_mem m.1))
    ext (i | i)
    exacts [by simpa [a] using congrFun z i, a]
  refine le_antisymm ((c.le_of_inj (h.subbundle_directSum (.const ⊤)) _ i e).trans (c.dsum h (.const ⊤)).le) ?_
  let A : QuotientVectorBundle X := ⟨(subbundle_of_inj (h.subbundle_directSum (.const ⊤)) i).congr e, h, fun _ => le_sup_left⟩
  refine c.unit (A := A) (QuotientVectorBundle.cls_eq_of_onto (A := .sub (.const ⊤)) g (fun p => (congrArg (· ⊔ E p) r).trans (sup_comm ..)) (by simp) ?_).symm
  obtain ⟨p⟩ := Variety.nonempty X
  have : finrank k ↥(E p ⊔ k ∙ u) = finrank k (E p) + A.rank := A.finrank_eq p
  rw [← e, finrank_map_of_inj (i _), finrank_submoduleDirectSum, add_right_inj] at this
  rwa [QuotientVectorBundle.rank_sub _ p]

theorem eq_of_inj (h : Subbundle E) (f : Matrix κ ι k) (i : ∀ p, ∀ v ∈ E p, act f v = 0 → v = 0) (e : ∀ p, (E p).map (actₗ k f) = F p) : c.χ F = c.χ E := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨g, hg⟩ : ∃ g : Finset ι → Matrix (κ ⊕ ι) ι k, ∀ s (v : ι → k), act (g s) v = Sum.elim (act f v) fun a => if a ∈ s then v a else 0 :=
    ⟨fun s => f.fromRows (scalarMatrixOf k fun x a => if a ∈ s then x a else 0), by simp⟩
  have i' s p v (m : v ∈ E p) (z : ∀ a, act (g s) v (.inl a) = 0) : v = 0 := i p v m (funext fun a => by simpa [hg] using z a)
  have b s := subbundle_of_inj h fun p v m z => i' s p v m fun a => congrFun z _
  have key s : c.χ (fun p => (E p).map (actₗ k (g s))) ≤ c.χ F := by
    induction s using Finset.induction with
    | empty =>
      exact c.le_of_inj ((subbundle_of_inj h i).congr e) (Mat.inl.toK k) (by simp [funext_iff]) fun p => by ext; simp [← e, hg, Pi.zero_def]
    | insert a s n ih =>
      have out s p : Pi.single (.inr a) 1 ∉ (E p).map (actₗ k (g s)) := fun ⟨v, m, z⟩ => by
        rw [actₗ_apply] at z
        obtain rfl := i' s p v m (by simp [z])
        simpa using congrFun z (.inr a)
      have q (v : ι → k) : act (g (insert a s)) v = act (g s) v + v a • Pi.single (.inr a) 1 := by ext (i | i) <;> simp [hg, Pi.single_apply]; grind
      refine le_trans (add_right_cancel ((c.sup_line (b _) (out _)).symm.trans (.trans ?_ (c.sup_line (b s) (out s))))).le ih
      congr! 2 with p
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rintro _ ⟨v, m, rfl⟩
      · rw [actₗ_apply, q]; exact Submodule.add_mem_sup ⟨v, m, rfl⟩ (Submodule.mem_span_singleton.2 ⟨_, rfl⟩)
      · rw [actₗ_apply, eq_sub_of_add_eq (q v).symm]; exact Submodule.sub_mem_sup ⟨v, m, rfl⟩ (Submodule.mem_span_singleton.2 ⟨_, rfl⟩)
  exact (c.le_of_inj h f i e).antisymm <| (key .univ).trans' <|
    c.le_of_inj (b _) (Mat.snd.toK k) (by simp +contextual [hg, ← Pi.zero_def]) fun p => by ext; simp [hg]

theorem eq_of_iso (h : Subbundle E) (h' : Subbundle F) (e : Vect.of E = .of F) : c.χ E = c.χ F := by
  obtain ⟨C, f, g, a, b⟩ := exists_graph ((Vect.of_eq h).symm.trans (e.trans (Vect.of_eq h')))
  have z p v (m : v ∈ C.top p) : act f v = 0 ↔ act g v = 0 := by simpa [m] using (a.bot p v).symm.trans (b.bot p v)
  let T p := (C.top p).map (actₗ k (f.fromRows g))
  have i p : ∀ v ∈ T p, act (Mat.fst.toK k) v = 0 → v = 0 := by rintro _ ⟨v, m, rfl⟩ e; simp at e; simp [e, (z p v m).1 e]
  have i' p : ∀ v ∈ T p, act (Mat.snd.toK k) v = 0 → v = 0 := by rintro _ ⟨v, m, rfl⟩ e; simp at e; simp [e, (z p v m).2 e]
  have e p : (T p).map (actₗ k (Mat.fst.toK k)) = E p := .trans (by ext; simp [T]) (a.top p)
  have t : Subbundle T := C.top_bundle.map _ (fun _ => rfl) fun p q => by rw [← finrank_map_of_inj (i p), ← finrank_map_of_inj (i q), e, e, h.rank_eq]
  exact (c.eq_of_inj t _ i e).trans (c.eq_of_inj t _ i' fun p => .trans (by ext; simp [T]) (b.top p)).symm

open Classical in
def ht (x : Vect X) : G := if h : ∃ A : QuotientVectorBundle X, Vect.of A.top = x then c.χ h.choose.top else 0

theorem eq_ht (h : Subbundle E) : c.χ E = c.ht (.of E) := by
  have e : ∃ A : QuotientVectorBundle X, Vect.of A.top = .of E := ⟨.sub h, rfl⟩
  simpa only [ht, e, dite_true] using c.eq_of_iso h (QuotientVectorBundle.top_bundle _) e.choose_spec.symm

theorem ht_natCast_mul (h : Subbundle E) (n : ℕ) : c.ht (n * .of E) = n * c.ht (.of E) := by
  induction n with
  | zero => simpa [c.bot] using (c.eq_ht (ι := ι) (.const ⊥)).symm
  | succ n i =>
    have b := (Subbundle.const (ι := Fin n) ⊤).tensor h
    simpa [c.eq_ht (b.subbundle_directSum h), c.eq_ht b, c.eq_ht h, Vect.of_directSum₂ b h, Vect.of_tensor (.const ⊤) h, add_mul, i] using c.dsum b h

end Count
end GaussianFoundations.Points.Pencils
