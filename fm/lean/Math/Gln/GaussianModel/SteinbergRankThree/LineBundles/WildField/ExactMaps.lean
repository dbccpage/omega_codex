import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactClasses

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub
open GaussianFoundations.Laurent (Op)

variable {M N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem mem_graph {r : Op M} {z} : z ∈ r.graph ↔ r (z (.inl ())) = z (.inr ()) := by rw [← Sum.elim_comp_inl_inr z]; exact Op.rel_graph

variable [Sited M] [Ranked N] {Y : System M} {φ : Lax M N}

theorem System.exact_bot (Y : System M) : Y.exact (⊥ : M.Sub ι) := ⟨∅, by simp, Y.rep_bot⟩

namespace Exact.Keeps

variable (k : Y.exact.Keeps φ)
include k

theorem fst {X : M.Sub ι} {Z : M.Sub (ι ⊕ Unit)} {r : Op M} {i} (x : Y.exact X) (z : Y.exact Z)
    (e : ∀ z, z ∈ Z ↔ (fun i => z (.inl i)) ∈ X ∧ r (z (.inl i)) = z (.inr ())) : (φ Z).map .fst = φ X ∧ φ Z ⊓ Lin.Sub.ker .fst = ⊥ := by
  have a : Z.map .fst = X := by ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, e, Laurent.exists_unit_fun]
  have b : Z ⊓ Lin.Sub.ker .fst = ⊥ := le_bot_iff.1 fun z ⟨m, n⟩ => by
    replace n (i) : z (.inl i) = 0 := by simpa using congrFun (show _ = 0 from n) i
    exact funext (Sum.rec n fun _ => by simp [← ((e z).1 m).2, n])
  have o : Y.exact (Z ⊓ Lin.Sub.ker .fst) := b ▸ Y.exact_bot
  rw [← k.map z o (a ▸ x), ← k.ker z o (a ▸ x), a, b]; simp

theorem exists_op (r : Y.ring) : ∃ s : Op N, s.graph = φ r.1.graph := by
  obtain ⟨Z, z, e⟩ := Y.exact_graph Y.exact.top r ()
  obtain rfl : Z = r.1.graph := by ext; simp [e, mem_graph]
  have ⟨a, b⟩ := k.fst Y.exact.top z e
  refine Op.exists_graph.2 ⟨by simpa using a, le_bot_iff.1 fun y m => funext fun _ => ?_⟩
  simpa using congrFun (mem_bot.1 (b.le (mem_inf.2 ⟨mem_comap.1 m, by simp⟩))) (.inr ())

def op (r : Y.ring) : Op N := (k.exists_op r).choose

theorem graph_op (r) : (k.op r).graph = φ r.1.graph := (k.exists_op r).choose_spec

theorem transfer {X : M.Sub ι} (x : Y.exact X) (r : Y.ring) (i : ι) (p : Mat (ι ⊕ Unit) κ) {V : M.Sub κ}
    (h : ∀ x ∈ X, p.app (Sum.elim x fun _ => r.1 (x i)) ∈ V) {v} (m : v ∈ φ X) : p.app (Sum.elim v fun _ => k.op r (v i)) ∈ φ V := by
  obtain ⟨Z, z, e⟩ := Y.exact_graph x r i
  obtain ⟨w, m⟩ := mem_map_fst.1 ((k.fst x z e).1.ge m)
  have := mem_comap.1 (φ.le_comap (f := .pull (Sum.map (fun _ => i) id)) (Y := r.1.graph) (fun z m => by simp [mem_graph, ((e z).1 m).2]) m)
  rw [← k.graph_op, mem_graph] at this
  rw [show (fun _ => k.op r (v i)) = w from funext fun _ => by simpa using this]
  refine φ.le_comap (f := p) (fun z m => ?_) m
  have ⟨a, b⟩ := (e z).1 m
  convert mem_comap.2 (h _ a); ext (_ | _); exacts [rfl, b.symm]

@[simps] def hom : Y.ring →+* Op N :=
  have g (r : Y.ring) (a) : Sum.elim (fun _ => a) (fun _ => k.op r a) ∈ φ r.1.graph := k.graph_op r ▸ mem_graph.2 rfl
  have e {r : Y.ring} {z} (m : z ∈ φ r.1.graph) : k.op r (z (.inl ())) = z (.inr ()) := mem_graph.1 (k.graph_op r ▸ m)
  have add (r s) : k.op (r + s) = k.op r + k.op s := Op.ext fun a => by
    simpa using e (r := r + s) <| k.transfer (Y.exact_op s) r (.inl ()) (.pair (.pull fun _ => .inl (.inl ())) (.snd + .pull fun _ => .inl (.inr ())))
      (by simp +contextual [mem_graph]) (g s a)
  { toFun := k.op
    map_add' := add
    map_zero' := by simpa using add 0 0
    map_one' := Op.ext fun a => by
      simpa using e (r := 1) (φ.le_comap (f := .pull fun _ => ()) (X := ⊤) (fun _ _ => by simp [mem_graph]) (show (fun _ => a) ∈ φ ⊤ by simp))
    map_mul' r s := Op.ext fun a => by
      simpa using e (r := r * s) <| k.transfer (Y.exact_op s) r (.inr ()) (.pull (Sum.map .inl id)) (by simp +contextual [mem_graph]) (g s a) }

variable {P Q Z : M.Sub Unit} (r : Y.ring)

theorem image_le (p : Y.exact P) (h : (toMap r.1).image P ≤ Q) : (toMap (k.hom r)).image (φ P) ≤ φ Q :=
  Lin.Map.image_le_iff.2 fun _ m => by simpa using k.transfer p r () .snd (fun x m => h (Lin.Map.mem_image.2 ⟨x, m, by simp⟩)) m

theorem image_eq (p : Y.exact P) (z : Y.exact (P ⊓ r.1.ker)) (q : Y.exact ((toMap r.1).image P)) :
    φ ((toMap r.1).image P) = (toMap (k.hom r)).image (φ P) := by
  refine (k.image_le r p le_rfl).antisymm' ?_
  obtain ⟨Z, t, e⟩ := Y.exact_graph p r ()
  have a : Z.map .snd = (toMap r.1).image P := by ext; rw [mem_map_snd]; simp [Lin.Sub.Rel, e, Laurent.unit_fun_eq]
  have b : Z ⊓ Lin.Sub.ker .snd = (P ⊓ r.1.ker).prod ⊥ := by ext; simp +contextual [e, Laurent.unit_fun_eq]
  rw [← a, k.map t (b ▸ Y.exact.prod z Y.exact_bot) (a ▸ q)]
  rintro _ ⟨v, m, rfl⟩
  refine Lin.Map.mem_image.2 ⟨_, (k.fst p t e).1.le ⟨v, m, rfl⟩, funext fun _ => ?_⟩
  simpa [← k.graph_op, mem_graph] using φ.mono (Y := r.1.graph) (fun z m => mem_graph.2 ((e z).1 m).2) m

end Exact.Keeps

end SteinbergRankThree.Bundles.DeFinettiTheory
