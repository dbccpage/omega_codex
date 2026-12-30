import Gln.GaussianModel.RationalPoints.Isotropic.Powers.LabelledReadings
import Gln.GaussianModel.RationalPoints.Isotropic.Powers.PartialEmbeddingLabels

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Galois Construction Construction.Flat MeasureTheory Equiv
open Function (Bijective Injective injective_of_subsingleton curry uncurry)
variable {Z : Flow} {k : Type} [Field k] [Ground k] {ι α β E : Type} [Finite ι] [Fintype α] [Fintype β] [AddCommGroup E] [Module ℝ E] {L L' : Lin} [World L]
  [World L'] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] [c.Equipped k]
  [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {W : Stages c (Fin 2 → E) I} {u : E}
  (Λ : CopyLimit 𝒰 L L')

theorem rk_line_eq {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (P : LPoint (α → M k) K) (f : _ → M k) (m : Morphism f := by fun_prop) :
    rk (P fun p => line (f p)) = rk P.base := by rw [P.rk_eq (m.pull .line) 0, line, finrank_span_singleton] <;> simp

variable (W 𝒰 u) in
structure Setting extends Slots where
  infinite : S.Infinite
  subset : W.sites ⊆ S
  mode : Bool → Eval W 𝒰
  sites_eq (b) : (mode b).atlas.sites = S
  frozen : (mode false).Frozen
  lim : (mode true).lim = Pi.single 0 u
  probe (n) : (mode true).probe n = (mode true).lim

theorem Source.nonempty_setting (S : Source k 𝒰 W u) : Nonempty (Setting 𝒰 W u) := by
  obtain ⟨A, a, i, d⟩ := Limit.exists_infinite W.countable
  obtain ⟨m, l, p, s, -⟩ := Eval.exists_moving S.flat.neutral S.swaps a i d.symm (Pi.single 0 u)
  obtain ⟨f, z, s'⟩ := Eval.exists_frozen S.flat.neutral S.swaps a i d.symm
  obtain ⟨γ, h, -⟩ := exists_copies Slot Set.countable_empty (W.countable.union a) Set.countable_empty (by simp)
  exact ⟨⟨_, W.countable.union a, γ, h.3⟩, i.mono (by simp), by simp, Bool.rec f m, Bool.rec s' s, z, l, p⟩

variable (S : Source k 𝒰 W u) (T : Setting 𝒰 W u) {e : α → Slot} {e' : β → Slot} {h : Perm Site}

theorem Setting.spaced {g : α → Perm Site} {m : α → Eval W 𝒰} (i : e.Injective) (s : ∀ a, ∀ x ∈ T.S, g a x = T.γ (e a) x) (o : ∀ a, (m a).atlas.sites = T.S) :
    Eval.Spaced g m := fun a b n => by
  simpa only [o, Set.union_eq_left.2 T.subset, Set.image_congr (s _)] using T.disjoint (i.ne n)

structure At (e : α → Slot) where
  inj : e.Injective
  P : W.Power α k 𝒰
  sits (a) : ∀ x ∈ T.S, P.g a x = T.γ (e a) x
  R : S.Reads P

variable [Uncountable k]

theorem exists_at [Nonempty α] {g : α → Perm Site} (i : e.Injective) (s : ∀ a, ∀ x ∈ T.S, g a x = T.γ (e a) x) : ∃ A : At S T e, A.P.g = g := by
  obtain ⟨P, rfl⟩ := S.flat.exists_power k (g := g) (by simp) S.swaps
    ((T.spaced i s fun _ => T.sites_eq true).mono fun _ _ => .mono (Set.image_mono (by simp)) (Set.image_mono (by simp)))
  exact ⟨⟨i, P, s, (S.nonempty_reads P).some⟩, rfl⟩

def someAt [Nonempty α] (i : e.Injective) : At S T e := (exists_at S T i fun _ _ _ => rfl).choose

namespace At
variable {S T} (A : At S T e) (A' : At S T e')

theorem spaced : Eval.Spaced A.P.g fun a => T.mode (e a).1 := T.spaced A.inj A.sits fun _ => T.sites_eq _

abbrev emb : PartialRankEmbedding (finite A.P.sheaf) L' := realise Λ A.P _ A.spaced

theorem finite_event : A.R.g.In (finite A.P.sheaf) := fun B x => ((A.R.labelled.invariant B).neutral (Function.swap x)).1
theorem finite_line (H j) : finite A.P.sheaf (A.R.y.div H fun p => line (p j)) := fun x => A.R.y.fin_line H j (Function.swap x)

def label : Label L' (Matrix α α ℂ) := (exists_sends (A.emb Λ) A.finite_event).choose
theorem sends : Sends (A.emb Λ) A.R.g (A.label Λ) := (exists_sends (A.emb Λ) A.finite_event).choose_spec

def lines (H : ℕ+) (i : Fin 2) (a : α) : L'.Sub (Fin 4) := A.emb Λ (A.R.y.div H fun p => line (p (i, a)))

theorem natural (i : α ↪ β) (t : ∀ a, T.Takes h (e a) (e' (i a))) {Y : A.P.lin.Sub ι} (y : finite A.P.sheaf Y) :
    A'.emb Λ (A.P.emb A'.P i Y) = perm h (A.emb Λ Y) := by
  refine (realise_emb Λ A.P A'.P _ i (T.spaced A.inj A.sits fun _ => T.sites_eq _) A'.spaced (h := h) (fun a x m => ?_) y fun x => (S.keeps ..).fin (y _)).trans
    (by simp only [← (t _).1])
  rw [T.sites_eq, Set.union_eq_left.2 T.subset] at m
  rw [A.sits a x m, A'.sits _ x m, (t a).2 x m]

theorem copy_lines {a b} (t : T.Takes h (e a) (e' b)) (H i) : perm h (A.lines Λ H i a) = A'.lines Λ H i b := by
  have B := someAt S T (injective_of_subsingleton fun _ : Unit => e a)
  have key {α : Type} [Fintype α] {f : α → Slot} (A : At S T f) {h b} (t : T.Takes h (e a) (f b)) : A.lines Λ H i b = perm h (B.lines Λ H i ()) :=
    (congrArg _ (B.R.extend A.R (.punit b) H i ())).trans (B.natural Λ A _ (fun _ => t) (B.finite_line _ _))
  rw [key A' t, key A (h := 1) ⟨rfl, fun _ _ => rfl⟩, perm_one]

theorem copy_entry {a b a' b'} (s : T.Takes h (e a) (e' a')) (t : T.Takes h (e b) (e' b')) :
    (entry (A.label Λ) a b).image (perm h) = entry (A'.label Λ) a' b' := by
  let γ := {p : α × β // T.Takes h (e p.1) (e' p.2)}
  have : Fintype γ := .ofFinite _; have : Nonempty γ := ⟨(a, a'), s⟩
  obtain ⟨x, m⟩ := T.infinite.nonempty
  have inj {a b} (q : T.γ a x = T.γ b x) : a = b := by_contra fun n => (T.disjoint n).ne_of_mem ⟨x, m, rfl⟩ ⟨x, m, rfl⟩ q
  let i : γ ↪ α := ⟨(·.1.1), fun p q k => Subtype.ext (Prod.ext k (A'.inj (inj (by rw [← p.2.2 x m, ← q.2.2 x m, show p.1.1 = _ from k]))))⟩
  let i' : γ ↪ β := ⟨(·.1.2), fun p q k => i.2 (A.inj (inj (h.injective (by rw [p.2.2 x m, q.2.2 x m, show p.1.2 = _ from k]))))⟩
  have B := someAt S T (A.inj.comp i.2)
  have key {α : Type} [Fintype α] {f : α → Slot} (A : At S T f) {h} (j : γ ↪ α) (t : ∀ p, T.Takes h (e (i p)) (f (j p))) p q :
      entry (A.label Λ) (j p) (j q) = (entry (B.label Λ) p q).image (perm h) := by
    have : (A.label Λ).map (·.submatrix j j) = (B.label Λ).image (perm h) := Label.ext fun V _ => by
      rw [← (A.sends Λ).map.eq, B.R.label, Label.image_apply, B.natural Λ A j t (B.finite_event V), (B.sends Λ).eq, Label.image_apply]
    simpa [entry, Label.image_map] using congr(entry $this p q)
  have q := key A (h := 1) i (fun _ => ⟨rfl, fun _ _ => rfl⟩) ⟨(a, a'), s⟩ ⟨(b, b'), t⟩
  exact congr(Label.image $(q.trans Label.image_one) (perm h)).trans (key A' i' (·.2) _ _).symm

theorem neutral : (A.label Λ).In ((Λ.cls fun _ => c.Alg) ⊓ Neutral) := fun V => by
  have r := (Eval.power _ _ A.spaced).rational Λ A.P.gives (A.finite_event V)
  rw [← (A.sends Λ).eq]
  exact ⟨r.1, neutral_iff_le.2 ⟨r.2, (Eval.ht_le _ Λ A.P.gives (A.finite_event V)).trans_eq ((A.R.labelled.invariant V).neutral fun i a => (T.mode (e a).1).lim i).2.2⟩⟩

end At

theorem exists_at_finset (s : Finset Slot) {a} (m : a ∈ s) : Nonempty (At S T (Subtype.val : s → _)) :=
  have : Nonempty s := ⟨a, m⟩; ⟨someAt S T Subtype.val_injective⟩

def Joins (g : Label L' (Matrix Slot Slot ℂ)) : Prop :=
  ∀ {α : Type} [Fintype α] {e : α → Slot} (A : At S T e) (a b), entry g (e a) (e b) = entry (A.label Λ) a b

theorem exists_joins : ∃ g, Joins Λ S T g := by
  have this (a b : Slot) : ∃ g : Label L' ℂ, ∀ {α : Type} [Fintype α] {e : α → Slot} (A : At S T e) (i j), a = e i → b = e j → g = entry (A.label Λ) i j :=
    let ⟨B⟩ := exists_at_finset S T {a, b} (a := a) (by simp)
    ⟨(entry (B.label Λ) ⟨a, by simp⟩ ⟨b, by simp⟩).image (perm 1), fun A _ _ x y =>
      B.copy_entry Λ A (h := 1) (a := ⟨a, by simp⟩) (b := ⟨b, by simp⟩) (by simp [Slots.Takes, x]) (by simp [Slots.Takes, y])⟩
  choose g h using this
  obtain ⟨w, k⟩ := Label.exists_pi (uncurry g) fun (a, b) (a', b') => by
    obtain ⟨A⟩ := exists_at_finset S T {a, b, a', b'} (a := a) (by simp)
    rw [uncurry, uncurry, h a b A ⟨a, by simp⟩ ⟨b, by simp⟩ rfl rfl, h a' b' A ⟨a', by simp⟩ ⟨b', by simp⟩ rfl rfl]; exact Label.commute_map
  exact ⟨w.map (fun f => .of (curry f)) (.of_eval fun _ => .of_eval fun _ => measurable_pi_apply _), fun A a b =>
    (Label.map_map ..).trans ((k _).trans (h _ _ A a b rfl rfl))⟩

namespace Joins
variable {Λ S T} {g : Label L' (Matrix Slot Slot ℂ)} (j : Joins Λ S T g)
include j

theorem list (A : At S T e) : g.map (·.submatrix e e) = A.label Λ := Labels.ext_matrix fun a b => (Label.map_map ..).trans (j A a b)

theorem copy {a b a' b'} (s : T.Takes h a a') (t : T.Takes h b b') : (entry g a b).image (perm h) = entry g a' b' := by
  obtain ⟨A⟩ := exists_at_finset S T {a, b, a', b'} (a := a) (by simp)
  rw [j A ⟨a, by simp⟩ ⟨b, by simp⟩, j A ⟨a', by simp⟩ ⟨b', by simp⟩]; exact A.copy_entry Λ A s t

theorem neutral (a b) : (entry g a b).In ((Λ.cls fun _ => c.Alg) ⊓ Neutral) :=
  let ⟨A⟩ := exists_at_finset S T {a, b} (a := a) (by simp); j A ⟨a, by simp⟩ ⟨b, by simp⟩ ▸ (A.neutral Λ).map

theorem strict (a b) : (entry g (false, a) (false, b)).In (Λ.C c) := by
  obtain ⟨A⟩ := exists_at_finset S T {(false, a), (false, b)} (a := (false, a)) (by simp)
  rw [j A ⟨(false, a), by simp⟩ ⟨(false, b), by simp⟩]
  exact .map fun V => (A.sends Λ).eq V ▸ realise_strict Λ _ _ _ (fun x => by rw [show x.1.1 = false by grind]; exact T.frozen) (A.finite_event V)

theorem inv (A : At S T e) (H i a) : g.Inv (A.lines Λ H i a) := inv_matrix fun x y => by
  obtain ⟨B⟩ := exists_at_finset S T {x, y, e a} (a := x) (by simp)
  rw [j B ⟨x, by simp⟩ ⟨y, by simp⟩, ← B.copy_lines Λ A (h := 1) (a := ⟨e a, by simp⟩) ⟨rfl, fun _ _ => rfl⟩, perm_one]
  exact Label.inv_le_map _ (((B.sends Λ).inv_iff (B.finite_line _ _)).2 ((B.R.labelled.inv H).lines _))

end Joins

theorem At.on_lines {S : Source k 𝒰 W u} {T : Setting 𝒰 W u} (A : At S T e) (H i a) : On (T.sites {e a}) (A.lines Λ H i a) :=
  (on_iff T.countable_sites).2 fun _ f => A.copy_lines Λ A ⟨rfl, T.forall_sites.1 f _ rfl⟩ H i

end GaussianFoundations.Points.Isotropic
