import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.DistributiveDiagonals
import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.LeafMerging

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset _root_.SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {t : ℝ} {U V : Set Site}

variable (S t) in
structure Tree where
  (V E : Type)
  [finV : Fintype V]
  [finE : Fintype E]
  W : Forest G V E
  T : Tuple Ω G P V
  frame (v : V) : T.frame v ∈ S.frames ∧ ∀ a, (T.frame v).width a ∈ Set.Icc 1 t
  small (e : E) : S.Small (W.cell e)
  load (v : V) (a : Fin 2) : S.bound * W.load v a ≤ 1

open Classical in
theorem load_eq {V E : Type} [Fintype E] (W : Forest G V E) (v a) : W.load v a = ∑ e, if W.src e = v ∨ W.tip e = v then (W.cell e).peak a else 0 := by
  rw [Forest.load, Finset.sum_apply, sum_filter]

namespace Tree
attribute [instance] finV finE
variable (X : Tree S t)

def edge (e : X.E) : Ω.Sub Unit := X.W.diag X.T.frame e (X.W.cell e)
def lattice : Set (Ω.Sub Unit) := latticeClosure (insert ⊥ (Set.range (X.T.space ⊓ X.edge ·)))
theorem wide : X.W.Wide S.toFrames X.T.frame := ⟨⟨(X.frame · |>.1), X.T.disjoint⟩, X.small, fun v a => (X.load v a).trans ((X.frame v).2 a).1⟩

structure Has (n : ℕ) (M : Set (Frame Ω G P)) (U : Set Site) (E : Ω.Sub Unit) (u : ℝ) (l : List (Ω.Sub Unit)) : Prop where
  card : Fintype.card X.V = n
  marks : M ⊆ Set.range X.T.frame
  sites : X.T.sites = U
  space : X.T.space = E
  unit : X.T.unit = u
  edges : ∀ D ∈ l, D ∈ Set.range X.edge

def Open (M : Frame Ω G P) (r : ℝ) : Prop := ∃ v, X.T.frame v = M ∧ (∀ e, X.W.tip e ≠ v) ∧ ∀ a, S.bound * X.W.load v a ≤ r

variable {X} {Y : Tree S t}

theorem Has.subset {n M E u l} (h : X.Has n M U E u l) : latticeClosure ((E ⊓ ·) '' {D | D ∈ ⊥ :: l}) ⊆ X.lattice := latticeClosure_mono <| by
  rintro _ ⟨D, m, rfl⟩
  obtain rfl | m := List.mem_cons.1 m
  exacts [.inl (inf_bot_eq _), .inr ((h.edges D m).imp fun _ e => congr($h.space ⊓ $e))]

theorem exists_single (N : Tuple Ω G P Unit) (h : ∀ i, N.frame i ∈ S.frames ∧ ∀ a, (N.frame i).width a ∈ Set.Icc 1 t) :
    ∃ X : Tree S t, X.Has 1 {N.frame ()} N.sites N.space N.unit [] ∧ X.Open (N.frame ()) 0 :=
  ⟨⟨Unit, Empty, ⟨nofun, nofun, nofun, nofun, 0, nofun⟩, N, h, nofun, by simp [load_eq]⟩, ⟨rfl, by simp, rfl, rfl, rfl, by simp⟩, (), rfl, nofun, by simp [load_eq]⟩

theorem exists_join {n m M N E E' u u' l l' A B r ψ} (x : X.Has n M U E u l) (y : Y.Has m N V E' u' l') (a : X.Open A r) (b : Y.Open B (1 / 2)) (le : r ≤ 1 / 2)
    (d : Disjoint U V) (s : S.Small ψ) (p : ∀ a, 2 * S.bound * ψ.peak a ≤ 1) :
    ∃ Z : Tree S t, Z.Has (n + m) (M ∪ N) (U ∪ V) (E ⊓ E') (u * u') (A.D B ψ :: (l ++ l')) ∧ Z.Open A (r + 1 / 2) := by
  obtain ⟨rfl, mx, rfl, rfl, rfl, ex⟩ := x; obtain ⟨rfl, my, rfl, rfl, rfl, ey⟩ := y
  obtain ⟨v, rfl, tv, lv⟩ := a; obtain ⟨w, rfl, tw, lw⟩ := b
  let W : Forest G (X.V ⊕ Y.V) (Option (X.E ⊕ Y.E)) := ⟨Option.elim' (.inl v) (Sum.map X.W.src Y.W.src), Option.elim' (.inr w) (Sum.map X.W.tip Y.W.tip),
    Option.elim' ψ (Sum.elim X.W.cell Y.W.cell), by rintro (_ | a | a) (_ | b | b) <;> simp [X.W.injective.eq_iff, Y.W.injective.eq_iff, tw, (tw _).symm], by
      obtain ⟨f, a⟩ := X.W.depth; obtain ⟨g, b⟩ := Y.W.depth
      exact ⟨Sum.elim f (g · + f v + 1), by rintro (_ | e | e) <;> simp [a, b]⟩⟩
  classical
  have one (z a) : W.load (.inl z) a = (if v = z then ψ.peak a else 0) + X.W.load z a := by simp [load_eq, W]
  have two (z a) : W.load (.inr z) a = (if w = z then ψ.peak a else 0) + Y.W.load z a := by simp [load_eq, W]
  refine ⟨⟨_, _, W, ⟨Sum.elim X.T.frame Y.T.frame, ?_⟩, Sum.rec X.frame Y.frame, Option.rec s (Sum.rec X.small Y.small), ?_⟩,
    ⟨Fintype.card_sum, by simpa only [Set.Sum.elim_range] using Set.union_subset_union mx my, Set.iUnion_sum, by ext; simp [Tuple.space], Fintype.prod_sum_type _,
      List.forall_mem_cons.2 ⟨⟨none, rfl⟩, List.forall_mem_append.2 ⟨fun D m => (ex D m).imp' (some ∘ .inl) fun _ => id, fun D m => (ey D m).imp' (some ∘ .inr) fun _ => id⟩⟩⟩,
    .inl v, rfl, by rintro (_ | e | e) <;> simp [W, tv], fun a => by dsimp only; rw [one, if_pos rfl]; linarith [lv a, p a]⟩
  · rintro (a | a) (b | b) n
    exacts [X.T.disjoint (by simpa using n), d.mono (X.T.subset_sites a) (Y.T.subset_sites b), d.symm.mono (Y.T.subset_sites a) (X.T.subset_sites b),
      Y.T.disjoint (by simpa using n)]
  rintro (z | z) a
  · rw [one]; split; exacts [by subst z; linarith [lv a, p a], by simpa using X.load z a]
  · rw [two]; split; exacts [by subst z; linarith [lw a, p a], by simpa using Y.load z a]

variable {T T' : Stop Ω G P Unit} {l l' : List (Stop Ω G P Unit)} {N : Tuple Ω G P Unit}

theorem _root_.SteinbergForms.ModuleWords.edgeDiagonal_eq (T : Stop Ω G P Unit) (N : Tuple Ω G P Unit) (g) : T.edgeDiagonal N id g = (N.frame ()).D (T.frame ()) ((T.cell ()).about (g ())) := by
  simp [Stop.edgeDiagonal, Tuple.space, Frame.D_translate_left, Frame.D_le_left, Frame.D_le_right]

theorem exists_step {n m M N E E' u u' l l' A r} (x : X.Has n M U E u l) (y : Y.Has m N V E' u' l') (a : X.Open (Tuple.frame A ()) r) (b : Y.Open (T.frame ()) (1 / 2))
    (le : r ≤ 1 / 2) (d : Disjoint U V) (s : T.IsSlim F t) (g) :
    ∃ Z : Tree S t, Z.Has (n + m) (M ∪ N) (U ∪ V) (E ⊓ E') (u * u') (T.edgeDiagonal A id g :: (l ++ l')) ∧ Z.Open (A.frame ()) (r + 1 / 2) :=
  edgeDiagonal_eq T A g ▸ exists_join x y a b le d (Flat.small_about (s.small ()) _) (by simpa using s.peak ())

theorem Has.mono {n m M N E E' u u' l l'} (h : X.Has n M U E u l) (a : n = m) (b : N ⊆ M) (c : U = V) (d : E = E') (e : u = u') (f : l' ⊆ l) : X.Has m N V E' u' l' :=
  ⟨h.1.trans a, b.trans h.2, h.3.trans c, h.4.trans d, h.5.trans e, fun D m => h.6 D (f m)⟩

theorem exists_path (p : IsPath F t U (T :: l)) : ∃ X : Tree S t,
    X.Has (l.length + 1) {T.frame ()} (sitesOf (T :: l)) (spaces (T :: l)) (units (T :: l)) (edges T l) ∧ X.Open ((l.getLastD T).frame ()) (1 / 2) := by
  suffices ∀ (X : Tree S t) {n M V E u e}, X.Has n M V E u e → X.Open (T.frame ()) (1 / 2) → V ⊆ U ∪ T.sites → ∃ X : Tree S t,
      X.Has (l.length + n) M (V ∪ sitesOf l) (E ⊓ spaces l) (u * units l) (e ++ edges T l) ∧ X.Open ((l.getLastD T).frame ()) (1 / 2) by
    obtain ⟨X, x, v, a, b, c⟩ := exists_single (S := S) T.toTuple fun i => ⟨F.subset (p.1.mem i), p.1.width i⟩
    exact this X x ⟨v, a, b, fun a => (c a).trans (by simp)⟩ Set.subset_union_right
  induction l generalizing T U with
  | nil => exact fun X _ _ _ _ _ _ x o _ => ⟨X, by simpa [sitesOf, spaces, units], o⟩
  | cons T' l ih =>
    intro X n M V E u e x o s
    obtain ⟨Y, y, a⟩ := exists_single (S := S) T'.toTuple fun i => ⟨F.subset (p.2.2.1.mem i), p.2.2.1.width i⟩
    obtain ⟨Z, z, a⟩ := exists_step y x a o (by simp) (p.2.2.2.1.symm.mono_right s) p.1 1
    obtain ⟨Z, z, a⟩ := ih p.2.2 Z z (by rwa [zero_add] at a) (Set.union_subset Set.subset_union_right (s.trans Set.subset_union_left))
    exact ⟨Z, z.mono (by simp; omega) Set.subset_union_right (by simp only [sitesOf, List.foldr_cons]; ac_rfl) (by simp only [spaces, List.foldr_cons]; ac_rfl)
      (by simp [units]; ring) (fun _ => by simp; tauto), by rwa [List.getLastD_cons]⟩

theorem exists_links (p : IsPath F t U (T :: l)) (q : IsPath F t V (T' :: l')) (d : Disjoint (sitesOf (T :: l)) (sitesOf (T' :: l')))
    (e : Disjoint (sitesOf (T :: l) ∪ sitesOf (T' :: l')) N.sites) (n : ∀ i, N.frame i ∈ S.frames ∧ ∀ a, (N.frame i).width a ∈ Set.Icc 1 t) (g) :
    ∃ X : Tree S t, X.Has (l.length + l'.length + 3) {T.frame (), T'.frame ()} (sitesOf (T :: l) ∪ N.sites ∪ sitesOf (T' :: l'))
      (spaces (T :: l) ⊓ N.space ⊓ spaces (T' :: l')) (units (T :: l) * N.unit * units (T' :: l')) (links T l N 1 ++ links T' l' N g) := by
  obtain ⟨X, x, a⟩ := exists_path p; obtain ⟨Y, y, b⟩ := exists_path q; obtain ⟨Z, z, c⟩ := exists_single N n
  rw [Set.disjoint_union_left] at e
  obtain ⟨Z, z, c⟩ := exists_step z x c a (by simp) e.1.symm (p.pairwise.1 _ List.getLastD_mem_cons).1 fun _ => 1
  obtain ⟨Z, z, -⟩ := exists_step z y c b (by simp) (e.2.symm.union_left d) (q.pairwise.1 _ List.getLastD_mem_cons).1 fun _ => g
  exact ⟨Z, z.mono (by omega) (by simp [Set.insert_subset_iff]) (by ac_rfl) (by ac_rfl) (by ring) fun _ => by simp [links]; tauto⟩

end Tree
end SteinbergForms.ModuleWords
