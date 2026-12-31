import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.LeafAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.AdmissibleTerms
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.RootComplexTerm
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.StarRank

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset SteinbergForms.Frame
open Minors.Modules (hang on_hang le_hang)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι n V E : Type} [MulAction G P] [Fintype ι] [Finite n] [Fintype V] [Fintype E]
  {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {U : Set Site} {v w : ℝ} {N : ℕ} {Y : Term Ω G P ι n} {M : Tuple Ω G P ι}
set_option linter.unusedSectionVars false

structure Rooted (F : S.Ground) (w : ℝ) (W : Forest G V E) (T : V → Frame Ω G P) (o : V) : Prop where
  wide : W.Wide S.toFrames T
  root (c) : W.tip c ≠ o
  load (a) : 2 * S.bound * W.load o a ≤ 1 ∧ 1 ≤ (T o).width a
  frame (x) : T x ∈ F.frames ∧ ∀ a, (T x).width a ≤ w

namespace Rooted
variable {W : Forest G V E} {T : V → Frame Ω G P} {o : V} (h : Rooted F w W T o) (ψ : Cell G)

@[simps] def forest : Forest G (Option V) (Option E) where
  src := Option.map W.src
  tip c := some (c.elim o W.tip)
  cell c := c.elim ψ W.cell
  injective := by rintro (_ | a) (_ | b) <;> simp [h.root, (h.root _).symm, W.injective.eq_iff]
  depth := have ⟨d, l⟩ := W.depth; ⟨(·.elim 0 (d · + 1)), by simpa [Option.forall]⟩

theorem cons {M : Frame Ω G P} (m : M ∈ F.frames) (width : ∀ a, M.width a ∈ Set.Icc 1 w) (d : ∀ x, Disjoint M.sites (T x).sites) (s : ψ.supp ⊆ S.nhd)
    (p : ∀ a, 2 * S.bound * ψ.peak a ≤ 1) : Rooted F w (h.forest ψ) (Option.elim' M T) none := by
  classical
  have new : (h.forest ψ).load none = ψ.peak := by simp [Leaves.load_eq]
  have old (x) : (h.forest ψ).load (some x) = (if o = x then ψ.peak else 0) + W.load x := by simp [Leaves.load_eq]
  refine ⟨⟨h.wide.toIsFamily.cons (F.subset m) d, Option.forall.2 ⟨small_of s, h.wide.small⟩, ?_⟩, nofun, fun a => ⟨new ▸ p a, (width a).1⟩,
    Option.forall.2 ⟨⟨m, (width · |>.2)⟩, h.frame⟩⟩
  rintro (_ | x) a <;> simp only [new, old, Pi.smul_apply, smul_eq_mul, Option.elim', Pi.add_apply]
  · linarith [p a, (width a).1]
  split_ifs with e; exacts [e ▸ by linarith [p a, h.load a], by simpa using h.wide.wide x a]

end Rooted

def Chain (F : S.Ground) (w : ℝ) (N : ℕ) (U : Set Site) (Y : Term Ω G P ι n) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (W : ι → Forest G V E) (T : Tuple Ω G P (ι × V)) (o : V) (X : Ω.Sub n), Fintype.card V = N ∧ T.sites ⊆ U ∧
    On (U \ T.sites) X ∧ (∀ i, T.frame (i, o) = Y.frame i ∧ Rooted F w (W i) (T.frame ⟨i, ·⟩) o) ∧ Y.top = X ⊓ T.space.pow n ∧
      letI D (c : ι × E) := (W c.1).diag (T.frame ⟨c.1, ·⟩) c.2 ((W c.1).cell c.2); Y.rel ≤ (univ.sup D).pow n ∧ ∀ c, Y.top ⊓ (D c).pow n ≤ Y.rel

theorem chain_one (o : Y.Valid F U) (s : Y.IsSlim F w) (e : Y.rel = ⊥) : Chain F w 1 U Y := by
  let T : Tuple Ω G P (ι × Unit) := ⟨(Y.frame ·.1), fun _ _ n => Y.disjoint fun e => n (Prod.ext e rfl)⟩
  have sites : T.sites = Y.sites := by ext; simp [Tuple.sites, T]
  exact ⟨Unit, Empty, _, _, fun _ => ⟨nofun, nofun, nofun, nofun, 0, nofun⟩, T, (), Y.source, rfl, sites ▸ o.sites, sites ▸ o.on_source, fun i =>
    ⟨rfl, ⟨⟨fun _ => F.subset (s.mem i), Subsingleton.pairwise⟩, nofun, fun _ => by simpa [Forest.load] using (width_pos _).le⟩, nofun,
      fun a => ⟨by simp [Forest.load], (s.width i a).1⟩, fun _ => ⟨s.mem i, (s.width i · |>.2)⟩⟩,
        congrArg (Y.source ⊓ pow n ·) (by ext; simp [Tuple.space, T]), e.trans_le bot_le, nofun⟩

theorem Chain.hang {M : Stop Ω G P ι} (h : Chain F w N U Y) (s : Y.IsSlim F w) (m : M.IsSlim F w) (d : Disjoint U M.sites) :
    Chain F w (N + 1) (U ∪ M.sites) (Y.hang M) := by
  obtain ⟨V, E, _, _, W, T, o, X, rfl, sub, x, r, top, hi, lo⟩ := h
  choose root r using r
  have far (i x) := d.symm.mono (M.subset_sites i) ((T.subset_sites x).trans sub)
  let A : Tuple Ω G P (ι × Option V) := ⟨fun p => Option.elim' (M.frame p.1) (T.frame ⟨p.1, ·⟩) p.2, by
    rintro ⟨i, _ | a⟩ ⟨j, _ | b⟩ n; exacts [M.disjoint (by simpa using n), far _ _, (far _ _).symm, T.disjoint (by simpa using n)]⟩
  have sites : A.sites = M.sites ∪ T.sites := by ext; simp [Tuple.sites, A, Option.exists, exists_or]
  have space : A.space = M.space ⊓ T.space := by ext; simp [Tuple.space, A, Option.forall, forall_and]
  refine ⟨Option V, Option E, inferInstance, inferInstance, fun i => (r i).forest (Y.cell i), A, none, X, by simp, by rw [sites]; sites, by rw [sites]; sites,
    fun i => ⟨rfl, (r i).cons _ (m.mem i) (m.width i) (fun _ => far _ _) (s.small i) (s.peak i)⟩, ?_, sup_le (inf_le_left.trans (hi.trans (pow_mono' <|
      Finset.sup_le fun (c : ι × E) _ => le_sup_of_le (mem_univ (c.1, some c.2)) (by rfl)))) (inf_le_right.trans (pow_mono' <| Finset.sup_le fun i _ =>
        le_sup_of_le (mem_univ (i, (none : Option E))) (by simp [Forest.diag, A, root]))), ?_⟩
  · change Y.top ⊓ M.space.pow n = _; rw [top, space, pow_inf']; ac_rfl
  rintro ⟨i, _ | c⟩ y h
  · exact inr ⟨h.1.1, mem_pow.2 fun a => mem_of (A := Y.space ⊓ M.space ⊓ _) ⟨⟨mem_pow.1 h.1.1.2 a, mem_pow.1 h.1.2 a⟩, mem_pow.1 h.2 a⟩
      (le_sup_of_le (mem_univ i) (by simp [Forest.diag, A, root]))⟩
  · exact inl ⟨lo (i, c) ⟨h.1.1, h.2⟩, h.1.2⟩

theorem Chain.along {l} (h : Chain F w N U Y) (s : Y.IsSlim F w) (p : IsPath F w U l) : ∃ U, Chain F w (N + l.length) U (Y.along l) ∧ (Y.along l).IsSlim F w := by
  induction l generalizing N U Y with
  | nil => exact ⟨U, h, s⟩
  | cons M l ih => exact Nat.succ_add_eq_add_succ .. ▸ ih (h.hang s p.1 p.2.1) p.1 p.2.2

theorem Stage.coh_le_forest (σ : Stage Ω) {T : Tuple Ω G P V} {X R : Ω.Sub n} {a b : E → V} {o : ι → V} {ψ : E → Cell G} {φ : ι → Cell G}
    (u : U.Countable) (sub : T.sites ⊆ U)
    (x : On (U \ T.sites) X) (off : ∀ i, On Uᶜ (σ.top i) ∧ On Uᶜ (σ.bot i)) (d : Disjoint U M.sites)
    (hi : R ≤ (univ.sup fun c => (T.frame (a c)).D (T.frame (b c)) (ψ c)).pow n) (lo : ∀ c, X ⊓ T.space.pow n ⊓ ((T.frame (a c)).D (T.frame (b c)) (ψ c)).pow n ≤ R) (k) :
    letI D := univ.sup fun i => (M.frame i).D (T.frame (o i)) (φ i)
    σ.coh D (X ⊓ T.space.pow n) R k ≤ Nat.card n * σ.coh D T.space (univ.sup fun c => (T.frame (a c)).D (T.frame (b c)) (ψ c)) k := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨K, ck, big, on⟩ := Site.exists_large ((Site.eventually_subset (u.union M.countable)).and
    (Filter.eventually_all.2 fun i => (eventually_on (σ.top i)).and (eventually_on (σ.bot i))))
  obtain ⟨e, ⟨-, oe⟩, into, fix, keep⟩ := exists_projection rich_top T (fun _ => trivial) ck
  obtain ⟨π, oπ, range, same⟩ := (roomy_on (not_countable_compl (ck.mono (Set.sdiff_subset (t := U \ T.sites))))).exists_proj (On.compl x Set.disjoint_sdiff_left)
  let p (i : n) : Ω.Map n Unit := .ofMat (.pull fun _ => i)
  let q (i : n) : Ω.Map Unit n := π.comp (.ofMat ((mask (· = i)).comp (.pull fun _ => ())))
  have oq (i) : On (K \ (U \ T.sites))ᶜ (q i).graph := oπ.comp (.ofMat _)
  have up {B y} (i) (b : On (K \ (U \ T.sites)) B) (m : y ∈ B) : q i y ∈ pow n B := apply_mem_pow (On.indep_compl b (oq i)).symm (by rwa [pow_unit])
  have out {B y} (i) (a : On K B) (b : On Uᶜ B) (m : y ∈ B) : q i (e y) ∈ pow n B := up i (by sites) (apply_mem (by sites) m)
  have top (i y) : q i (e y) ∈ X ⊓ T.space.pow n := ⟨range _, up i (by sites [T.on_space]) (into y)⟩
  have diag {A : Frame Ω G P} {c ψ y} (i) (l : A.sites ⊆ T.sites ∪ M.sites) (h : (∃ i, T.frame i = A) ∨ Disjoint A.sites T.sites) (m : y ∈ A.D (T.frame c) ψ) :=
    have o := Minors.Modules.on_D (ψ := ψ) l (le_sup_of_le_left (T.subset_sites c))
    up i (On.mono o (by sites)) (keep (On.mono o (by sites)) (plain_D T h (.inl ⟨c, rfl⟩) ψ) y m)
  rw [Nat.card_eq_fintype_card]
  refine Stage.coh_le (f := p) (g := fun i => (q i).comp e) (fun i z => ⟨fun y m => by simpa [p] using And.intro (mem_pow.1 m.1.2 i) (mem_pow.1 m.2 i),
    fun _ m => by simpa [p] using mem_pow.1 (mem_of m (sup_le (hi.trans (pow_mono' le_sup_left)) (pow_mono' le_sup_right))) i⟩) (fun i z => ?_) fun y m => ?_
  · simp only [pow_unit, Lin.Map.comp_apply]
    refine ⟨fun y m => ⟨top i y, out i (on z).1 (off z).1 m.2⟩, fun y m => Lin.Map.mem_preimage (f := (q i).comp e) |>.1 <| mem_of m <|
      sup_le (Finset.sup_le fun c _ y m => ?_) (sup_le (Finset.sup_le fun j l y m => ?_) fun y m => ?_)⟩ <;> rw [Lin.Map.mem_preimage]
    · exact inl (lo c ⟨top i y, diag i (le_sup_of_le_left (T.subset_sites _)) (.inl ⟨_, rfl⟩) m⟩)
    · exact inr (mem_of (diag i (le_sup_of_le_right (M.subset_sites j)) (.inr (d.symm.mono (M.subset_sites j) sub)) m) (pow_mono' (le_sup_of_le_left (le_sup_of_le l le_rfl))))
    · exact inr (mem_of (out i (on z).2 (off z).2 m) (pow_mono' le_sup_right))
  refine mem_of_eq (zero_mem R) (sub_eq_zero.2 ((same y m.1).symm.trans ?_))
  simp only [Lin.Map.comp_apply, fun i => fix (p i y) (by simpa [p] using Lin.Sub.mem_pow.1 m.2 i), q, ← map_sum]
  congr 1; ext; simp [p, mask_app]

theorem pow_inf_le {e : Ω.Map Unit Unit} {T B : Ω.Sub Unit} {R : Ω.Sub n} (i : Indep e.graph R) (into : ∀ x, e x ∈ T) (fix : ∀ x ∈ T, e x = x)
    {B'} (keep : ∀ x ∈ B, e x ∈ B') : T.pow n ⊓ (R ⊔ B.pow n) ≤ R ⊓ T.pow n ⊔ pow n B' := fun y h => by
  obtain ⟨r, a, b, m, rfl⟩ := Lin.Sub.mem_sup.1 h.2
  exact Lin.Sub.mem_sup.2 ⟨fun a => e (fun _ => r a) (), ⟨left_mem i (fun _ => a) (), mem_pow.2 fun _ => into _⟩, fun a => e (fun _ => b a) (),
    mem_pow.2 fun a => keep _ (mem_pow.1 m a), funext fun a => congrFun ((map_add e (fun _ => r a) fun _ => b a).symm.trans (fix _ (mem_pow.1 h.1 a))) ()⟩

theorem inf_le_null (y : Y.Valid F U) (d : Disjoint U M.sites) : Y.top ⊓ M.space.pow n ⊓ (Y.rel ⊔ (hang M Y.toTuple Y.cell).pow n) ≤ Y.null M id 1 := by
  obtain ⟨K, l, c, o⟩ := On.exists_countable y.on_rel
  have sub := y.sites; have x := y.on_source; have oy := Y.on_space; have om := M.on_space
  obtain ⟨e, ⟨-, oe⟩, into, fix, keep⟩ := exists_projection rich_top M (fun _ => trivial) (c.union (M.countable.union Y.countable))
  have key := pow_inf_le (R := Y.rel) (B := hang M Y.toTuple Y.cell) (by sites) into fix fun x m => Lin.Map.mem_preimage.1 <| mem_of m <|
    Finset.sup_le fun i _ x m => Lin.Map.mem_preimage.2 <| le_hang M Y.toTuple Y.cell i <|
      keep (On.inr (On.mono (on_D ..) (Set.union_subset_union (M.subset_sites i) (Y.subset_sites i))))
        (plain_D M (.inl ⟨i, rfl⟩) (.inr (d.mono_left ((Y.subset_sites i).trans sub))) _) x m
  let A := Y.sum M (d.mono_left sub)
  have cuts : Minors.Modules.Cuts (Minors.Modules.factors A) (Y.space ⊓ M.space) :=
    .inf (.finsetInf fun i _ => .frame (Minors.Modules.factors A) (.inl i)) (.finsetInf fun i _ => .frame (Minors.Modules.factors A) (.inr i))
  have ties : Y.space ⊓ M.space ⊓ hang M Y.toTuple Y.cell ≤ Y.edgeDiagonal M id 1 := excess_eq_zero₂.1 <| le_antisymm (.trans
    (cuts.excess_inf_finsetSup_le (Z := fun i => (M.frame i).D (Y.frame i) (Y.cell i)) (fun i => .D (T := A) (.inl ⟨.inr i, rfl⟩) (.inl ⟨.inl i, rfl⟩) _) _)
      (sum_eq_zero fun i m => excess_eq_zero₂.2 (le_sup_of_le m (by simp))).le) (exc_nonneg ..)
  intro v h
  obtain ⟨b, i, j⟩ := mem_sup_iff.1 (key ⟨h.1.2, h.2⟩)
  have t : b ∈ Y.top ⊓ M.space.pow n := mem_of_eq (sub_mem (H := Y.top ⊓ M.space.pow n) h.1 ⟨y.rel_le j.1, j.2⟩) (by simp)
  exact mem_sup_iff.2 ⟨b, ⟨t.1, mem_pow.2 fun a => ties ⟨⟨mem_pow.1 t.1.2 a, mem_pow.1 t.2 a⟩, mem_pow.1 i a⟩⟩, j⟩

end SteinbergForms.Cycle.Split
