import Gln.GaussianModel.RationalPoints.Isotropic.Powers.SiteLabels
import Gln.GaussianModel.RationalPoints.Isotropic.Powers.NeutralSubsheafLift

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Galois Construction Construction.Flat MeasureTheory Equiv
open Function (Bijective Injective injective_of_subsingleton curry uncurry)
variable {Z : Flow} {k : Type} [Field k] [Ground k] {ι α β E : Type} [Finite ι] [Fintype α] [Fintype β] [AddCommGroup E] [Module ℝ E] {L L' : Lin} [World L]
  [World L'] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] [c.Equipped k]
  [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {W : Stages c (Fin 2 → E) I} {u : E}
  (Λ : CopyLimit 𝒰 L L') [Uncountable k] {S : Source k 𝒰 W u} {T : Setting 𝒰 W u} {R : Set Site} (r : R.Countable) (d : Disjoint T.S R)

theorem Eval.aux_subset {W : Stages c E I} (e : Eval W 𝒰) : e.atlas.aux ⊆ e.atlas.sites :=
  let ⟨n, _⟩ := 𝒰.nonempty_of_mem univ_mem; e.atlas.aux_eq n ▸ e.atlas.sites_eq n ▸ Chart.subset _

variable (T) in
abbrev Setting.moving : Eval (enlarge W r) 𝒰 := (T.mode true).enlarge r (d.mono_left (T.sites_eq true ▸ Eval.aux_subset _))

section
variable {γ : Perm Site} {g : Unit → Perm Site} (cp : W.Copies (Option.elim · γ g)) (one : W.Copies g)

theorem piece_option (n) (j : Unit → (W n).J) (i) : (one.stages n j).vars ≤ (cp.stages n (·.elim i j)).vars ∧
    (one.stages n j).lo ⊓ perm γ (W n i).hi ⊔ (one.stages n j).hi ⊓ perm γ (W n i).lo ≤ (cp.stages n (·.elim i j)).lo ∧
      (cp.stages n (·.elim i j)).hi ≤ (one.stages n j).hi ⊓ perm γ (W n i).hi := by
  have p := ((Stages.piSplit _ cp none .some (by decide)).piece n (·.elim i j)).symm
  have l o := Finset.inf_le (f := fun o : Option Unit => perm (o.elim γ g) (W n (o.elim i j)).hi) (Finset.mem_univ o)
  exact ⟨p.left, p.le_lo, le_inf (Finset.le_inf fun o _ => by exact l (some o)) (l none)⟩

theorem ev_option (l : Option Unit → Lists W 𝒰) (z : (l none).D = 0) (n) (j : Unit → (W n).J) (i) {Y : L.Sub Unit} (s : (cp.stages n (·.elim i j)).vars.SubsheafClass Y) :
    (Lists.power cp l).ev n (·.elim i j) Y = (Lists.power one fun o => l (some o)).ev n j Y := by
  refine (((Lists.power cp l).lifts n _).fits.ev_freeze (piece_option cp one n j i).1 (fun G m₀ k => ?_) (Vars.moving_of_subsheaf s)).trans ?_
  · obtain ⟨_ | o, F, m, rfl⟩ := (mem_axes cp).1 m₀
    exacts [(Lists.join_copy cp l (j := (·.elim i j)) (a := none) m).trans (by simp [z]), (k ((mem_axes one).2 ⟨o, F, m, rfl⟩)).elim]
  rw [Vars.ev_congr]
  intro G m₀
  obtain ⟨o, F, m, rfl⟩ := (mem_axes one).1 m₀
  exact (Lists.join_copy cp l (j := (·.elim i j)) (a := some o) m).trans (Lists.join_copy one (fun o => l (some o)) (j := j) m).symm

variable (T γ) in
abbrev Setting.pieces (n) := ((T.mode false).pieces n).move (.copy (copious_alg c) γ) ((T.mode false).toLists.in_alg n)

theorem Setting.pieces_eq (n i) : (T.pieces γ n).lo i = perm γ (W n i).lo ∧ (T.pieces γ n).hi i = perm γ (W n i).hi := by
  simp [Lists.ev, T.frozen.D, Vars.ev_zero, Vars.moving_of_subsheaf, Piece.sh_lo, Piece.sh_hi]

variable (T) in
theorem h0_option (l : Lists W 𝒰) {X : cp.stages.Family Unit} (fin : cp.stages.Fin X) (n) : let l₁ := Lists.power one fun _ => l
    (∀ j i, Bdl (l₁.ev n j (X n (·.elim i j)))) ∧ (cp.stages n).h0 (·.elim 0 fun _ => l.probe n) (X n) (cp.stages.top n) 0 = (one.stages n).sum fun j =>
      (T.pieces γ n).h0 (fun i => l₁.ev n j (X n (·.elim i j))) ((l₁.pieces n).hi j ⊓ (T.pieces γ n).hi ·) ((l₁.pieces n).shift j) := by
  intro l₁
  let m (o : Option Unit) := o.elim (T.mode false).toLists fun _ => l
  have ev j i : (Lists.power cp m).ev n (·.elim i j) (X n (·.elim i j)) = l₁.ev n j (X n (·.elim i j)) := ev_option cp one m T.frozen.D n j i (fin.1.1 n _).1
  have s j := (fin.piece n j).isSubbundlePair_of_fin (Piece.fin_hi _) ((fin.1.1 n j).3.trans (pow_unit _).le) ((Lists.power cp m).probe n)
  refine ⟨fun j i => ev j i ▸ (((Lists.power cp m).lifts n _).isFiniteDegreeSubquotient_eval (s _)).1, ?_⟩
  rw [← show (Lists.power cp m).probe n = (·.elim 0 fun _ => l.probe n) from funext (Option.rec (congrFun T.frozen.probe n) fun _ => rfl)]
  simp only [Stage.h0, Stage.sum, Pieces.h0, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine (Finset.sum_bijective (fun q : (Unit → (W n).J) × (W n).J => (Option.elim · q.2 q.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun j => (j ∘ some, j none), fun _ => rfl, fun _ => funext (Option.rec rfl fun _ => rfl)⟩) (by simp) fun (j, i) _ => ?_).symm
  dsimp only
  rw [← mul_assoc, Piece.h0, Stages.top, Piece.top, pow_unit, ((Lists.power cp m).lifts n _).h0_eq (s _), ev, zero_sub, neg_add_eq_sub,
    ← Lists.pieces_hi (.power cp m), ← Lists.pieces_shift (.power cp m), Lists.pieces_power cp, Lists.pieces_power one]
  simp [Pieces.pi, m, univ_option, Finset.insertNone, inf_comm, mul_comm, add_sub_add_comm]

end

variable (Q : (enlarge W r).Power Unit k 𝒰)

abbrev single (m : Eval (enlarge W r) 𝒰) : Eval Q.copies.stages 𝒰 := .power Q.copies (fun _ => m) Subsingleton.pairwise

theorem lies_single (n j) : (Q.copies.stages n j).Lies (Q.g () '' W.sites) :=
  ((Stages.Copies.stages (W := W) (g := Q.g) Subsingleton.pairwise).lies n j).mono (Set.iUnion_subset fun _ => le_rfl)

variable {Λ r Q} {a : ℕ} (sits : ∀ x ∈ T.S, Q.g () x = T.γ (true, a) x)
include sits

theorem single_sites : (single r Q (T.moving r d)).atlas.sites = T.γ (true, a) '' T.S := by simp [T.sites_eq, Set.image_congr sits, Set.iUnion_const]

theorem lifted_option {b : ℕ} (sub : T.γ (false, b) '' T.S ⊆ Q.g () '' R) (P : W.Power (Option Unit) k 𝒰) (q : P.g = (·.elim (T.γ (false, b)) Q.g)) (sp)
    {Y : P.lin.Sub Unit} (y : neutral P.sheaf Y) :
    (single r Q (T.moving r d)).lifted Λ Q.gives (realise Λ P (fun o => T.mode (o.elim (false, b) fun _ => (true, a)).1) sp Y) := by
  obtain ⟨_, cp, size, K, Γ, F, G⟩ := P
  dsimp only at q Y y sp; subst q
  obtain ⟨X, t, fin, best⟩ := G.exists_best Y
  let f := T.mode false; let φ := Move.copy (copious_alg c) (T.γ (false, b))
  have one : W.Copies Q.g := Subsingleton.pairwise
  have dis := T.disjoint (show (true, a) ≠ (false, b) by simp)
  let e := Eval.power cp _ sp
  have u := e.to_emb Λ G (neutral_le y) t
  apply Eval.lifted_mixed _ Λ Q.gives (V := T.pieces (T.γ (false, b))) (X := fun n j i => X n (·.elim i j))
    (f.fits.move (fun _ => φ) f.in_alg f.toLists.in_alg tendsto_const_nhds)
  · exact fun n p => ⟨(f.mem.move (fun _ => φ) f.in_alg (fun _ _ => c.C.ample.perm _) n p).1, (T.frozen.const n p).2.imp (c.C.ample.perm _) (c.C.ample.perm _)⟩
  · intro n i
    rw [(T.pieces_eq n i).1, (T.pieces_eq n i).2]; exact ⟨c.C.ample.perm _ (Vars.const_of_sh (W n i).sh_lo), c.C.ample.perm _ (Vars.const_of_sh (W n i).sh_hi)⟩
  · intro n; ext; simp [T.frozen.D, T.frozen.probe, Vars.ν]
  · exact Set.subset_iUnion_of_subset () ((Set.image_mono (T.sites_eq _).le).trans (sub.trans (Set.image_mono le_sup_right)))
  · rw [single_sites d sits]; simpa only [f, T.sites_eq]
  · refine fun n j => (lies_single r Q n j).mono ?_
    grw [T.subset, Set.image_congr sits]; simpa only [f, T.sites_eq] using dis.subset_compl_right
  · exact fun n j i => Vars.subsheafClass_freeze (piece_option cp one n j i).1 (t.has.1 n _).1
  · refine fun n j i => On.mono (t.has.2 n _) (Set.iUnion_subset ?_)
    rintro (_ | _) <;> refine Set.subset_iUnion_of_subset () ?_
    exacts [(Set.image_mono T.subset).trans (sub.trans (Set.image_mono le_sup_right)), Set.image_mono le_sup_left]
  · exact fun n j i => On.compl (t.has.2 n _) (Set.disjoint_iUnion_left.1 e.off none)
  · intro n j i
    rw [(T.pieces_eq n i).1, (T.pieces_eq n i).2]
    exact (piece_option cp one n j i).2.imp (·.trans ((pow_unit _).ge.trans (t.has.1 n _).2)) ((t.has.1 n _).3.trans (pow_unit _).le).trans
  · intro x
    let l : Lists W 𝒰 := ⟨fun _ => x (), x (), fun _ => tendsto_const_nhds, _, fun _ _ => Vars.lifts ..⟩
    replace y := y (·.elim 0 x)
    have h := h0_option T cp one l fin
    have := ((G.tendsto_h0 t Γ.to_top fin cp.stages.fin_top (best.best y.1) G.neutral.best_top (fun n j => (t.has.1 n j).3) 0).mono_right
      (show _ ≤ 𝓝 0 by simp [FlatSheaf.h0, h0_top y.2.1, y.2.2])).congr fun n => (h n).2
    exact ⟨.power Q.copies fun _ => ⟨l.probe, l.lim, l.tendsto, l.D, l.lifts⟩, fun _ => rfl, fun n => (h n).1, this⟩
  refine u.lim.congr (.of_forall fun n => (Chart.pull_option _ (sp.charts n) (u.off n)).trans ?_)
  have ev j i := ev_option cp one (fun o => (T.mode (o.elim (false, b) fun _ => (true, a)).1).toLists) T.frozen.D n j i (t.has.1 n _).1
  simp only [e, ev]; rfl

theorem Joins.lifted {g} (h : Joins Λ S T g) {b : ℕ} (sub : T.γ (false, b) '' T.S ⊆ Q.g () '' R) :
    (entry g (false, b) (true, a)).In ((single r Q (T.moving r d)).lifted Λ Q.gives) := by
  obtain ⟨A, q⟩ := exists_at S T (e := fun o : Option Unit => o.elim (false, b) fun _ => (true, a)) (g := (·.elim (T.γ (false, b)) Q.g))
    (by rintro (_ | _) (_ | _) <;> simp) (Option.rec (fun _ _ => rfl) fun _ => sits)
  refine (show entry g (false, b) (true, a) = _ from h A none (some ())) ▸ .map fun B => ?_
  rw [← (A.sends Λ).eq]
  exact lifted_option d sits sub A.P q A.spaced fun x => (A.R.labelled.invariant B).neutral (Function.swap x)

theorem Joins.window {n} {G : Labels L' n} (e : G.toSlots = T.toSlots) (h : Joins Λ S T G.g) {B : Set Slot} {v : Label L' Prop} (w : G.Window (Λ.C c) a B v)
    (sub : Q.g () '' R = T.sites (insert (true, a + 2) B)) : v.In ((single r Q (T.moving r d)).lifted Λ Q.gives) := by
  have off {a} : (true, a) ∉ B := fun m => nomatch w.frozen _ m
  refine w.mem (PartialRankEmbedding.closed_range _ closed_neutral') (fun (f, b) m => ?_) fun ι _ Y ⟨y, o⟩ => ?_
  · obtain rfl : f = false := w.frozen _ m
    exact h.lifted d sits (sub ▸ Set.subset_biUnion_of_mem (u := fun a => T.γ a '' T.S) (.inr m))
  obtain ⟨X, t, x⟩ := Λ.exists_rep_on c.C.ample.1 y (e ▸ o) (T.sites_mono (Set.subset_insert (true, a + 2) B)) <|
    Set.Infinite.mono (Set.subset_sdiff.2 ⟨T.sites_mono (A := {(true, a + 2)}) (by simp), T.disjoint_sites (by simp [off])⟩)
      (by simpa [Slots.sites] using T.infinite.image (Equiv.injective _).injOn)
  have dis : Disjoint (T.γ (true, a) '' T.S) (T.sites (insert (true, a + 2) B)) :=
    (T.disjoint_sites (A := {(true, a)}) (by simp [off])).mono_left (by simp [Slots.sites])
  exact Eval.lifted_const _ Λ Q.gives t x (sub ▸ Set.subset_iUnion_of_subset () (Set.image_mono (by simp))) (single_sites d sits ▸ dis) fun n j =>
    (lies_single r Q n j).mono (by grw [T.subset, Set.image_congr sits]; exact dis.subset_compl_right)

end GaussianFoundations.Points.Isotropic
