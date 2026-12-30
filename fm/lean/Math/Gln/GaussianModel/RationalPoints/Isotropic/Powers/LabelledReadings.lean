import Gln.GaussianModel.RationalPoints.Isotropic.Powers.Naturality
import Gln.GaussianModel.RationalPoints.Isotropic.SymmetryBreaking
import Gln.GaussianModel.RationalPoints.Construction.Reading.Main
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Galois Construction Construction.Flat Flat.Product
open Function (Bijective Injective injective_of_subsingleton curry uncurry)
open scoped ENNReal
variable {Z : Flow} {k : Type} [Field k] [Ground k] {ι α β E E' : Type} [Finite ι] [Fintype α] [Fintype β] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E'] [Module ℝ E'] {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K']

section
variable {S : Zeros.Spectrum Z} [ShiftRightModule S E] [ShiftRightModule S E'] {φ : Emb K' K}

structure Keeps (F' : FlatSheaf k E' K') (F : FlatSheaf k E K) (f : E → E') (φ : Emb K' K) : Prop where
  fin {ι : Type} [Finite ι] {x} {Y : K'.Sub ι} : F'.Fin (f x) Y → F.Fin x (φ Y)
  neutral {ι : Type} [Finite ι] {x} {Y : K'.Sub ι} : F'.Neutral (f x) Y → F.Neutral x (φ Y)
  h0 {ι : Type} [Finite ι] {x} {X Y : K'.Sub ι} : F'.IsBundleQuotientAlong (f x) X Y → F.h0 x (φ X) (φ Y) = F'.h0 (f x) X Y
  h1 {ι : Type} [Finite ι] {x} {X Y : K'.Sub ι} : F'.IsBundleQuotientAlong (f x) X Y → F.h1 x (φ X) (φ Y) = F'.h1 (f x) X Y

section
variable {U U' : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule S U'] {F' : FlatSheaf k E' K'}
  {F : FlatSheaf k E K} {f : E → E'} (h : Keeps F' F f φ) (s : ShiftEquivariantMap U E)
include h

theorem Keeps.comap : Keeps F' (F.comap s) (fun x => f (s x)) φ := ⟨fun y => h.1 y, fun y => h.2 y, fun y => h.3 y, fun y => h.4 y⟩

theorem Keeps.comap₂ (s' : ShiftEquivariantMap U' E') (f' : U → U') (e : ∀ x, f (s x) = s' (f' x)) : Keeps (F'.comap s') (F.comap s) f' φ :=
  have h : Keeps F' (F.comap s) (fun x => s' (f' x)) φ := funext e ▸ h.comap s
  ⟨fun y => h.1 y, fun y => h.2 y, fun y => h.3 ⟨y.1, y.2, y.3⟩, fun y => h.4 ⟨y.1, y.2, y.3⟩⟩

end

variable (E α) in
def swap : ShiftEquivariantMap (Fin 2 → α → E) (α → Fin 2 → E) := ⟨⟨⟨Function.swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable {F : FlatSheaf k (Fin 2 → E) K} {F' : FlatSheaf k (Fin 2 → E') K'} {π : E →+ E'} {y : FlatSheafReading α F} {y' : FlatSheafReading β F'} {u : E}
  {g : Label K (Matrix α α ℂ)} {g' : Label K' (Matrix β β ℂ)}

theorem Keeps.exists_labelled_reading [φ.KeepsScalars k] (h : Keeps F' F (π ∘ ·) φ) (l : y'.Labelled (π u) g') :
    ∃ y : FlatSheafReading β F, y.Extends y' φ id ∧ y.Labelled u (g'.image φ) := by
  refine ⟨⟨y'.hom φ.toHom, fun H j x => h.fin (y'.fin_line H j _), fun H i j x e => h.neutral (y'.axis H i j (by simp [e])),
    fun H j x e => h.neutral (y'.diag H j (by simp [e]))⟩, fun _ _ _ => rfl, fun B => ⟨fun x => h.neutral ((l.invariant B).neutral _), fun H j => ?_⟩,
    l.posSemidef, fun H i a s => ?_⟩
  · exact .trans (congrArg rk (by simp [LPoint.lines])) (((φ.rk_eq _).trans ((l.invariant B).preserves H j)).trans (φ.rk_eq _).symm)
  rw [FlatSheafReading.Extends.point (y' := y') (φ := φ) (e := id) (fun _ _ _ => rfl) H i (a := a) (fun _ => rfl) .pencil, Label.image_apply]
  obtain ⟨a₁, a₂, a₃, a₄⟩ := show F'.IsStep (π ∘ Pi.single i u) _ _ _ from
    (Pi.single_op (fun _ => π) (fun _ => π.map_zero) i u : _ = π ∘ _) ▸ l.step H i a s
  have A : F'.Fin _ (y'.point H i a pencil) := (y'.fin H (π ∘ Pi.single i u)).point (fun p => M.row a fun j => p (i, j)) pencil
  have G := Class.pow _ (κ := Fin 2) ((l.invariant {m | rowHeight a m ≤ (H : ℝ) ^ 2 * s}).neutral (π ∘ Pi.single i u)).1
  constructor
  · simpa using (congrFun (h.h1 ⟨Class.bot _, Class.inf _ A G, bot_le⟩) _).trans a₁
  · simpa using (congrFun (h.h0 ⟨Class.inf _ A G, G, inf_le_right⟩) _).trans a₂
  · simpa using (congrFun (h.h0 ⟨Class.inf _ A G, A, inf_le_left⟩) _).trans a₃
  · simpa using (congrFun (h.h1 ⟨Class.sup _ A G, Class.top _, le_top⟩) _).trans a₄

variable [Uncountable k] [Complete K]

theorem exists_select (l : y.Labelled u g) (e : β → α) : ∃ y' : FlatSheafReading β F, y.Extends y' (.id K) e ∧ y'.Labelled u (g.map (·.submatrix e e)) := by
  classical
  let A : Matrix β α GaussianInt := .of fun b => Pi.single (e b) 1
  obtain ⟨_, h⟩ := l.rows A
  refine ⟨y.rows A, fun H i j => ?_, by simpa [A, Pi.single_apply, apply_ite, ite_mul, Matrix.submatrix] using h⟩
  show _ = ((y.rows A).div H).lines (i, j)
  rw [FlatSheafReading.rows, Divisible.map_div, LPoint.map_lines]; simp [A, M.row, Pi.single_apply]

theorem Keeps.label [φ.KeepsScalars k] (h : Keeps F' F (π ∘ ·) φ) (l : y.Labelled u g) (l' : y'.Labelled (π u) g') {e} (x : y.Extends y' φ e) :
    g.map (·.submatrix e e) = g'.image φ := by
  obtain ⟨y₁, x₁, l₁⟩ := exists_select l e
  obtain ⟨y₂, x₂, l₂⟩ := h.exists_labelled_reading l'
  obtain rfl : y₁ = y₂ := FlatSheafReading.ext (funext fun H => LPoint.ext_line (by simp) fun j => (x₁ H j.1 j.2).symm.trans ((x ..).trans (x₂ ..).symm))
  exact l₁.unique l₂

end

variable {L : Lin} [World L] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] [c.Equipped k]
  [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]

section
variable (W : Stages c E I) {T : Set Site} (t : T.Countable)

@[reducible] def enlarge : Stages c E I := ⟨W.stage, W.sites ∪ T, W.countable.union t, fun n j => (W.subset n j).trans (by simp),
  fun n j => On.inl (W.on_lo n j), fun n j => On.inl (W.on_hi n j)⟩

variable {W}

theorem isFlat_enlarge {B} (h : W.IsFlat 𝒰 B) : (enlarge W t).IsFlat 𝒰 B :=
  ⟨h.1, h.2.imp fun _ k q p => (k q p).mono fun _ => .imp fun _ => .imp_left fun g => { g with on := fun m =>
    have o := g.on m; ⟨o.1.trans (by simp), On.inl o.2, On.inl o.3, fun t => On.inl (o.4 t), fun t => On.inl (o.5 t)⟩ }⟩

@[reducible] def Eval.enlarge (e : Eval W 𝒰) (d : Disjoint e.atlas.aux T) : Eval (enlarge W t) 𝒰 :=
  ⟨⟨e.probe, e.lim, e.tendsto, e.D, e.lifts⟩, e.atlas, e.fits, e.mem, e.off.union_right d⟩

theorem exists_enlarge {L' : Lin} [World L'] (Λ : CopyLimit 𝒰 L L') (P : W.Power α k 𝒰) (Q : (enlarge W t).Power α k 𝒰) (e : P.g = Q.g) :
    ∃ φ : Emb P.lin Q.lin, φ.KeepsScalars k ∧ Keeps P.sheaf Q.sheaf id φ ∧ ∀ {ι : Type} [Finite ι] {Y : P.lin.Sub ι} (m s) (d : ∀ a, _) (s'),
      finite P.sheaf Y → realise Λ Q (fun a => Eval.enlarge t (m a) (d a)) s' (φ Y) = realise Λ P m s Y := by
  obtain ⟨g, d, size, K, Γ, F, G⟩ := P
  subst e
  have on {ι} [Finite ι] {X : L.Sub ι} (o : On d.stages.sites X) : On Q.copies.stages.sites X := On.mono o (Set.iUnion_mono fun _ => Set.image_mono (by simp))
  have ex (ι) [Finite ι] (Y : K.Sub ι) : ∃ Y', ∀ {X}, Γ.To X Y → Q.limit.To X Y' :=
    let ⟨X, t⟩ := Γ.exists_to Y
    ⟨_, fun s => (Q.limit.to_lim (X := X) ⟨t.has.1, fun n j => on (t.has.2 n j)⟩).congr ⟨s.has.1, fun n j => on (s.has.2 n j)⟩ (s.dist_zero t)⟩
  choose φ p using ex
  obtain ⟨φ, p⟩ : ∃ φ : Emb K Q.lin, ∀ {ι : Type} [Finite ι] {X} {Y : K.Sub ι}, Γ.To X Y → Q.limit.To X (φ Y) := by
    refine ⟨⟨.mk' (φ _) (fun Y Y' => ?_) (fun f Y => ?_) fun f Y => ?_, fun Y => ?_⟩, p _ _⟩ <;> obtain ⟨X, t⟩ := Γ.exists_to Y
    · exact (Γ.exists_to Y').elim fun _ s => (p _ _ (t.inf s)).unique ((p _ _ t).inf (p _ _ s))
    exacts [(p _ _ (t.map f)).unique ((p _ _ t).map f), (p _ _ (t.comap f)).unique ((p _ _ t).comap f), tendsto_nhds_unique (p _ _ t).tendsto_rk t.tendsto_rk]
  have fin {ι} [Finite ι] {X : d.stages.Family ι} (f : d.stages.Fin X) : Q.copies.stages.Fin X := ⟨⟨f.1.1, fun n j => on (f.1.2 n j)⟩, f.2⟩
  have keeps : Keeps F Q.sheaf id φ := by
    constructor
    · exact fun y => let ⟨_, t, f, b⟩ := G.exists_best_at y; Q.gives.fin_of_best (p t) (fin f) b
    · exact fun y => let ⟨_, t, f, b⟩ := G.exists_best_at y.1
        Q.gives.neutral_of_tendsto (p t) (fin f) (.of_forall fun _ => le_rfl) (y.2.2 ▸ G.tendsto_ht t f b)
    all_goals intro _ _ _ _ _ s; obtain ⟨_, _, t, t', f, f', b, b', l⟩ := G.exists_best_pair s; funext w
    · exact tendsto_nhds_unique (Q.gives.tendsto_h0 (p t) (p t') (fin f) (fin f') b b' l w) (G.tendsto_h0 t t' f f' b b' l w)
    · exact tendsto_nhds_unique (Q.gives.tendsto_h1 (p t) (p t') (fin f) (fin f') b b' l w) (G.tendsto_h1 t t' f f' b b' l w)
  refine ⟨φ, Hom.keepsScalars _ fun a => (p (Γ.to_scalar a)).unique (Q.limit.to_scalar a), keeps, fun {_ _ Y} m s d s' y => ?_⟩
  obtain ⟨X, t⟩ := Γ.exists_to Y
  exact (Eval.to_emb _ Λ Q.gives (fun x => keeps.fin (y x)) (p t)).lim.unique (Eval.to_emb (.power _ m s) Λ G y t).lim

end

theorem keeps_emb {W : Stages c E I} {B} (f : W.IsFlat 𝒰 (.ofReal B)) (sw : c.C.HasSwaps) (P : W.Power α k 𝒰) (Q : W.Power β k 𝒰) (i : α ↪ β) :
    Keeps P.sheaf Q.sheaf (· ∘ i) (P.emb Q i) := by
  classical
  have p := P.isProduct (f.nonempty_power _ k (by simp) sw).some Q i _ (bijective_compl i)
  exact ⟨p.fin_left, p.neutral_left, p.h0_left, p.h1_left⟩

variable (k 𝒰) (W : Stages c (Fin 2 → E) I) (u : E) in
structure Source where
  B : ℝ
  flat : W.IsFlat 𝒰 (.ofReal B)
  lin : Lin
  [ranked : Ranked lin]
  [module : Module k lin.M]
  [linear : Linear k lin]
  limit : W.Limit 𝒰 k lin
  sheaf : FlatSheaf k (Fin 2 → E) lin
  gives : limit.Gives sheaf
  y : FlatSheafReading Unit sheaf
  g : Label lin (Matrix Unit Unit ℂ)
  labelled : y.Labelled u g

attribute [instance] Source.ranked Source.module Source.linear

namespace Source
variable {W : Stages c (Fin 2 → E) I} {u : E} (S : Source k 𝒰 W u) (P : W.Power α k 𝒰) (Q : W.Power β k 𝒰)

include S in
theorem swaps : c.C.HasSwaps := Curve.Equipped.swaps k

include S in
theorem keeps (i : α ↪ β) : Keeps P.sheaf Q.sheaf (· ∘ i) (P.emb Q i) := keeps_emb S.flat S.swaps P Q i

theorem keeps_factor (a : α) : Keeps S.sheaf P.sheaf (· a) (P.factor S.limit a) := by
  classical
  have p := (S.flat.nonempty_power _ k (by simp) S.swaps).some.isProduct_factor P S.gives a _ (bijective_compl (.punit a))
  exact ⟨p.fin_left, p.neutral_left, p.h0_left, p.h1_left⟩

structure Reads where
  y : FlatSheafReading α (P.sheaf.comap (swap (S := c.spectrum) α E))
  g : Label P.lin (Matrix α α ℂ)
  labelled : y.Labelled (fun _ => u) g
  factor (a) : y.Extends S.y (P.factor S.limit a) fun _ => a

variable [Uncountable k]

theorem nonempty_reads [n : Nonempty α] : Nonempty (S.Reads P) := by
  classical
  induction h : Fintype.card α using Nat.strong_induction_on generalizing α with | _ _ ih
  obtain ⟨a⟩ := n
  let i := Function.Embedding.subtype (· ≠ a)
  have b : Bijective (Sum.elim (fun _ : Unit => a) i) := ⟨.sumElim (injective_of_subsingleton _) i.2 fun _ b => b.2.symm, fun b =>
    (eq_or_ne b a).elim (⟨.inl (), ·.symm⟩) fun n => ⟨.inr ⟨b, n⟩, rfl⟩⟩
  obtain ⟨Q⟩ := S.flat.nonempty_power {b // b ≠ a} k (by simp) S.swaps
  have p := Q.isProduct_factor P S.gives a i b
  obtain e | _ := isEmpty_or_nonempty {b // b ≠ a}
  · obtain ⟨y, x, l⟩ := Keeps.exists_labelled_reading (F := P.sheaf.comap (swap (S := c.spectrum) α E)) (π := Pi.evalAddMonoidHom _ a) (u := fun _ => u)
      (φ := P.factor S.limit a) ((S.keeps_factor P a).comap _) S.labelled
    obtain ⟨y', x', l⟩ := exists_select l fun _ : α => ()
    refine ⟨y', _, l, fun b H v j => ?_⟩
    obtain rfl : b = a := by_contra fun n => e.false ⟨b, n⟩
    exact (x' H v _).symm.trans (x H v j)
  obtain ⟨R⟩ := ih _ (h ▸ Fintype.card_subtype_lt (p := (· ≠ a)) (x := a) (by simp)) Q rfl
  obtain ⟨y, g, l, x₁, x₂, -⟩ := FlatSheafReading.Labelled.exists_prod (W := P.sheaf.comap (swap (S := c.spectrum) α E)) (u := fun _ => u)
    (π₁ := Pi.evalAddMonoidHom _ a) (π₂ := .mk' (· ∘ i) fun _ _ => rfl) (f₁ := ⟨⟨⟨fun x j => x j a, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (f₂ := ⟨⟨⟨fun x j => x j ∘ i, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩) (l := P.factor S.limit a) (r := Q.emb P i) S.labelled R.labelled
    ((P.gives.isFlat_of_flattens (S.flat.flattens_copies (by simp) P.copies)).comap _ fun x => ⟨Function.swap x, rfl⟩)
    ⟨p.1, p.2, p.3, fun {_ _ _ x} => p.fin_left (x := Function.swap x), fun {_ _ _ x} => p.fin_right (x := Function.swap x),
      fun {_ _ _ _ _ _ _ _ x} => p.slopes (x := Function.swap x)⟩ (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨y', x, l⟩ := exists_select l (Equiv.ofBijective _ b).symm
  refine ⟨y', _, l, b.2.forall.2 fun v H i j => (x H i _).symm.trans ?_⟩
  rw [Equiv.ofBijective_symm_apply_apply]
  obtain v | v := v
  exacts [x₁ H i j, by rw [x₂, R.factor v H i j, Stages.Power.emb_factor]; rfl]

variable {S P Q} (R : S.Reads P) (R' : S.Reads Q) (i : α ↪ β)

theorem Reads.extend : R'.y.Extends R.y (P.emb Q i) i := fun H j a => by rw [R.factor a H j (), R'.factor (i a) H j (), Stages.Power.emb_factor]

theorem Reads.label : R'.g.map (·.submatrix i i) = R.g.image (P.emb Q i) :=
  have h := S.keeps P Q i
  Keeps.label (π := .mk' (· ∘ i) fun _ _ => rfl) (h.comap₂ _ _ _ fun _ => rfl) R'.labelled R.labelled (R.extend R' i)

end Source
end GaussianFoundations.Points.Isotropic
