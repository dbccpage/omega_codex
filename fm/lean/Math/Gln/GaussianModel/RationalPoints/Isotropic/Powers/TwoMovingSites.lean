import Gln.GaussianModel.RationalPoints.Isotropic.Powers.Pairing

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Galois Construction Construction.Flat MeasureTheory Equiv
open Function (Bijective Injective injective_of_subsingleton curry uncurry)
variable {Z : Flow} {k : Type} [Field k] [Ground k] {ι α β E : Type} [Finite ι] [Fintype α] [Fintype β] [AddCommGroup E] [Module ℝ E] {L L' : Lin} [World L]
  [World L'] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] [c.Equipped k]
  [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {W : Stages c (Fin 2 → E) I} {u : E}
  (Λ : CopyLimit 𝒰 L L') [Uncountable k] [Module k L'.M] [Scalars k L'] [Λ.KeepsScalars k] {S : Source k 𝒰 W u} {T : Setting 𝒰 W u}

theorem exists_onto {S R B : Set Site} {γ : Perm Site} (s : S.Countable) (r : R.Countable) (b : B.Countable) (i : R.Infinite) (j : B.Infinite) (d : Disjoint S R)
    (d' : Disjoint (γ '' S) B) : ∃ g : Perm Site, (∀ x ∈ S, g x = γ x) ∧ g '' R = B := by
  have := r.to_subtype; have := b.to_subtype; have := i.to_subtype; have := j.to_subtype
  obtain ⟨e⟩ : Nonempty (R ≃ B) := inferInstance
  obtain ⟨h, k⟩ := Site.exists_perm (u := ((↑) : R → _)) (v := (e ·)) (by simp [Subtype.val_inj])
  have q : h '' R = B := by rw [Set.image_eq_range, funext k]; exact (e.surjective.range_comp _).trans Subtype.range_coe
  obtain ⟨g, x, y⟩ := Site.exists_glue₂ s r γ h d (q ▸ d')
  exact ⟨g, x, (Set.image_congr y).trans q⟩

theorem realise_one {W : Stages c E I} {B} (f : W.IsFlat 𝒰 (.ofReal B)) (sw : c.C.HasSwaps) (P : W.Power Unit k 𝒰) (Q : W.Power α k 𝒰) {a} (e : P.g = fun _ => Q.g a)
    (m s) {Y : P.lin.Sub ι} (y : finite P.sheaf Y) : realise Λ Q m s (P.emb Q (.punit a) Y) = realise Λ P (fun _ => m a) Subsingleton.pairwise Y :=
  (realise_emb Λ P Q m _ _ s (h := 1) (fun _ _ _ => by rw [e]; rfl) y fun _ => (keeps_emb f sw ..).fin (y _)).trans (perm_one _)

abbrev Eval.two {W : Stages c E I} (m : Eval W 𝒰) (p : ∀ n, m.probe n = m.lim) {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) (a : Bool) := cond a m (m.tr p t)

theorem realise_two {W : Stages c E I} {B} (f : W.IsFlat 𝒰 (.ofReal B)) (sw : c.C.HasSwaps) (P : W.Power Unit k 𝒰) (Q : W.Power Bool k 𝒰) {a}
    (e : P.g = fun _ => Q.g a) (m : Eval W 𝒰) (p) {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) (s s') {Y : P.lin.Sub ι} (y : finite P.sheaf Y) :
    realise Λ Q (m.two p t) s' (P.emb Q (.punit a) Y) =
      cond a (realise Λ Q (fun _ => m) s (P.emb Q (.punit a) Y)) (Λ.tr c t (realise Λ Q (fun _ => m) s (P.emb Q (.punit a) Y))) := by
  simp only [realise_one Λ f sw P Q e _ _ y]
  cases a; exacts [realise_tr Λ P (fun _ => m) _ (fun _ => p) t _ y, rfl]

def At.point [DecidableEq α] {e : α → Slot} (A : At S T e) (a : α) : Point k L' := (A.R.y.point 1 0 (Pi.single a 1)).push (A.emb Λ).toPHom

theorem At.point_line [DecidableEq α] {e : α → Slot} (A : At S T e) (a) : A.point Λ a line = A.lines Λ 1 0 a := by
  rw [point, Point.push_apply _ (point_single A.R.y a ▸ A.finite_line _ _), point_single]; rfl

theorem At.taut [DecidableEq α] {e : α → Slot} (A : At S T e) (m : ∀ a, (e a).1 = true) (a) : (A.point Λ a).Taut :=
  taut_push A.R.labelled (A.emb Λ) (x := fun i a => (T.mode (e a).1).lim i) (point_single A.R.y a ▸ A.finite_line _ _) fun y =>
    ⟨(Eval.rational _ Λ A.P.gives y).2, Eval.ht_emb _ Λ A.P.gives y fun n => funext fun a => by simpa [m] using T.probe n⟩

variable {Λ} {d : ℕ} {G : Labels L' d} (slots : G.toSlots = T.toSlots) (joins : Joins Λ S T G.g)
include slots joins

theorem Joins.pairing {B : Bool → Set Slot} (dB : Disjoint (B false) (B true)) {w : Bool → Label L' Prop} (win : ∀ a, G.Window (Λ.C c) a.toNat (B a) (w a)) :
    ∃ (A : At S T fun a : Bool => (true, a.toNat)) (β₁ β₂ : Form (Fin 2 → Bool → E)),
      let b x : ℂ := 2 * (β₁.bil (pair x 0) (pair 0 u) + β₂.bil (pair x 0) (pair 0 u) * .I)
      b u = ∫ x, x ∂(entry G.g (true, 0) (true, 1)).lawOn (w false {p | p} ⊓ w true {p | p}) ∧ ∀ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)),
        (((A.point Λ false).window (w false)).push (Λ.tr c t).toPHom).pairing ((A.point Λ true).window (w true)) = √(Z.exp ζ) * b (Probe.rot ζ u) := by
  have off {a n} : (true, n) ∉ B a := fun m => nomatch (win a).frozen _ m
  obtain ⟨R, r, i, d⟩ := Limit.exists_infinite T.countable
  replace d := d.symm
  have this (a : Bool) : ∃ g : Perm Site, (∀ x ∈ T.S, g x = T.γ (true, a.toNat) x) ∧ g '' R = T.sites (insert (true, a.toNat + 2) (B a)) :=
    exists_onto T.countable r T.countable_sites i ((T.infinite.image (Equiv.injective _).injOn).mono (Set.subset_biUnion_of_mem (u := fun a => T.γ a '' T.S) (.inl rfl)))
      d ((T.disjoint_sites (A := {(true, a.toNat)}) (by simp [off])).mono_left (by simp [Slots.sites]))
  choose g sits onto using this
  obtain ⟨A, rfl⟩ := exists_at S T (e := fun a : Bool => (true, a.toNat)) (by decide) sits
  have dis : Pairwise fun a b => Disjoint (A.P.g a '' (T.S ∪ R)) (A.P.g b '' (T.S ∪ R)) := fun a b n => by
    simpa [Set.image_union, onto, Set.image_congr (sits _), Slots.sites] using T.disjoint_sites (A := insert (true, a.toNat) (insert (true, a.toNat + 2) (B a)))
      (B := insert (true, b.toNat) (insert (true, b.toNat + 2) (B b))) (by cases a <;> cases b <;> simp [off, dB, dB.symm] at n ⊢)
  have sub : W.sites ∪ R ⊆ T.S ∪ R := Set.union_subset_union_left _ T.subset
  have flat := isFlat_enlarge r S.flat
  obtain ⟨Q, eQ⟩ := flat.exists_power k (by simp) S.swaps (dis.mono fun _ _ => .mono (Set.image_mono sub) (Set.image_mono sub))
  let m := T.moving r d
  have sp {m : Bool → Eval (enlarge W r) 𝒰} (h : ∀ a, (m a).atlas.sites = T.S) : Eval.Spaced Q.g m := fun a b n => by
    simpa only [eQ, h, ← Set.union_assoc, Set.union_eq_left.2 T.subset] using dis n
  have s₀ := sp (m := fun _ => m) fun _ => T.sites_eq _
  have s₁ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) := sp (m := m.two T.probe t) (Bool.rec ((Set.image_id _).trans (T.sites_eq _)) (T.sites_eq _))
  obtain ⟨ψ, _, keeps, same⟩ := exists_enlarge r Λ A.P Q eQ.symm
  obtain ⟨y, ex, lab⟩ := Keeps.exists_labelled_reading (F := Q.sheaf.comap (swap (S := c.spectrum) Bool E)) (π := .id _) (φ := ψ) (keeps.comap₂ _ _ _ fun _ => rfl) A.R.labelled
  have same₀ {ι} [Finite ι] {Y : A.P.lin.Sub ι} (y : finite A.P.sheaf Y) : realise Λ Q _ s₀ (ψ Y) = A.emb Λ Y := same _ A.spaced _ s₀ y
  have lines H i a : realise Λ Q _ s₀ (y.div H fun p => line (p (i, a))) = A.lines Λ H i a := (congrArg _ (ex H i a)).trans (same₀ (A.finite_line _ _))
  have sg : Sends (realise Λ Q _ s₀) (A.R.g.image ψ) (A.label Λ) :=
    ⟨fun V x => keeps.fin (A.finite_event V x), fun V => (same₀ (A.finite_event V)).trans ((A.sends Λ).eq V)⟩
  have this a : ∃ v : Label Q.lin Prop, v.In (Isotropic.neutral Q.sheaf) ∧ Sends (realise Λ Q _ s₀) v (w a) ∧
      ∀ {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) V, realise Λ Q _ (s₁ t) (v V) = cond a (w a V) (Λ.tr c t (w a V)) := by
    obtain ⟨P, e⟩ := flat.exists_power k (g := fun _ : Unit => Q.g a) (by simp) S.swaps Subsingleton.pairwise
    obtain ⟨v, h⟩ := exists_sent _ (joins.window (Q := P) d (by simpa only [e, eQ] using sits a) slots (win a) (by simp only [e, eQ, onto]))
    have n V : Isotropic.neutral Q.sheaf (P.emb Q (.punit a) (v V)) := fun _ => (keeps_emb flat S.swaps ..).neutral (h.1 V _)
    have q V := (realise_one Λ flat S.swaps P Q e _ s₀ (neutral_le (h.1 V))).trans (h.2 V)
    exact ⟨v.image _, n, ⟨fun V => neutral_le (n V), q⟩, fun t V => q V ▸ realise_two Λ flat S.swaps P Q e m _ t s₀ _ (neutral_le (h.1 V))⟩
  choose v nv sv ev using this
  have inv a H i b : (w a).Inv (A.lines Λ H i b) := (win a).inv (joins.inv A H i b) (slots ▸ On.compl (A.on_lines ..) (T.disjoint_sites (by simp [off])))
  have mem a := (win a).mem ((Λ.copious (copious_alg c)).1.inf closed_neutral) (fun _ _ => joins.neutral _ _) (inf_le_left.trans (Λ.C_le c))
  have apart := G.disjoint_sites (A := insert (true, 0) (B false)) (B := insert (true, 1) (B true)) (by simp [off, dB])
  choose U eU using fun a : Bool => exists_at S T (e := fun _ : Unit => (true, a.toNat)) (injective_of_subsingleton _) fun _ => sits a
  have one a := (point_single y a).trans ((ex 1 0 a).trans (congrArg _ ((U a).R.extend A.R (.punit a) 1 0 ())))
  have zero a {x : Fin 2 → Bool → E} (z : x 0 a = 0) : Q.sheaf.Neutral (Function.swap x) (y.point 1 0 (Pi.single a 1) line) :=
    one a ▸ keeps.neutral ((S.keeps ..).neutral ((U a).R.y.axis 1 0 () (x := fun i _ => x i a) (funext fun _ => z)))
  have lim {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)) : (fun a => (m.two T.probe t a).lim) = Function.swap (pair (Probe.shift ζ u) u) := by
    ext (_ | _) i <;> fin_cases i <;> simp [m, pair, T.lim, Function.swap]
  obtain ⟨β₁, β₂, int, h⟩ := pairing_of_embeddings Λ lab (C := finite Q.sheaf) (fun _ _ _ h x => h (Function.swap x)) (fun t => realise Λ Q _ (s₁ t)) (fun _ => inferInstance)
    (fun t _ y => (Eval.ht_le _ Λ Q.gives y).trans_eq congr(Q.sheaf.ht $(lim t) _))
    (fun ζ _ y => (Eval.ht_emb _ Λ Q.gives y fun n => funext (Bool.rec (congrArg (Probe.shift ζ) (T.probe n)) (T.probe n))).trans congr(Q.sheaf.ht $(lim _) _))
    ⟨zero false rfl, zero true rfl⟩ (fun a V x => nv a V (Function.swap x))
    (fun a H j => ((sv a).inv_iff fun x => y.fin_line H j (Function.swap x)).1 (lines H j.1 j.2 ▸ inv _ _ _ _))
    (fun a => (sv a).commute sg (joins.list A ▸ (win a).commute.map_right)) ((sv _).commute (sv _) ((win _).on.commute (win _).on apart))
    (P := A.point Λ) (S := fun a => G.sites (insert (true, a.toNat) (B a))) apart (A.taut Λ fun _ => rfl)
    (A.point_line Λ _ ▸ Eval.rational _ Λ A.P.gives (A.finite_line _ _))
    (fun a => by rw [A.point_line Λ, slots]; exact On.mono (A.on_lines ..) (T.sites_mono (by simp))) (fun V => ⟨(mem _ V).1, (mem _ V).2.1⟩)
    (fun a => (win a).on) (fun a V => (mem a V).2) (fun a => A.point_line Λ a ▸ inv _ _ _ _) (fun t a => by
      have f := (U a).finite_line 1 (0, ())
      have s := T.spaced A.inj A.sits (m := (T.mode true).two T.probe t) (Bool.rec ((Set.image_id _).trans (T.sites_eq _)) (T.sites_eq _))
      rw [one, A.point_line Λ, At.lines, show (A.R.y.div 1 fun p => line (p (0, a))) = _ from (U a).R.extend A.R (.punit a) 1 0 (),
        ← realise_two Λ S.flat S.swaps _ _ (eU a) _ T.probe t _ s f]
      have d a : Disjoint ((T.mode true).two T.probe t a).atlas.aux R := d.mono_left ((Eval.aux_subset _).trans (by cases a <;> simp [T.sites_eq]))
      have e : m.two T.probe t = fun a => Eval.enlarge r _ (d a) := funext (Bool.rec rfl rfl)
      simp only [e]; exact same _ s d _ fun _ => (S.keeps ..).fin (f _)) fun t a => ev a t
  refine ⟨A, β₁, β₂, ?_, h⟩
  rw [int, ← sg.map.lawOn (Class.inf _ ((sv _).1 _) ((sv _).1 _)), PHom.map_inf _ ((sv _).1 _) ((sv _).1 _), (sv _).eq, (sv _).eq]
  exact congr(∫ x, x ∂Label.lawOn $(joins A false true) _).symm

end GaussianFoundations.Points.Isotropic
