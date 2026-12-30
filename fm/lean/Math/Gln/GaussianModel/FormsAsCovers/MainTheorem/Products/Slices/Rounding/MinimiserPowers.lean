import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.CoverAsEndomorphism

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Finset Products.Lat Products.Lat.Stage First Products.Union
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' E'' : Stage F} {g e : Point} {m m' : Mult ι}

section
variable (m') (I J : (E.pow m).Part)

theorem inner_principal (N : (E.pow m).Sub) : Part.inner m' (principal N) = principal (N.inner m') := image_principal ..

theorem inner_mono : Monotone (Part.inner (E := E) (m := m) m') := fun _ _ l _ ⟨N, i, k⟩ => ⟨N, l i, k⟩

theorem inner_gc : ∃ u, GaloisConnection (Part.inner (E := E) (m := m) m') u :=
  ⟨fun J => ⟨⟨{N | Sub.inner m' N ∈ J}, fun _ _ l => J.lower (Sub.inner_mono _ _ l)⟩, ⟨⊥, (congrArg (· ∈ J) (Sub.inner_bot (E := E) (m := m) m')).mpr J.bot_mem⟩,
    fun N a A b => ⟨N ⊔ A, (congrArg (· ∈ J) (Sub.inner_sup m' N A)).mpr (Order.Ideal.sup_mem a b), le_sup_left, le_sup_right⟩⟩, fun _ _ => image_le _⟩

theorem inner_sup : Part.inner m' (I ⊔ J) = I.inner m' ⊔ J.inner m' := (inner_gc (E := E) (m := m) m').choose_spec.l_sup

theorem inner_map (u : (E.pow m).Endo e) : Part.inner m' (u.map I) = (u.inner m').map (I.inner m') := by
  refine (Union.image_image ..).trans (.trans ?_ (Union.image_image ..).symm)
  congr 1; exact funext (Endo.inner_push m' u)

theorem inner_span (e) : Part.inner m' (span e I) = span e (I.inner m') := (inner_gc m').choose_spec.l_iSup.trans (iSup_congr fun z => inner_map m' I z.endo)

end

variable (E) in
def diag (h : ∀ n, m.ν n = m.q n) : Lat.Copy E (E.pow m) :=
  .ofLevels (E' := E.pow m) (fun n => Bridges.diagonal (E.M n) (Fin (m.q n))) (fun n => by rw [Fintype.card_fin, ← h]; exact (mul_div_cancel_right₀ _ (E.pos n).ne').symm)
    fun n a b φ _ _ _ => by dsimp only; generalize Transport.fixed (E.Y n) _ = s; rfl

theorem entries {R V U κ : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U] [Fintype κ] [DecidableEq κ] (u : (κ → V) →ₗ[R] κ → U) (v i) :
    u v i = ∑ j, (LinearMap.proj (φ := fun _ => U) i ∘ₗ u ∘ₗ .single R (fun _ => V) j) (v j) := by
  conv_lhs => rw [← univ_sum_single v, map_sum]
  exact Finset.sum_apply ..

variable {c : Lat.Copy E E'} {f : Lat.Copy E' E''}

theorem lim_trans {n a b} (u) : ((c.trans f).pow m).lim n a b u = (f.pow m).lim n a b ((c.pow m).lim n a b u) := LinearMap.ext fun v => funext fun i =>
  have e := entries (V := (E.M n).obj a) (U := (E.M n).obj b) u
  (Rough.Copy.pow_apply (f := (c.trans f).level n) e v i).trans (Rough.Copy.pow_apply (f := f.level n) (Rough.Copy.pow_apply (f := c.level n) e) v i).symm

theorem lim_diag (h : ∀ n, m'.ν n = m'.q n) {n a b} (u) : ((diag E h).pow m).lim n a b u = innerMap u := LinearMap.ext fun v => funext₂ fun i j =>
  have e := entries (V := (E.M n).obj a) (U := (E.M n).obj b) u
  (congrFun (Rough.Copy.pow_apply (f := (diag E h).level n) e v i) j).trans ((Finset.sum_apply ..).trans (e (v · j) i).symm)

theorem holds_trans {N N' N''} (h : (c.pow m).Holds g N N') (k : (f.pow m).Holds g N' N'') : ((c.trans f).pow m).Holds g N N'' := fun e _ near =>
  ((h e near).and (k e near)).mono fun _ ⟨h, k⟩ => ⟨h.1, h.fg, fun {_ u} p l => (congrArg LinearMap.range (lim_trans u)).trans_le (k.lower p (h.lower p l)),
    fun {_ u} l => (k.upper (h.upper l)).trans (congrArg LinearMap.ker (lim_trans u)).ge⟩

theorem holds_diag (eq : ∀ n, m'.ν n = m'.q n) {N N'} (h : (c.pow m).Holds g N N') : ((c.trans (diag E' eq)).pow m).Holds g N (N'.inner m') := fun e _ near =>
  (h e near).mono fun _ h => ⟨h.1, h.fg, fun {_ u} p l => (congrArg LinearMap.range ((lim_trans u).trans (lim_diag eq _))).trans_le
    fun _ ⟨v, e⟩ => Sub.mem_inner.2 fun j => h.lower p l ⟨(v · j), e ▸ rfl⟩, fun {_ u} l => le_of_le_of_eq
      (fun _ i => funext₂ fun k j => congrFun (h.upper l (Sub.mem_inner.1 i j)) k) (congrArg LinearMap.ker ((lim_trans u).trans (lim_diag eq _))).symm⟩

variable [NeZero d] {K : Rounding F.first} (K' : Rounding F.second) {I J T : (K.on E).Part} {J' : (K.on E').Part}

theorem inner_bot (m) : Part.inner m (K.family E).bot = (K.family (E.pow m)).bot := (inner_principal ..).trans (congrArg _ (K.inner_rel m))

theorem inner_spans (m e) (I : (K.on E).Part) : Part.inner m ((K.family E).span e I) = (K.family (E.pow m)).span e (I.inner m) := by
  rw [Family.span, inner_sup, inner_span, inner_bot]; rfl

theorem inner_crown (m) (π : ∀ n, Shifted (E.M n) 0) : Part.inner m (crown K π) = crown (E := E.pow m) K fun n => (π n).pow _ := by
  rw [crown_eq, crown_eq, inner_sup, inner_map, inner_bot, ← Order.Ideal.principal_top, inner_principal, Sub.inner_top, Order.Ideal.principal_top]; rfl

theorem bot_le_both (E) : (K.family (K'.on E)).bot ≤ (K.both K' E).bot := Order.Ideal.principal_le_iff.2 (le_sup_left (a := K.rel (K'.on E)))

variable (c) in
theorem exists_holds {N} (h : (K.family E).Formula g N) : ∃ N', (K.family E').Formula g N' ∧ (c.pow K.toMult).Holds g N N' := by
  obtain ⟨I, k, t⟩ := (maps K c).exists_tracks h.isDef
  have up {A} (i : A ∈ I) : ∃ B ∈ I, A ≤ B ∧ (c.pow K.toMult).Holds g N B := by
    obtain ⟨M, a, B, b, l, u, t⟩ := Copy.Tracks.iff.1 t N (le_refl N) A i
    exact ⟨B, b, u, le_antisymm (a := M) (b := N) a l ▸ t⟩
  obtain ⟨A, a, -, x⟩ := up I.bot_mem
  obtain ⟨B, b, l, k⟩ := Union.frequently_iff.1 k.frequently A a
  obtain ⟨C, -, u, y⟩ := up b
  exact ⟨B, k, fun e _ near => ((x e near).and (y e near)).mono fun n ⟨x, y⟩ => ⟨x.1, x.fg, fun p i => (x.lower p i).trans (l n _), fun i => (u n _).trans (y.upper i)⟩⟩

variable (c f) in
theorem exists_copies_trans (h : (K.family E).Def g J) : ∃ J' J'', Copies c g J J' ∧ Copies f g J' J'' ∧ Copies (c.trans f) g J J'' := by
  let κ := {N // N ∈ J ∧ (K.family E).Formula g N}
  have up := Union.frequently_iff.1 h.frequently
  have : Nonempty κ := let ⟨N, i, _, k⟩ := up ⊥ J.bot_mem; ⟨N, i, k⟩
  have eq : ⨆ N : κ, principal N.1 = J := le_antisymm (iSup_le fun N => Order.Ideal.principal_le_iff.2 N.2.1) fun A a =>
    let ⟨N, i, l, k⟩ := up A a; le_iSup (fun N : κ => principal N.1) ⟨N, i, k⟩ l
  choose A a x using fun N : κ => exists_holds c N.2.2
  choose B b y using fun N => exists_holds f (a N)
  have p := Family.Def.iSup fun N => (a N).isDef
  have q := Family.Def.iSup fun N => (b N).isDef
  exact ⟨_, _, .of_tracks h p (eq ▸ .iSup fun N => .principal (x N)), add_zero g ▸ copies_map (f := c.corner) p q (.iSup fun N => .principal (y N)) rfl rfl,
    .of_tracks h q (eq ▸ .iSup fun N => .principal (holds_trans (x N) (y N)))⟩

theorem sits_inner (h : Copies c g J J') (m) : Sits g (Part.inner m J') (((c.corner.pow m).pow K.toMult).map (Part.inner m J') ⊔ (K.family (E'.pow m)).bot) := by
  have := h.sits.inner (m' := m)
  rwa [inner_sup, inner_map, inner_bot] at this

theorem copies_inner (h : Copies c g J J') (m) : Copies (c.pow m) g (Part.inner m J) (Part.inner m J') :=
  ⟨Rounding.def_inner m h.source, Rounding.def_inner m h.isDef, h.tracks.inner m, (sits_inner h m).trans (.sup (sits_map_of_rows (fun N n =>
    ((((c.isCorner.pow m).pow _).push (F.convex_deg g n) N).trans (((c.pow m).isCorner.pow _).push (F.convex_deg g n) N).symm).le) _) (.of_le le_rfl))⟩

theorem copies_diag (h : Copies c g J J') (eq : ∀ n, m.ν n = m.q n) : Copies (c.trans (diag E' eq)) g J (Part.inner m J') :=
  ⟨h.source, Rounding.def_inner m h.isDef, .of_tendsto tendsto_fst ((tendsto_image ..).comp tendsto_snd) (Frequently.mono h.tracks fun _ => holds_diag eq), sits_inner h m⟩

theorem best_congr {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟] {u γ} {T T' I I' : W.Part} (h : Best Δ 𝒟 g u T I γ) (k : 𝒟.Def g I') (t : Agree g T T') (i : Agree g I I') :
    Best Δ 𝒟 g u T' I' γ := ⟨k, i.ge.trans (h.sits.trans t.le), fun _ n s => (value_congr₂ Δ k h.isDef i.ge i.le u).trans_le (h.le n (s.trans t.ge))⟩

theorem best_inner {Δ : Deform F} [∀ E, Δ.Fits (K.family E)] {u γ} (h : Stays K Δ g u T J γ) (prep : c.IsPrepared) (eq : ∀ n, m.ν n = m.q n) :
    Best Δ (K.family (E'.pow m)) g u ((copy K (c.pow m)).map g (Part.inner m T)) ((copy K (c.pow m)).map g (Part.inner m J)) γ := by
  obtain ⟨_, _, t, j, -⟩ := h c prep
  exact best_congr (h.best (prep.trans (diag E' eq))) ((copy K _).isDef (copies_inner j m).source) ((copies_diag t eq).agree.trans (copies_inner t m).agree.symm)
    ((copies_diag j eq).agree.trans (copies_inner j m).agree.symm)

theorem agree_round {I} (i : (K.both K' E).Def g I) (a : Agree g I (round K K' J)) (h : Copies c g J J') : Agree g ((c.both K K').map g I) (round K K' J') :=
  have t := h.tracks.inner K'.toMult
  (Agree.of_gap (((c.maps_both K K').gap_corner i t).trans a.gap)).trans ⟨(t.sits (c.maps_both K K').corner).sup (.of_le le_rfl),
    ((sits_inner h _).mono le_rfl (sup_le_sup_left (bot_le_both K' E') _)).sup_le (.of_le le_sup_right)⟩

end FormsAsCovers.Summit.Products.Second
