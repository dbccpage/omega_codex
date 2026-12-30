import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.ExternalProduct

namespace SteinbergForms.Lifting.Field

open GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle Function
open RankTwoForms (ValuedField IsScalingEmbedding)
open Lin.Map (mem_image)

noncomputable section

variable {K K' Ω : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor Ω] [Complete Ω] {G : DimGroup} {P I : Type} [MulAction G P] {S : Variety Ω G P}
  {F : S.Ground} {n : ℕ} [NeZero n] {U U' V : Set Site} {j : PartialFieldEmb F.const K} {j' : PartialFieldEmb F.const K'} {u : SitedFieldEmbedding K K'} {𝒰 : Ultrafilter I} {l : Filter I} {x big : ℝ} {e : G → ℝ}

set_option linter.unusedSectionVars false

section

variable {A : Nets (Fin 2) n} {T : A.Parts} {d : (Fin 2 → ℕ) → ℕ} {R : Lifting.Rep K A.degrees (Fin <| d ·)}

theorem IsPlain.mono (h : IsPlain U T R) (l : U ⊆ V) : IsPlain V T R := { h with lies m := On.mono (h.lies m) l }

theorem stable_range (R : Lifting.Rep K A.degrees (Fin <| d ·)) : R.Stable fun a => (R.act a a 1).range :=
  ⟨fun {a b s v} m _ => mem_image.2 ⟨R.act a b s v, trivial, by rw [← Lin.Map.comp_apply, ← R.act_mul (A.degrees.one_mem b) m, one_mul]⟩, fun m => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 m
    rw [← Lin.Map.comp_apply, ← R.act_mul (A.degrees.one_mem _) (A.degrees.one_mem _), one_mul]⟩

theorem IsPlain.stable_pow (h : IsPlain U T R) {Q} (s : R.Stable Q) {W : K.Sub Unit} (o : On Uᶜ W) : R.Stable fun a => Q a ⊓ W.pow _ :=
  ⟨fun {_ _ _ v} m k => ⟨s.mem m k.1, Lin.Sub.mem_pow.2 (apply_mem_off o (by simpa using h.lies m) (v := fun _ => v) (Lin.Sub.mem_pow.1 k.2))⟩, fun k => s.one k.1⟩

end

theorem map_diagonals (h : ∀ X : Ω.Sub Unit, j' X = u (j X)) (W s) : u (diagonals j W s) = diagonals j' (u W) s := by simp [diagonals, h]

namespace Frames

variable (K') in
structure Other (X : Frames K n) where
  Y : Scheme n
  cut : Y.Cut X.q
  rep : Lifting.Rep K' Y.nets.degrees fun a => Fin (X.dim a)
  adic : rep.IsAdic fun _ : Unit => cut.parts
  sites : Set Site
  countable : sites.Countable
  nonempty : sites.Nonempty
  lies {a b : Fin 2 → ℕ} {s : Y.B} : s ∈ Y.nets.hom a b → On sites (rep.act a b s).graph

variable {X : Frames K n}

abbrev Other.frames (O : X.Other K') : Frames K' n := ⟨O.Y, X.q, O.cut, X.dim, O.rep, O.adic, O.sites, O.countable, O.lies⟩

structure Path.Joined (p : X.Path U j) (O : X.Other K') (u : SitedFieldEmbedding K K') (j' : PartialFieldEmb F.const K') (U' : Set Site) where
  scales : IsScalingEmbedding u 1
  const (W : Ω.Sub Unit) : j' W = u (j W)
  countable : U'.Countable
  subset : U ⊆ U' ∧ O.sites ⊆ U'
  lies (a) : On (O.sites ∪ p.stop.sites) (p.rel a)
  off : Disjoint U' p.sites
  A : Nets (Fin 2) n
  parts : A.Parts
  rep : Lifting.Rep K' A.degrees fun a => Fin (X.dim a)
  plain : IsPlain U' parts rep ∧ IsPlain U' X.cut.parts (X.rep.map u.toHom)
  plain_new : IsPlain O.sites O.cut.parts O.rep
  old : (X.rep.map u.toHom).Extends (fun _ : Unit => X.cut.parts) (fun _ => parts) rep
  new : O.rep.Extends (fun _ : Unit => O.cut.parts) (fun _ => parts) rep
  stable : rep.Stable (u <| p.rel ·)
  ranks (a) : ∃ (T : Stop Ω G P Unit) (v c : ℝ), T.IsSlim F v ∧ T.sites ⊆ U ∧ ∀ A B : K'.Sub Unit, On Uᶜ A → On Uᶜ B →
    rk (u (X.frame a) ⊓ A.pow _ ⊔ u (p.rel a) ⊓ B.pow _) = c * rk (u (j T.space) ⊓ A ⊔ u (j (T.edgeDiagonal p.stop.toTuple id 1)) ⊓ B)

namespace Path.Joined

variable {p : X.Path U j} {O : X.Other K'} (J : p.Joined O u j' U')

def mono (c : V.Countable) (l : U' ⊆ V) (d : Disjoint V p.sites) : p.Joined O u j' V :=
  { J with countable := c, subset := ⟨J.subset.1.trans l, J.subset.2.trans l⟩, off := d, plain := ⟨J.plain.1.mono l, J.plain.2.mono l⟩ }

include J

theorem frame_eq (a) : O.frames.frame a = u (X.frame a) := by simp [frame, ← J.new.act_one, J.old.act_one]

theorem stable_frame : J.rep.Stable (u <| X.frame ·) := by simpa only [J.new.act_one, ← J.frame_eq] using stable_range J.rep

theorem mix_eq (A B) : O.frames.mix (u <| p.rel ·) (u A) (u B) = (u <| X.mix p.rel A B ·) := funext fun a => by rw [mix, J.frame_eq]; simp [mix]

theorem tends_iff {A B : I → _} (a : ∀ i, On U'ᶜ (A i)) (b : ∀ i, On U'ᶜ (B i)) :
    O.frames.Tends l (fun i => O.frames.mix (u <| p.rel ·) (u (A i)) (u (B i))) x ↔ X.Tends l (fun i => X.mix p.rel (A i) (B i)) x := by
  have s (i) : J.rep.Stable (u <| X.mix p.rel (A i) (B i) ·) := by
    convert (J.plain.1.stable_pow J.stable_frame (u.on (a i))).sup (J.plain.1.stable_pow J.stable (u.on (b i))); simp [mix]
  have t (i) := Rep.stable_map_iff.1 (J.old.stable (s i))
  have e := Piece.tends_map (l := l) (x := x) (F := X.cut.number) J.scales X.adic J.plain.2.adic t
  simp only [J.mix_eq]
  exact ⟨fun h => ⟨t, e.1 (J.new.tends J.old _ J.plain.1.adic O.cut.isLong_number X.cut.isLong_number s h.2)⟩,
    fun h => ⟨_, J.old.tends J.new O.adic J.plain.1.adic X.cut.isLong_number O.cut.isLong_number s (e.2 h.2)⟩⟩

theorem isRegular {A B} (a : On U'ᶜ A) (b : On U'ᶜ B) (h : X.IsRegular (X.mix p.rel A B)) : O.frames.IsRegular (O.frames.mix (u <| p.rel ·) (u A) (u B)) :=
  let ⟨s, k, _⟩ := (J.tends_iff (l := pure ()) (fun _ => a) fun _ => b).2 ⟨fun _ => h.1, fun W => h.2 W ▸ tendsto_const_nhds, tendsto_const_nhds⟩
  ⟨s (), fun W => tendsto_const_nhds_iff.1 (k W)⟩

abbrev path : O.frames.Path U' j' where
  __ := p
  rel a := u (p.rel a)
  countable := J.countable
  nonempty := O.nonempty
  subset := J.subset.2
  isPath := p.isPath.off J.off
  lies a := u.on (J.lies a)
  le a := by rw [J.frame_eq, J.const]; exact (u.mono (p.le a)).trans (by simp)
  ranks a := let ⟨T, v, c, s, l, h⟩ := J.ranks a; ⟨T, v, c, s, l.trans J.subset.1, fun A B x y => by
    rw [mix, J.frame_eq, J.const, J.const]; exact h A B (On.mono x (Set.compl_subset_compl.2 J.subset.1)) (On.mono y (Set.compl_subset_compl.2 J.subset.1))⟩
  regular := by
    have e {K : Lin} [Tensor K] [ValuedField K] (X : Frames K n) rel : X.mix rel ⊤ ⊥ = X.frame := funext fun _ => by simp [mix]
    have := J.isRegular (Class.top _) (Class.bot _) ((e X _).symm ▸ p.regular)
    rwa [show u ⊤ = ⊤ by simp, show u ⊥ = ⊥ by simp, e] at this
  short k l := by
    have path := (isPath_append.1 ((List.take_append_drop (k + 1) (p.stop :: p.path)).symm ▸ p.isPath.off J.off)).1
    have w := j.on (Arm.const_spaces path) (On.compl (on_spaces _) path.disjoint)
    obtain ⟨M, mem, z, far⟩ := F.exists_tuple (ι := Unit) (J.countable.union (countable_sitesOf (p.stop :: p.path))) (w := 1) fun _ _ => one_pos
    simpa only [map_diagonals J.const, J.const] using! J.isRegular (on_diagonals w fun A a => (p.on_links (M := M) ⟨mem (), by simp [z], sites_unit M ▸ far⟩ J.off).2.2 1 A
      (List.mem_of_mem_take (((Arm.mk p.stop p.path () ()).take_eq_edges_and_drop_on_sites M 1 (l.trans ((le_max_left ..).trans p.long.le))).1 ▸ a))) w (p.short k l)

theorem one {N : Lin} {y : Cyc N F} {Y : I → K.Sub Unit} (h : J.path.One 𝒰 e big y (u <| Y ·) x) (valid : ∀ i, (y.at' (Y i)).Valid V) (c : V.Countable) (d : Disjoint U' V) :
    p.One 𝒰 e big y Y x := h.mono <| by
  obtain ⟨i⟩ := 𝒰.neBot.nonempty
  filter_upwards [eventually_wide 1 (J.countable.union (countable_sitesOf (p.stop :: p.path))), eventually_root y (valid i).fits c] with M k root g x ⟨a, b, s, t, z⟩
  obtain ⟨o₁, o₂, o⟩ := p.on_links k J.off
  have w := Class.inf _ o₁ (Class.inf _ o₂ (On.compl (Cyc.on_space (j := j) y.mem) (d.mono_right (valid i).sites)))
  refine ⟨a, b, (J.tends_iff (fun _ => w) fun _ => Class.bot _).1 ?_, (J.tends_iff (fun i => Class.sup _ (Class.inf _ w (On.compl
    (((valid i).term (j := j)).on_null (root.translate g⁻¹)) (d.union_right (k.off.mono_left le_sup_left)))) (on_diagonals w (o 1))) fun _ => w).1 ?_, z⟩
  · convert s using 3 <;> simp [J.const]
  · convert t using 3 <;> simp [J.const, map_diagonals J.const, Cyc.Term.null, Cyc.Term.top, Cyc.term]

end Path.Joined

theorem Box.isBox {X : Bool → Frames K n} (R : Box X) : IsBox (A := (X · |>.Y.nets)) (d := (X · |>.dim)) (X · |>.rep) R.rep := fun _ _ _ m => by
  ext v z; exact (R.act_pure m v z.1 z.2).trans (boxMap_apply ..).symm

theorem Box.nonempty_of_plain {X : Bool → Frames K n} (h : ∀ c, IsPlain (X c).sites (X c).cut.parts (X c).rep) (apart : Disjoint (X true).sites (X false).sites) : Nonempty (Box X) :=
  let ⟨ρ, k⟩ := exists_box (d := (X · |>.dim)) h apart; ⟨ρ, k.adic h, fun m v p q => congr($(k m) v (p, q)).trans (boxMap_apply ..)⟩

theorem Box.two_of_joined {X : Bool → Frames K n} {U U' : Bool → _} {p : ∀ c, (X c).Path (U c) j} {O : ∀ c, (X c).Other K'} (J : ∀ c, (p c).Joined (O c) u j' (U' c))
    {R' : Box (O · |>.frames)} (R : Box X) (apart : Disjoint (U' true ∪ (p true).sites) (U' false ∪ (p false).sites))
    (h : R'.Two 𝒰 e big (J true).path (J false).path x) : R.Two 𝒰 e big (p true) (p false) x := h.mono <| by
  obtain ⟨ρ, isBox⟩ := exists_box (d := (X · |>.dim)) (J · |>.plain.1) (apart.mono le_sup_left le_sup_left)
  have image : IsBox (A := (X · |>.Y.nets)) (d := (X · |>.dim)) (X · |>.rep.map u.toHom) (R.rep.map u.toHom) := fun _ _ _ m =>
    (congrArg u.onMap (R.isBox m)).trans (by simp [boxMap])
  obtain ⟨⟨f⟩, ⟨f'⟩⟩ := And.intro (image.nonempty_extends isBox (J · |>.old)) (R'.isBox.nonempty_extends isBox (J · |>.new))
  have tends {Q Q' x} (h : R'.Tends (𝒰 : Filter I) Q' x) (s : ρ.Stable Q') (e : ∀ a, u ((Q : ∀ _, K.Sub _) a) = Q' a) : R.Tends (𝒰 : Filter I) Q x := by
    obtain rfl := funext e
    exact ⟨_, (Piece.tends_map (J true).scales R.adic (image.adic (J · |>.plain.2)) fun _ : I => Rep.stable_map_iff.1 (f.stable s)).1
      (f'.tends f _ (isBox.adic (J · |>.plain.1)) (Scheme.isLong_number (O · |>.cut)) (Scheme.isLong_number (X · |>.cut)) (fun _ => s) h.2)⟩
  have ev c := eventually_wide (big := big) (F := F) 1 (((J true).countable.union (J false).countable).union (countable_sitesOf ((p c).stop :: (p c).path)))
  filter_upwards [ev true, ev false] with M k k' g x ⟨a, b, s, t, z⟩
  obtain ⟨⟨o₁, o₂, o⟩, o₃, -, o'⟩ := And.intro ((J true).path.on_links k ((J true).off.union_left (apart.symm.mono le_sup_left le_sup_right)))
    ((J false).path.on_links k' ((apart.mono le_sup_left le_sup_right).union_left (J false).off))
  have w := Class.inf _ (Class.inf _ o₁ o₂) o₃
  have far (c) : Disjoint (U' !c) ((O c).sites ∪ (p c).stop.sites) :=
    .mono le_sup_left (Set.union_subset_union (J c).subset.2 le_sup_left) (show Disjoint (U' (!c) ∪ (p !c).sites) (U' c ∪ (p c).sites) from c.rec apart apart.symm)
  have frame (c a) : On (U' !c)ᶜ ((O c).frames.frame a) := On.compl (On.inl (on_frame _)) (far c)
  have rel (c a) := On.compl ((J c).path.lies a) (far c)
  have st (c) : (J c).rep.Stable (O c).frames.frame := funext (J c).frame_eq ▸ (J c).stable_frame
  have all {W} := isBox.stable (J · |>.plain.1) (st _) (st _) (frame true) (frame false) (W := W)
  refine ⟨a, b, tends s (all w) fun _ => ?_, tends t ((all (on_diagonals w (List.forall_mem_append.2 ⟨o 1, o' g⟩))).sup
    ((isBox.stable (J · |>.plain.1) (J _).stable (st _) (rel true) (frame false) w).sup (isBox.stable (J · |>.plain.1) (st _) (J _).stable (frame true) (rel false) w))) fun _ => ?_, z⟩
  all_goals simp only [(J _).frame_eq]; simp [box, (J true).const, map_diagonals (J true).const]

end Frames

end

end SteinbergForms.Lifting.Field
