import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FrameAvoidance
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle Filter Topology
open RankTwoForms (ValuedField)
open RankTwoForms.ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [NeZero n] {U V R : Set Site} {I : Type} {x big : ℝ} {l : Filter I} (π : Equiv.Perm Site)

theorem exists_away (u : U.Countable) (v : V.Countable) (d : Disjoint U V) :
    ∃ π : Equiv.Perm Site, {s | π s ≠ s}.Countable ∧ (∀ s ∈ V, π s = s) ∧ Disjoint U (π '' U) := by
  classical
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint v u u d
  let R := ⋃ k : ℤ, (g ^ k) ⁻¹' U
  have h (s) : g s ∈ R ↔ s ∈ R := by
    simp only [R, Set.mem_iUnion, Set.mem_preimage, ← Equiv.Perm.mul_apply, ← zpow_add_one]; exact ((Equiv.addRight 1).surjective.exists (p := fun k : ℤ => (g ^ k) s ∈ U)).symm
  have e (s) : Equiv.Perm.ofSubtype (g.subtypePerm h) s = if s ∈ R then g s else s := by
    split_ifs with m; exacts [Equiv.Perm.ofSubtype_subtypePerm_of_mem h m, Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h m]
  refine ⟨.ofSubtype (g.subtypePerm h), .mono (s₂ := R) (fun s => by simp +contextual [e]) (Set.countable_iUnion fun _ => u.preimage (Equiv.injective _)),
    fun s m => by simp [e, fix s m], ?_⟩
  rwa [Set.image_congr (s := U) fun s m => (e s).trans (ite_eq_left (Set.mem_iUnion_of_mem 0 m))]

section
variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {A : Nets κ n} {S : ι → A.Parts} {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] {R R' : Lifting.Rep K A.degrees σ}
  {X : ∀ a, K.Sub (σ a)}

theorem _root_.SteinbergForms.Lifting.Rep.IsAdic.moved (r : R.IsAdic S) : (R.map (perm π).toHom).IsAdic S :=
  ⟨⟨fun i => (r.small i).imp fun δ => .imp_right fun h a M => by
    simpa only [move_act, move_twist, move_move_inv] using (move π).mono (h a (move π⁻¹ M))⟩, fun m => by
      simpa only [move_act, move_ball] using (move_le_ball (g := π)).2 (r.integral m)⟩

theorem stable_moved : (R.map (perm π).toHom).Stable (perm π <| X ·) ↔ R.Stable X := by
  simp only [Rep.stable_iff]
  refine and_congr (forall₄_congr fun _ _ _ _ => ?_) (forall_congr' fun _ => ?_) <;> exact .trans (by simp [-Emb.le_iff]) (perm π).le_iff

theorem len_act_moved {α β : Type} [Finite α] [Finite β] {f : K.Map α β} (h : f.act (ball 0) ≤ ball 0) (X) {θ} (p : 0 < θ) :
    len (((perm π).onMap f).act (lat (perm π X))) (ball θ) = len (f.act (lat X)) (ball θ) := by
  have k {f : K.Map α β} (h : f.act (ball 0) ≤ ball 0) X : f.act (lat X) = (lat (f.graph ⊓ Lin.Sub.comap .fst X)).map .snd := by
    ext y
    rw [Lin.Map.act, Lin.Map.mem_image, Lin.Sub.mem_map_snd]
    refine exists_congr fun x => ?_
    have := @h (sub.onMap f x)
    simp [-ball_prod, lat, ← ball_prod, Lin.Sub.Rel, Lin.Map.mem_graph, Lin.Map.act] at this ⊢; grind
  rw [k h, k (by simpa only [move_act, move_ball] using (move π).mono h)]
  simpa only [RankTwoForms.ValuedField.test, Hom.map_inf, Hom.map_comap, Hom.map_graph, div_left_inj' p.ne'] using test_perm .snd (f.graph ⊓ X.comap .fst) θ π

theorem piece_moved (r : R.IsAdic S) (s : R.Stable X) : letI M : Piece K S := ⟨r.moved π, (stable_moved π).2 s⟩
    (∀ W, M.defect W = Piece.defect ⟨r, s⟩ W) ∧ ∀ {ν W} (Φ : Nets.Functional S ν W), M.number Φ = Piece.number ⟨r, s⟩ Φ := by
  have e : ∀ᶠ θ in atTop, A.degrees.depthRanks (R.map (perm π).toHom).act (perm π <| X ·) θ = A.degrees.depthRanks R.act X θ := (eventually_gt_atTop 0).mono fun θ p =>
    funext fun m => by
      rw [Degrees.depthRanks, ← hom_sigma (perm π).toHom]
      refine .trans ?_ (len_act_moved π (blockMap_integral (f := fun i j => R.act (m.src i) (m.tgt j) (m.entry i j)) fun i j => r.integral (m.mem i j)) _ p)
      congr 2; simp [blockMap]
  have t := (r.moved π).lattice ((stable_moved π).2 s)
  refine ⟨fun W => tendsto_nhds_unique_of_eventuallyEq (t.tends.defect W) ((r.lattice s).tends.defect W) ?_, fun _ => limsup_congr (e.mono fun θ e => by dsimp only at e ⊢; rw [e])⟩
  filter_upwards [e, eventually_ge_atTop 0] with θ e p
  simp only [← Nets.defectOf_ranks, (r.lattice s).ranks_cut p, t.ranks_cut p, e]
end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {j : PartialFieldEmb F.const K} {𝒰 : Ultrafilter I} {e : G → ℝ}

namespace Frames
variable {X : Frames K n}

variable (X) in
abbrev moved : Frames K n := { X with
  rep := X.rep.map (perm π).toHom, adic := X.adic.moved π, sites := π '' X.sites, countable := X.countable.image _, lies m := by simpa using On.image (X.lies m) π }

theorem frame_moved (a) : (X.moved π).frame a = perm π (X.frame a) := by simp [frame]

theorem mix_moved (rel A B) : (X.moved π).mix (perm π <| rel ·) (perm π A) (perm π B) = (perm π <| X.mix rel A B ·) := funext fun _ => by
  rw [mix, frame_moved]; simp [mix]

theorem tends_moved {Q : I → ∀ a, K.Sub (Fin (X.dim a))} : (X.moved π).Tends l (perm π <| Q · ·) x → X.Tends l Q x
  | ⟨s, a, b⟩ => have t i := (stable_moved π).1 (s i)
    ⟨t, fun W => (a W).congr fun i => (piece_moved π X.adic (t i)).1 W, b.congr fun i => (piece_moved π X.adic (t i)).2 _⟩

theorem IsRegular.moved {Q} : X.IsRegular Q → (X.moved π).IsRegular (perm π <| Q ·) | ⟨s, h⟩ => ⟨_, fun W => ((piece_moved π X.adic s).1 W).trans (h W)⟩

namespace Path
variable (p : X.Path U j) {π} (fix : ∀ s ∈ p.sites, π s = s)
include fix

theorem off_moved (d : Disjoint V p.sites) : Disjoint (π '' V) p.sites := by rwa [← Set.image_id p.sites, ← Set.image_congr (g := id) fix, Set.disjoint_image_iff π.injective]

theorem ranks_moved {K' : Lin} [Tensor K'] (j' : PartialFieldEmb F.const K') {ι : Type} [Fintype ι] {X Y : K'.Sub ι} :
    letI Q (U : Set Site) (X Y : K'.Sub ι) := ∃ (T : Stop Ω G P Unit) (v c : ℝ), T.IsSlim F v ∧ T.sites ⊆ U ∧ ∀ A B : K'.Sub Unit, On Uᶜ A → On Uᶜ B →
      rk (X ⊓ A.pow _ ⊔ Y ⊓ B.pow _) = c * rk (j' T.space ⊓ A ⊔ j' (T.edgeDiagonal p.stop.toTuple id 1) ⊓ B)
    Q U X Y → Q (π '' U) (perm π X) (perm π Y) := by
  rintro ⟨T, v, c, s, l, h⟩
  refine ⟨⟨T.toTuple.move π, T.cell⟩, v, c, { s with mem i := F.move_mem (s.mem i) π }, Set.iUnion_subset fun i => Set.image_mono ((T.subset_sites i).trans l), fun A B a b => ?_⟩
  have back {A : K'.Sub Unit} (o : On (π '' U)ᶜ A) : On Uᶜ (perm π⁻¹ A) := by simpa [Set.image_compl_eq π.symm.bijective] using On.image o π⁻¹
  have stop s z := fix s (.inl z)
  have slim : p.stop.IsSlim F p.size := p.isPath.1
  have : (p.stop.frame ()).move π = p.stop.frame () := Frame.move_eq_self _ fun s z => stop s (p.stop.subset_sites () z)
  have e : Stop.edgeDiagonal ⟨T.toTuple.move π, T.cell⟩ p.stop.toTuple id 1 = perm π (T.edgeDiagonal p.stop.toTuple id 1) := by
    simp [Stop.edgeDiagonal, On.fixed p.stop.on_space stop, ← Frame.D_move, this, Tuple.move_space]
  rw [e, Tuple.move_space, j'.map_perm _ (T.const_space s.mem), j'.map_perm _ (Stop.const_starRelations (T := T) (M := p.stop.toTuple) (π := id) (g := 1) s.mem slim.mem (p.isPath.disjoint.mono l Set.subset_union_left) (s.fits s) (s.fits slim))]
  have := h _ _ (back a) (back b)
  rw [← (perm π).rk_eq, ← (perm π).rk_eq (j' _ ⊓ _ ⊔ _)] at this
  simpa [-Emb.rk_eq] using this

abbrev moved : (X.moved π).Path (π '' U) j where
  __ := p
  rel a := perm π (p.rel a)
  countable := p.countable.image _
  nonempty := p.nonempty.image _
  subset := Set.image_mono p.subset
  isPath := p.isPath.off (p.off_moved fix p.isPath.disjoint)
  lies a := by simpa [Set.image_union, Set.image_congr (s := p.stop.sites) fun s z => fix s (.inl z)] using On.image (p.lies a) π
  le a := by
    rw [frame_moved]
    simpa [On.fixed (j.on (p.stop.const_space p.isPath.1.mem) p.stop.on_space) fun s z => fix s (.inl z)] using (perm π).mono (p.le a)
  ranks a := by simpa only [mix, frame_moved] using p.ranks_moved fix j (p.ranks a)
  regular := funext (frame_moved (X := X) π) ▸ p.regular.moved π
  short k l := by
    have path : IsPath F p.size p.sitesᶜ (p.stop :: p.path.take k) :=
      (isPath_append.1 ((List.take_append_drop (k + 1) (p.stop :: p.path)).symm.subst (motive := IsPath F p.size p.sitesᶜ) (p.isPath.off disjoint_compl_left))).1
    have sub := Set.disjoint_compl_left_iff_subset.1 path.disjoint
    have w := j.on (Arm.const_spaces path) (On.mono (on_spaces _) sub)
    obtain ⟨M, mem, z, far⟩ := F.exists_tuple (ι := Unit) (countable_sitesOf (p.stop :: p.path)) (w := 1) fun _ _ => one_pos
    have o A (a : A ∈ edges p.stop (p.path.take k)) : On p.sites (j A) := j.on (Arm.const_starRelations (a := .mk p.stop p.path () ()) (M := M) (g := 1) (p.isPath.off far.symm) mem (by simp [z]) A
      (List.mem_of_mem_take (((Arm.mk p.stop p.path () ()).take_eq_edges_and_drop_on_sites M 1 (l.trans ((le_max_left ..).trans p.long.le))).1 ▸ a))) (On.mono (on_edges a) sub)
    have := (p.short k l).moved π
    rwa [← mix_moved, On.fixed (on_diagonals w o) fix, On.fixed w fix] at this

theorem one_moved (c : {s | π s ≠ s}.Countable) {N : Lin} {y : Cyc N F} {Y : I → K.Sub Unit} (valid : ∀ i, (y.at' (Y i)).Valid V) (keep : ∀ s ∈ V, π s = s) (v : V.Countable) :
    (p.moved fix).One 𝒰 e big y Y x → p.One 𝒰 e big y Y x := by
  rintro ⟨f, R, r, h, rest⟩
  refine ⟨f, R ∪ V ∪ (_ ∪ p.sites), (r.union v).union (c.union (countable_sitesOf _)), fun M g m => ?_, rest⟩
  obtain ⟨a, b, ha, hb, e⟩ := h M g ⟨m.mem, m.le, m.off.mono_left (by grind)⟩
  obtain ⟨s, t, links⟩ := p.on_links (M := M) ⟨m.mem, (le_of_max_le_left <| m.le ·), m.off.mono_left le_sup_right⟩ (Set.disjoint_right.2 fun s m z => z (fix s m))
  have sub : V ∪ (M.frame ()).sites ⊆ {s | π s ≠ s}ᶜ := by have := m.off; grind
  have still {A : K.Sub Unit} (o : On {s | π s ≠ s}ᶜ A) : perm π A = A := On.fixed o fun _ => not_not.1
  have w := Class.inf _ s (Class.inf _ t (On.mono (Cyc.on_space (j := j) y.mem) (((valid (𝒰.nonempty_of_mem univ_mem).some).sites.trans le_sup_left).trans sub)))
  have key {A B : I → K.Sub Unit} {x} (a : ∀ i, On {s | π s ≠ s}ᶜ (A i)) (b : ∀ i, On {s | π s ≠ s}ᶜ (B i))
      (h : (X.moved π).Tends 𝒰 (fun i => (X.moved π).mix (perm π <| p.rel ·) (A i) (B i)) x) : X.Tends 𝒰 (fun i => X.mix p.rel (A i) (B i)) x :=
    tends_moved π (by convert h using 2 with i; exact (mix_moved π ..).symm.trans (by rw [still (a i), still (b i)]))
  refine ⟨a, b, key (fun _ => w) (fun _ => Class.bot _) ha, key (fun i => ?_) (fun _ => w) hb, e⟩
  exact Class.sup _ (Class.inf _ w (On.mono ((valid i).term.on_null (.translate ⟨m.mem, (valid i).fits.of_width_le (F.subset m.mem) fun k =>
    ((le_abs_self _).trans (norm_le_pi_norm y.frame.width k)).trans (le_of_max_le_right (le_of_max_le_right (m.le k))), m.off.mono_left (by grind)⟩ _)) sub)) (on_diagonals w (links 1))

end Path
end Frames
end SteinbergForms.Lifting.Field
