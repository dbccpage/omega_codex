import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.OddSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.WeakModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.LargerField

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Filter Topology Set
open GaussianFoundations.TestsBoundedBy (even odd spare even_or_odd)
open Grand.Variety (ev od)
open scoped Cardinal

local notation "𝔊" => Laurent.Sym

variable {K L C : Type} [OpField K] [OpField L] [OpField C] {S R T : Set Site} {g h : 𝔊} {κ : Cardinal.{0}}

theorem exists_far (s : S.Countable) (t : T.Countable) : ∃ k : 𝔊, Disjoint T (k '' S) := by
  obtain ⟨j, far⟩ := QuaternionForms.exists_sites_embedding t
  obtain ⟨k, e⟩ := Site.exists_extend s (f := fun s => j (0, s)) fun _ _ _ _ e => by simpa using e
  exact ⟨k, Set.disjoint_right.2 <| by rintro _ ⟨s, m, rfl⟩; exact e s m ▸ far _⟩

theorem exists_aside (s : S.Countable) (g : 𝔊) : ∃ k f : 𝔊, Disjoint S (k '' S) ∧ (∀ s ∈ S, f s = g s) ∧ ∀ s ∈ k '' S, f s = s :=
  let ⟨k, far⟩ := exists_far s (s.union (s.image g))
  let ⟨f, e⟩ := exists_patch (g := g) (k := 1) s (s.image k) (far.mono_left subset_union_left) (by simpa using far.mono_left subset_union_right)
  ⟨k, f, far.mono_left subset_union_left, e⟩

theorem exists_room (s : S.Countable) : ∃ T, T.Countable ∧ S ⊆ T ∧ (T \ S).Infinite :=
  let ⟨j, far⟩ := QuaternionForms.exists_sites_embedding s
  ⟨S ∪ range fun n => j (n, Classical.arbitrary _), s.union (countable_range _), subset_union_left,
    infinite_of_injective_forall_mem (f := fun n : ℕ => j (n, Classical.arbitrary _)) (fun _ _ e => by simpa using e) fun n => ⟨.inr ⟨n, rfl⟩, far _⟩⟩

theorem exists_ev {u : K} (l : Lies (range even) u) : ∃ c, ev c = u := by
  obtain ⟨S, sub, s, l⟩ := l.exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend (s.preimage even.injective) even.injective.injOn
  refine ⟨g⁻¹ • u, (QuaternionForms.move_eq (g := g) _ (l.image g⁻¹) ?_).trans (smul_inv_smul ..)⟩
  rintro _ ⟨t, m, rfl⟩
  obtain ⟨t, rfl⟩ := sub m
  rw [← e t m]; simpa using e t m

theorem exists_uses (x : K) : ∃ S : Set Site, S.Countable ∧ Lies (range odd ∪ even '' S) x :=
  let ⟨T, _, t, l⟩ := (Nominal.lies x).exists_countable
  ⟨_, t.preimage even.injective, l.mono fun s m => by obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := even_or_odd s; exacts [.inr ⟨s, m, rfl⟩, .inl ⟨s, rfl⟩]⟩

theorem copy_smul (C : Summit.Near.Copy K) (g : 𝔊) (x : K) : C.T (spare g • x) = spare g • C.T x := by
  obtain ⟨S, s, l⟩ := exists_uses x
  obtain ⟨k, f, -, a, b⟩ := exists_aside s g
  obtain ⟨T, -, t, both⟩ := (Nominal.lies (x, spare k • x)).exists_countable
  obtain ⟨u, unit, off, e⟩ := OpField.swaps (spare k) (T ∩ range odd) (fun _ => x) (t.mono inter_subset_left) (by rintro _ ⟨-, s, rfl⟩; simp)
  obtain ⟨p, fix, on⟩ := exists_within u t (subset_union_left (t := range even)) <| by
    obtain ⟨U, -, -, i⟩ := exists_room (t.preimage even.injective)
    exact (i.image even.injective.injOn).mono (by rintro _ ⟨s, m, rfl⟩; exact ⟨.inr ⟨s, rfl⟩, m.2⟩)
  obtain ⟨c, eq⟩ := exists_ev ((on.inter (off.image p)).mono <| by
    rintro _ ⟨m | m, s, n, rfl⟩; swap; exact m
    have e := p.injective (fix _ m)
    exact (even_or_odd _).resolve_right fun o => n (e ▸ ⟨m, o⟩))
  obtain ⟨q, q'⟩ := Prod.ext_iff.1 (both.fixed fix)
  replace e : ev c * x = spare k • x * ev c := by simpa only [smul_mul', ← eq, show p • x = x from q, show p • spare k • x = spare k • x from q'] using congrArg (p • ·) (e 0)
  have move {K : Type} [OpField K] (c : K) : spare f • ev c = ev (f • c) := (QuaternionForms.move_smul _ (by simp) c).symm
  have y := congrArg (fun z => C.T (spare f • z)) e
  have z := congrArg (fun z => spare f • C.T z) e
  simp only [smul_mul', map_mul, move, C.const, map_smul, uses_of_lies (lies_spare l k) f b, uses_of_lies (C.lies (lies_spare l k)) f b] at y z
  rw [← (uses_of_lies l).congr a, ← (uses_of_lies (C.lies l)).congr a]
  refine IsUnit.mul_left_cancel ?_ (y.trans z.symm)
  rw [← map_smul, ← C.const, ← move, eq]
  exact ((unit.map (MulSemiringAction.toRingHom 𝔊 K p)).map (MulSemiringAction.toRingHom 𝔊 K (spare f))).map _

variable (κ) in
def Swaps (j : C →ₒ K) : Prop := ∀ (g : 𝔊) ⦃R S : Set Site⦄ ⦃N : Type⦄ (x : N → K), #N ≤ κ → R.Countable → S.Countable → (∀ n, Lies S (x n)) → (∀ s ∈ R, g s = s) →
  ∃ u : C, IsUnit u ∧ Lies Rᶜ u ∧ ∀ n, j u * x n = g • x n * j u

theorem Swaps.extend (h : Swaps κ (.id C)) {j : C →ₒ K} (serves : ∀ (g : 𝔊) (x : K), ∃ u : C, IsUnit u ∧ j u * x = g • x * j u) : Swaps κ j := by
  intro g R S N x card r s l fix
  have few := r.union s
  obtain ⟨k, f, far, a, b⟩ := exists_aside few g
  obtain ⟨T, t, sub, room⟩ := exists_room (few.union (few.image k))
  replace l (n) := (l n).mono (subset_union_right (s := R))
  have each (n) : ∃ u : C, IsUnit u ∧ Lies T u ∧ j u * x n = k • x n * j u := by
    obtain ⟨u, unit, e⟩ := serves k (x n)
    obtain ⟨p, q, on⟩ := exists_within u (few.union (few.image k)) sub room
    refine ⟨p • u, unit.map (MulSemiringAction.toRingHom 𝔊 C p), on, ?_⟩
    simpa only [smul_mul', map_smul, (l n).fixed fun s m => q s (.inl m), ((l n).image k).fixed fun s m => q s (.inr m)] using congrArg (p • ·) e
  choose v unit on e using each
  obtain ⟨u, i, off, key⟩ := h f v card (r.union (few.image k)) t on fun s m => m.elim (fun m => (a s (.inl m)).trans (fix s m)) (b s)
  refine ⟨u, i, off.mono (by simp), fun n => (((unit n).map (MulSemiringAction.toRingHom 𝔊 C f)).map j).mul_left_cancel ?_⟩
  have c := ((j.lies_iff.2 off).apart ((l n).image k) (disjoint_compl_left.mono_right subset_union_right)).commute
  have y : j u * j (v n) = j (f • v n) * j u := by rw [← map_mul, ← map_mul]; exact congrArg j (key n)
  have z := congrArg (f • ·) (e n)
  simp only [smul_mul', ← map_smul, ((l n).image k).fixed b, (l n).congr a] at z
  change j (f • v n) * _ = j (f • v n) * _
  rw [← mul_assoc, ← y, mul_assoc, e, ← mul_assoc, c.eq, mul_assoc, y, ← mul_assoc, ← z, mul_assoc]

variable {I : Type} [Countable I] (𝒰 : Ultrafilter I)

theorem Swaps.diag {j : C →ₒ K} (h : Swaps κ j) (big : ℵ₀ ≤ κ) : Swaps κ ((UltraPower.diag 𝒰).comp j) := by
  intro g R S N x card r s l fix
  obtain ⟨T, t, sub, room⟩ := exists_room s
  have each (n) : ∃ a : I → K, Lies T a ∧ UltraPower.mk 𝒰 a = x n := by
    obtain ⟨a, e⟩ := UltraPower.mk_surjective 𝒰 (x n)
    obtain ⟨p, q, on⟩ := exists_within a s sub room
    exact ⟨_, on, by rw [← (l n).fixed q, ← e]; exact (UltraPower.smul_mk ..).symm⟩
  choose a on e using each
  obtain ⟨u, i, off, key⟩ := h g (fun p : N × I => a p.1 p.2) (by simpa using Cardinal.mul_le_of_le big card (Cardinal.mk_le_aleph0.trans big)) r t (fun p => (on p.1).apply p.2) fix
  refine ⟨u, i, off, fun n => ?_⟩
  have := congrArg (UltraPower.mk 𝒰) (show (fun _ => j u) * a n = g • a n * fun _ => j u from funext fun i => key (n, i))
  rw [map_mul, map_mul] at this
  rw [← e]; exact this.trans (congrArg (· * _) (UltraPower.smul_mk ..).symm)

theorem Swaps.ultra (h : Swaps κ (.id C)) (big : ℵ₀ ≤ κ) : Swaps κ (.id (UltraPower C 𝒰)) := fun g _ _ _ x card r s l fix =>
  let ⟨_, i, off, e⟩ := h.diag 𝒰 big g x card r s l fix; ⟨_, i.map (UltraPower.diag 𝒰), (UltraPower.diag 𝒰).lies_iff.2 off, e⟩

variable {B : Ground}

variable (B κ) in
def IsRoomy : Prop := ℵ₀ ≤ κ ∧ ∃ (C : Type) (_ : OpField C) (j : C →ₒ B.E), (∀ x, j x ∈ B.consts) ∧ Swaps κ j

theorem IsRoomy.hasExchanges : IsRoomy κ B → HasExchanges B := by
  rintro ⟨big, C, _, j, mem, h⟩ g R x r few fix
  have := few.to_subtype
  obtain ⟨S, -, s, l⟩ := (Nominal.lies (Subtype.val : x → B.E)).exists_countable
  obtain ⟨u, i, off, e⟩ := h g (Subtype.val : x → B.E) (Cardinal.mk_le_aleph0.trans big) r s l.apply fix
  exact ⟨(i.map (j.toRingHom.codRestrict B.consts mem)).unit, j.lies_iff.2 off, fun y m => e ⟨y, m⟩⟩

theorem IsRoomy.exists_exchange {N : Type} (x : N → UltraPower B.E 𝒰) (card : #N ≤ κ) (s : S.Countable) (l : ∀ n, Lies S (x n)) : IsRoomy κ B →
    ∃ E : Exchange B, Disjoint S E.U ∧ (∀ t ∈ S \ B.rows, E.g t = t) ∧ ∀ n, letI v := UltraPower.mk 𝒰 fun _ : I => E.v.1.1; x n * v = v * E.g • x n := by
  rintro ⟨big, C, _, j, mem, h⟩
  have rows := B.countable.mono subset_union_left
  have all : (S ∪ B.sites).Countable := s.union B.countable
  have rest := all.mono (sdiff_subset (t := B.rows))
  obtain ⟨k, far⟩ := exists_far rows all
  obtain ⟨g, a, b⟩ := exists_patch (g := 1) (k := k) rest rows disjoint_sdiff_left (by simpa using far.mono_left sdiff_subset)
  obtain ⟨u, i, off, e⟩ := h.diag 𝒰 big g⁻¹ (g • x ·) card rest (s.image g) (fun n => (l n).image g) fun t m => Equiv.Perm.inv_eq_iff_eq.2 (a t m).symm
  obtain ⟨T, sub, t, on⟩ := off.exists_countable
  have d : Disjoint (S ∪ B.sites) (k '' B.rows ∪ T \ B.rows) := far.union_right (Set.disjoint_right.2 fun _ m n => sub m.1 ⟨n, m.2⟩)
  refine ⟨⟨g, _, (rows.image k).union (t.mono sdiff_subset), d.mono_left subset_union_right, (image_congr b).le.trans subset_union_left,
    (i.map (j.toRingHom.codRestrict B.consts mem)).unit, j.lies_iff.2 (on.mono fun t m => (em _).imp_right fun n => .inr ⟨m, n⟩)⟩, d.mono_left subset_union_left,
    fun t m => a t ⟨.inl m.1, m.2⟩, fun n => ?_⟩
  have := (e n).symm
  rwa [inv_smul_smul] at this

theorem smul_eq_move (g : 𝔊) (x : K) : g • x = QuaternionForms.move g.toEmbedding x := (QuaternionForms.move_eq _ (Nominal.lies x) fun _ _ => rfl).symm

theorem oddRelocation_mul_eq_mul_od {x w : K} (l : Lies (range odd ∪ even '' S) x) (k : Lies (range odd ∪ even '' (R ∪ T)) w) (sub : R ⊆ S) (d : Disjoint S T) (into : g '' R ⊆ T)
    (fix : ∀ t ∈ S \ R, g t = t) (keep : ∀ t ∈ R, h t = t) (e : x * w = w * spare g • x) :
    oddSiteHom Rᶜ (spare h • x) * conjugateOddSiteHom R g w = conjugateOddSiteHom R g w * od (spare h • x) := by
  have mem (t) : h t ∈ R ↔ t ∈ R := ⟨fun m => h.injective (keep _ m) ▸ m, fun m => (keep t m).symm ▸ m⟩
  have out (t) (m : t ∈ R) : g t ∉ S := Set.disjoint_right.1 d (into ⟨t, m, rfl⟩)
  have := congrArg (conjugateOddSiteHom (h '' S) (g * h⁻¹)) e
  rw [map_mul, map_mul] at this
  have same : conjugateOddSiteHom (h '' S) (g * h⁻¹) w = conjugateOddSiteHom R g w := by
    simp only [buryAt_apply, smul_eq_move, QuaternionForms.moveHom_apply, move_move]
    refine move_congr k ?_
    rintro _ (⟨t, rfl⟩ | ⟨t, m, rfl⟩); simp [-map_mul, -map_inv]
    obtain ⟨t, rfl⟩ := g.surjective t
    by_cases r : t ∈ R
    · have := keep t r; have := (mem_image_of_mem h (sub r)); simp_all [-map_mul, -map_inv, oddSiteEmbedding_even]
    have n : t ∉ S := fun n => (fix t ⟨n, r⟩ ▸ m : t ∈ R ∪ T).elim r (Set.disjoint_left.1 d n)
    simp [-map_mul, -map_inv, oddSiteEmbedding_even, r, n]
  rw [same] at this
  refine .trans (congrArg (· * _) ?_) (this.trans (congrArg _ ?_)) <;> simp only [od, buryAt_apply, smul_eq_move, QuaternionForms.moveHom_apply, move_move] <;> refine move_congr l ?_ <;>
    rintro _ (⟨t, rfl⟩ | ⟨t, m, rfl⟩)
  · simp [-map_mul, -map_inv]
  · by_cases r : t ∈ R
    · obtain ⟨t, rfl⟩ := g.surjective t
      have n : t ∉ S := fun n => (em (t ∈ R)).elim (fun p => out t p m) fun p => p (fix t ⟨n, p⟩ ▸ r)
      simp [-map_mul, -map_inv, oddSiteEmbedding_even, r, n, keep _ r]
    simp [-map_mul, -map_inv, oddSiteEmbedding_even, mem, r, m, g.symm_apply_eq.2 (fix t ⟨m, r⟩).symm]
  · simp [-map_mul, -map_inv]
  simp [-map_mul, -map_inv, oddSiteEmbedding_even, m]

theorem exists_twin {𝒰 : Ultrafilter I} (c : B.Cell 𝒰) (C : ∀ m, Summit.Near.Copy (Op (c.Λ m).L)) :
    ∃ (c' : B.Cell 𝒰) (W : Twin c c') (j : ∀ m, (C m).L →ₒ Op (c'.Λ m).L), ∀ m x, W.T m x = j m ((C m).T x) := by
  let Λ (m) : Values := ⟨Laurent.lin (C m).L⟩
  let j (m) : (C m).L →ₒ Op (Λ m).L := Laurent.toOp _
  have smul (m) (g : 𝔊) (x) : j m ((C m).T (spare g • x)) = spare g • j m ((C m).T x) := by rw [copy_smul, map_smul]
  refine ⟨c.change (Λ := Λ) (T := fun m => ((j m).toRingHom.comp (C m).T).comp (oddSiteHom ∅)) fun m =>
    ⟨fun g x => (congrArg (fun y => j m ((C m).T y)) (oddRelocation_smul (by simp) x)).trans (smul ..), fun {x} l => ?_⟩, ⟨fun m => (j m).toRingHom.comp (C m).T, smul, fun _ _ => rfl⟩, j, fun _ _ => rfl⟩
  change Lies _ (j m ((C m).T (QuaternionForms.move _ x)))
  rw [QuaternionForms.move_eq_self _ l (by simp [oddSiteEmbedding_even])]
  obtain ⟨x, rfl⟩ := exists_ev l
  exact (j m).lies_iff.2 ((C m).const x ▸ Grand.Variety.lies_ev _)

end FormsAsCovers.Summit.Prime.Lift
