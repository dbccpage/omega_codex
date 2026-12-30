import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.DestabilisingCell
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.LocalRing
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Set
open GaussianFoundations.TestsBoundedBy (even odd spare halves even_or_odd)

local notation "𝔊" => Laurent.Sym

variable {K L α : Type} [OpField K] [OpField L] [MulAction 𝔊 α] {S R T : Set Site} {x : K} {g k : 𝔊}

theorem exists_patch (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (e : Disjoint (g '' S) (k '' T)) : ∃ h : 𝔊, (∀ s ∈ S, h s = g s) ∧ ∀ s ∈ T, h s = k s := by
  classical
  have a (s) (m : s ∈ S) : S.piecewise g k s = g s := piecewise_eq_of_mem _ _ _ m
  have b (s) (m : s ∈ T) : S.piecewise g k s = k s := piecewise_eq_of_notMem _ _ _ (Set.disjoint_right.1 d m)
  obtain ⟨h, p⟩ := Site.exists_extend (s.union t) (f := S.piecewise g k) ((injOn_union d).2 ⟨g.injective.injOn.congr fun s m => (a s m).symm,
    k.injective.injOn.congr fun s m => (b s m).symm, fun s m t n => by rw [a s m, b t n]; exact e.ne_of_mem ⟨s, m, rfl⟩ ⟨t, n, rfl⟩⟩)
  exact ⟨h, fun s m => (p s (.inl m)).trans (a s m), fun s m => (p s (.inr m)).trans (b s m)⟩

def Uses (S : Set Site) (x : K) : Prop := ∀ g : 𝔊, (∀ s ∈ S, g s = s) → spare g • x = x

theorem Uses.congr (h : Uses S x) (e : ∀ s ∈ S, g s = k s) : spare g • x = spare k • x := by
  have := h (k⁻¹ * g) fun s m => by simp [e s m]
  rwa [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at this

theorem uses_of_lies (l : Lies (range odd ∪ even '' S) x) : Uses S x := fun g e => l.fixed (by rintro _ (⟨t, rfl⟩ | ⟨t, m, rfl⟩) <;> simp [*])

theorem Uses.lies (h : Uses S x) (c : S.Countable) : Lies (range odd ∪ even '' S) x := by
  obtain ⟨T, -, t, l⟩ := (Nominal.lies x).exists_countable
  have t' := t.preimage even.injective
  obtain ⟨j, far⟩ := QuaternionForms.exists_sites_embedding (c.union t')
  obtain ⟨k, e⟩ := Site.exists_extend t' (f := fun s => j (0, s)) fun _ _ _ _ e => by simpa using e
  obtain ⟨g, a, b⟩ := exists_patch (g := 1) (k := k) c (t'.mono (sdiff_subset (t := S))) disjoint_sdiff_right (Set.disjoint_right.2 <| by
    rintro _ ⟨s, m, rfl⟩ n; exact far (0, s) (.inl (by simpa [e s m.1] using n)))
  refine (l.inter (h g a ▸ l.image (spare g))).mono ?_
  rintro _ ⟨m, s, n, rfl⟩
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := even_or_odd s; swap; simp
  by_cases p : s ∈ S
  · exact .inr ⟨s, p, by simp [a s p]⟩
  exact (far (0, s) (.inr (by simpa [b s ⟨n, p⟩, e s n] using m))).elim

theorem lies_even {a : α} (l : Lies S a) (e : ∀ g : 𝔊, g • a = a → spare g • x = x) : Lies (range odd ∪ even '' S) x :=
  let ⟨_, sub, c, l⟩ := l.exists_countable; (Uses.lies (fun g p => e g (l.fixed p)) c).mono (by gcongr)

open Classical in
def oddSiteEmbedding (R : Set Site) : Site ↪ Site := ⟨fun s => if s ∈ even '' Rᶜ then s else odd s, fun s t e => by
  dsimp only at e
  split_ifs at e with a b b
  exacts [e, by obtain ⟨_, -, rfl⟩ := a; simp at e, by obtain ⟨_, -, rfl⟩ := b; simp at e, odd.injective e]⟩

@[simp] theorem oddSiteEmbedding_odd (t) : oddSiteEmbedding R (odd t) = odd (odd t) := ite_eq_right (by simp)

open Classical in
theorem oddSiteEmbedding_even (t) : oddSiteEmbedding R (even t) = if t ∈ R then odd (even t) else even t := by by_cases m : t ∈ R <;> simp [oddSiteEmbedding, m]

abbrev oddSiteHom (R : Set Site) : K →+* K := QuaternionForms.moveHom (oddSiteEmbedding R)

theorem oddRelocation_smul (e : ∀ s ∈ R, g s = s) (x : K) : oddSiteHom R (spare g • x) = spare g • oddSiteHom R x := QuaternionForms.move_smul _ (fun s => by
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := even_or_odd s; swap; simp
  by_cases m : s ∈ R
  · simp [oddSiteEmbedding_even, e s m, m]
  simp [oddSiteEmbedding_even, m, show g s ∉ R from fun n => m (g.injective (e _ n) ▸ n)]) x

theorem lies_oddRelocation_sdiff (l : Lies (range odd ∪ even '' S) x) : Lies (range odd ∪ even '' (S \ R)) (oddSiteHom R x) := (QuaternionForms.lies_move _ l).mono <| by
  rintro _ ⟨_, ⟨t, rfl⟩ | ⟨t, m, rfl⟩, rfl⟩; simp
  by_cases n : t ∈ R <;> simp [oddSiteEmbedding_even, *]

theorem oddRelocation_eq_of_disjoint (l : Lies (range odd ∪ even '' S) x) (d : Disjoint S R) : oddSiteHom R x = oddSiteHom ∅ x := by
  obtain ⟨T, sub, c, l⟩ := l.exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend c (oddSiteEmbedding ∅).injective.injOn
  refine (QuaternionForms.move_eq _ l fun s m => (e s m).trans ?_).trans (QuaternionForms.move_eq _ l e).symm
  obtain ⟨t, rfl⟩ | ⟨t, n, rfl⟩ := sub m; simp
  simp [oddSiteEmbedding_even, Set.disjoint_left.1 d n]

theorem lies_spare (l : Lies (range odd ∪ even '' S) x) (g : 𝔊) : Lies (range odd ∪ even '' (g '' S)) (spare g • x) := (l.image _).mono <| by
  rintro _ ⟨_, ⟨t, rfl⟩ | ⟨t, m, rfl⟩, rfl⟩; exacts [by simp, .inr ⟨_, ⟨t, m, rfl⟩, by simp⟩]

def conjugateOddSiteHom (R : Set Site) (k : 𝔊) : K →+* K := (MulSemiringAction.toRingHom 𝔊 K (spare k)).comp ((oddSiteHom R).comp (MulSemiringAction.toRingHom 𝔊 K (spare k⁻¹)))

theorem buryAt_apply : conjugateOddSiteHom R k x = spare k • oddSiteHom R (spare k⁻¹ • x) := rfl

theorem smul_conjugateOddSiteHom {h : 𝔊} (e : ∀ s ∈ R, g (k s) = h s) : spare g • conjugateOddSiteHom R k x = conjugateOddSiteHom R h (spare g • x) := by
  have := oddRelocation_smul (R := R) (g := h⁻¹ * g * k) (fun s m => by simp [e s m]) (spare k⁻¹ • x)
  simp only [map_mul, mul_smul, map_inv, smul_inv_smul] at this
  simp only [buryAt_apply, map_inv, this, smul_inv_smul]

theorem lies_conjugateOddSiteHom (l : Lies (range odd ∪ even '' S) x) : Lies (range odd ∪ even '' (S \ k '' R)) (conjugateOddSiteHom R k x) :=
  (lies_spare (lies_oddRelocation_sdiff (lies_spare l k⁻¹)) k).mono (by rw [image_sdiff k.injective, image_image]; simp)

theorem conjugateOddSiteHom_eq (l : Lies (range odd ∪ even '' S) x) (d : Disjoint S (k '' R)) : conjugateOddSiteHom R k x = oddSiteHom ∅ x := by
  rw [buryAt_apply, oddRelocation_eq_of_disjoint (lies_spare l k⁻¹) (Set.disjoint_left.2 <| by rintro _ ⟨s, m, rfl⟩ n; exact Set.disjoint_left.1 d m ⟨_, n, by simp⟩), oddRelocation_smul (by simp), map_inv, smul_inv_smul]

theorem range_unit {L : Lin} [Tensor L] [Complete L] [Products L] {p u : Op L} (h : IsUnit u) : (p * u).range = p.range := by
  obtain ⟨v, e⟩ := h.exists_right_inv
  have l (a b : Op L) : (a * b).range ≤ a.range := fun _ m => by
    obtain ⟨w, k⟩ := Op.mem_range.1 m; exact Op.mem_range.2 ⟨b w, k⟩
  exact (l ..).antisymm (by simpa [mul_assoc, e] using l (p * u) v)

variable {B : Ground} {I J : Type} [Countable I] [Countable J] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {V : Tuple A} {c c' : B.Cell 𝒰} {π : I → J} (h : 𝒰.map π = 𝒮)

theorem lies_rho {a : B.seqs I} (l : Lies S a.1) (m) : Lies (range odd ∪ even '' S) (c.ρ m a) := lies_even l fun g e => (c.smul m g e.symm).symm

theorem lies_loc {c : B.Cell 𝒮} {a} (k : B.IsLocal (A.ι a)) (l : Lies S a) (m) : Lies (range odd ∪ even '' S) (c.loc m (A.ι a)) :=
  lies_even l fun g e => by rw [← k.loc_smul, ← map_smul, e]

variable (B) in
def HasExchanges : Prop := ∀ (g : 𝔊) (R : Set Site) (x : Set B.E), R.Countable → x.Countable → (∀ s ∈ R, g s = s) → ∃ u : B.constsˣ, Lies Rᶜ u.1.1 ∧ ∀ y ∈ x, u.1.1 * y = g • y * u.1.1

variable (B I) in
def steady : B.consts →+* B.seqs I := ((Pi.constRingHom I B.E).comp B.consts.subtype).codRestrict _ fun u => B.mem_seqs.2 fun _ => B.le u.2

theorem lies_steady {u : B.consts} (l : Lies S u.1) : Lies S (steady B I u).1 := l.of fun _ e => funext fun _ => e

variable (B) in
structure Exchange where
  g : 𝔊
  U : Set Site
  countable : U.Countable
  disjoint : Disjoint B.sites U
  into : g '' B.rows ⊆ U
  v : B.constsˣ
  lies : Lies (B.rows ∪ U) v.1.1

variable (c c') in
structure Twin where
  T (m : ℕ) : Op (c.Λ m).L →+* Op (c'.Λ m).L
  smul (m) (g : 𝔊) (x) : T m (spare g • x) = spare g • T m x
  eq (m a) : c'.ρ m a = T m (oddSiteHom ∅ (c.ρ m a))

namespace Twin

variable (C : Twin c c') (E : Exchange B)

theorem embeds (C : Twin c c') : c.Embeds c' := fun m => ⟨(C.T m).comp (oddSiteHom ∅), fun a _ => (C.eq m a).symm⟩

theorem loc_eq {x} (k : B.IsLocal x) (m) : (c'.along π h).loc m x = C.T m (oddSiteHom ∅ ((c.along π h).loc m x)) := by
  let f := (C.T m).comp (oddSiteHom ∅)
  have e (a) : (c'.along π h).ρ m a = f ((c.along π h).ρ m a) := C.eq ..
  obtain ⟨near, n, p, q, t, a, b⟩ := k.takes (c.along π h) m
  refine Ground.Cell.loc_eq (c := c'.along π h) (z := f ((c.along π h).loc m x)) ⟨fun p q => .trans (le_of_eq ?_) (near p q), n, p, q, (f <| t ·), a, .trans ?_ ((congrArg f b).trans f.map_one)⟩
  · rw [e, e]; exact .trans (congrArg _ ((f.map_sub ..).trans (congrArg (· - _) (f.map_mul ..))).symm) (RamanujanBound.norm_ringHom f _)
  exact ((map_sum f ..).trans (Finset.sum_congr rfl fun _ _ => (f.map_mul ..).trans (congrArg (· * _) (e _).symm))).symm

def θ (m : ℕ) : Op (c'.Λ m).L := C.T m (conjugateOddSiteHom B.rows E.g (c.ρ m (steady B I E.v)))

theorem isUnit (m) : IsUnit (C.θ E m) := (((E.v.isUnit.map _).map _).map _).map _

set_option maxHeartbeats 800000 in
theorem hasCopies (swaps : HasExchanges B) {e : ∀ m, Op (c'.Λ m).L} (o : ∀ m, Lies (range odd) (e m)) : c'.HasCopies fun m => (C.θ E m * e m).range := by
  intro g R x h few fix
  obtain ⟨X, -, cX, lX⟩ := (Nominal.lies x).exists_countable
  have rows := B.countable.mono subset_union_left
  let S := R ∪ X ∪ ⋃ n, h n '' (B.rows ∪ E.U)
  have cS : S.Countable := (few.union cX).union (countable_iUnion fun _ => (rows.union E.countable).image _)
  have sub (n) : h n '' (B.rows ∪ E.U) ⊆ S := subset_union_of_subset_right (subset_iUnion (fun n => h n '' (B.rows ∪ E.U)) n) _
  obtain ⟨k, far⟩ : ∃ k : 𝔊, Disjoint (S ∪ g '' S) (k '' B.rows) := by
    obtain ⟨j, far⟩ := QuaternionForms.exists_sites_embedding (cS.union (cS.image g))
    obtain ⟨k, e⟩ := Site.exists_extend rows (f := fun s => j (0, s)) fun _ _ _ _ e => by simpa using e
    exact ⟨k, Set.disjoint_right.2 <| by rintro _ ⟨s, m, rfl⟩; exact e s m ▸ far _⟩
  obtain ⟨g', a, b⟩ := exists_patch (g := g) (k := 1) cS (rows.image k) (far.mono_left subset_union_left) (by simpa using far.mono_left subset_union_right)
  choose f p q using fun n => exists_patch (g := h n) (k := k * E.g⁻¹) ((rows.union E.countable).mono (sdiff_subset (t := E.g '' B.rows))) (rows.image E.g) disjoint_sdiff_left
    (by rw [image_image]; simpa using far.mono_left (((image_mono sdiff_subset).trans (sub n)).trans subset_union_left))
  obtain ⟨u, l, key⟩ := swaps g' (R ∪ k '' B.rows) (range x ∪ range fun n => f n • E.v.1.1) (few.union (rows.image k)) ((countable_range _).union (countable_range _))
    fun s m => m.elim (fun m => (a s (.inl (.inl m))).trans (fix s m)) (b s)
  refine ⟨u.map (steady B I).toMonoidHom, lies_steady (l.mono (by simp)), ⟨u.1.1, u.1.2, rfl, fun n => by
    rw [key _ (.inl ⟨n, rfl⟩), (lX.apply n).congr fun s m => a s (.inl (.inr m))]⟩, fun n m => ?_⟩
  let y := conjugateOddSiteHom B.rows E.g (c.ρ m (steady B I E.v))
  have uses : Uses _ y := uses_of_lies (lies_conjugateOddSiteHom (lies_rho (lies_steady E.lies) m))
  let w (t : 𝔊) : B.seqs I := ⟨fun _ => t • E.v.1.1, B.mem_seqs.2 fun _ => B.smul_mem t (B.le E.v.1.2)⟩
  have val (t : 𝔊) (e : ∀ s ∈ B.rows, t (E.g s) = k s) : spare t • y = conjugateOddSiteHom B.rows k (c.ρ m (w t)) := (smul_conjugateOddSiteHom e).trans (congrArg _ (c.smul m t rfl).symm)
  have q' (s) (m : s ∈ B.rows) : f n (E.g s) = k s := by simpa using q n _ ⟨s, m, rfl⟩
  have main : oddSiteHom ∅ (c.ρ m (steady B I u)) * spare (h n) • y = spare (g * h n) • y * oddSiteHom ∅ (c.ρ m (steady B I u)) := by
    rw [← uses.congr (p n), ← uses.congr (g := g' * f n) (k := g * h n) fun s m => (congrArg g' (p n s m)).trans (a _ (sub n ⟨s, m.1, rfl⟩)), val _ q',
      val (g' * f n) fun s m => (congrArg g' (q' s m)).trans (b _ ⟨s, m, rfl⟩),
      ← conjugateOddSiteHom_eq (R := B.rows) (k := k) (lies_rho (lies_steady l) m) (disjoint_compl_left.mono_right subset_union_right), ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (congrArg _ (Subtype.ext (funext fun _ => (key _ (.inr ⟨n, rfl⟩)).trans (congrArg (· * _) (mul_smul ..).symm))))
  replace main := congrArg (C.T m) main
  rw [(C.T m).map_mul, (C.T m).map_mul, ← C.eq, C.smul, C.smul] at main
  have fixed (t : 𝔊) : spare t • e m = e m := (o m).fixed (by simp)
  have comm : Commute (c'.ρ m (steady B I u)) (e m) := ((c'.const m (a := steady B I u) fun _ => u.1.2).apart (o m) (by simp [Set.disjoint_left])).commute
  rw [← Op.range_smul, ← Op.range_smul, img_range, smul_mul', smul_mul', fixed, fixed, ← range_unit (p := spare (g * h n) • _ * _) ((u.isUnit.map (steady B I)).map (c'.ρ m)),
    mul_assoc, ← comm.eq, ← mul_assoc, ← mul_assoc]
  exact congrArg (fun z => (z * e m).range) main

theorem isLift (swaps : HasExchanges B) {e : ∀ m, Op (c'.Λ m).L} (o : ∀ m, Lies (range odd) (e m))
    (ops : ∀ a ∈ V.ops, ∀ m, C.θ E m * e m ∣ C.T m (oddSiteHom ∅ ((c.along π h).loc m (A.ι a))) * (C.θ E m * e m))
    (base : ∀ a : B.seqs I, Lies B.rowsᶜ a.1 → ∀ m, C.θ E m * e m ∣ C.T m (oddSiteHom ∅ (c.ρ m a)) * (C.θ E m * e m)) : V.IsLift c' h fun m => (C.θ E m * e m).range := by
  have few := (B.countable.mono subset_union_left).union E.countable
  refine ⟨C.hasCopies E swaps o, E.U, E.countable, E.disjoint, ⟨fun m => on_range (Uses.lies (fun g p => ?_) few), fun m a l v p => ?_⟩, fun a mem l m => keeps_range.2 ?_⟩
  · rw [smul_mul', (o m).fixed (by simp), θ, ← C.smul, uses_of_lies (lies_conjugateOddSiteHom (lies_rho (lies_steady E.lies) m)) g fun s n => p s n.1]
  · have k : Keeps (c'.ρ m a) (C.θ E m * e m).range := keeps_range.2 (C.eq m a ▸ base a (l.mono (by simp)) m)
    exact keeps_iff.1 k (v ()) p
  rw [C.loc_eq h (V.isLocal mem)]; exact ops a mem m

end Twin

end FormsAsCovers.Summit.Prime.Lift
