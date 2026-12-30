import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.LargestSubmodule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent Matrix GenericFibreTheory.Rational
open QuaternionForms (Mx.img Mx.rk Mx.lin Mx.img_le_img)
open GaussianFoundations.TestsBoundedBy (even odd spare halves even_or_odd)
open Grand.Variety (ev od)
open Grand.Limit (Divisors)
open Grand.Lift (Carrier)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground ground_mem)
open FormsAsCovers.Summit.Model.Over (oddCopy_mem)

attribute [local instance] Abelian.hasFiniteBiproducts

local notation "𝔊" => Laurent.Sym

variable {B : Ground} {P L : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W h : Deg H} [OpField L]
  (R : Inner Y H A) (split : B.SplitsAt tripleUltrafilter) (k : Fits X z W h) (τ : Probe (X.self.all.axes H) (X.self.all.rich H))

variable {I ρ o : Type} [Countable I] {𝒰 : Ultrafilter I} {π : I → ℕ × ℕ × ℕ} (e : 𝒰.map π = tripleUltrafilter) [Fintype ρ] [DecidableEq ρ] [Fintype o] [DecidableEq o] [Nonempty o] {deg : ρ → Deg H}

structure Covers (V : Tuple A) (σ : Matrix (Σ i, k.TwoRowIndex R.n (deg i)) o (Op A.L)) : Prop where
  isConvex (i : ρ) : Grand.Limit.IsConvex (deg i).1
  isLocal (i j) : B.IsLocal (A.ι (σ i j)) ∧ Lies B.rows (σ i j)
  comm : ∀ a ∈ V.ops, ∃ s : ∀ i j g, Matrix (Fin (R.n (g + deg j))) (Fin (R.n (g + deg i))) (Op A.L), (∀ i j, IsShift R R (deg i) (deg j) (s i j)) ∧
    σ * Matrix.diagonal (fun _ : o => a) = (tiles fun i j => k.win (s i j)) * σ

set_option maxHeartbeats 800000 in
theorem Covers.exists_part {V : Tuple A} {σ : Matrix (Σ i, k.TwoRowIndex R.n (deg i)) o (Op A.L)} (covers : Covers R k V σ) {c : B.Cell tripleUltrafilter} {m size} {f : Op (c.Λ m).L →+* L}
    (t : Term R split k c m f size) (lies : ∀ a i j, Lies (.range odd) (t.Z (deg a) i j)) (given : ∀ i j, Lies (.range odd) (f (c.mat m σ i j))) :
    ∃ p : Matrix o o L, (∀ i j, Lies (.range odd) (p i j)) ∧ Mx.img p = (Mx.img (blockDiagonal' (t.Z <| deg ·))).comap (Mx.lin ((c.mat m σ).map f)) ∧
      (∀ a ∈ V.ops, p ∣ Matrix.diagonal (fun _ => f (c.loc m (A.ι a))) * p) ∧
      ∀ x, (∀ i j, Commute x (f (c.mat m σ i j))) → (∀ i, Mx.img (x • t.Z (deg i)) ≤ Mx.img (t.Z (deg i))) → p ∣ Matrix.diagonal (fun _ => x) * p := by
  obtain ⟨p, odd, img⟩ := exists_preimage (Z := blockDiagonal' (t.Z <| deg ·)) (x := (c.mat m σ).map f) (fun ⟨i, a⟩ ⟨j, b⟩ => by
    obtain rfl | n := eq_or_ne i j; exacts [by rw [blockDiagonal'_apply_eq]; exact lies .., (lies _ a a).of fun _ _ => by rw [blockDiagonal'_apply_ne _ _ _ n, smul_zero]]) given
  have keep (x : L) (s : Matrix (Σ i, k.TwoRowIndex R.n (deg i)) (Σ i, k.TwoRowIndex R.n (deg i)) L) (k : (c.mat m σ).map f * Matrix.diagonal (fun _ : o => x) = s * (c.mat m σ).map f)
      (l : Mx.img (s * blockDiagonal' (t.Z <| deg ·)) ≤ Mx.img (blockDiagonal' (t.Z <| deg ·))) : p ∣ Matrix.diagonal (fun _ => x) * p := by
    refine Mx.img_le_img.1 ?_
    rw [QuaternionForms.Mx.img_mul] at l ⊢; rw [img]
    rintro _ ⟨v, n, rfl⟩
    exact l ⟨_, n, (mulVec_mulVec ..).trans ((congrArg (· *ᵥ v) k.symm).trans (mulVec_mulVec ..).symm)⟩
  refine ⟨p, odd, img, fun a n => ?_, fun x comm l => keep x (.diagonal fun _ => x) (Matrix.ext fun i j => by rw [mul_diagonal, diagonal_mul, map_apply, comm i j])
    ((congrArg Mx.img (Matrix.ext fun _ _ => diagonal_mul ..)).trans_le (scalar_dvd l))⟩
  obtain ⟨s, joins, comm⟩ := covers.comm a n
  have j (i j) {g : Deg H} (l : Grand.Limit.IsConvex g.1) (a b) := (joins i j).isLocal (g := g) a b (l.add (covers.isConvex i)) (l.add (covers.isConvex j))
  let O := split.ring.comap A.ι.toRingHom
  let φ : O →+* _ := (split.loc c m).comp (A.ι.toRingHom.restrict O _ fun _ => id)
  have loc : ∀ a b, tiles (fun i j => k.win (s i j)) a b ∈ O := by
    rintro ⟨_, a | a⟩ ⟨_, b | b⟩; exacts [j _ _ k.rows.1 a b, O.zero_mem, O.zero_mem, j _ _ k.rows.2.1 a b]
  let σ' : Matrix _ _ O := .of fun i j => ⟨_, (covers.isLocal i j).1⟩
  have key : σ' * Matrix.diagonal (fun _ : o => (⟨a, V.isLocal n⟩ : O)) = (Matrix.of fun a b => (⟨_, loc a b⟩ : O)) * σ' :=
    Matrix.map_injective O.subtype_injective (by simp only [Matrix.map_mul, diagonal_map O.subtype.map_zero]; exact comm)
  replace key := congrArg (Matrix.map · (f.comp φ)) key
  simp only [Matrix.map_mul, diagonal_map (f.comp φ).map_zero] at key
  refine keep _ _ key ((congrArg (fun x => Mx.img (x * blockDiagonal' (t.Z <| deg ·))) ?_).trans_le (tiles_dvd fun i j => t.natural (covers.isConvex i) (covers.isConvex j) (joins i j)))
  ext ⟨_, a | a⟩ ⟨_, b | b⟩; exacts [rfl, congrArg f φ.map_zero, congrArg f φ.map_zero, rfl]

theorem exists_folded (c : B.Cell 𝒰) (C : ∀ m, Summit.Near.Copy (Op (c.Λ m).L)) : ∃ (c' : B.Cell 𝒰) (D : Twin c c') (F : ∀ m, Matrix o o (C m).L →+* Op (c'.Λ m).L),
    (∀ m x, D.T m x = F m (.diagonal fun _ => (C m).T x)) ∧ (∀ m (g : 𝔊) x, F m (spare g • x) = spare g • F m x) ∧
      ∀ m p, (∀ i j, Lies (.range odd) ((p : Matrix o o _) i j)) → Lies (.range odd) (F m p) := by
  choose Φ smul diag _ using fun m => Weak.Mean.exists_folding (R := (C m).L) (o := o)
  choose const keeps _ using fun m => exists_moved (C m) (J := .refl _) (J' := Weak.Mean.halfOddEmbedding) (fun _ => rfl) (by simp)
  obtain ⟨c', D, j, eq⟩ := exists_twin c fun m => ⟨(C m).L, (C m).j, _, const m, keeps m⟩
  refine ⟨c', D, fun m => (j m).toRingHom.comp (Φ m), fun m x => (eq m x).trans (congrArg (j m) ((congrArg (fun x => QuaternionForms.move _ ((C m).T x))
    (QuaternionForms.move_eq_self _ (Nominal.lies x) fun _ _ => rfl)).trans (diag m _).symm)), fun m g x => (congrArg (j m) (smul m g x)).trans (map_smul (j m) ..),
    fun m p l => (j m).lies_iff.2 ?_⟩
  simpa using Uses.lies (S := ∅) (x := Φ m p) (fun g _ => (smul ..).symm.trans (congrArg _ (Matrix.ext fun i j => (l i j).fixed (by simp)))) Set.countable_empty

theorem exists_turned {K : Type} [OpField K] (F : Matrix o o L →+* K) (v : Kˣ) (u : Lˣ) (g : 𝔊) (smul : ∀ x, F (g • x) = g • F x) (k : g • v.1 = v * F (.diagonal fun _ => u)) :
    ∃ θ : L →+* L, (∀ x, g • turn v⁻¹ (F x) = turn v⁻¹ (F (x.map θ))) ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] {Z : Matrix α α L}, (∀ i j, g • Z i j = Z i j) → Mx.img (u.1 • Z) ≤ Mx.img Z → Mx.img (Z.map θ) ≤ Mx.img Z := by
  refine ⟨(turn u⁻¹).comp (MulSemiringAction.toRingHom 𝔊 L g), fun x => (v.isUnit.map (MulSemiringAction.toRingHom 𝔊 K g)).mul_left_injective ?_, fun {α} _ _ Z e l => ?_⟩
  · change g • (v * F x * v⁻¹.1) * g • v.1 = v * F _ * v⁻¹.1 * g • v.1
    rw [← smul_mul', Units.inv_mul_cancel_right, smul_mul', k, ← smul]
    simp only [mul_assoc, Units.inv_mul_cancel_left, ← F.map_mul]
    exact congrArg (_ * F ·) (Matrix.ext fun _ _ => by rw [diagonal_mul, mul_diagonal]; exact (Units.inv_mul_cancel_right _ u).symm)
  refine (Mx.img_le_img.2 ⟨.diagonal fun _ => u⁻¹.1, Matrix.ext fun i j => ?_⟩).trans l
  rw [mul_diagonal]; exact congrArg (turn u⁻¹) (e i j)

theorem exists_subgroup {G : Type} [AddCommGroup G] {s : Set G} (c : s.Countable) : ∃ Λ : AddSubgroup G, Countable Λ ∧ s ⊆ Λ :=
  have := c.to_subtype
  ⟨(Submodule.span ℤ (.range (Subtype.val : s → G))).toAddSubgroup, inferInstanceAs (Countable (Submodule.span ℤ _)), fun x m => Submodule.subset_span ⟨⟨x, m⟩, rfl⟩⟩

theorem countable_entries {ι : Type} [Countable ι] (R : ι → Inner Y H A) (Λ : AddSubgroup (Deg H)) [Countable Λ] {S : Set X.self.Ring} (c : S.Countable) :
    (Set.range fun p : Σ (r : ι) (a b : Λ), S × Fin ((R r).n b) × Fin ((R r).n a) => (R p.1).act p.2.1 p.2.2.1 (fun _ => ground Y p.2.2.2.1.1) p.2.2.2.2.1 p.2.2.2.2.2).Countable :=
  have := c.to_subtype; Set.countable_range _

set_option maxHeartbeats 2400000 in
theorem exists_lift {h : ℕ → Deg H} (k : ∀ m, Fits X z W (h m)) (τ : ℕ → Probe (X.self.all.axes H) (X.self.all.rich H))
    {ι : Type} [Countable ι] (R : ι → Inner Y H A) {site} (sites : ∀ i, (R i).site = site) (roomy : IsRoomy .aleph0 B) (big : B.SplitsAt 𝒰)
    {more : Set (Op A.L)} (few : more.Countable) (rows : ∀ x ∈ more, B.IsLocal (A.ι x) ∧ Lies B.rows x)
    {V : Tuple A} {deg : ι → ρ → Deg H} {σ : ∀ m i, Matrix (Σ r, (k m).TwoRowIndex (R i).n (deg i r)) o (Op A.L)} (covers : ∀ m i, Covers (R i) (k m) V (σ m i))
    (c : B.Cell 𝒰) [∀ m, Algebra ℚ (Op ((c.along π e).Λ m).L)] (opens : ∀ m i, Opens z (groundCone (R i) split (c.along π e) m)) :
    ∃ c' : B.Cell 𝒰, c.Embeds c' ∧ ∀ {Ω secs}, Set.Countable Ω → Set.Countable secs →
    ∃ P : ι → _, (∀ i, V.IsLift c' e (P i)) ∧ ∀ m, ∃ (L : Type) (_ : OpField L) (f : _ →+* L) (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : RamanujanBound.BigLength S)
      (V : Carrier _ S) (t : ∀ i, Term (R i) split (k m) (c.along π e) m f ((τ m).size V)) (Φ : Matrix o o L →+* Op (c'.Λ m).L), 0 < (RamanujanBound.moduleLength S V.V).toReal ∧
      (∀ i, Ω ⊆ (t i).rows ∧ (t i).secs = secs) ∧
      (∀ x, B.IsLocal x → (c'.along π e).loc m x = Φ (.diagonal fun _ => f ((c.along π e).loc m x))) ∧
      (∀ i j ⦃a b : Deg H⦄ ⦃x⦄, Grand.Limit.IsConvex a.1 → Grand.Limit.IsConvex b.1 → IsShift (R i) (R j) a b x →
        Mx.img (((k m).win fun g => (c.along π e).mat m (x g)).map f * (t i).Z a) ≤ Mx.img ((t j).Z b)) ∧
      (∀ g : 𝔊, (∀ t ∈ B.rows, g t = t) → ∃ θ : L →+* L, (∀ x, spare g • Φ x = Φ (x.map θ)) ∧
        ∀ i (a : Deg H), Grand.Limit.IsConvex a.1 → Mx.img (((t i).Z a).map θ) ≤ Mx.img ((t i).Z a)) ∧
      (∃ (T : _ →+* L) (N : Kernels ((τ m).measure.via V) T), ∀ i, (∀ a ∈ Ω, (t i).Z a = N.row (k m) (opens m i) a) ∧
        ∀ x ∈ more, f ((c.along π e).loc m (A.ι x)) = T (od ((R i).hide ((c.along π e).loc m (A.ι x))))) ∧
      ∀ i, ∃ p, P i m = (Φ p).range ∧ (∀ g : 𝔊, (∀ t ∈ B.rows, g t = t) → Φ p ∣ spare g • Φ p) ∧
        Mx.img p = (Mx.img (blockDiagonal' ((t i).Z <| deg i ·))).comap (Mx.lin (((c.along π e).mat m (σ m i)).map f)) := by
  choose C sparse using fun m => (τ m).measure.exists_sparse (Op ((c.along π e).Λ m).L)
  let J : Site ↪ Site := halves.symm.toEmbedding.trans (.trans (.sumMap (.refl _) (exists_back (site.trans even)).choose) halves.toEmbedding)
  choose const keeps _ using fun m => exists_moved (C m) (J := J) (J' := .refl _) (fun t => by simp [J, even]) fun _ => rfl
  have self {L : Type} [OpField L] (x : L) : QuaternionForms.moveHom (.refl _) x = x := QuaternionForms.move_eq_self _ (Nominal.lies x) fun _ _ => rfl
  simp only [RingHom.comp_apply, self] at const keeps
  let G (m) : Summit.Near.Copy (Op ((c.along π e).Λ m).L) := ⟨(C m).L, (C m).j, (C m).T.comp (QuaternionForms.moveHom J), const m, keeps m⟩
  obtain ⟨c', D, F, eq, smul, keeps⟩ := exists_folded (o := o) c G
  refine ⟨c', D.embeds, fun {Ω secs} small count => ?_⟩
  obtain ⟨Λ, countable, sub⟩ := exists_subgroup ((small.union (Set.countable_range deg.uncurry)).union (Set.countable_iUnion fun m => show (k m).three.Countable by simp [Fits.three]))
  have := count.to_subtype
  choose S _ _ _ V T N symbols rare pos lies still sparse using fun m => sparse m (fun (i : ι × Λ) s => ((k m).symbols (opens m i.1) i.2 s).map (R i.1).hide) (Set.countable_iUnion fun i =>
    (few.union (countable_entries R Λ (count.image fun s l => ev (s l)))).image fun x => od ((R i).hide ((c.along π e).loc m (A.ι x))))
  obtain ⟨E, moves⟩ := exists_moves roomy split (((Set.countable_range fun p : Σ m i, (Σ r, (k m).TwoRowIndex (R i).n (deg i r)) × o => σ p.1 p.2.1 p.2.2.1 p.2.2.2).union few).union
    (Set.countable_iUnion fun m => countable_entries R Λ ((((rare m).biUnion fun y _ => show ((k m).letters y).Countable by simp [Fits.letters]).image X.self.oddCopy).union
      (count.image fun s l => ev (s l)))))
  have extra {x} (l : x ∈ more) : E.Moves x := moves x (.inl (.inr l)) (rows x l).1
  have given (m r i j) : E.Moves (σ m r i j) := moves _ (.inl (.inl ⟨⟨m, r, i, j⟩, rfl⟩)) ((covers m r).isLocal i j).1
  let y (m) := E.v.map (((conjugateOddSiteHom B.rows E.g).comp ((c.along π e).ρ m)).comp (steady B _)).toMonoidHom
  let ψ (m) := (QuaternionForms.moveHom J).comp (turn (y m))
  have hidden (m r) {x} (l : E.Moves (A := A) x) : od ((R r).hide ((c.along π e).loc m (A.ι x))) = ψ m (oddSiteHom B.rowsᶜ ((c.along π e).loc m (A.ι x))) := .trans (.trans (move_move ..)
    (.trans (move_congr (Nominal.lies _) fun t _ => by simp [J, odd, sites]) (move_move odd J _).symm)) (congrArg (QuaternionForms.move J) (turn_eq.2 (l (c.along π e) m)).symm)
  choose t known row natural known' scalar turns using fun m => exists_terms (k m) (τ m) R Λ (N m) (opens m) (C m).T (ψ m) (fun _ n => sub (.inr (Set.mem_iUnion.2 ⟨m, n⟩))) secs (sparse m)
    (fun r a u b v s n p => Matrix.ext fun i j => hidden m r (moves _ (.inr (Set.mem_iUnion.2 ⟨m, ⟨r, ⟨a, u⟩, ⟨b, v⟩, ⟨s, n⟩, i, j⟩, rfl⟩)) ((R r).isLocal p i j)))
    fun r a u b v s n i j => still m _ (Set.mem_iUnion.2 ⟨r, _, .inr ⟨⟨r, ⟨a, u⟩, ⟨b, v⟩, ⟨_, s, n, rfl⟩, i, j⟩, rfl⟩, rfl⟩)
  have buried (m r i j) := oddRelocation_eq_of_disjoint (R := B.rowsᶜ) (lies_loc (c := c.along π e) ((covers m r).isLocal i j).1 ((covers m r).isLocal i j).2 m) disjoint_compl_right
  choose p odd img ops base using fun r m => (covers m r).exists_part (R r) split (k m) (t m r) (fun a => have n := sub (.inl (.inr ⟨(r, a), rfl⟩)); row m r (deg r a) n ▸ lies m (r, ⟨_, n⟩))
    fun i j => (congrArg (fun x => Lies _ ((G m).T x))
    ((congrArg (turn (y m)) (buried m r i j).symm).trans (turn_eq.2 (given m r i j (c.along π e) m)))).mpr ((G m).lies_odd (Grand.Lift.lies_range ..))
  have conj (m) (x : Op (c.Λ m).L) : D.T m x * D.θ E m = D.θ E m * F m (.diagonal fun _ => (G m).T (turn (y m) x)) :=
    ((D.T m).map_mul ..).symm.trans ((congrArg (D.T m) ((turn_eq (u := y m) (x := x)).1 rfl)).trans (((D.T m).map_mul ..).trans (congrArg _ (eq ..))))
  have folded (m x) : D.T m x = turn (D.isUnit E m).unit⁻¹ (F m (.diagonal fun _ => (C m).T (ψ m x))) := (Units.eq_mul_inv_iff_mul_eq (D.isUnit E m).unit).2 (conj ..)
  have keep {r} (m) (x : Op (c.Λ m).L) (l : p r m ∣ Matrix.diagonal (fun _ => (G m).T (turn (y m) x)) * p r m) : D.θ E m * F m (p r m) ∣ D.T m x * (D.θ E m * F m (p r m)) := by
    rw [← mul_assoc, conj m x, mul_assoc]; exact mul_dvd_mul_left _ ((map_dvd (F m) l).trans ((F m).map_mul ..).dvd)
  have comm (m) (g : 𝔊) (fix : ∀ t ∈ B.rows, g t = t) {x} (k : E.Moves (A := A) x) : Commute (spare g • (y m).1 * (y m)⁻¹.1) (oddSiteHom B.rowsᶜ ((c.along π e).loc m (A.ι x))) := by
    replace k : _ * (y m).1 = (y m).1 * _ := k (c.along π e) m
    generalize (c.along π e).loc m (A.ι x) = x at k
    have := congrArg (spare g • ·) k
    rw [smul_mul', smul_mul', uses_of_lies (lies_oddRelocation_sdiff (R := B.rowsᶜ) (exists_uses x).choose_spec.2) g fun t n => fix t (not_not.1 n.2),
      (Grand.Lift.lies_range TestsBoundedBy.odd x : Lies _ (od x)).fixed (x := od x) (by simp)] at this
    rw [Commute, SemiconjBy, ← mul_assoc, this, ← show (y m)⁻¹.1 * _ * y m = _ from turn_eq.2 k]; simp only [mul_assoc, Units.mul_inv, mul_one]
  have turned (m r) (g : 𝔊) (fix : ∀ t ∈ B.rows, g t = t) := known' m r _ fun a u b v s n p i j =>
    comm m g fix (moves _ (.inr (Set.mem_iUnion.2 ⟨m, ⟨r, ⟨a, u⟩, ⟨b, v⟩, ⟨s, n⟩, i, j⟩, rfl⟩)) ((R r).isLocal p i j))
  have fixed (r m) (g : 𝔊) (fix : ∀ t ∈ B.rows, g t = t) : D.θ E m * F m (p r m) ∣ spare g • (D.θ E m * F m (p r m)) := by
    obtain ⟨v, q⟩ := keep m (spare g • (y m).1 * (y m)⁻¹.1 :) (base r m _ (fun i j => (((congrArg (Commute _) (buried m r i j)).mp (comm m g fix (given m r i j))).map (turn (y m))).map (G m).T)
      fun i => turned m r g fix _ (sub (.inl (.inr ⟨(r, i), rfl⟩))) ((covers m r).isConvex i))
    rw [smul_mul', (keeps m _ (odd r m)).fixed (by simp), show spare g • D.θ E m = D.T m (spare g • (y m).1 * (y m)⁻¹.1 :) * D.θ E m from
      (D.smul ..).symm.trans ((congrArg (D.T m) (Units.inv_mul_cancel_right (spare g • (y m).1) (y m)).symm).trans ((D.T m).map_mul ..)), mul_assoc, q]
    exact dvd_mul_right ..
  exact ⟨fun r m => (D.θ E m * F m (p r m)).range, fun r => D.isLift e E roomy.hasExchanges (fun m => keeps m _ (odd r m)) (fun a n m => keep m _ (ops r m a n))
    fun a l m => keep m _ (base r m _ (fun i j => Commute.map (M := Op ((c.along π e).Λ m).L) (loc_comm m e big c ((covers m r).isLocal i j).1 l (((covers m r).isLocal i j).2.mono (by simp)))
      (((G m).T.comp (turn (y m))).comp (oddSiteHom ∅))) fun i => scalar m r _ (fun _ _ _ p _ => base_comm (R r) m e big c p l) _ ((covers m r).isConvex i)),
    fun m => ⟨_, _, _, S m, _, _, _, V m, t m, (turn (D.isUnit E m).unit⁻¹).comp (F m), pos m, fun i => (known m i).imp_left fun e _ n => e.ge (sub (.inl (.inl n))),
      fun x l => (D.loc_eq e l m).trans ((Units.eq_mul_inv_iff_mul_eq (D.isUnit E m).unit).2 (conj ..)),
      natural m, fun g fix => (exists_turned (F m) (D.isUnit E m).unit
        (((y m).map (MulSemiringAction.toRingHom 𝔊 _ (spare g)).toMonoidHom * (y m)⁻¹).map ((G m).T.comp (turn (y m))).toMonoidHom) (spare g) (smul m g)
        (((D.smul ..).symm.trans ((congrArg (D.T m) (Units.inv_mul_cancel_right (spare g • (y m).1) (y m)).symm).trans ((D.T m).map_mul ..))).trans (conj ..))).imp fun _ l =>
          ⟨l.1, turns m _ g fix (fun x => hom_injective (((turn (D.isUnit E m).unit⁻¹).comp (F m)).comp (Matrix.scalar o)) ((congrArg (turn _ <| F m ·) (diagonal_map (map_zero _))).symm.trans
            ((l.1 _).symm.trans ((congrArg _ (folded m x)).symm.trans ((D.smul ..).symm.trans (folded ..))))))
            fun r a n cv => l.2 (by rw [row m r a n]; exact fun _ _ => (lies m (r, ⟨a, n⟩) ..).fixed (by simp)) (turned m r g fix a n cv)⟩,
      ⟨_, N m, fun r => ⟨fun a n => row m r a (sub (.inl (.inl n))), fun x l => .symm <| (still m _ (Set.mem_iUnion.2 ⟨r, x, .inl l, rfl⟩)).trans <| .symm <| congrArg (C m).T ((hidden m r (extra l)).trans
        (congrArg (ψ m) (oddRelocation_eq_of_disjoint (lies_loc (rows x l).1 (rows x l).2 m) disjoint_compl_right))).symm⟩⟩,
      fun r => ⟨p r m, (range_unit (D.isUnit E m).unit⁻¹.isUnit).symm,
      fun g k => Units.mul_right_dvd.2 ((fixed r m g k).trans (map_dvd (MulSemiringAction.toRingHom 𝔊 _ (spare g)) (dvd_mul_right ..))), img r m⟩⟩⟩

end FormsAsCovers.Summit.Prime.Lift
