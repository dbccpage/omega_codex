import Gln.GaussianModel.Ramanujan.Lattice.Pairs
import Gln.GaussianModel.Ramanujan.Lattice.SupersingularLocus
import Gln.GaussianModel.Ramanujan.Laminations.SmallCoverings
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalTriviality
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

noncomputable section

namespace RamanujanBound.Uniformisation

open Pair Variety
open scoped MatrixGroups

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {Γ : Subgroup SL(n, F.K)} {X : Variety k} {I : Ideal X.A}
  (u : Uniformisation Γ X I) {z w : Pair F k n} {A B A' B' : Lat F.O F.K n} {γ δ : Γ} {x y : X.Point}

theorem pt_smul_of_mem {γ : SL(n, F.K)} (g : γ ∈ Γ) : u.pt (γ • z) = u.pt z := (u.pt_eq.2 ⟨γ, g, rfl⟩).symm

@[simp] theorem pt_smul : u.pt (γ.1 • z) = u.pt z := u.pt_smul_of_mem γ.2

theorem pt_mem (z : Pair F k n) : u.pt z ∈ X.zeros I := (u.range.1 ⟨z, rfl⟩).1

theorem isMax_pt (z : Pair F k n) : IsMax (u.pt z) := (u.range.1 ⟨z, rfl⟩).2

def image (A B : Lat F.O F.K n) : Set X.Point := closure (u.pt '' {z | z.Between A B})

theorem isClosed_image : IsClosed (u.image A B) := isClosed_closure

theorem image_subset : u.image A B ⊆ X.zeros I := closure_minimal (Set.image_subset_iff.2 fun z _ => u.pt_mem z) (isClosed_zeros I)

theorem pt_mem_image (l : B.scale 1 ≤ A) : u.pt z ∈ u.image A B ↔ ∃ γ : Γ, (γ.1 • z).Between A B := by
  obtain ⟨T, c, e⟩ := u.closed l
  refine ⟨fun h => ?_, fun ⟨γ, b⟩ => subset_closure ⟨_, b, u.pt_smul⟩⟩
  simpa using (e z).1 (closure_minimal (Set.image_subset_iff.2 fun w b => (e w).2 ⟨1, one_mem _, by simpa using b⟩) c h)

@[simp] theorem image_smul : u.image (γ.1 • A) (γ.1 • B) = u.image A B := by
  unfold image; congr 1; ext
  exact (MulAction.surjective γ.1).exists.trans (by simp)

variable [X.Projective]

theorem exists_pair {U : Set X.Point} (m : x ∈ X.zeros I) (o : IsOpen U) (h : x ∈ U) : ∃ z, x ≤ u.pt z ∧ u.pt z ∈ U := by
  obtain ⟨y, l, c, h⟩ := Point.exists_isMax_mem o h
  obtain ⟨z, rfl⟩ := u.range.2 ⟨mem_zeros_of_le m l, c⟩
  exact ⟨z, l, h⟩

variable [IsSmallLattice Γ]

theorem exists_general (m : x ∈ X.zeros I) : ∃ z, x ≤ u.pt z ∧ x ∈ u.image z.bot z.top := by
  obtain ⟨S, s⟩ := exists_components k Γ
  obtain ⟨z, l, h⟩ := u.exists_pair (U := ⋂ B ∈ S, ⋂ A ∈ Finset.Icc (B.scale 1) B, ⋂ _ : x ∉ u.image A B, (u.image A B)ᶜ) m
    (isOpen_biInter_finset fun _ _ => isOpen_biInter_finset fun _ _ => isOpen_iInter_of_finite fun _ => u.isClosed_image.isOpen_compl) (by simp)
  obtain ⟨γ, g, s⟩ := s z _ z.on_top
  simp only [Set.mem_iInter] at h
  have := h _ s (γ • z.bot) (by simp [← Lat.sl_smul_scale, z.scale_top_le, z.between.le])
  rw [u.image_smul (γ := ⟨γ, g⟩)] at this
  exact ⟨z, l, by_contra fun n => this n (subset_closure ⟨z, z.between, rfl⟩)⟩

def gen (m : x ∈ X.zeros I) : Pair F k n := (u.exists_general m).choose

theorem le_gen (m : x ∈ X.zeros I) : x ≤ u.pt (u.gen m) := (u.exists_general m).choose_spec.1

theorem mem_image_gen (m : x ∈ X.zeros I) : x ∈ u.image (u.gen m).bot (u.gen m).top := (u.exists_general m).choose_spec.2

theorem mem_image (m : x ∈ X.zeros I) (l : B.scale 1 ≤ A) : x ∈ u.image A B ↔ ∃ γ : Γ, (γ.1 • u.gen m).Between A B :=
  ⟨fun h => (u.pt_mem_image l).1 (Point.mem_of_isClosed u.isClosed_image h (u.le_gen m)), fun ⟨γ, b⟩ => by
    have := u.mem_image_gen m
    rw [← u.image_smul (γ := γ), ← bot_smul, ← top_smul] at this
    exact closure_mono (Set.image_mono fun _ h => Near.between h b) this⟩

def move (x y : X.Point) : Γ := Classical.epsilon fun γ => ∀ (m : x ∈ X.zeros I) (m' : y ∈ X.zeros I), (γ.1 • u.gen m').Near (u.gen m)

theorem near_move (m : x ∈ X.zeros I) (l : x ≤ y) (γ : Γ) : ((γ * u.move x y).1 • u.gen (mem_zeros_of_le m l)).Near (γ.1 • u.gen m) := by
  obtain ⟨δ, h⟩ := (u.mem_image (mem_zeros_of_le m l) (scale_top_le _)).1 (Point.mem_of_isClosed u.isClosed_image (u.mem_image_gen m) l)
  rw [Subgroup.coe_mul, mul_smul, near_smul]
  exact Classical.epsilon_spec (p := fun γ : Γ => ∀ (m : x ∈ X.zeros I) (m' : y ∈ X.zeros I), (γ.1 • u.gen m').Near (u.gen m))
    ⟨δ, fun _ _ => h⟩ m _

theorem eq_of_on (h : (γ.1 • z).LiesOnComponent₂ B) (h' : (δ.1 • z).LiesOnComponent₂ B) : γ = δ := Subtype.ext (h.unique h' γ.2 δ.2)

theorem eq_of_near (h : (γ.1 • z).Near w) (h' : (δ.1 • z).Near w) : γ = δ := eq_of_on (h.between w.on_top) (h'.between w.on_top)

theorem exists_sheet (z : Pair F k n) : ∃ γ : Γ, γ.1 • u.gen (u.pt_mem z) = z := by
  simpa using u.pt_eq.1 ((u.isMax_pt z).eq_of_ge (u.le_gen (u.pt_mem z)))

def sheet (z : Pair F k n) : Γ := (u.exists_sheet z).choose

theorem sheet_spec (m : x ∈ X.zeros I) (e : u.pt z = x) : (u.sheet z).1 • u.gen m = z := by subst e; exact (u.exists_sheet z).choose_spec

theorem sheet_eq (m : x ∈ X.zeros I) (e : u.pt z = x) (h : γ.1 • u.gen m = z) : u.sheet z = γ :=
  eq_of_near (w := z) (by rw [u.sheet_spec m e]; exact .refl z) (by rw [h]; exact .refl z)

@[simp] theorem sheet_smul : u.sheet (γ.1 • z) = γ * u.sheet z :=
  u.sheet_eq (u.pt_mem z) u.pt_smul (by rw [Subgroup.coe_mul, mul_smul, u.sheet_spec _ rfl])

theorem ext_pair (e : u.pt z = u.pt w) (s : u.sheet z = u.sheet w) : z = w := by
  rw [← u.sheet_spec (u.pt_mem w) e, s, u.sheet_spec _ rfl]

theorem exists_lift (m : x ∈ X.zeros I) (c : IsMax x) (γ : Γ) : ∃ z, u.pt z = x ∧ u.sheet z = γ :=
  let ⟨z, e⟩ := u.range.2 ⟨m, c⟩; ⟨(γ * (u.sheet z)⁻¹).1 • z, u.pt_smul.trans e, by rw [sheet_smul]; simp⟩

variable [X.Homog I]

abbrev cover : X.Covering Γ where
  I := I
  move := u.move
  move_mul m l l' := by
    simpa using eq_of_near ((u.near_move (mem_zeros_of_le m l) l' _).trans (u.near_move m l 1)) (u.near_move m (l.trans l') 1)

def piece (A B : Lat F.O F.K n) : u.cover.Piece where
  pts := {p | B.scale 1 ≤ A ∧ ∃ m : p.1 ∈ X.zeros I, (p.2.1 • u.gen m).Between A B}
  mem_Z h := h.2.1
  closed := by
    by_cases l : B.scale 1 ≤ A
    · convert u.isClosed_image (A := A) (B := B) using 1
      exact Set.ext fun x => ⟨fun ⟨γ, _, m, b⟩ => (u.mem_image m l).2 ⟨γ, b⟩, fun h => ((u.mem_image (u.image_subset h) l).1 h).imp fun _ b => ⟨l, _, b⟩⟩
    · simp [l]
  spec := fun ⟨l, m, b⟩ h => ⟨l, _, (u.near_move m h _).between b⟩
  unique := fun ⟨l, _, b⟩ ⟨_, _, b'⟩ => eq_of_on (b.on l) (b'.on l)

abbrev component (B : Lat F.O F.K n) : u.cover.Piece := u.piece (B.scale 1) B

theorem mem_piece : (u.pt z, u.sheet z) ∈ (u.piece A B).pts ↔ B.scale 1 ≤ A ∧ z.Between A B :=
  and_congr_right' ((exists_prop_of_true (u.pt_mem z)).trans (by rw [u.sheet_spec _ rfl]))

theorem mem_component : (u.pt z, u.sheet z) ∈ (u.component B).pts ↔ z.LiesOnComponent₂ B := u.mem_piece.trans (and_iff_right le_rfl)

theorem base_piece (l : B.scale 1 ≤ A) : (u.piece A B).base = u.image A B :=
  Set.ext fun _ => ⟨fun ⟨γ, _, m, b⟩ => (u.mem_image m l).2 ⟨γ, b⟩, fun h => ((u.mem_image (u.image_subset h) l).1 h).imp fun _ b => ⟨l, _, b⟩⟩

theorem piece_le {T U : u.cover.Piece} (h : ∀ z, (u.pt z, u.sheet z) ∈ T.pts → (u.pt z, u.sheet z) ∈ U.pts) : T ≤ U := by
  rintro ⟨x, γ⟩ t
  have all (z) (l : x ≤ u.pt z) : (u.pt z, γ * u.move x (u.pt z)) ∈ U.pts := by
    obtain ⟨w, e, s⟩ := u.exists_lift (u.pt_mem z) (u.isMax_pt z) (γ * u.move x (u.pt z))
    have := h w
    rw [e, s] at this
    exact this (T.spec t l)
  obtain ⟨δ, d⟩ : x ∈ U.base := by_contra fun n => let ⟨z, l, o⟩ := u.exists_pair (T.mem_Z t) U.closed.isOpen_compl n; o ⟨_, all z l⟩
  have l := u.le_gen (T.mem_Z t)
  rwa [mul_right_cancel (U.unique (all _ l) (U.spec d l))]

theorem piece_ext {T U : u.cover.Piece} (h : ∀ z, (u.pt z, u.sheet z) ∈ T.pts ↔ (u.pt z, u.sheet z) ∈ U.pts) : T = U :=
  le_antisymm (u.piece_le fun z => (h z).1) (u.piece_le fun z => (h z).2)

theorem smul_piece : γ • u.piece A B = u.piece (γ.1 • A) (γ.1 • B) := u.piece_ext fun z => by
  rw [Covering.Piece.mem_smul, ← sheet_smul, mem_piece, ← u.pt_smul (γ := γ⁻¹), mem_piece, smul_between]
  simp [← Lat.sl_smul_scale]

theorem smul_component : γ • u.component B = u.component (γ.1 • B) := by rw [smul_piece, Lat.sl_smul_scale]

theorem piece_inf (l : B.scale 1 ≤ A) (l' : B'.scale 1 ≤ A') : u.piece A B ⊓ u.piece A' B' = u.piece (A ⊔ A') (B ⊓ B') :=
  u.piece_ext fun z => by
    have : (B ⊓ B').scale 1 ≤ A ⊔ A' := (Lat.scale_le_scale.2 inf_le_left).trans (le_sup_of_le_left l)
    simp [mem_piece, between_sup_inf, *]

theorem piece_mono (l : B'.scale 1 ≤ A') (a : A' ≤ A) (b : B ≤ B') : u.piece A B ≤ u.piece A' B' :=
  fun _ ⟨_, m, h⟩ => ⟨l, m, h.mono a b⟩

theorem exists_component (m : x ∈ X.zeros I) (γ : Γ) : ∃ B, (x, γ) ∈ (u.component B).pts := ⟨_, le_rfl, m, on_top _⟩

instance : u.cover.Small where
  out y γ := by
    by_cases m : y ∈ X.zeros I
    case neg => exact ⟨⊥, fun x h l => (m (mem_zeros_of_le h l)).elim⟩
    have := (γ.1 • u.gen m).finite_on.to_subtype
    refine ⟨.union (fun B : {B | (γ.1 • u.gen m).LiesOnComponent₂ B} => u.component B) ?_, fun x h l δ e => ?_⟩
    · rintro A B x α β ⟨-, _, a⟩ ⟨-, _, b⟩
      exact Subtype.ext (mul_inv_eq_one.1 (eq_one_of_on (β * α⁻¹).2 A.2 B.2 a (by simpa [mul_smul]))).symm
    · exact Covering.Piece.mem_union.2 ⟨⟨_, e ▸ (u.near_move h l δ).between (on_top _)⟩, le_rfl, h, on_top _⟩

theorem exists_open (z : Pair F k n) : ∃ U, IsOpen U ∧ ∀ w, u.pt w ∈ U ↔ ∃ γ : Γ, z.Near (γ.1 • w) := by
  obtain ⟨S, s⟩ := exists_components k Γ
  refine ⟨⋂ B ∈ S, ⋂ A ∈ Finset.Icc (B.scale 1) B, ⋂ _ : u.pt z ∉ u.image A B, (u.image A B)ᶜ,
    isOpen_biInter_finset fun _ _ => isOpen_biInter_finset fun _ _ => isOpen_iInter_of_finite fun _ => u.isClosed_image.isOpen_compl, fun w => ?_⟩
  simp only [Set.mem_iInter, Set.mem_compl_iff, not_imp_not, Finset.mem_Icc]
  refine ⟨fun h => ?_, fun ⟨γ, h⟩ B _ A l => ?_⟩
  · obtain ⟨γ, g, s⟩ := s w _ w.on_top
    have := h _ s (γ • w.bot) (by simp [← Lat.sl_smul_scale, w.scale_top_le, w.between.le])
    rw [u.image_smul (γ := ⟨γ, g⟩)] at this
    obtain ⟨δ, b⟩ := (u.pt_mem_image w.scale_top_le).1 (this (subset_closure ⟨w, w.between, rfl⟩))
    exact ⟨δ⁻¹, by simpa using (near_smul (γ := δ.1⁻¹)).2 b⟩
  · rw [← u.pt_smul (γ := γ), u.pt_mem_image l.1, u.pt_mem_image l.1]
    exact Exists.imp fun _ => (near_smul.2 h).between

end RamanujanBound.Uniformisation
