import Gln.GaussianModel.Varieties.CycleClasses.Family
import Gln.GaussianModel.Cohomology.Classes.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function CategoryTheory Filter

variable {k R σ : Type} {I : Type*} [Field k] [Ring R] [Algebra k R] [Norm R] [Neumann R] {X : Variety k} {o : Order I} {x : I → X.System σ}

theorem dim_ker_of_exact {A B C : X.Rep R} [Spaced A] [Spaced B] {u : A ⟶ B} {v : B ⟶ C} (e : Exact u.hom v.hom ∧ Surjective v.hom) (g) :
    dim (Rep.ker u) g = dim A g - dim B g + dim C g := by
  have := linearMapRealRank_add_of_exact (Rep.part_exact e.1 g)
  rw [linearMapRealRank_of_surjective (Rep.part_surjective e.2 g)] at this
  rw [dim_ker]; unfold dim; linarith

theorem good_of_ray {A B : X.Rep R} (u : A ⟶ B) {g h} (a : X.Ample h) (b : ∀ n : ℕ, Bijective (u.part (g + n • h))) : A.Good g ↔ B.Good g := by
  have i := (Mod.isoOn_univ u.mod).2 ⟨Rep.null_ker_of_ray u a fun n => (b n).1, Rep.null_coker_of_ray u a fun n => (b n).2⟩
  have l := Rep.like_of_isoOn u i
  have k (A : X.Rep R) : A.Good g ↔ Bijective (A.toH.part g) ∧ ∀ i, A.cohomologyDegreePart (i + 1) g = ⊥ := ⟨fun h => ⟨Rep.bijective_toCohomology_part h, h.higher⟩, fun h =>
    .of (fun m d t => congr($((injective_iff_map_eq_zero _).1 h.1.1 ⟨m, d⟩ (Rep.Part.ext (toH_eq_zero.2 t))).val))
      (fun c d => have ⟨m, e⟩ := h.1.2 ⟨c, d⟩; ⟨m.1, congr(($e).val)⟩) h.2⟩
  have c : Bijective (Rep.mapH u 0).hom := Mod.mapH_bijective i 0
  replace b : Bijective (u.part g) := by have := b 0; rwa [zero_smul, add_zero] at this
  rw [k, k]
  exact and_congr ((Bijective.of_comp_iff' ⟨Rep.part_injective c.1 g, Rep.part_surjective c.2 g⟩ _).symm.trans (Bijective.of_comp_iff (B.toH.part g) b))
    (forall_congr' fun _ => ⟨l.degreeCohomology_eq_bot_of_like, l.symm.degreeCohomology_eq_bot_of_like⟩)

namespace Family
variable {A B C M G : Family X R I} {m : ℕ}

theorem Near.of_surjective (f : ∀ i, A i ⟶ B i) (s : ∀ i, Surjective (f i).hom) (c : C.Small o x) (l : ∀ i g, dim (A i) g ≤ dim (B i) g + dim (C i) g) : Near o x A B :=
  .of f (c.of_le fun i g => by linarith [(seq_ker _ (s i)).dim g, l i g])
    (small_of_zero fun i g => by rw [dim_coker, linearMapRealRank_of_surjective (Rep.part_surjective (s i) g), dim, sub_self])

theorem Near.of_ray (f : ∀ i, A i ⟶ B i) (b : ∀ᶠ j : ℤ in atTop, ∀ i, Bijective ((f i).part (j • (x i).deg))) : Near o x A B :=
  .of f (b.mono fun _ b => o.le o.zero fun i => by rw [dim_ker, linearMapRealRank_of_injective (b i).1, dim, sub_self])
    (b.mono fun _ b => o.le o.zero fun i => by rw [dim_coker, linearMapRealRank_of_surjective (b i).2, dim, sub_self])

theorem EventuallyRegularSections.left (s : ∀ i, Seq (A i) (B i) (C i)) (b : B.EventuallyRegularSections x) (c : C.EventuallyRegularSections x) : A.EventuallyRegularSections x :=
  (b.and c).mono fun _ h i => have ⟨u, v, a, e, s⟩ := s i; Mod.good₁ (f := u.mod) (g := v.mod) a e s (h.1 i) (h.2 i)

theorem EventuallyRegularSections.middle (s : ∀ i, Seq (A i) (B i) (C i)) (a : A.EventuallyRegularSections x) (c : C.EventuallyRegularSections x) : B.EventuallyRegularSections x :=
  (a.and c).mono fun _ h i => have ⟨u, v, a, e, s⟩ := s i; Mod.good₂ (f := u.mod) (g := v.mod) a e s (h.1 i) (h.2 i)

theorem EventuallyRegularSections.twist (h : M.EventuallyRegularSections x) (j : ℤ) : (M.twist x j).EventuallyRegularSections x :=
  ((tendsto_atTop_add_const_right _ j tendsto_id).eventually h).mono fun _ h i => Mod.good_twist.2 (by simpa [add_smul] using h i)

theorem EventuallyRegularSections.regularFrom (h : M.EventuallyRegularSections x) : ∀ᶠ j : ℤ in atTop, ∀ i, (M i).RegularFrom (x i).deg (j • (x i).deg) :=
  (eventually_forall_ge_atTop.2 h).mono fun j h i n => .of_good (by simpa [add_smul] using h (j + n) (by omega) i) inferInstance inferInstance

variable (amp : ∀ i, X.Ample (x i).deg)

include amp in
theorem EventuallyRegularSections.isSheaf (h : M.EventuallyRegularSections x) (i) : (M i).IsSheaf := (h.regularFrom.exists.choose_spec i).isSheaf (amp i)

variable [X.Projective] {y : I → ClassSpace X R}

variable (o x) in
inductive Res : ℕ → Family X R I → (I → ClassSpace X R) → Prop
  | zero {M : Family X R I} : M.EventuallyRegularSections x → Res 0 M fun i => (M i).cl
  | succ {m : ℕ} {y : I → ClassSpace X R} {A B M : Family X R I} (u : ∀ i, A i ⟶ B i) (v : ∀ i, B i ⟶ M i) : Res m A y → B.EventuallyRegularSections x →
    (∀ i, Exact (u i).hom (v i).hom ∧ Surjective (v i).hom) → Small o x ⟨fun i => Rep.ker (u i)⟩ → Res (m + 1) M fun i => (B i).cl - y i

theorem Res.cast {z} (h : Res o x m M y) (e : ∀ i, y i = z i) : Res o x m M z := funext e ▸ h

theorem Res.regular [Fintype σ] [LinearOrder σ] (h : Res o x m M y) : M.Regular o x := by
  induction h with
  | zero h => exact h.regular
  | succ u v _ b e s a =>
    exact .right (A := ⟨fun i => Rep.image (u i)⟩) (fun i => ⟨Rep.fromImage _, v i, Subtype.val_injective,
      fun m => ((e i).1 m).trans (Set.ext_iff.1 Subtype.range_val m).symm, (e i).2⟩) (.right (fun i => seq_image (u i)) s.regular a) b.regular

include amp

theorem Res.ker (h : Res o x m A y) (g : G.EventuallyRegularSections x) (b : B.EventuallyRegularSections x) (q : ∀ i, Variety.Rep.prod (A.obj i) (G.obj i) ⟶ B.obj i) (s : ∀ i, Surjective (q i).hom) :
    Res o x m ⟨fun i => Rep.ker (q i)⟩ fun i => y i + (G i).cl - (B i).cl := by
  have key {A : Family X R I} (a : A.EventuallyRegularSections x) (q : ∀ i, Variety.Rep.prod (A.obj i) (G.obj i) ⟶ B.obj i) (s : ∀ i, Surjective (q i).hom) :
      EventuallyRegularSections x ⟨fun i => Rep.ker (q i)⟩ ∧ ∀ i, (Rep.ker (q i)).cl = (A i).cl + (G i).cl - (B i).cl := by
    have : EventuallyRegularSections x ⟨fun i => Rep.ker (q i)⟩ := .left (B := ⟨fun i => (A i).prod (G i)⟩) (fun i => seq_ker _ (s i)) (.middle (fun _ => seq_prod ..) a g) b
    refine ⟨this, fun i => ?_⟩
    rw [← ClassSpace.cl_prod (a.isSheaf amp i) (g.isSheaf amp i), (seq_ker _ (s i)).short.cl (this.isSheaf amp i) (b.isSheaf amp i), add_sub_cancel_right]
  cases h with
  | zero a => exact (Res.zero (key a q s).1).cast (key a q s).2
  | @succ m y A' C _ u v h c e t =>
    let w (i) : (C i).prod (G i) ⟶ (A i).prod (G i) := Rep.pair (Rep.fst .. ≫ v i) (Rep.snd ..)
    have onto (i) : Surjective (w i).hom := (e i).2.prodMap surjective_id
    obtain ⟨k, l⟩ := key c (fun i => w i ≫ q i) fun i => (s i).comp (onto i)
    refine (Res.succ (B := ⟨fun i => Rep.ker (w i ≫ q i)⟩) (M := ⟨fun i => Rep.ker (q i)⟩) (fun i => Variety.Rep.lift (u i ≫ Rep.inl ..) fun m =>
      (congrArg (fun a => q i (a, 0)) ((e i).1.apply_apply_eq_zero m)).trans (q i).hom.map_zero) (fun i => Variety.Rep.lift (Rep.fromKer (w i ≫ q i) ≫ w i) Subtype.prop) h k
      (fun i => ⟨fun m => ⟨fun z => ?_, ?_⟩, fun m => ?_⟩) (t.of_le fun i => ?_)).cast fun i => by dsimp only; rw [l]; module
    · exact (((e i).1 m.1.1).1 congr(($z).1.1)).imp fun _ h => Subtype.ext (Prod.ext h congr(($z).1.2).symm)
    · rintro ⟨a, rfl⟩; exact Subtype.ext (Prod.ext ((e i).1.apply_apply_eq_zero a) rfl)
    · obtain ⟨n, h⟩ := onto i m.1
      exact ⟨⟨n, (congrArg (q i) h).trans m.2⟩, Subtype.ext h⟩
    · exact dim_le_of_injective (Rep.lift (Rep.fromKer _) fun m => congr($(m.2).1.1)) fun _ _ h => Subtype.ext congr(($h).1)

theorem Res.schanuel (h : Res o x (m + 1) M y) (g : G.EventuallyRegularSections x) (p : ∀ i, G i ⟶ M i) (s : ∀ i, Surjective (p i).hom)
    (proj : ∀ i (B : X.Rep R) (v : B ⟶ M i), Surjective v.hom → ∃ l, l ≫ v = p i) :
    ∃ K, Res o x m K (fun i => (G i).cl - y i) ∧ Near o x K ⟨fun i => Rep.ker (p i)⟩ := by
  obtain _ | @⟨_, z, A, B, _, u, v, h, b, e, t⟩ := h
  choose l hl using fun i => proj i _ (v i) (e i).2
  obtain rfl := funext hl
  have onto (i) : Surjective (Rep.copair (u i) (l i)).hom := fun n => by
    obtain ⟨c, h⟩ := s i (v i n)
    obtain ⟨a, h⟩ := ((e i).1 (n - l i c)).1 ((map_sub ..).trans (sub_eq_zero.2 h.symm))
    exact ⟨(a, c), eq_sub_iff_add_eq.1 h⟩
  refine ⟨_, (h.ker amp g b _ onto).cast fun i => by dsimp only; module, .of_surjective (fun i => Rep.lift (Rep.fromKer _ ≫ Rep.snd ..) fun m => ?_) (fun i c => ?_) t fun i d => ?_⟩
  · have := congrArg (v i).hom (show u i m.1.1 + l i m.1.2 = 0 from m.2)
    rwa [map_add, (e i).1.apply_apply_eq_zero, zero_add, map_zero] at this
  · obtain ⟨a, h⟩ := ((e i).1 (l i c.1)).1 c.2
    exact ⟨⟨(-a, c.1), show (u i).hom (-a) + l i c.1 = 0 by rw [map_neg, h, neg_add_cancel]⟩, rfl⟩
  · linarith [(seq_ker _ (onto i)).dim d, (seq_ker _ (s i)).dim d, (seq_prod (A i) (G i)).dim d, dim_ker_of_exact (e i) d]

end Family

end GaussianVarieties.Class
