import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.RoundingHypotheses
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.NearlyAdditiveFunctions

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees Topology
open Filter (Tendsto)

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n H w b V W k : ℕ} {K : ℝ} {c : ℕ → ℝ} {A : Nets κ n} {S : ι → A.Parts} {R : A.Parts} {ν : Sides ι κ}

section
variable {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D] {N : A.Mod C}

section
omit [Fintype κ]
variable {M L P : A.Mod D} (h : Inherits M N)
include h

theorem Inherits.tors (t : Tors S N) : Tors S M := fun i => (t i).imp fun k => h 0 _ ((S i).pow_mem k)

theorem Inherits.kills {p} (t : N.Kills (R.ideal p)) : M.Kills (R.ideal p) := fun a d s m => h d s ((R.isIdeal p).le d m) (t · d s m) a

theorem Inherits.ext : L.Ext M P → Inherits L N ∧ Inherits P N := fun ⟨u, v, e⟩ => have := e.mono; have := e.epi
  ⟨fun d s m z a => Mod.act_eq_zero_of_mono u (Forms.mem_hom m) (h d s m z a), fun d s m z a => Mod.act_eq_zero_of_epi v (Forms.mem_hom m) (h d s m z a)⟩

end

variable [NeZero n] [SemiLength C] [SemiLength D] {M P : ℕ → A.Mod D} (h : Cuts R H w K c b V k N M P)
include h

theorem Cuts.step {j} (l : j ≤ k) : Inherits (M j) N := Nat.decreasingInduction (fun j l m => (m.ext (h.ext j l)).2) h.inherits l

theorem Cuts.piece {j} (l : j < k) : Inherits (P j) N := ((h.step l).ext (h.ext j l)).1

theorem Cuts.adds {F : A.Mod D → ℝ} (f : Adds S W F) (o : W + n ≤ b) (t : Tors S N) : ∀ j ≤ k, A.defect W (M j) = 0 ∧ F (M j) = ∑ j ∈ range j, F (P j)
  | 0, l => by
    have z {V} (l : V ≤ b) : A.size V (M 0) = 0 := ((A.size_mono _ l).trans h.zero.le).antisymm (size_nonneg ..)
    exact ⟨le_antisymm (by simpa [z o] using A.defect_le_size W (M 0)) (defect_nonneg ..), by simpa [z (le_of_add_le_left o)] using f.abs_le ((h.step l).tors t)⟩
  | j + 1, l => by
    obtain ⟨p, q⟩ := Cuts.adds f o t j (by omega)
    obtain ⟨_, _, s⟩ := h.ext j l
    have z := ((A.defect_mono _ (le_of_add_le_left o)).trans (h.regular j l).le).antisymm (defect_nonneg ..)
    have := f.ext ((h.step l).tors t) s.ext
    dsimp only at z
    simp only [p, z, add_zero, mul_zero, abs_nonpos_iff] at this
    exact ⟨by linarith [A.defect_short W s, A.defect_nonneg W (M (j + 1))], by rw [sum_range_succ]; linarith⟩

end

variable {Λ : Type} {𝒰 : Ultrafilter Λ} {C D : Λ → LenCat ℚ} {N : A.Mod (BddFamily 𝒰 (C ·))}

theorem isBdd_of_size {X : ∀ i, D i} (h : ∀ i, len (X i) ≤ V * A.size V (N.term i)) : isBdd 𝒰 (D ·) X :=
  ⟨_, (((A.tendsto_size V N).const_mul (V : ℝ)).eventually_le_const (lt_add_one _)).mono fun i => (h i).trans⟩

theorem Functional.tendsto (F : Functional S ν W) (t : Tors S N) :
    Tendsto (fun i => F (N.term i).ranks) 𝒰 (𝓝 (Filter.limUnder 𝒰 fun i => F (N.term i).ranks)) := by
  have := ((A.tendsto_size W N).const_mul (W : ℝ)).eventually_le_const (lt_add_one _)
  obtain ⟨x, -, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => F (N.term i).ranks)
    (this.mono fun i l => _root_.abs_le.1 ((F.valid.abs_le (t.map _)).trans l))
  exact tendsto_nhds_limUnder ⟨x, h⟩

theorem exists_lagrangeInterpolant {r} {T : ∀ i, (poly r).Mod (C i) ⥤ D i} (h : ∀ i, IsRoundingFunctor w K c (T i)) :
    ∃ z, IsRoundingFunctor w K c (BddFamily.lift 𝒰 (fun i => Mod.mapFunctor _ (BddFamily.eval 𝒰 (C ·) i) ⋙ T i) z) := by
  have s (P : (poly r).Mod (BddFamily 𝒰 (C ·))) := (tendsto_finsetSum (range w) fun j _ => (P.obj j).tendsto_len).const_mul K
  have z (P : (poly r).Mod (BddFamily 𝒰 (C ·))) : isBdd 𝒰 (D ·) fun i => (T i).obj (P.term i) :=
    ⟨K * ∑ j ∈ range w, len (P.obj j) + 1, ((s P).eventually_le_const (lt_add_one _)).mono fun i => ((h i).len_le (P.term i)).trans⟩
  let U := BddFamily.lift 𝒰 (fun i => Mod.mapFunctor _ (BddFamily.eval 𝒰 (C ·) i) ⋙ T i) z
  refine ⟨z, fun {_ Q S} u v e => ?_, fun P => le_of_tendsto_of_tendsto' (U.obj P).tendsto_len (s P) fun i => (h i).len_le _, fun P =>
    le_of_tendsto_of_tendsto' ((U.obj P).tendsto_len.sub (tendsto_finsetSum _ fun j _ => (P.obj j).tendsto_len.const_mul _)).abs
      ((tendsto_finsetSum _ fun _ _ => P.tendsto_homology _ _).const_mul K) fun i => (h i).len_near (P.term i)⟩
  have (i : Λ) := (h i).exact ((Mod.mapFunctor _ (BddFamily.eval 𝒰 (C ·) i)).map u) ((Mod.mapFunctor _ _).map v) fun a =>
    have := (e a).1; ⟨(BddFamily.eval 𝒰 (C ·) i).map_epi (v.app a), _, (e a).2.2.map (BddFamily.eval 𝒰 (C ·) i)⟩
  exact ⟨tendsto_nhds_unique ((BddFamily.tendsto_rank (U.map v)).congr fun i => (this i).1) (U.obj S).tendsto_len,
    tendsto_nhds_unique (((BddFamily.tendsto_rank (U.map u)).add (U.obj S).tendsto_len).congr fun i => (this i).2) (U.obj Q).tendsto_len⟩

variable [NeZero n]

omit [Fintype κ] [NeZero n] in
theorem Inherits.of_term {M : A.Mod (BddFamily 𝒰 (D ·))} (h : ∀ i, Inherits (M.term i) (N.term i)) : Inherits M N :=
  fun d s m z a => BddFamily.hom_ext fun i => h i d s m (fun a => congr(($(z a)).hom i)) a

theorem Rounds.of_term {M : A.Mod (BddFamily 𝒰 (D ·))} (h : ∀ i, Rounds H w K c b V (N.term i) (M.term i)) : Rounds H w K c b V N M := by
  choose T _ r X p q z o l using h
  obtain ⟨y, r⟩ := exists_lagrangeInterpolant (𝒰 := 𝒰) r
  have t {X Y : BddFamily 𝒰 (D ·)} (f : X ⟶ Y) : Tendsto (fun i => isoError (f.hom i)) 𝒰 (𝓝 (isoError f)) := by
    simpa [isoError_map (NullSerreQuotient.Q _)] using Ultra.tendsto_isoError f
  let Z := (A.grid.rays H N).map (BddFamily.lift 𝒰 _ y)
  let e (i) : (trunc (b + n)).obj ((A.grid.rays H (N.term i)).map (T i)) ≅ ((trunc (b + n)).obj Z).term i :=
    (trunc _).mapIso (Mod.isoMk (N := Z.term i) (fun _ => .refl _) fun m => (Category.comp_id _).trans <| .trans (congrArg (T i).map <| Mod.hom_ext fun l =>
      (A.grid.rays_act H (N.term i) m l).trans congr(($(A.grid.rays_act H N m l)).hom i).symm) (Category.id_comp _).symm) ≪≫ (truncIso ..).symm
  refine ⟨_, inferInstance, r, .family X fun a => isBdd_of_size (o · a), Mod.familyHom fun i => p i ≫ (e i).hom, Mod.familyHom q, .of_term z,
    fun a => le_of_tendsto_of_tendsto' (BddFamily.tendsto_len _) ((A.tendsto_size V N).const_mul _) (o · a),
    fun a m => le_of_tendsto_of_tendsto' ((t _).add (t _)) ((A.tendsto_defect V N).const_mul _) fun i => .trans (add_le_add ?_ le_rfl) (l i a m)⟩
  exact (isoError_comp_le ((p i).app a) ((e i).hom.app a)).trans (by rw [isoError_of_isIso ((e i).hom.app a), add_zero])

theorem Cuts.family {M P : ∀ i, ℕ → A.Mod (D i)} (h : ∀ i, Cuts R H w K c b V k (N.term i) (M i) (P i)) :
    ∃ M' P' : ℕ → A.Mod (BddFamily 𝒰 (D ·)), Cuts R H w K c b V k N M' P' ∧ ∀ j < k, ∀ i, (P' j).term i = P i j := by
  have o {j} (l : j ≤ k) (a i) : len ((M i j).obj a) ≤ V * A.size V (N.term i) := Nat.decreasingInduction
    (fun j l m => let ⟨_, _, s⟩ := (h i).ext j l; .trans (by simp [s.len_eq]) m) ((h i).bounded a) l
  have x (j) (l : j ≤ k) : ∃ X : A.Mod (BddFamily 𝒰 (D ·)), ∀ i, X.term i = M i j := ⟨.family (M · j) fun a => isBdd_of_size (o l a), fun _ => rfl⟩
  have y (j) (l : j < k) : ∃ X : A.Mod (BddFamily 𝒰 (D ·)), ∀ i, X.term i = P i j := ⟨.family (P · j) fun a => isBdd_of_size (N := N) (V := V) fun i =>
    let ⟨_, _, s⟩ := (h i).ext j l; .trans (by simp [s.len_eq]) (o l a i), fun _ => rfl⟩
  have := (x k le_rfl).nonempty
  choose! X x using x
  choose! Y y using y
  refine ⟨X, Y, ⟨.of_term fun i => x k le_rfl i ▸ (h i).rounds, tendsto_nhds_unique (A.tendsto_size ..) (by simp [x, (h _).zero]),
    .of_term fun i => x k le_rfl i ▸ (h i).inherits, fun a => le_of_tendsto_of_tendsto' (BddFamily.tendsto_len _) ((A.tendsto_size V N).const_mul _)
      fun i => show len (((X k).term i).obj a) ≤ _ from x k le_rfl i ▸ (h i).bounded a, fun j l => Mod.ext_of_term fun i => ?_,
    fun j l => tendsto_nhds_unique (A.tendsto_defect ..) (by simp [y j l, (h _).regular j l]), fun j l a d s m => BddFamily.hom_ext fun i =>
      (y j l i ▸ (h i).side j l) a d s m⟩, y⟩
  rw [y j l, x j l.le, x (j + 1) l]; exact (h i).ext j l

end SteinbergForms.Lifting.Nets
