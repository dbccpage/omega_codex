import Gln.GaussianModel.Varieties.Heart.Sheaf.LocalOperators
import Gln.GaussianModel.Varieties.Heart.StabilityCondition.MiddleImage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked MulOpposite
open Fintype (card)
open FormsAsCovers.Hall.Angles (RankFn)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α β V W σ : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] {n m l l' k : ℕ} [NeZero n] {s : Scale S.width}
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Fintype σ] [LinearOrder σ] {θ : ℝ} {a b b' c : ℤ} {g g' : X.G} {A E Y : FiniteComplexes X R} {L : Layers X}

theorem kosHom_map {x : σ → Module.End R V} {y : σ → Module.End R W} {f : V →ₗ[R] W} (inj : Function.Injective f) (comm : ∀ j v, f (x j v) = y j (f v)) (U B : ℤ → _) :
    kosHom y (U · |>.map f) (B · |>.map f) a = kosHom x U B a := by
  have : kos y ∘ₗ f.compLeft _ = f.compLeft _ ∘ₗ kos x := LinearMap.ext fun _ => funext (by simp [kos_apply, comm])
  have rank (a) : kosRank y (U · |>.map f) (B · |>.map f) a = kosRank x U B a := by
    rw [kosRank, ← map_rows, ← map_rows, ← map_comp, this, map_comp, excess_map_of_injective₂ (f := f.compLeft _) inj.comp_left]; rfl
  simp only [kosHom, rank, excess_map_of_injective₂ inj]

theorem Close.excess_le_of_close₂ {A B A' B' : Submodule R V} [FinDim R A] [FinDim R A'] [FinDim R B'] {δ} (p : Close δ A A') (q : Close δ B B') : exc A B ≤ exc A' B' + 2 * δ := by
  linarith [excess_triangle₅ (A := A) (D := B) A', excess_triangle₅ (A := A') (D := B) B', p.1, q.2]

theorem Close.symm {A B : Submodule R V} {δ} (h : Close δ A B) : Close δ B A := ⟨h.2, h.1⟩

theorem Close.map {A B : Submodule R V} [FinDim R A] [FinDim R B] {δ} (h : Close δ A B) (f : V →ₗ[R] W) : Close δ (A.map f) (B.map f) := ⟨excess_map_le₄.trans h.1, excess_map_le₄.trans h.2⟩

theorem Close.rows {A B : Submodule R V} [FinDim R A] [FinDim R B] {δ} (h : Close δ A B) : Close (card α * δ) (rows α A) (rows α B) :=
  ⟨by grw [excess_pi₂, h.1], by grw [excess_pi₂, h.2]⟩

theorem kosHom_close (x : σ → Module.End R V) {U B U' B' : ℤ → Submodule R V} [∀ a, FinDim R (U a)] [∀ a, FinDim R (B a)] [∀ a, FinDim R (U' a)] [∀ a, FinDim R (B' a)] {δ}
    (h : ∀ i, a ≤ i → i ≤ a + 2 → Close δ (U i) (U' i) ∧ Close δ (B i) (B' i)) : kosHom x U B a ≤ kosHom x U' B' a + 6 * card (Finset σ) * δ := by
  have rank (i) (p : a ≤ i) (q : i ≤ a + 1) : kosRank x U' B' i ≤ kosRank x U B i + _ :=
    ((h i p (by omega)).1.symm.rows.map (kos x)).excess_le_of_close₂ (h (i + 1) (by omega) (by omega)).2.symm.rows
  have ⟨p, q⟩ := h (a + 1) (by omega) (by omega)
  grw [kosHom, kosHom, p.excess_le_of_close₂ q]; linarith [rank a le_rfl (by omega), rank (a + 1) (by omega) le_rfl]

namespace View
variable {w : View X R n}

theorem yields_top (h : Fit n w.b a (Free R α g)) : w.Yields a (𝟙 (sheaf R α g)) (rows α (w.probe.deg (w.degree a g))) := by
  simpa [Probe.ker] using yields_matrix (f := 𝟙 _) h h (m := 0) (p := fun _ _ => zero_mem _) ⟨by simp [matrix_zero], by rw [matrix_zero, RankFn.zero, add_zero, RankFn.r_id]⟩

theorem Yields.zero {f : E ⟶ sheaf R α g} {U} (h : w.Yields a f U) : w.Yields a (0 : E ⟶ sheaf R α g) ⊥ := by
  simpa [matrix_zero] using h.push h.1 (m := 0) fun _ _ => zero_mem _

end View

def Core.error {τ : Stability (FiniteComplexes X R)} {f : E ⟶ Y} (C : Core τ f) (F : RankFn (FiniteComplexes X R)) : ℝ := F.r f - F.dim C.I + 2 * (F.dim C.P + F.dim C.Q)

theorem Core.le_error {τ : Stability (FiniteComplexes X R)} {f : E ⟶ Y} (C : Core τ f) (F : RankFn (FiniteComplexes X R)) : F.dim C.P + F.dim C.Q ≤ C.error F := by
  have := F.le_comp_add C.cone C.i
  grw [C.fac, F.right, F.left] at this
  unfold error; linarith [F.exact C.cocone, F.le_src C.j]

theorem linear_le (F : RankFn ((Axes.space S.width).Mod R)) {A E I Y B P Q} {u : A ⟶ E} {f : E ⟶ Y} {v : Y ⟶ B} {p : A ⟶ I} {i : I ⟶ B} {q : I ⟶ P} {j : Q ⟶ I}
    (fac : p ≫ i = u ≫ f ≫ v) (s : IsTri p q) (t : IsTri j i) (φ : _ → Matrix α α ℤ) : F.r (Angles.linearOn φ a (a + 1) I) ≤
      F.r (Angles.linearOn φ a (a + 1) E ≫ biproduct.map fun _ => (Twist R _ (a + 1)).map f) + card α * (F.dim ((Twist R _ a).obj P) + F.dim ((Twist R _ (a + 1)).obj Q)) := by
  have nat {A B} (f : A ⟶ B) : biproduct.map (fun _ => (Twist R S.width a).map f) ≫ Angles.linearOn φ a (a + 1) B =
      Angles.linearOn φ a (a + 1) A ≫ biproduct.map fun _ => (Twist R _ (a + 1)).map f := biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ fun _ => by
    simp only [Angles.linearOn, Category.assoc, biproduct.map_π, biproduct.matrix_π_assoc, biproduct.matrix_π, biproduct.ι_desc_assoc, biproduct.ι_desc, biproduct.ι_map_assoc,
      Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, (Angles.twists (Axes.space S.width) R).natural]
  have le := F.le_of_eq_comp (g := Angles.linearOn φ a (a + 1) E ≫ biproduct.map fun _ => (Twist R _ (a + 1)).map f) (biproduct.map fun _ => (Twist R _ a).map u)
    (biproduct.map fun _ => (Twist R _ (a + 1)).map v)
    (f := (biproduct.map fun _ => (Twist R _ a).map p) ≫ Angles.linearOn φ a (a + 1) I ≫ biproduct.map fun _ => (Twist R _ (a + 1)).map i) <| by
      simp only [Category.assoc, reassoc_of% nat]
      exact _ ≫= biproduct.hom_ext _ _ (by simp [← Functor.map_comp, fac])
  have x := F.sylvester (biproduct.map fun _ => (Twist R _ a).map p) (Angles.linearOn φ a (a + 1) I ≫ biproduct.map fun _ => (Twist R _ (a + 1)).map i)
  have y := F.sylvester (Angles.linearOn φ a (a + 1) I) (biproduct.map fun _ => (Twist R _ (a + 1)).map i)
  simp only [F.r_map, F.dim_biproduct, ← F.exact (s.map (Twist R _ a)), ← F.exact (t.map (Twist R _ (a + 1))), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at x y
  grw [← F.le_tgt ((Twist R _ a).map q), ← F.le_src ((Twist R _ (a + 1)).map j)]; linarith

namespace Setup
variable (Z : Setup X R n m s) (G : Rig R s 0 l) (z : Place X R n) (near : ∀ i, k + L.ht i ≤ n) {f : E ⟶ sheaf R α (c • (polar X n).deg)}
include near

theorem kosHom_le {g : A ⟶ _} {u : _ ⟶ Y} (C : Core Z.σ (f ≫ u)) (x : ∀ F : RankFn _, F.IsExact g u) (le : 0 ≤ a ∧ a + 3 ≤ s.v) {U V : ℤ → _}
    (h : ∀ i, a ≤ i → i ≤ a + 2 → (G.view z L k).Yields i f (U i) ∧ (G.view z L k).Yields i g (V i)) :
    kosHom (fun j => (G.view z L k).inner (1 ⊗ₜ (polar X n).val j)) U V a ≤ card (Finset (Fin (S.width + 1))) *
      (C.error ((G.view z L k).rank a) + C.error ((G.view z L k).rank (a + 1)) + C.error ((G.view z L k).rank (a + 1 + 1))) := by
  have := Z.small; have := pi_gt_three
  have b := (Z.turns_up z near).between C.between
  have key := (centred_gauge (R := R) (θ := 0) fun i : Fin (_ + 1) × Fin 2 => i.1.is_le.trans G.short).koszul (E := (G.view z L k).Ψ.obj C.I) (n := a) b.2 b.1 (by grind)
  change _ * (G.view z L k).F.dim _ ≤ (G.view z L k).F.r _ + (G.view z L k).F.r _ at key
  revert U V key; generalize G.view z L k = w; intro U V h key
  have rank (i) (p : a ≤ i) (q : i ≤ a + 1) := (linear_le (a := i) w.F (u := w.Ψ.map C.a) (f := w.Ψ.map (f ≫ u)) (v := w.Ψ.map C.b) (by simp only [← w.Ψ.map_comp, C.fac])
    (C.cone.map w.Ψ) (C.cocone.map w.Ψ) State.koszul).trans (add_le_add_left ((h i p (by omega)).1.koszul (h _ (by omega) (by omega)).2 (x _)) _)
  have ⟨p, q⟩ := h (a + 1) (by omega) (by omega)
  grw [kosHom, ← p.exc q (x _), ← C.le_error (w.rank a), ← C.le_error (w.rank (a + 1 + 1))]
  have pos (a E) := mul_nonneg (card (Finset (Fin (S.width + 1)))).cast_nonneg (w.F.dim_nonneg ((Twist R _ a).obj (w.Ψ.obj E)))
  simp only [Core.error, kosRank, RankFn.comap_dim, Functor.comp_obj]
  linarith [rank a le_rfl (by omega), rank (a + 1) (by omega) le_rfl, pos a C.Q, pos (a + 1) C.P, pos (a + 1) C.Q, pos (a + 1 + 1) C.P]

theorem kosHom_sub {q : _ ⟶ Y} (t : IsTri f q) (high : Z.σ.above (-0.1) Y) (p : A ⟶ E) (low : Z.σ.below (π / 6) A) (le : 0 ≤ a ∧ a + 3 + l ≤ s.v ∧ m ≤ c) {U : ℤ → _} {δ}
    (h : ∀ i, a ≤ i → i ≤ a + 2 → (G.view z L k).Yields i f (U i) ∧ ((G.view z L k).rank i).r f ≤ ((G.view z L k).rank i).r (p ≫ f) + δ) :
    kosHom (fun j => (G.view z L k).inner (1 ⊗ₜ (polar X n).val j)) U ⊥ a ≤ card (Finset (Fin (S.width + 1))) * (3 * δ) := by
  have := Z.small; have := pi_gt_three
  obtain ⟨Q, j, tj⟩ := IsTri.cocone (Z.σ.loι (π / 6) E ≫ f)
  obtain ⟨_, tq⟩ := tj.rot
  obtain ⟨_, _, o, -⟩ := (Z.σ.isTri ..).exists_octahedron t tq
  have hq : Z.σ.above (0.9 * π) Q := ((o.isExt.above₂ (Z.σ.above_hi ..).mono high).shift (-1)).of_iso (shiftShiftNeg ..)
  obtain ⟨u, rfl⟩ := (Z.σ.isTri (π / 6) E).lift p (low.perp (Z.σ.above_hi ..) le_rfl _)
  let C : Core Z.σ (f ≫ 𝟙 _) := ⟨Z.σ.loι .., 𝟙 _, by simp, ⟨_, Pretriangulated.contractible_distinguished _⟩, tj,
    ((t.isExt.above₁ (θ := -0.1) (Z.narrow_free le.2.2).1.mono high).between_lo _).mono⟩
  have err (i) (p : a ≤ i) (q : i ≤ a + 2) : C.error ((G.view z L k).rank i) ≤ δ := by
    have zero : ((G.view z L k).rank i).dim Q = 0 := (G.rank_eq ..).trans <| Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ <| by
      rw [RankFn.r_id, RankFn.comap_dim, FormsAsCovers.Hall.Angles.dim_rankFn]; exact (s.lines R).rk_of_above ((Z.turns z near (abs_le.2 (by omega))).above hq)
    grw [Core.error, congrArg (RankFn.r _) (Category.comp_id f), (h i p q).2, RankFn.left, RankFn.left, RankFn.le_tgt, zero, RankFn.dim_zero _ (A := C.P) (isZero_zero _)]
    simp only [C]; linarith
  refine (Z.kosHom_le G z near (g := (0 : E ⟶ _)) C (fun _ => ⟨by simp, by simp⟩) (by omega) fun i p q => ⟨(h i p q).1, (h i p q).1.zero⟩).trans ?_
  gcongr; linarith [err a le_rfl (by omega), err (a + 1) (by omega) (by omega), err (a + 1 + 1) (by omega) (by omega)]

end Setup

variable (X R) in
def once (ι : Type) : (ι → Forms X R) ≃ₗ[R] ι → Unit → Forms X R := ⟨(LinearMap.pi fun _ => .id).compLeft _, (· · ()), fun _ => rfl, fun _ => rfl⟩

omit e [Fintype α] in
theorem once_inj {ι} : Function.Injective ((once X R ι).toLinearMap.compLeft α) := (once ..).injective.comp_left

theorem Kernel.val_one {ρ : R →ₐ[Qbar] R} (K : Kernel X ρ) (u) (T : Marked.Formula S.Spot R α) :
    (K.markedOn (.one X) u g).val T = ((K.marked u g).val T).map ((once X R _).toLinearMap.compLeft α) := by
  have lin : (K.marked u g).Linear (K.markedOn (.one X) u g) (once X R _).toLinearMap := fun _ _ => rfl
  rw [val, val, ← map_comp, show _ ∘ₗ _ = (K.markedOn (.one X) u g).mat T.out ∘ₗ (once X R _).toLinearMap.compLeft _ from LinearMap.ext fun _ => funext fun _ => (lin.form _).symm, map_comp,
    ← map_comap_eq_of_surjective (f := (once X R _).toLinearMap.compLeft _) (once ..).surjective.comp_left (sol ..)]
  congr 2; ext v
  simp only [mem_comap, mem_sol]
  refine and_congr (forall_congr' fun a => ⟨fun m => have ⟨_, m, w⟩ := K.iso_one.onto _ m; (once X R _).injective w ▸ m, K.iso_one.mem⟩) (forall₂_congr fun ⟨p, f⟩ _ => ?_)
  erw [lin.form]
  obtain _ | p := p
  exacts [(once ..).map_eq_zero_iff, forall₂_congr fun _ t => ⟨(· () t), fun h _ _ => h⟩]

instance (z : Place X R n) (K u) : FinDim R ((z.kernel K).marked u g).top := inferInstanceAs (FinDim R ((z.kernel K).plain.deg g))
instance (z : Place X R n) (K u) : FinDim R ((z.kernel K).markedOn L u g).top := inferInstanceAs (FinDim R (((z.kernel K).probe L).deg g))

variable (X n α) in
def axis (ι : Type) (j : Fin (S.width + 1)) : Module.End R (α → ι → Forms X R) := ((LinearMap.mulRight R (1 ⊗ₜ (polar X n).val j)).compLeft ι).compLeft α

namespace Rig
variable (G : Rig R s θ l) (z : Place X R n)

def Gives (k : ℕ) (a : ℤ) (f : E ⟶ sheaf R α g) (U : Submodule R (α → G.K.cx.V 1 × z.μ → Forms X R)) : Prop := (G.view z (.one X) k).Yields a f (U.map ((once X R _).toLinearMap.compLeft α))

theorem kosHom_once (U V : ℤ → Submodule R _) : kosHom (fun j => (G.view z (.one X) k).inner (1 ⊗ₜ (polar X n).val j)) (U · |>.map ((once X R _).toLinearMap.compLeft α))
    (V · |>.map ((once X R _).toLinearMap.compLeft α)) a = kosHom (axis X α n _) U V a := kosHom_map once_inj (fun _ v => funext₂ fun a p => (Spread.one X R).inner _ fun _ => v a p) ..

variable {G z} {f : E ⟶ sheaf R α g} {U V : Submodule R (α → G.K.cx.V 1 × z.μ → Forms X R)}

theorem gives_top (h : Fit n (k • e.step) a (Free R α g)) : G.Gives z k a (𝟙 (sheaf R α g)) (rows α ((z.kernel G.K).plain.deg (a • (polar X n).deg + k • e.step + g))) := by
  convert View.yields_top (w := G.view z (.one X) k) h using 0
  rw [Gives, map_rows, ((z.kernel G.K).iso_one.onto _).antisymm (map_le_iff_le_comap.2 fun _ => (z.kernel G.K).iso_one.mem)]; rfl

namespace Gives
variable (h : G.Gives z k a f U)
include h

theorem rank : ((G.view z (.one X) k).rank a).r f = rdim R U := (View.Yields.rank h).trans (realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ once_inj).1)

theorem exc {f' : A ⟶ _} (p : G.Gives z k a f' V) {u : _ ⟶ Y} (t : IsTri f' u) : ((G.view z (.one X) k).rank a).r (f ≫ u) = Marked.exc U V :=
  (View.Yields.exc h p (RankFn.isExact _ t)).trans (excess_map_of_injective₂ once_inj ..)

theorem push (fit : Fit n (k • e.step) a (Free R β g')) {m : Matrix α β _} (p : Maps _ g g' m) : G.Gives z k a (f ≫ matrix m p) (U.map ((z.kernel G.K).plain.mat m)) := by
  convert View.Yields.push h fit p using 0
  rw [Gives, ← map_comp, ← map_comp]; congr! 2; exact LinearMap.ext ((z.kernel G.K).iso_one.mat m)

end Gives
end Rig

namespace Model
variable {f : A ⟶ sheaf R α (c • (polar X n).deg)} (M : Model (polar X n) m f m (m + (m + S.width)) l') (Z : Setup X R n m s) (G : Rig R s θ l) (z : Place X R n)
include Z

theorem gives (near : k ≤ n) (h : 2 * S.width + 5 ≤ a ∧ a ≤ s.v ∧ m ≤ c := by omega) : G.Gives z k a f (M.val (z.kernel G.K).plain (a • (polar X n).deg + k • e.step)) := by
  convert (M.yields Z G z (a := a) (L := .one X) (k := k) fun _ => near).1 using 0
  have i := (z.kernel G.K).iso_one
  refine iff_of_eq (congrArg _ (le_antisymm
    (by simpa only [add_zero] using! M.val_mem (g := a • (polar X n).deg + k • e.step) (d := 0) ⟨i.comm, by simpa [Probe.shift] using @i.mem⟩) ?_))
  rintro _ ⟨v, ⟨m, d⟩, rfl⟩
  choose u k w using fun p => i.onto _ (m p trivial)
  obtain rfl : (once X R _).toLinearMap.compLeft _ u = v := funext w
  exact ⟨_, ⟨u, ⟨fun p _ => k p, (map_eq_zero_iff _ once_inj).1 ((i.mat ..).trans d)⟩, rfl⟩, i.mat ..⟩

theorem leads (near : ∀ i, k + L.ht i ≤ n) (inj : ∀ k ≤ n, ((G.view z (.one X) k).rank a).r f = ((G.view z (.one X) k).rank a).dim A)
    (h : 2 * S.width + 5 ≤ a ∧ a ≤ s.v ∧ m ≤ c := by omega) :
    Leads L.ht (LinearMap.proj · |>.compLeft _ |>.compLeft α) (M.val ((z.kernel G.K).probe L) (a • (polar X n).deg + k • e.step))
      fun i => M.val (z.kernel G.K).plain (a • (polar X n).deg + (k + L.ht i) • e.step) := by
  have tri {ι κ : Type} [Fintype ι] (m : Matrix ι κ _) : Tri L.ht (LinearMap.proj · |>.compLeft _ |>.compLeft ι) (LinearMap.proj · |>.compLeft _ |>.compLeft κ)
    (((z.kernel G.K).probe L).mat m) ((z.kernel G.K).plain.mat m) := fun v i _ => (z.kernel G.K).probe L |>.mat_comm (y := (z.kernel G.K).plain) (g := (LinearMap.proj i).compLeft _) (fun _ _ _ => rfl) v
  have lead (g) : Leads L.ht (LinearMap.proj · |>.compLeft _) (((z.kernel G.K).probe L).deg g) fun i => (z.kernel G.K).plain.deg (g + L.ht i • e.step) := by
    simpa only [Kernel.plain, ← add_assoc] using! ((leads_pi L.ht _).rows _).ker ((Probe.self X R).tri_move L.moves _)
  have fill (g) (l : g - (m + (2 * S.width + 5) : ℤ) • (polar X n).deg ∈ e.cone) :
      Fills L.ht (LinearMap.proj · |>.compLeft _) (((z.kernel G.K).probe L).deg g) fun i => (z.kernel G.K).plain.deg (g + L.ht i • e.step) := by
    rw [z.deg_eq G.K L (a := 0) (b := g) (c := 0) G.le (good_free' Z.regularSaturatedFrom₂.1 (by convert l using 1; module)) (by simp)]
    simp only [fun i => Z.plain_eq G z (add_sub_right_comm g _ _ ▸ add_mem l (step_mem (L.ht i))), ← add_assoc]
    exact ((fills_pi L.ht _).rows _).map ((Probe.self X R).tri_move L.moves _)
  have inside {V} [AddCommGroup V] [Module R V] (x : Probe _ R V) (g) : (rows M.W (x.deg (g + (m + (m + S.width) - (m + S.width) : ℤ) • (polar X n).deg))).map (x.mat M.rel) ≤
      x.ker (M.high.d 0) (g + M.high.tw 0 • (polar X n).deg) ⊓ (x.mat M.out).ker := map_le_iff_le_comap.2 fun v k =>
    ⟨⟨x.mat_mem (by simpa only [Maps, add_sub_add_left_eq_sub] using M.rel_maps) k, by simp [← x.mat_mul, M.rel_d]⟩, by simp [← x.mat_mul, M.rel_out]⟩
  have deg (i g) : a • (polar X n).deg + k • e.step + g + L.ht i • e.step = a • (polar X n).deg + (k + L.ht i) • e.step + g := by module
  simp only [val, ← deg]
  refine (((lead _).rows _).ker (tri _)).map (tri _) (((fill (a • (polar X n).deg + k • e.step + (m + (m + S.width) - (m + S.width) : ℤ) • (polar X n).deg) ?_).rows _).map (tri M.rel))
    (inside ..) fun i => le_of_exc_nonpos₂ ?_
  · convert add_mem (polar_mem (X := X) (n := n) (sub_nonneg.2 h.1)) (step_mem k) using 1; module
  have sum := (M.ranks _ (Z.flat G z (L := .one X) (a := a) (k := k + L.ht i) (fun _ => near i) (abs_le.2 (by omega)))).2.2
  have := M.tw 0; have := M.tw (0 + 1)
  rw [← Category.id_comp (matrix M.rel _), ← Category.id_comp (matrix (M.high.d 0) _), ((Rig.gives_top Z.twist_bound).push Z.twist_bound _).rank, ((Rig.gives_top Z.twist_bound).push Z.twist_bound _).rank,
    ← RankFn.r_id _ (sheaf ..), (Rig.gives_top Z.twist_bound).rank, ← realModuleDim_inf_ker_add_map ((z.kernel G.K).plain.mat (M.high.d 0)) (rows (M.high.V 0) _),
    ← realModuleDim_inf_ker_add_map ((z.kernel G.K).plain.mat M.out) (_ ⊓ _)] at sum
  have le := (M.gives Z G z (near i)).rank.symm.trans (inj _ (near i))
  rw [deg, deg, excess_of_ge₃ (inside ..)]
  unfold val Probe.ker at le; linarith

end Model
end GaussianVarieties.Heart
