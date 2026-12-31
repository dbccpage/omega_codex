import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.WordRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Poles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.HallGenerators

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F Ω P ρ α β : Type} [OpField F] [OpField Ω] [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype β] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground}
  {A : B.Tame tripleUltrafilter} {deg : ρ → Deg H}

theorem rk_blocks_le {m : α → ℕ} {n : β → ℕ} (x : ∀ j i, Matrix (Fin (m j)) (Fin (n i)) F) (u : ∀ j, Matrix (Fin (m j)) (Fin (m j)) F) (v : ∀ i, Matrix (Fin (n i)) (Fin (n i)) F) :
    Mx.rk (.of fun (j : Σ j, Fin (m j)) (i : Σ i, Fin (n i)) => (u j.1 * x j.1 i.1 * v i.1) j.2 i.2) ≤ Mx.rk (.of fun (j : Σ j, Fin (m j)) (i : Σ i, Fin (n i)) => x j.1 i.1 j.2 i.2) := by
  classical
  refine le_trans (congrArg Mx.rk (Matrix.ext fun ⟨j, p⟩ ⟨i, q⟩ => ?_)).le ((Mx.rk_mul_le_left _ (Matrix.blockDiagonal' v)).trans (Mx.rk_mul_le_right (Matrix.blockDiagonal' u) _))
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i fun _ n => by simp [Matrix.blockDiagonal'_apply_ne _ _ _ n]]
  exact Finset.sum_congr rfl fun _ _ => by rw [Fintype.sum_eq_single j fun _ n => by simp [Matrix.blockDiagonal'_apply_ne _ _ _ n.symm]]; simp

namespace Inner.Folding
variable {R : Inner Y H A} (G : R.Folding deg) (u : Deg H)

def tile (i l : ρ) : Op A.L →+ Matrix (Fin (R.n (deg i))) (Fin (R.n (deg l))) (Op A.L) :=
  .mk' (fun x => .of fun a b => G.V ⟨i, a⟩ () * x * G.U () ⟨l, b⟩) fun _ _ => Matrix.ext fun _ _ => by simp [mul_add, add_mul]

def IsPolar (x : Op A.L) (s : Matrix ρ ρ (I → Y.Ring)) : Prop := ∀ i l, Joins (deg l) (deg i + u) (s i l) ∧ R.act (deg i) (deg i + u) 1 * G.tile i l x = R.act _ _ (s i l)

theorem tile_fold (s i l) : G.tile i l (G.fold s) = R.act _ _ (s.1 i l) := Matrix.ext fun a b => by
  have e : G.V ⬝ (G.U ⬝ R.block deg s ⬝ G.V) ⬝ G.U = R.block deg s := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, G.VU, Matrix.mul_assoc, G.VU, ← Subring.coe_one (blocks Y deg), R.block_mul G.isConvex, R.block_mul G.isConvex]; simp
  replace e := congrFun₂ e ⟨i, a⟩ ⟨l, b⟩
  rwa [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique] at e

theorem sum_tiles : ∑ i, ∑ a, G.U () ⟨i, a⟩ * G.V ⟨i, a⟩ () = 1 := (Fintype.sum_sigma fun p => G.U () p * G.V p ()).symm.trans (congrFun₂ G.UV () ())

theorem one_col (i) : R.act (deg i) (deg i) 1 ⬝ G.col i = G.col i := Matrix.ext fun a _ => by
  have e := congrFun₂ (show R.block deg 1 ⬝ G.V = G.V by rw [← G.VU, Matrix.mul_assoc, G.UV, Matrix.mul_one]) ⟨i, a⟩ ()
  have z (l) : R.act (deg l) (deg i) 0 = 0 := (G.tile_fold 0 i l).symm.trans (by rw [map_zero, map_zero])
  rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun l n => by simp [Inner.block, n.symm, z]] at e
  simpa [Inner.block, Matrix.mul_apply, col] using e

theorem tile_mul (x y i l) : G.tile i l (x * y) = ∑ k, G.tile i k x * G.tile k l y := Matrix.ext fun a b => by
  nth_rw 1 [← mul_one x, ← G.sum_tiles]
  simp only [tile, AddMonoidHom.mk'_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem one_tile (x i l) : R.act (deg i) (deg i) 1 * G.tile i l x = G.tile i l x := Matrix.ext fun a b => by
  simpa only [Matrix.mul_apply, Finset.sum_mul, tile, AddMonoidHom.mk'_apply, Matrix.of_apply, mul_assoc] using! congrArg (· * (x * G.U () ⟨l, b⟩)) (congrFun₂ (G.one_col i) a ())

theorem sum_tile (x) : (G.U ⬝ (.of fun p q => G.tile p.1 q.1 x p.2 q.2) ⬝ G.V) () () = x := by
  conv_rhs => rw [← one_mul x, ← mul_one (1 * x), ← G.sum_tiles, ← Fintype.sum_sigma fun p => G.U () p * G.V p (), Finset.mul_sum]
  simp only [Matrix.mul_apply, Finset.sum_mul, tile, AddMonoidHom.mk'_apply, Matrix.of_apply, mul_assoc]

variable {u} in
theorem commute_of_tiles (inj : ∀ i, ∃ W : Matrix (Fin (R.n (deg i))) _ (Op A.L), W ⬝ R.act (deg i) (deg i + u) 1 = R.act _ _ 1) {θ x s} (h : G.IsPolar u x s)
    (rows : ∀ y : Op A.L, Lies B.rows y → Commute θ y) (p : ∀ i l a b, Commute θ (R.act (deg l) (deg i + u) (s i l) a b)) (q : ∀ i a b, Commute θ (R.act (deg i) (deg i + u) 1 a b)) :
    θ * x = x * θ := by
  have z (i l) : G.tile i l (θ * x) = G.tile i l (x * θ) := by
    obtain ⟨W, e⟩ := inj i
    rw [← one_tile, ← one_tile _ (x * θ), ← e, Matrix.mul_assoc, Matrix.mul_assoc]
    refine congrArg _ (Matrix.ext fun a b => ?_)
    simpa only [← (h i l).2, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, tile, AddMonoidHom.mk'_apply, Matrix.of_apply, mul_assoc, (q _ _ _).left_comm,
      (rows _ (((lies_prod.1 G.lies).2.apply _).apply _)).left_comm, (rows _ (((lies_prod.1 G.lies).1.apply _).apply _)).eq] using (p i l a b).eq
  rw [← G.sum_tile (θ * x), ← G.sum_tile (x * θ)]; simp only [z]

variable {u} (cv : Limit.IsConvex u.1) (pos : 0 ≤ u.1) {x y : Op A.L} {s t : Matrix ρ ρ (I → Y.Ring)}

theorem _root_.FormsAsCovers.Summit.Prime.Inner.act_sums {a b : Deg H} (p : Limit.IsConvex a.1) (q : Limit.IsConvex b.1) {s : α → _} (m : ∀ k, Joins (Y := Y) a b (s k)) :
    Joins a b (∑ k, s k) ∧ ∑ k, R.act a b (s k) = R.act a b (∑ k, s k) := by
  have z : Joins (Y := Y) a b 0 := ⟨p, q, fun _ => zero_mem _⟩
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact ⟨z, by simpa [eq_comm] using R.add z z⟩
  | cons k _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih.2, R.add (m k) ih.1]; exact ⟨⟨p, q, fun q => add_mem ((m k).mem q) (ih.1.mem q)⟩, rfl⟩

variable {G} in
theorem IsPolar.add (h : G.IsPolar u x s) (k : G.IsPolar u y t) : G.IsPolar u (x + y) (s + t) := fun i l =>
  ⟨⟨(h i l).1.1, (h i l).1.2, fun q => add_mem ((h i l).1.mem q) ((k i l).1.mem q)⟩, by rw [map_add, Matrix.mul_add, (h i l).2, (k i l).2, Matrix.add_apply, R.add (h i l).1 (k i l).1]⟩

variable {G} in
theorem IsPolar.mul_fold (h : G.IsPolar u x s) (t) : G.IsPolar u (x * G.fold t) (s * t.1) := fun i l => by
  have j (k) : Joins (deg l) (deg k) (t.1 k l) := ⟨G.isConvex _, G.isConvex _, t.2 k l⟩
  simpa only [tile_mul, tile_fold, Matrix.mul_sum, ← Matrix.mul_assoc, (h _ _).2, R.mul (j _) (h _ _).1, Matrix.mul_apply] using
    R.act_sums (h i l).1.1 (h i l).1.2 fun k => (h i k).1.mul (j k)

include cv pos

include G in
theorem joins_pole (i) : Joins (Y := Y) (deg i) (deg i + u) 1 := ⟨G.isConvex i, (G.isConvex i).add cv, fun _ => Y.all.one (by rwa [add_sub_cancel_left])⟩

theorem isPolar_fold (s) : G.IsPolar u (G.fold s) s.1 := fun i l => by
  have j : Joins (deg l) (deg i) (s.1 i l) := ⟨G.isConvex _, G.isConvex _, s.2 i l⟩
  rw [tile_fold, R.mul j (G.joins_pole cv pos i), one_mul]; exact ⟨one_mul (s.1 i l) ▸ (G.joins_pole cv pos i).mul j, rfl⟩

variable {G} in
theorem IsPolar.fold_mul (h : G.IsPolar u x s) (t) : G.IsPolar u (G.fold t * x) (t.1 * s) := fun i l => by
  have j (k) : Joins (deg k + u) (deg i + u) (t.1 i k) := ⟨(h k l).1.2, (h i l).1.2, by rw [add_sub_add_right_eq_sub]; exact t.2 i k⟩
  rw [tile_mul, Matrix.mul_sum, Finset.sum_congr rfl fun k _ => show _ = R.act (deg l) (deg i + u) (t.1 i k * s k l) by
    rw [← Matrix.mul_assoc, (G.isPolar_fold cv pos t i k).2, ← R.mul (h k l).1 (j k), ← (h k l).2, ← Matrix.mul_assoc, R.mul (G.joins_pole cv pos k) (j k), mul_one]]
  exact R.act_sums (h i l).1.1 (h i l).1.2 fun k => (j k).mul (h k l).1

end Inner.Folding

namespace Yoneda.Sites
variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {M : Y.Mod H} {L : Flat fun _ => M} {o : Deg H} {k : Deg H → ℕ} {φ : F →ₒ Ω}
  (W : Standard S φ T.reserved) {R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L (a + o) (k a)} (G : (inner R).Folding deg) {D : ℕ}

structure Polar (D : ℕ) where
  e : N.Entry deg W D
  x : Op A.L
  s : Matrix ρ ρ (I → Y.Ring)
  eq : G.IsPolar (T.deg 1) x s
  near : s.map (Y.seq <| QuaternionForms.move T.free ·) ∈ T.near (deg · + o) 1

def polar : AddSubgroup (Op A.L) := .ofSub {x | ∃ s, G.IsPolar (T.deg 1) x s} ⟨_, _, G.isPolar_fold (T.isConvex zero_le_one) (T.nonneg zero_le_one) 0⟩ fun _ ⟨_, p⟩ y ⟨_, q⟩ =>
  ⟨_, by simpa only [map_neg, map_one, mul_neg_one y] using p.add (q.mul_fold (-1))⟩

variable (R) in
def Injects : Prop := ∀ a : Deg H, Limit.IsConvex a.1 → ∃ W : Matrix (Fin ((inner R).n a)) _ (Op A.L), W ⬝ (inner R).act a (a + T.deg 1) 1 = (inner R).act a a 1

variable {W G}

def Polar.pair (p : Polar W G D) : Op A.L × Matrix ρ ρ Y.flat.Fn := (p.x * p.e.p, .of fun i j => Y.seq (QuaternionForms.move T.free (p.s i j)) * up T.ι p.e.z)

theorem rk_polar (inj : Injects R) (Z : α → β → Polar W G D) : Mx.rk (.of (Z · · |>.pair.1)) = Mx.rk (.of fun (j : Σ j : α × ρ, Fin (k (deg j.2 + T.deg 1))) (i : Σ i : β × ρ, Fin (k (deg i.2))) =>
    (inner R).act (deg i.1.2) (deg j.1.2 + T.deg 1) ((Z j.1.1 i.1.1).s j.1.2 i.1.2) j.2 i.2 * (Z j.1.1 i.1.1).e.p) := by
  classical
  choose V inv using fun i => inj _ (G.isConvex i)
  let l : Matrix (Σ j : α × ρ, Fin (k (deg j.2 + T.deg 1))) α _ := .of fun j a => if j.1.1 = a then ((inner R).act _ (deg j.1.2 + T.deg 1) 1 ⬝ G.col j.1.2) j.2 () else 0
  let r : Matrix β (Σ i : β × ρ, Fin (k (deg i.2))) _ := .of fun b i => if b = i.1.1 then G.U () ⟨i.1.2, i.2⟩ else 0
  have fix (i) : (inner R).act (deg i) (deg i) 1 ⬝ G.col i = G.col i := G.one_col i
  have a : (.of fun a j => if a = j.1.1 then (G.row j.1.2 ⬝ V j.1.2) () j.2 else 0 : Matrix α _ _) ⬝ l = 1 := Matrix.ext fun a b => by
    have e (i) : ∑ c, (G.row i ⬝ V i) () c * ((inner R).act _ (deg i + T.deg 1) 1 ⬝ G.col i) c () = ∑ c, G.U () ⟨i, c⟩ * G.V ⟨i, c⟩ () := by
      rw [← Matrix.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (V i), inv, fix]; rfl
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Fintype.sum_eq_single a fun _ n => by simp [n.symm]]
    obtain rfl | n := eq_or_ne a b
    exacts [by simpa [l] using! (Finset.sum_congr rfl fun i _ => e i).trans G.sum_tiles, by simp [l, n]]
  have b : r ⬝ (.of fun i b => if i.1.1 = b then G.V ⟨i.1.2, i.2⟩ () else 0 : Matrix _ β _) = 1 := Matrix.ext fun a b => by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Fintype.sum_eq_single a fun _ n => by simp [r, n.symm]]
    obtain rfl | n := eq_or_ne a b
    exacts [by simpa [r] using! G.sum_tiles, by simp [n]]
  refine .trans (b := Mx.rk (l ⬝ Matrix.of (Z · · |>.pair.1) ⬝ r)) (le_antisymm ?_ ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))) (congrArg Mx.rk (Matrix.ext fun j i => ?_))
  · conv_lhs => rw [← Matrix.one_mul (Matrix.of _), ← Matrix.mul_one (_ ⬝ _), ← a, ← b, ← Matrix.mul_assoc, Matrix.mul_assoc _ l, Matrix.mul_assoc _ _ r]
    exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  rw [Matrix.mul_apply, Fintype.sum_eq_single i.1.1 fun _ n => by simp [r, n], Matrix.mul_apply, Fintype.sum_eq_single j.1.1 fun _ n => by simp [l, n.symm]]
  simp only [l, r, Matrix.of_apply, ite_true, ← ((Z _ _).eq _ _).2, Matrix.mul_apply, Finset.sum_mul, Inner.Folding.tile, AddMonoidHom.mk'_apply, Polar.pair, mul_assoc,
    (Apart.commute ⟨_, ((lies_prod.1 G.lies).1.apply ()).apply _, (Z _ _).e.lies⟩).eq]
  rfl

theorem tendsto_polar (clears : T.Clears) (inj : Injects R) (Z : α → β → Polar W G D) :
    Tendsto (fun n : ℕ => len (T.onAll L (deg · + o) (n, n) (((n : ℝ), (n : ℝ)) + whole (D + 1, D + 1)) (.of (Z · · |>.pair.2))) / n ^ 2) atTop (𝓝 (Mx.rk (.of (Z · · |>.pair.1)))) := by
  have p (i : β × ρ) := G.isConvex i.2
  have q (j : α × ρ) : Limit.IsConvex (deg j.2 + T.deg 1).1 := (G.isConvex j.2).add (T.isConvex zero_le_one)
  have m (j : α × ρ) (i : β × ρ) := ((Z j.1 i.1).eq j.2 i.2).1
  convert clears.tendsto_system (W := W) (f := fun j i (_ : Unit) => ((m j i).isFree T o).maps M) (fun i => (R _ (p i)).1) (fun j => (R _ (q j)).1)
    D.cast_nonneg (fun j i _ => (Z j.1 i.1).e.jets) fun i => (R _ (p i)).generates using 2 with n
  · let f (b : α × ρ → Deg H) := LinearMap.pi fun j => ∑ i : β × ρ, Free.act L _ (b j) ((Z j.1 i.1).pair.2 j.2 i.2) ∘ₗ .proj (φ := fun i : β × ρ => L.mod.obj (deg i.2 + o + T.deg (n, n))) i
    refine congrArg (· / _) ((len_congr (f := f fun j => deg j.2 + o + T.deg (((n : ℝ), (n : ℝ)) + whole (D + 1, D + 1))) (curry _ β fun i => L.mod.obj (deg i + o + T.deg (n, n)))
      (curry _ α fun i => L.mod.obj (deg i + o + T.deg _)) fun x => funext₂ fun a r => ?_).symm.trans <| (congrArg (fun b => Yoneda.len (f b))
        (show _ = fun j : α × ρ => deg j.2 + T.deg 1 + o + T.deg (n + D, n + D) from funext fun j => ?_)).trans (congrArg Yoneda.len (congrArg LinearMap.pi (funext fun j => ?_))))
    · rw [NearSectionPair.onAll, blocks_apply, Finset.sum_apply]; simp only [NearSectionPair.on_apply]
      simp only [f, curry, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.sum_apply, Fintype.sum_prod_type]; rfl
    · rw [add_right_comm _ (T.deg 1), add_assoc _ (T.deg 1), ← map_add]; congr 2; ext <;> simp [whole_apply] <;> ring
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_unique]
    have w : Y.seq (QuaternionForms.move T.free ((Z j.1 i.1).s j.2 i.2)) ∈ Y.wideSec ↑(deg j.2 + T.deg 1 + o - (deg i.2 + o)) := by rw [add_right_comm, add_sub_right_comm]; exact (Z ..).near ..
    exact LinearMap.ext fun x => ((NearSectionPair.Maps.lim_ofSeq L _ _ w _).trans (Free.act_act L (wideSec_mono (T.step (w := (n + D, n + D)) le_rfl)
      (T.poly_mem (whole_nonneg (D, D)) (Z ..).e.jets.poly)) (by rwa [add_sub_add_right_eq_sub]) (x i))).symm
  let x (j i) := NearSectionPair.mat (R _ (p i)).1.1 (R _ (q j)).1.1 (((m j i).isFree T o).maps M)
  let u (j : α × ρ) (i : β × ρ) : Matrix (Fin (k (deg i.2))) _ _ := .diagonal fun _ => (Z j.1 i.1).e.u
  let y (j : α × ρ) (i : β × ρ) := (R _ (p i)).mat (R _ (q j)) ((Z j.1 i.1).s j.2 i.2) ⬝ u j i
  have comm (j i) {V : Matrix _ _ (Up Y.C)} (o : ∀ a b, Lies T.reserved (V a b)) : u j i * V.map (emb (Up Y.C) (Up F)) = V.map (emb (Up Y.C) (Up F)) * u j i := Matrix.ext fun a b => by
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; exact (Apart.commute ⟨_, (emb _ (Up F)).lies_iff.2 (o a b), (up φ).lies_iff.1 (Z ..).e.jets.2⟩).symm
  have val (j i) : y j i = (R _ (q j)).U.map (emb (Up Y.C) (Up F)) ⬝ (x j i ⬝ u j i) ⬝ (R _ (p i)).V.map (emb (Up Y.C) (Up F)) := by
    simp only [y, Row.mat, NearSectionPair.sec_eq _ _ ((m j i).isFree T o), Matrix.mul_assoc, comm j i fun _ _ => (Row.lies ..).2.1]; rfl
  have back (j i) : (R _ (q j)).V.map (emb (Up Y.C) (Up F)) ⬝ y j i ⬝ (R _ (p i)).U.map (emb (Up Y.C) (Up F)) = x j i ⬝ u j i := by
    rw [val, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, ← Matrix.mul_assoc, NearSectionPair.one_mat, Matrix.mul_assoc,
      comm j i (R _ (p i)).lies_P, ← Matrix.mul_assoc, NearSectionPair.mat_one]
  calc _ = Mx.rk (.of fun (j : Σ j : α × ρ, Fin (k (deg j.2 + T.deg 1))) (i : Σ i : β × ρ, Fin (k (deg i.2))) => y j.1 i.1 j.2 i.2) := by
        rw [rk_polar inj, ← FormsAsCovers.Summit.Weak.Action.rk_map A.ι.toRingHom, ← FormsAsCovers.Summit.Weak.Action.rk_map N.Φ]
        refine congrArg Mx.rk (Matrix.ext fun j i => (map_mul A.ι ..).trans ?_)
        simp only [Matrix.map_apply, Matrix.of_apply, y, u, Matrix.mul_diagonal, map_mul]; exact congrArg₂ _ (congrFun₂ (ι_act R (m j.1 i.1)) j.2 i.2) (Z ..).e.eq
    _ = Mx.rk (.of fun (j : Σ j : α × ρ, Fin (k (deg j.2 + T.deg 1))) (i : Σ i : β × ρ, Fin (k (deg i.2))) => (x j.1 i.1 ⬝ u j.1 i.1) j.2 i.2) := le_antisymm
      (by simpa only [val] using rk_blocks_le (fun j i => x j i ⬝ u j i) (fun j => (R _ (q j)).U.map (emb (Up Y.C) (Up F))) fun i => (R _ (p i)).V.map (emb (Up Y.C) (Up F)))
      (by simpa only [back] using rk_blocks_le y (fun j => (R _ (q j)).V.map (emb (Up Y.C) (Up F))) fun i => (R _ (p i)).U.map (emb (Up Y.C) (Up F)))
    _ = _ := by rw [← FormsAsCovers.Summit.Weak.Action.rk_map (up φ).toRingHom]; exact congrArg Mx.rk (Matrix.ext fun j i => by simp [NearSectionPair.matrix, x, u])

end FormsAsCovers.Summit.Prime.Yoneda.Sites
