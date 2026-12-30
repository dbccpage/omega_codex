import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.HallGenerators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.MatrixOfMap
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.InnerMatrices

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over CategoryTheory Yoneda

variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}

structure Inner.Map (R R' : Inner Y H A) where
  app (a : Deg H) : Matrix (Fin (R'.n a)) (Fin (R.n a)) (Op A.L)
  isLocal {a : Deg H} (i j) : Limit.IsConvex a.1 → B.IsLocal (A.ι (app a i j)) ∧ Lies B.rows (app a i j)
  comm {a b : Deg H} {s} : Joins a b s → app b * R.act a b s = R'.act a b s * app a
  one {a : Deg H} : Limit.IsConvex a.1 → app a * R.act a a 1 = app a

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {M M' : Y.Mod H} {L : Flat fun _ => M} {L' : Flat fun _ => M'} {o : Deg H} {n n' : Deg H → ℕ}

theorem rk_opHom {K α β : Type} [OpField K] [Fintype α] [Fintype β] (f : K →ₒ F) (x : Matrix α β K) : Mx.rk (x.map f) = Mx.rk x := FormsAsCovers.Summit.Weak.Action.rk_map f.toRingHom x

namespace Yoneda.NearSectionPair.IsMatrix
variable {a : Deg H} {k l : ℕ} {U : T.Sited L N.order a k} {V : T.Sited L' N.order a l} {f : M ⟶ M'} {Z : Matrix (Fin l) (Fin k) (Up F)} (h : IsMatrix f U.1 V.1 Z) (t : IsTaut M) (t' : IsTaut M')
include h t t'

theorem one_mul : V.one * Z = Z := by
  rw [← h.one, ← Matrix.mul_assoc]
  exact U.1.ext fun e m => ((U.mem m).1.exists_carries (L := L) (L' := L') (f := f) t t').elim fun _ k => by rw [← Matrix.mulVec_mulVec, h.out k, V.fix]

theorem isLocal : N.Local Z := Link.local_of fun _ p => by
  obtain ⟨_, _, base, -, k⟩ := U.narrow p (Rat.cast_pos.2 p)
  obtain ⟨_, e, -⟩ := h.exists_matrix_map_image_eq t t' fun i => (U.mem (base i)).1
  replace k := k.mul Z
  rw [h.one, e] at k; exact ⟨_, _, Link.local_G V.1 _, k⟩

theorem tame (g : T.Generates L a) (g' : T.Generates L' a) : ∀ i j, N.Φ (Z i j) ∈ Set.range A.ι := Link.Near.tame fun ε p => by
  obtain ⟨ρ, z, lt⟩ := exists_rat_btwn (div_pos p three_pos)
  obtain ⟨n, pos, x, y⟩ := ((eventually_gt_atTop 0).and (((g.tendsto_dim U.1).eventually_lt_const (lt_add_of_pos_left _ z)).and
    ((g'.tendsto_dim V.1).eventually_lt_const (lt_add_of_pos_left _ z)))).exists
  rw [div_lt_iff₀ (by positivity), ← area_diag n.cast_nonneg, ← Rat.cast_natCast] at x y
  obtain ⟨_, _, _, w, base, c, -, first, -⟩ := U.low ((T.Rk_letters L ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dim_nonneg).2 x))
  obtain ⟨_, _, _, _, -, c', low, -, last⟩ := V.low ((T.Rk_letters L' ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dim_nonneg).2 y))
  obtain ⟨_, e, -⟩ := h.exists_matrix_map_image_eq t t' fun i => (U.mem (base i)).1
  replace first := first.mul Z
  rw [h.one, ← Matrix.mul_assoc, e] at first
  obtain ⟨W, e⟩ := Link.exists_tame (N := N.1) (x := V.one) fun _ _ => N.const _
  exact (((Link.Near.frac (ε := 0) ⟨W, by rw [e, sub_self, Mx.rk_zero]⟩ last).frac
    (V.coords.obeys.frac_frame (T.isRow L' a) (c · · |>.poly) _ (c' · · |>.poly) low)).frac first).imp fun _ l => by linarith

theorem fixed {g : 𝔖} (fix : ∀ t ∈ T.reserved, g t = t) (i j) : g • Z i j = Z i j := by
  obtain ⟨θ, u, o, e⟩ := exists_swap (Up Y.C) T.off_free fix (Set.countable_singleton (Z i j))
  obtain ⟨_, free, val⟩ := exists_const (T := T) o
  have k := h.comm t t' h (free a)
  rw [← sec_eq U U, ← sec_eq V V, sec_const _ (free a) val, sec_const _ (free a) val, Matrix.smul_mul, h.one_mul t t',
    show emb (Up Y.C) (Up F) θ • U.one = U.one * .diagonal fun _ => emb (Up Y.C) (Up F) θ from
      Matrix.ext fun i j => by rw [Matrix.mul_diagonal]; exact commute_off (K := Up Y.C) o ((emb _ (Up F)).lies_iff.2 (U.lies_P i j)), ← Matrix.mul_assoc, h.one] at k
  exact (u.map (emb (Up Y.C) (Up F))).mul_left_injective ((e _ rfl).symm.trans ((congrFun₂ k i j).symm.trans (Matrix.mul_diagonal ..)))

end Yoneda.NearSectionPair.IsMatrix

set_option maxHeartbeats 800000 in
theorem Yoneda.Sites.exists_matrices (big : X.IsBig H) (h : IsTaut M) (h' : IsTaut M') (f : M ⟶ M') (R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L (a + o) (n a))
    (R' : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L' (a + o) (n' a)) : ∃ φ : (Sites.inner R).Map (Sites.inner R'), ∀ a : Deg H, Limit.IsConvex a.1 →
    Tendsto (fun k : ℕ => (Rk (f.app (a + o + T.deg (k, k))).hom.range ⊥).toReal / k ^ 2) atTop (𝓝 (Mx.rk (φ.app a))) ∧ ∀ c, ∃ Z,
      NearSectionPair.IsMatrix f (R a c).1.1 (R' a c).1.1 Z ∧ (φ.app a).map A.ι = ((R' a c).U.map (emb (Up Y.C) (Up F)) * Z * (R a c).V.map (emb (Up Y.C) (Up F))).map N.Φ := by
  have ex (a : Deg H) : ∃ Z, ∀ c : Limit.IsConvex a.1, NearSectionPair.IsMatrix f (R a c).1.1 (R' a c).1.1 Z :=
    (em (Limit.IsConvex a.1)).elim (fun c => (NearSectionPair.exists_isMatrix f (R a c).1.1 (R' a c).1.1).imp fun _ h _ => h) fun n => ⟨0, (absurd · n)⟩
  choose Z mat using ex
  let W (a : Deg H) (c : Limit.IsConvex a.1) : Matrix (Fin (n' a)) (Fin (n a)) (Up F) := (R' a c).U.map (emb (Up Y.C) (Up F)) * Z a * (R a c).V.map (emb (Up Y.C) (Up F))
  have mem (a c i j) : W a c i j ∈ N.ring ⊓ A.ι.toRingHom.range.comap N.Φ := by
    have const (c : Up Y.C) : emb _ (Up F) c ∈ N.ring ⊓ A.ι.toRingHom.range.comap N.Φ := ⟨N.mem_ring.2 (N.isLocal (N.order.const c)), N.const c⟩
    simp only [W, Matrix.mul_apply]
    exact sum_mem fun _ _ => mul_mem (sum_mem fun _ _ => mul_mem (const _) (Subring.mem_inf.2
      ⟨(mat a c).isLocal h h' _ _, (mat a c).tame h h' (R a c).generates (R' a c).generates _ _⟩)) (const _)
  have ex (a : Deg H) : ∃ φ : Matrix _ _ (Op A.L), ∀ c, φ.map A.ι = (W a c).map N.Φ :=
    (em (Limit.IsConvex a.1)).elim (fun c => ⟨N.down (W a c), fun _ => Matrix.ext fun i j => Function.invFun_eq (mem a c i j).2⟩) fun n => ⟨0, (absurd · n)⟩
  choose φ val using ex
  have inj {α β : Type} := Matrix.map_injective (m := α) (n := β) A.ι.injective
  have inv {M : Y.Mod H} {L : Flat fun _ => M} {a k l} (R : N.Row L a k) (x : Matrix (Fin k) (Fin l) (Up F)) :
      R.V.map (emb (Up Y.C) (Up F)) * (R.U.map (emb (Up Y.C) (Up F)) * x : Matrix (Fin k) (Fin l) (Up F)) = R.1.1.one * x := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, R.inv]
  refine ⟨⟨φ, fun {a} i j c => ⟨(congrArg B.IsLocal (congrFun₂ (val a c) i j)).mpr (N.mem_ring.1 (mem a c i j).1), _, le_rfl, B.countable.mono Set.subset_union_left, fun g fix => ?_⟩,
    fun {a b s} k => inj ?_, fun {a} c => inj ?_⟩, fun a c => ?_⟩
  · obtain ⟨G, res, -, e⟩ := N.smul fix ((Sites.inner R).exists_perm fix).choose_spec
    have k : A.ι (φ a i j) = N.Φ (W a c i j) := congrFun₂ (val a c) i j
    refine A.ι.injective ?_
    rw [map_smul, k, ← e]
    have mul {l m n : ℕ} {x : Matrix (Fin l) (Fin m) (Up F)} {y : Matrix (Fin m) (Fin n) (Up F)} (p : ∀ i j, G • x i j = x i j) (q : ∀ i j, G • y i j = y i j) (i j) : G • (x * y) i j = (x * y) i j := by
      rw [Matrix.mul_apply, Finset.smul_sum]; simp only [smul_mul', p, q]
    exact congrArg _ (mul (mul (fun _ _ => ((emb _ (Up F)).lies_iff.2 (Row.lies ..).1).fixed res) ((mat a c).fixed h h' res)) (fun _ _ => ((emb _ (Up F)).lies_iff.2 (Row.lies ..).2.1).fixed res) i j)
  · beta_reduce; rw [Matrix.map_mul, Matrix.map_mul, val a k.1, val b k.2, ι_act R k, ι_act R' k, ← Matrix.map_mul, ← Matrix.map_mul]
    simp only [W, Row.mat, Matrix.mul_assoc, inv, NearSectionPair.sec_eq _ _ (k.isFree T o)]
    rw [← Matrix.mul_assoc (Z b), (mat b k.2).one, ← Matrix.mul_assoc (Z b), (mat a k.1).comm h h' (mat b k.2), ← Matrix.mul_assoc (NearSectionPair.mat _ _ _), NearSectionPair.mat_one, Matrix.mul_assoc]
  · beta_reduce; rw [Matrix.map_mul, val a c, ι_act R (.one c), Row.mat_one, ← Matrix.map_mul]
    refine congrArg (Matrix.map · N.Φ) ?_
    simp only [W, Matrix.map_mul, Matrix.mul_assoc, inv]; simp only [← Matrix.mul_assoc (Z a), (mat a c).one]
  have back : (R' a c).V.map (emb (Up Y.C) (Up F)) * W a c * ((R a c).U.map (emb (Up Y.C) (Up F)) * 1) = Z a := by
    simp only [W, Matrix.mul_assoc, inv]; rw [Matrix.mul_one, (mat a c).one, (mat a c).one_mul h h']
  rw [← rk_opHom A.ι, val a c, FormsAsCovers.Summit.Weak.Action.rk_map N.Φ, show Mx.rk (W a c) = Mx.rk (Z a) from
    ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)).antisymm ((congrArg Mx.rk back).ge.trans ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)))]
  exact ⟨(mat a c).tendsto h h' (R a c).generates, fun c => ⟨_, mat a c, rfl⟩⟩

theorem Yoneda.Sites.exists_map (big : X.IsBig H) (h : IsTaut M) (h' : IsTaut M') (f : M ⟶ M') (R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L (a + o) (n a))
    (R' : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L' (a + o) (n' a)) : ∃ φ : (Sites.inner R).Map (Sites.inner R'), ∀ a : Deg H, Limit.IsConvex a.1 →
    Tendsto (fun k : ℕ => (Rk (f.app (a + o + T.deg (k, k))).hom.range ⊥).toReal / k ^ 2) atTop (𝓝 (Mx.rk (φ.app a))) :=
  (exists_matrices big h h' f R R').imp fun _ k a c => (k a c).1

section
variable (R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L (a + o) (n a)) (R' : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L' (a + o) (n' a))

def Yoneda.Sites.Realises (f : M ⟶ M') (φ : (Sites.inner R).Map (Sites.inner R')) : Prop := ∀ a c, ∃ Z, NearSectionPair.IsMatrix f (R a c).1.1 (R' a c).1.1 Z ∧
  (φ.app a).map A.ι = ((R' a c).U.map (emb (Up Y.C) (Up F)) * Z * (R a c).V.map (emb (Up Y.C) (Up F))).map N.Φ

variable {R R'} in
theorem Yoneda.Sites.Realises.comp {Q : Y.Mod H} {K : Flat fun _ => Q} {k : Deg H → ℕ} {V : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row K (a + o) (k a)} {f g φ π χ}
    (x : Realises R R' f φ) (y : Realises R' V g π) (z : Realises R V (f ≫ g) χ) (h : IsTaut M) (h' : IsTaut M') (t : IsTaut Q) {a : Deg H} (c : Limit.IsConvex a.1) :
    π.app a * φ.app a = χ.app a := by
  obtain ⟨⟨Z, p, x⟩, ⟨W, q, y⟩, U, r, z⟩ := And.intro (x a c) (And.intro (y a c) (z a c))
  have one : W * Z = U := by
    rw [← p.one, ← r.one, ← Matrix.mul_assoc]
    refine (R a c).1.1.ext fun e m => ?_
    obtain ⟨ξ, good, rfl⟩ := ((R a c).mem m).1
    rw [← Matrix.mulVec_mulVec, p.out (good.carries h h'), q.out ((good.map f h').carries h' t), r.out (good.carries h t)]
  refine Matrix.map_injective A.ι.injective ?_
  beta_reduce; rw [Matrix.map_mul, x, y, z, ← Matrix.map_mul, ← one]; nth_rw 2 [← q.one]
  simp only [Letters.Basis.one, ← (R' a c).inv, Matrix.map_mul (f := emb (Up Y.C) (Up F)), Matrix.mul_assoc]

end

theorem Yoneda.Sites.exists_split {κ : Type} [Fintype κ] {M' : κ → Y.Mod H} {L' : ∀ j, Flat fun _ => M' j} {n' : κ → Deg H → ℕ} (big : X.IsBig H) (h : IsTaut M) (h' : ∀ j, IsTaut (M' j))
    (p : ∀ j, M ⟶ M' j) (i : ∀ j, M' j ⟶ M) (sum : ∀ a v, ∑ j, (i j).app a ((p j).app a v) = v) (R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L (a + o) (n a))
    (R' : ∀ j (a : Deg H), Limit.IsConvex a.1 → N.Row (L' j) (a + o) (n' j a)) : ∃ (π : ∀ j, (Sites.inner R).Map (Sites.inner (R' j))) (ι : ∀ j, (Sites.inner (R' j)).Map (Sites.inner R)),
      (∀ j, Realises R (R' j) (p j) (π j)) ∧ ∀ a : Deg H, Limit.IsConvex a.1 → ∑ j, (ι j).app a * (π j).app a = (Sites.inner R).act a a 1 := by
  choose π down using fun j => exists_matrices big h (h' j) (p j) R (R' j)
  choose ι up using fun j => exists_matrices big (h' j) h (i j) (R' j) R
  refine ⟨π, ι, fun j a c => (down j a c).2 c, fun a c => ?_⟩
  choose Z z x using fun j => (down j a c).2 c
  choose W w y using fun j => (up j a c).2 c
  have one : ∑ j, W j * Z j = (R a c).1.1.one := by
    rw [← (R a c).1.1.one_one, ← (R a c).1.1.ext (Z := ∑ j, W j * Z j) fun e m => ?_]
    · simp only [Matrix.sum_mul, Matrix.mul_assoc, (z _).one]
    obtain ⟨ξ, g, rfl⟩ := ((R a c).mem m).1
    have first (j) := g.carries (T := T) (L := L) (L' := L' j) (f := p j) h (h' j)
    have second (j) := (g.map (p j) (h' j)).carries (T := T) (L := L' j) (L' := L) (f := i j) (h' j) h
    simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, (z _).out (first _), (w _).out (second _)]
    refine (NearSectionPair.sum_G _ fun v x m => ?_).trans ((R a c).fix _).symm
    simp only [second _ v x m, first _ v x m]
    obtain ⟨t, e⟩ := L.lim_surjective (PermutationTwist.val _ ((T.plain g).ψ L v x))
    have k : ∑ j, across (L' j) L (i j) _ (across L (L' j) (p j) _ (L.lim _ t)) = L.lim _ t := by
      rw [Finset.sum_congr rfl fun j _ => (congrArg _ (across_lim L (L' j) (p j) t)).trans (across_lim (L' j) L (i j) _), ← map_sum]
      exact congrArg _ (funext fun q => (Finset.sum_apply ..).trans (sum ..))
    rwa [e] at k
  have term (j) : ((ι j).app a * (π j).app a).map A.ι = ((R a c).U.map (emb (Up Y.C) (Up F)) * (W j * Z j) * (R a c).V.map (emb (Up Y.C) (Up F))).map N.Φ := by
    rw [Matrix.map_mul, x, y, ← Matrix.map_mul]; nth_rw 2 [← (w j).one]; simp only [Letters.Basis.one, ← (R' j a c).inv, Matrix.map_mul (f := emb (Up Y.C) (Up F)), Matrix.mul_assoc]
  refine Matrix.map_injective A.ι.injective ((map_sum A.ι.toRingHom.mapMatrix ..).trans ((Finset.sum_congr rfl fun j _ => term j).trans ((map_sum N.Φ.mapMatrix ..).symm.trans ?_)))
  beta_reduce; rw [ι_act R (.one c), Row.mat_one, ← Matrix.sum_mul, ← Matrix.mul_sum, one]
  exact congrArg (Matrix.map · N.Φ) (by simp only [Matrix.map_mul])

theorem Yoneda.Sites.tendsto_blockRank {α β : Type} [Fintype α] [Fintype β] {Ω : Type} [OpField Ω] {φ : F →ₒ Ω} (W : Standard S φ T.reserved) (clears : T.Clears)
    (big : X.IsBig H) (h : IsTaut M) (R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L (a + o) (n a))
    {a : α → Deg H} {b : β → Deg H} {s : β → α → Y.Ring} (p : ∀ i, Limit.IsConvex (a i).1) (q : ∀ j, Limit.IsConvex (b j).1) (m : ∀ j i, Joins (a i) (b j) fun _ => s j i) :
    Tendsto (fun k : ℕ => blockRank M (a · + o + T.deg (k, k)) (b · + o + T.deg (k, k)) (fun j i => Y.all.of (b j - a i) (s j i)) / k ^ 2) atTop
      (𝓝 (Mx.rk (.of fun (j : Σ j, Fin (n (b j))) (i : Σ i, Fin (n (a i))) => (Sites.inner R).act (a i.1) (b j.1) (fun _ => s j.1 i.1) j.2 i.2))) := by
  classical
  have le (x : ∀ j i, Matrix (Fin (n (b j))) (Fin (n (a i))) (Up F)) (u : ∀ j, Matrix (Fin (n (b j))) (Fin (n (b j))) (Up F)) (v : ∀ i, Matrix (Fin (n (a i))) (Fin (n (a i))) (Up F)) :
      Mx.rk (.of fun (j : Σ j, Fin (n (b j))) (i : Σ i, Fin (n (a i))) => (u j.1 * x j.1 i.1 * v i.1) j.2 i.2) ≤ Mx.rk (.of fun (j : Σ j, Fin (n (b j))) (i : Σ i, Fin (n (a i))) => x j.1 i.1 j.2 i.2) := by
    refine le_trans (congrArg Mx.rk (Matrix.ext fun ⟨j, p⟩ ⟨i, q⟩ => ?_)).le ((Mx.rk_mul_le_left _ (Matrix.blockDiagonal' v)).trans (Mx.rk_mul_le_right (Matrix.blockDiagonal' u) _))
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single i fun _ n => by simp [Matrix.blockDiagonal'_apply_ne _ _ _ n]]
    exact Finset.sum_congr rfl fun _ _ => by rw [Fintype.sum_eq_single j fun _ n => by simp [Matrix.blockDiagonal'_apply_ne _ _ _ n.symm]]; simp
  have mem (v j i) : s j i ∈ Y.all.sec ↑(b j + o + T.deg v - (a i + o + T.deg v)) := by simpa only [add_sub_add_right_eq_sub] using (m j i).mem 0
  convert clears.tendsto_system (W := W) (f := fun j i (_ : Unit) => ((m j i).isFree T o).maps M) (y := fun _ _ _ => up φ 1) (z := fun _ _ _ => 1) (fun i => (R _ (p i)).1) (fun j => (R _ (q j)).1)
    (Nat.cast_nonneg 0) (fun _ _ _ => (N.entry (deg := fun _ : Unit => 0) W 0 0).jets) fun i => (R _ (p i)).generates using 2 with k
  · rw [Nat.cast_zero, add_zero]
    refine congrArg (· / _) (.trans (by simp only [blockRank, Model.block, Ends.sectionBlockMap, Over.mul, add_sub_add_right_eq_sub]; rfl) <| (tendsto_nhds_unique tendsto_const_nhds
      (Ends.Lim.tendsto_len (A := Ends.plainLim L big h) (p := fun _ => .id) (Q := fun _ => .id) (fun _ _ => rfl) (fun j i _ => mem (k, k) j i) (steady_mem <| mem _ · ·))).trans <|
      (Ends.len_move (V := L.wide) T.free (steady_mem <| mem (k, k) · ·)).symm.trans (congrArg Yoneda.len (LinearMap.ext fun x => funext fun j => ?_)))
    refine (Ends.nearSectionBlockMap_apply ..).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (LinearMap.sum_apply ..).symm)
    have e := map_move T.free Y.seq seq_smul fun _ => s j i
    rw [Fintype.sum_unique]
    change _ = (((m j i).isFree T o).maps M).lim L (k, k) (Free.act L (a i + o + T.deg (k, k)) _ (up T.ι 1) (x i))
    rw [map_one, Free.act_one, NearSectionPair.Maps.lim_ofSeq L _ _ (e ▸ Ends.move_mem _ (steady_mem (by simpa using (m j i).mem 0))), e]; rfl
  let x (j i) := NearSectionPair.mat (R _ (p i)).1.1 (R _ (q j)).1.1 (((m j i).isFree T o).maps M)
  have val (j i) : (R _ (p i)).mat (R _ (q j)) (fun _ => s j i) = (R _ (q j)).U.map (emb (Up Y.C) (Up F)) * x j i * (R _ (p i)).V.map (emb (Up Y.C) (Up F)) := by rw [Row.mat, NearSectionPair.sec_eq]
  have back (j i) : (R _ (q j)).V.map (emb (Up Y.C) (Up F)) * (R _ (p i)).mat (R _ (q j)) (fun _ => s j i) * (R _ (p i)).U.map (emb (Up Y.C) (Up F)) = x j i := by
    rw [val, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, NearSectionPair.one_mat, Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, NearSectionPair.mat_one]
  calc _ = Mx.rk (.of fun (j : Σ j, Fin (n (b j))) (i : Σ i, Fin (n (a i))) => (R _ (p i.1)).mat (R _ (q j.1)) (fun _ => s j.1 i.1) j.2 i.2) := by
        rw [← rk_opHom A.ι, ← FormsAsCovers.Summit.Weak.Action.rk_map N.Φ]; exact congrArg Mx.rk (Matrix.ext fun j i => congrFun₂ (ι_act R (m j.1 i.1)) j.2 i.2)
    _ = Mx.rk (.of fun (j : Σ j, Fin (n (b j))) (i : Σ i, Fin (n (a i))) => x j.1 i.1 j.2 i.2) :=
      le_antisymm (by simpa only [val] using le x (fun j => (R _ (q j)).U.map (emb (Up Y.C) (Up F))) fun i => (R _ (p i)).V.map (emb (Up Y.C) (Up F)))
        (by simpa only [back] using le (fun j i => (R _ (p i)).mat (R _ (q j)) fun _ => s j i) (fun j => (R _ (q j)).V.map (emb (Up Y.C) (Up F))) fun i => (R _ (p i)).U.map (emb (Up Y.C) (Up F)))
    _ = _ := by rw [← rk_opHom (up φ)]; exact congrArg Mx.rk (Matrix.ext fun j i => by simp [NearSectionPair.matrix, x])

end FormsAsCovers.Summit.Prime
