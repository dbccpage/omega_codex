import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.SumOfTwistsGerm

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Yoneda
open Grand.Limit (Divisors)
open Summit.Strong.Defect (twists)
local notation "Cvx" => Grand.Limit.IsConvex
variable {F P ι : Type} [OpField F] [Divisors P] [Fintype ι] [DecidableEq ι] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A A' : B.Tame tripleUltrafilter}
  {M M' M'' : Y.Mod H} {a b a' b' o w : Deg H}
variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {L : Flat fun _ => M} {n n' : Deg H → ℕ} {u : ι → Deg H}

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

set_option maxHeartbeats 2400000 in
open Shifted Sites in
theorem Yoneda.Sites.exists_slots (t : IsTaut M) (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (n a)) (h : B.SplitsAt tripleUltrafilter) (cv : ∀ j, Cvx (u j).1) {D : Deg H → Deg H}
    (eq : ∀ a, D a = a + w) (cw : Cvx w.1) {L' : Flat fun _ => (twists M u : Y.Mod H)}
    (R' : ∀ a : Deg H, Cvx a.1 → N.Row L' (a + (w + o)) (n' a)) : ∃ φ : (inner R').Iso (((inner R).along D eq cw).sum h cv), ∀ {A'}, N.Within A' → ∀ a : Deg H, Cvx a.1 →
      (∀ i j, A.ι (φ.hom.app a i j) ∈ Set.range A'.ι ∧ A.ι (φ.inv.app a j i) ∈ Set.range A'.ι) ∧ ∀ c j k r s,
        A.ι (φ.hom.app a ((label fun j => n (D (a + u j))).symm ⟨j, r⟩) s) = N.Φ ((proj M u j).mat (R' a c) (R (D (a + u j)) k) r s) := by
  have t' := isTaut_twists t u
  have conv {a : Deg H} (c : Cvx a.1) (j) : Cvx (D (a + u j)).1 := eq _ ▸ (c.add (cv j)).add cw
  have up (a j) : a + (w + o) + u j = D (a + u j) + o := by rw [eq]; abel
  have low (a j) : D (a + u j) + o + -u j = a + (w + o) := by rw [eq]; abel
  have lift {k l} {a : Deg H} (x : Cvx a.1 → Matrix (Fin k) (Fin l) (Up F)) (m : ∀ c i j, N.Φ (x c i j) ∈ Set.range A.ι) : ∃ φ : Matrix _ _ (Op A.L), ∀ c, φ.map A.ι = (x c).map N.Φ :=
    (em (Cvx a.1)).elim (fun c => ⟨N.down (x c), fun _ => Matrix.ext fun i j => Function.invFun_eq (m c i j)⟩) fun n => ⟨0, (absurd · n)⟩
  choose p vp using fun a j => lift (fun c => (proj M u j).mat (R' a c) (R (D (a + u j)) (conv c j))) fun _ _ _ => (mat_mem (up a j) t' t N.within ..).2
  choose q vq using fun a j => lift (fun c => (single M u j).mat (R (D (a + u j)) (conv c j)) (R' a c)) fun _ _ _ => (mat_mem (low a j) t t' N.within ..).2
  have inj {α β : Type} {x y : Matrix α β (Op A.L)} (e : x.map A.ι = y.map A.ι) : x = y := Matrix.map_injective A.ι.injective e
  have mul {α β γ : Type} [Fintype β] {x : Matrix α β (Op A.L)} {y : Matrix β γ (Op A.L)} {x' y'} (a : x.map A.ι = Matrix.map x' N.Φ) (b : y.map A.ι = Matrix.map y' N.Φ) :
      (x * y).map A.ι = (x' * y').map N.Φ := by rw [Matrix.map_mul, Matrix.map_mul, a, b]
  have good {x y} (e : A.ι x = N.Φ y) (m : y ∈ N.ring) (k : ∀ g : 𝔖, (∀ t ∈ T.reserved, g t = t) → g • y = y) : B.IsLocal (A.ι x) ∧ Lies B.rows x :=
    ⟨e ▸ N.mem_ring.1 m, _, le_rfl, B.countable.mono Set.subset_union_left, fun g fix => A.ι.injective <| by
      obtain ⟨G, res, -, l⟩ := N.smul fix ((inner R).exists_perm fix).choose_spec
      rw [map_smul, e, ← l, k G res]⟩
  have one {a b c : Deg H} (e : a = b) (v) : Over.mul M b c 1 (Over.mul M a b 1 v) = Over.mul M a c 1 v := by subst e; rw [mul_self]
  have sum {a : Deg H} (f : (Σ j, Fin (n (D (a + u j)))) → Op A.L) : ∑ r, f (label _ r) = ∑ j, ∑ r, f ⟨j, r⟩ := (Equiv.sum_comp ..).trans (Fintype.sum_sigma _)
  let π (a) : Matrix (Σ j, Fin (n (D (a + u j)))) (Fin (n' a)) (Op A.L) := .of fun r => p a r.1 r.2
  let σ (a) : Matrix (Fin (n' a)) (Σ j, Fin (n (D (a + u j)))) (Op A.L) := .of fun r c => q a c.1 r c.2
  have left {a b} (x : ∀ j, Matrix (Fin (n (D (b + u j)))) (Fin (n (D (a + u j)))) (Op A.L)) (r c) : (diagOf x ⬝ (π a).submatrix (label _) id : Matrix _ (Fin (n' a)) _) r c =
      (x (label _ r).1 ⬝ p a (label _ r).1 : Matrix _ (Fin (n' a)) _) (label (fun j => n (D (b + u j))) r).2 c :=
    (congrFun₂ (Matrix.submatrix_mul_equiv ..) r c).trans (blockDiagonal'_mulVec x (π a · c) _ _)
  have right {a b} (x : ∀ j, Matrix (Fin (n (D (b + u j)))) (Fin (n (D (a + u j)))) (Op A.L)) (r c) : ((σ b).submatrix id (label _) ⬝ diagOf x : Matrix (Fin (n' b)) _ _) r c =
      (q b (label _ c).1 ⬝ x (label _ c).1 : Matrix (Fin (n' b)) _ _) r (label (fun j => n (D (a + u j))) c).2 := by
    refine (congrFun₂ (Matrix.submatrix_mul_equiv ..) r c).trans ((Fintype.sum_sigma _).trans ?_)
    generalize label _ c = c; obtain ⟨j, c⟩ := c
    exact (Fintype.sum_eq_single j fun _ n => Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (Matrix.blockDiagonal'_apply_ne _ _ _ n)).trans
      (Finset.sum_congr rfl fun _ _ => congrArg _ (Matrix.blockDiagonal'_apply_eq ..))
  refine ⟨⟨⟨fun a => (π a).submatrix (label _) id, fun {a} i j c => good (congrFun₂ (vp a _ c) ..) (mat_mem (up ..) t' t N.within ..).1 fun _ k => mat_fixed (up ..) t' t k ..,
    fun {a b s} k => Matrix.ext fun r c => ?_, fun {a} c => Matrix.ext fun r _ => congrFun₂ (inj ((mul (vp a (label _ r).1 c) (ι_act R' (.one c))).trans (by rw [Shifted.mat_one, vp]))) ..⟩,
    ⟨fun a => (σ a).submatrix id (label _), fun {a} i j c => good (congrFun₂ (vq a _ c) ..) (mat_mem (low ..) t t' N.within ..).1 fun _ k => mat_fixed (low ..) t t' k ..,
    fun {a b s} k => Matrix.ext fun r c => ?_, fun {a} c => Matrix.ext fun _ r => (right ..).trans (congrFun₂ (inj ((mul (vq a (label _ r).1 c) (ι_act R (.one (conv c _)))).trans
      (by rw [Shifted.mat_one, vq]))) ..)⟩, fun {a} c => ?_, fun {a} c => ?_⟩, fun w a c => ⟨fun i j =>
    ⟨Set.mem_of_eq_of_mem (congrFun₂ (vp a _ c) ..) (mat_mem (up ..) t' t w ..).2, Set.mem_of_eq_of_mem (congrFun₂ (vq a _ c) ..) (mat_mem (low ..) t t' w ..).2⟩, fun _ j _ r s =>
      (congrArg (A.ι <| π a · s) (Equiv.apply_symm_apply ..)).trans (congrFun₂ (vp a j c) r s)⟩⟩
  · have m := (k.twist (cv (label _ r).1)).along eq cw
    exact (congrFun₂ (inj ((mul (vp b (label _ r).1 k.2) (ι_act R' k)).trans ((congrArg (Matrix.map · N.Φ) (mat_comm (up ..) t' t (up ..) (k.isFree T (w + o)) (m.isFree T o))).trans
      (mul (ι_act R m) (vp a _ k.1)).symm))) _ c).trans (left (fun j => (inner R).act (D (a + u j)) (D (b + u j)) s) r c).symm
  · have m := (k.twist (cv (label _ c).1)).along eq cw
    exact (right ..).trans (congrFun₂ (inj ((mul (vq b (label _ c).1 k.2) (ι_act R m)).trans ((congrArg (Matrix.map · N.Φ) (mat_comm (low ..) t t' (low ..) (m.isFree T o) (k.isFree T (w + o)))).trans
      (mul (ι_act R' k) (vq a _ k.1)).symm))) r _)
  · refine .trans (b := ∑ j, q a j * p a j) (Matrix.ext fun r s => (sum fun x => σ a r x * π a x s).trans (Matrix.sum_apply r s _ fun j => q a j ⬝ p a j).symm)
      (inj ((map_sum A.ι.toRingHom.mapMatrix ..).trans ((Finset.sum_congr rfl fun j _ => mul (vq a j c) (vp a j c)).trans ((map_sum N.Φ.mapMatrix ..).symm.trans
        (.trans (congrArg (Matrix.map · N.Φ) (sum_mat _ _ _ t' t (up a) (low a) fun e z => ?_)) (ι_act R' (.one c)).symm)))))
    exact (Finset.sum_congr rfl fun j _ => congrArg (Pi.single j) ((one (a := a + (w + o) + e + u j) (b := D (a + u j) + o + e) (by rw [eq]; abel) _).trans (mul_self _))).trans (Finset.univ_sum_single z)
  refine congrArg (Matrix.submatrix · (label _) (label _)) (show π a * σ a = .blockDiagonal' fun j => (inner R).act (D (a + u j)) (D (a + u j)) 1 from Matrix.ext fun ⟨i, r⟩ ⟨j, s⟩ => ?_)
  obtain rfl | ne := eq_or_ne i j
  · refine (congrFun₂ (inj ((mul (vp a i c) (vq a i c)).trans (.trans (congrArg (Matrix.map · N.Φ) ((Fintype.sum_unique _).symm.trans (sum_mat (κ := Unit) (fun _ => single M u i)
      (fun _ => proj M u i) (fun _ => R' a c) t t' (fun _ => low a i) (fun _ => up a i) fun e z => ?_))) (ι_act R (.one (conv c i))).symm))) r s).trans
      (Matrix.blockDiagonal'_apply_eq (fun j => (inner R).act (D (a + u j)) (D (a + u j)) 1) i r s).symm
    exact (Fintype.sum_unique _).trans ((congrArg (Over.mul M _ _ 1) (Pi.single_eq_same (M := fun j => M.obj (a + (w + o) + e + u j)) i _)).trans ((one (a := D (a + u i) + o + e) (b := a + (w + o) + e + u i) (by rw [eq]; abel) _).trans (mul_self _)))
  refine (congrFun₂ (inj (y := 0) ((mul (vp a i c) (vq a j c)).trans ?_)) r s).trans (Matrix.blockDiagonal'_apply_ne (fun j => (inner R).act (D (a + u j)) (D (a + u j)) 1) r s ne).symm
  rw [mat_zero _ _ t t' t (low a j) (up a i) fun e z => (congrArg (Over.mul M _ _ 1) (Pi.single_eq_of_ne ne _)).trans (map_zero _)]; simp

end FormsAsCovers.Summit.Prime

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
variable {P F Ω' C₀ α β γ : Type} [OpField F] [OpField Ω'] [OpField C₀] [Divisors P] [Fintype α] [Fintype β] [Fintype γ] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J J₀ : Site ↪ Site} {a b o : Deg H} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'}
  {Γ : Plane S φ T.reserved} {B : Prime.Ground} {A A' : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)}
  {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter} {j : C₀ →+* Up Γ.E} {e : C₀ →+* UltraPower B.E tripleUltrafilter} {Q : Prime.Inner Y H A} {Θ : Prime.Strong.Acts N.splits.ring Y Q.n}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {M : GrMod (Y.all.deg H) (ModuleCat.{0} (UltraPower B.E tripleUltrafilter)ᵐᵒᵖ)}

set_option maxHeartbeats 800000 in
theorem exists_likeness {ι : Type} [Fintype ι] [DecidableEq ι] {V : Y.Mod H} (taut : Model.Over.IsTaut V) (reg : Model.Over.IsRegular V) {L₀ : Flat fun _ => V} {n : Deg H → ℕ}
    (R₀ : ∀ a : Deg H, IsConvex a.1 → N.Row L₀ (a + o) (n a)) {u : ι → Deg H} (cv : ∀ i, IsConvex (u i).1) {D : Deg H → Deg H} (eq : ∀ a, D a = a + b) (cb : IsConvex b.1)
    {L : Flat fun _ => ((Prime.isTaut_twists taut u).sheaf (Prime.isRegular_twists reg cv)).M} (R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + (b + o)) (k a))
    (within : N.Within A') (le : Set.range A'.ι ⊆ e.range) (comp : ∀ z, Φ (Prime.Yoneda.up Γ.j z) = N.Φ z) (val : ∀ z, Φ (j z) = e z) : letI Q := (Sites.inner R₀).along D eq cb
    ∃ ℓ : (Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q.sum N.splits cv) (Θ := (Q.acts N.splits J₀).sum u) (J₀ := J₀)), ∀ a c j k r s,
      A.ι (ℓ.hom.app a ((Prime.label fun j => n (D (a + u j))).symm ⟨j, r⟩) s) = N.Φ ((Prime.Yoneda.Shifted.proj V u j).mat (R a c) (R₀ (D (a + u j)) k) r s) :=
  letI Q := (Sites.inner R₀).along D eq cb
  let ⟨f, mem⟩ := Sites.exists_slots taut R₀ N.splits cv eq cb R
  ⟨⟨f, comp, val, fun {a b s} p q m => Matrix.map_injective N.splits.ring.subtype_injective (((Q.sum N.splits cv).gives N.splits J₀ p q m).trans
    ((Prime.diagOf_map _ (map_zero A.ι)).trans ((congrArg Prime.diagOf (funext fun i => Q.gives N.splits J₀ (a := a + u i) (b := b + u i) (p.add (cv i)) (q.add (cv i))
      (by rwa [add_sub_add_right_eq_sub]))).symm.trans (Prime.Strong.Acts.map_sum _ s).symm))), fun p r c => le ((mem within _ p).1 c r).2, fun p r c => le ((mem within _ p).1 r c).1⟩,
    fun a c => (mem within a c).2 c⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
