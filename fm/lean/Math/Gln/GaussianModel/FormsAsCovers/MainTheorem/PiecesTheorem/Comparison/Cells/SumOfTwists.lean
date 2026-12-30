import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.DegreeShift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TwistChart

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Yoneda
open Grand.Limit (Divisors)
open Summit.Strong.Defect (twists)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
local notation "Cvx" => Grand.Limit.IsConvex
variable {F P ι : Type} [OpField F] [Divisors P] [Fintype ι] [DecidableEq ι] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A A' : B.Tame tripleUltrafilter}
  {M M' M'' : Y.Mod H} {a b a' b' o w : Deg H}

omit [Fintype ι] [DecidableEq ι] in
theorem mul_twists (u : ι → Deg H) (s v j) : mul (twists M u) a b s v j = mul M (a + u j) (b + u j) s (v j) := by rw [mul, mul, add_sub_add_right_eq_sub]; rfl

theorem isTaut_twists (h : IsTaut M) (u : ι → Deg H) : IsTaut (Y := Y) (twists M u) := by
  have := h.space
  have ker {V W : ι → Type} [∀ j, AddCommGroup (V j)] [∀ j, AddCommGroup (W j)] [∀ j, Module Y.Cᵐᵒᵖ (V j)] [∀ j, Module Y.Cᵐᵒᵖ (W j)] (f : ∀ j, V j →ₗ[Y.Cᵐᵒᵖ] W j) :
      Rk (LinearMap.piMap f).ker ⊥ = ∑ j, Rk (f j).ker ⊥ := by rw [← Rk.pi, Submodule.pi_univ_bot]; congr 1; ext; simp [funext_iff]
  refine ⟨⟨fun a => inferInstanceAs (IsLat Y.C (∀ j, M.obj (a + u j))), fun a => ?_⟩, fun a => ?_⟩
  · choose n f null even using fun j => h.isOver (a + u j)
    refine ⟨_, Strong.flatten ∘ₗ .piMap f, le_zero_iff.1 ((Rk.mono_left fun v z => ?_).trans_eq ((ker f).trans (by simp [null]))), fun c v => funext fun r =>
      congrFun ((congrArg (f _) (mul_twists ..)).trans (even (label n r).1 c _)) _⟩
    exact funext₂ fun j r => (Strong.flatten_apply (LinearMap.piMap f v) j r).symm.trans (congrFun z _)
  have lim := tendsto_finsetSum .univ fun j _ => h.slight (a + u j)
  rw [Finset.sum_const_zero] at lim
  refine lim.congr fun ⟨x, y, s⟩ => ?_
  have e : (Over.mul (Y := Y) (twists M u) (x + a) (y + a) s).hom = .piMap fun j => (Over.mul M (x + a + u j) (y + a + u j) s).hom := LinearMap.ext fun v => funext (mul_twists u s v)
  simp only [← add_assoc]
  rw [loss, e, ker, show (LinearMap.piMap _).range = .pi .univ fun j => (Over.mul M (x + a + u j) (y + a + u j) s).hom.range from SetLike.coe_injective (Set.range_piMap _),
    ← Submodule.pi_top .univ, Rk.pi, ENNReal.toReal_sum fun _ _ => Rk_finite _ _, ENNReal.toReal_sum fun _ _ => Rk_finite _ _]
  exact Finset.sum_add_distrib

omit [DecidableEq ι] in
theorem isRegular_twists (h : IsRegular M) {u : ι → Deg H} (cv : ∀ j, Cvx (u j).1) : IsRegular (Y := Y) (twists M u) := fun g c => by
  have key {g : Deg H} (c : Cvx g.1) : IsExactAt (Y.all.axes H) (twists M u) g := fun v => by
    have exact (j) : IsExactAt (Y.all.axes H) M (g + u j) := by
      simpa using good_iff_exact.1 (fun n => h _ ((c.add (cv j)).add ((convex P).Convex.toAddSubmonoid.nsmul_mem H.2 n))) 0
    have val (v) : Model.koszul (Y.all.axes H) (twists M u) (g + ·.card • (Y.all.axes H).h) v = fun T j =>
        Model.koszul (Y.all.axes H) M (g + ·.card • (Y.all.axes H).h + u j) (v · j) T := by
      funext T j; rw [koszul_apply, koszul_apply]; exact Finset.sum_apply ..
    replace exact (j) := (congrArg (fun G => Function.Exact (Model.koszul (Y.all.axes H) M G) (Model.koszul _ M G)) (funext fun _ => add_right_comm ..)).mp (exact j) (v · j)
    simp only [Set.mem_range, val, funext_iff] at exact ⊢
    exact forall_comm.trans ((forall_congr' exact).trans (Classical.skolem.trans ⟨fun ⟨w, e⟩ => ⟨fun T j => w j T, fun T j => e j T⟩, fun ⟨w, e⟩ => ⟨fun j T => w T j, fun j T => e T j⟩⟩))
  simpa using good_iff_exact.2 (fun n => key (g := g + n • (Y.all.axes H).h) (c.add ((convex P).Convex.toAddSubmonoid.nsmul_mem H.2 n))) 0

abbrev _root_.FormsAsCovers.Summit.Model.Over.IsTaut.sheaf (h : IsTaut M) (reg : IsRegular M) : Y.Sheaf H := 
  ⟨M, h.1, reg, reg.thick (h.isOver · |>.finite) fun _ p => (eventually_mem_nhdsWithin.and ((h.eventually _ (v := Tests.Space.polar H) H.2 p).mono fun _ => And.left)).exists⟩

theorem _root_.FormsAsCovers.Summit.Model.Over.IsTaut.tidy (h : IsTaut M) (reg : IsRegular M) : (h.sheaf reg).IsTidy (CategoryTheory.CategoryStruct.id M) :=
  ⟨fun _ _ => CategoryTheory.IsIso.id _, fun _ => h.steady _, h.thick, id⟩

namespace Yoneda.Shifted

theorem mul_self (v) : mul M a a 1 v = v := by rw [mul, sub_self, Tests.Filtration.of_one, M.act_one]; rfl

variable (M) in
def proj (u : ι → Deg H) (j) : Shifted (Y := Y) (twists M u) M (u j) where
  app a b := (mul M (a + u j) b 1).hom ∘ₗ .proj (φ := fun j => M.obj (a + u j)) j
  comm := by rintro a b _ _ rfl rfl s v; exact (mul_self _).trans ((mul_twists ..).trans (congrArg _ (mul_self _).symm))

variable (M) in
def single (u : ι → Deg H) (j) : Shifted (Y := Y) M (twists M u) (-u j) where
  app a b := .single _ (fun j => M.obj (b + u j)) j ∘ₗ (mul M a (b + u j) 1).hom
  comm {a b a' b'} x y s v := by
    obtain ⟨rfl, rfl⟩ := And.intro (eq_add_of_add_neg_eq x) (eq_add_of_add_neg_eq y)
    refine funext fun i => .trans ?_ (mul_twists ..).symm
    change Pi.single (M := fun j => M.obj (b' + u j)) j (mul M _ _ 1 _) i = mul M _ _ s (Pi.single (M := fun j => M.obj (a' + u j)) j (mul M _ _ 1 v) i)
    rw [mul_self, mul_self]; exact (Pi.apply_single (fun i => mul M (a' + u i) (b' + u i) s) (fun _ => map_zero _) j v i).symm

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {L : Flat fun _ => M} {L' : Flat fun _ => M'} {L'' : Flat fun _ => M''} {k l k' l' : ℕ}
  (f : Shifted M M' w) (R : N.Row L a k) (R' : N.Row L' a' l)

local notation "𝐞" => emb (Up (Over.C Y)) (Up F)

def mat : Matrix (Fin l) (Fin k) (Up F) := R'.U.map 𝐞 * (f.exists_isMatrix R.1.1 R'.1.1).choose * R.V.map 𝐞

theorem spec : f.IsMatrix R.1.1 R'.1.1 (f.exists_isMatrix R.1.1 R'.1.1).choose := (f.exists_isMatrix R.1.1 R'.1.1).choose_spec

omit [Serves Y.C F] in
theorem cancel (x : Matrix (Fin k) (Fin l) (Up F)) : R.V.map 𝐞 * (R.U.map 𝐞 * x : Matrix (Fin k) (Fin l) (Up F)) = R.1.1.one * x := by rw [← Matrix.mul_assoc, ← Matrix.map_mul, R.inv]

theorem mat_one : f.mat R R' * R.mat R 1 = f.mat R R' := by
  simp only [Sites.Row.mat_one, mat, Matrix.map_mul, Matrix.mul_assoc, cancel]; simp only [← Matrix.mul_assoc (Exists.choose _), (f.spec R R').one]

variable {f R R'}

section
variable (e : a + w = a') (t : IsTaut M) (t' : IsTaut M')
include e t t'

theorem mat_mem (h : N.Within A') (i j) : f.mat R R' i j ∈ N.ring ⊓ A'.ι.toRingHom.range.comap N.Φ := by
  have const (c : Up Y.C) : 𝐞 c ∈ N.ring ⊓ A'.ι.toRingHom.range.comap N.Φ := ⟨N.mem_ring.2 (N.isLocal (N.order.const c)), h.const c⟩
  simp only [mat, Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (sum_mem fun _ _ => mul_mem (const _) (Subring.mem_inf.2
    ⟨(f.spec R R').isLocal e t t' _ _, (f.spec R R').tame e t t' h R.generates R'.generates _ _⟩)) (const _)

theorem mat_fixed {g : 𝔖} (res : ∀ t ∈ T.reserved, g t = t) (i j) : g • f.mat R R' i j = f.mat R R' i j := by
  have mul {l m n : ℕ} {x : Matrix (Fin l) (Fin m) (Up F)} {y : Matrix (Fin m) (Fin n) (Up F)} (p : ∀ i j, g • x i j = x i j) (q : ∀ i j, g • y i j = y i j) (i j) : g • (x * y) i j = (x * y) i j := by
    rw [Matrix.mul_apply, Finset.smul_sum]; simp only [smul_mul', p, q]
  exact mul (mul (fun _ _ => ((𝐞).lies_iff.2 (Sites.Row.lies ..).1).fixed res) ((f.spec R R').fixed e t t' res)) (fun _ _ => ((𝐞).lies_iff.2 (Sites.Row.lies ..).2.1).fixed res) i j

theorem mat_comm {Q : N.Row L b k'} {Q' : N.Row L' b' l'} (e' : b + w = b') {s} (m : T.IsFree a b (QuaternionForms.move T.free s)) (m' : T.IsFree a' b' (QuaternionForms.move T.free s)) :
    f.mat Q Q' * R.mat Q s = R'.mat Q' s * f.mat R R' := by
  simp only [mat, Sites.Row.mat, Matrix.mul_assoc, cancel, NearSectionPair.sec_eq _ _ m, NearSectionPair.sec_eq _ _ m']
  rw [← Matrix.mul_assoc (Exists.choose _), (f.spec Q Q').one, ← Matrix.mul_assoc (Exists.choose _), (f.spec R R').comm e t t' (f.spec Q Q') e' m m', ← Matrix.mul_assoc (NearSectionPair.mat _ _ _), NearSectionPair.mat_one,
    Matrix.mul_assoc]

end

theorem mat_mul {c v} (g : Shifted M' M'' v) (Q : N.Row L'' c k') : g.mat R' Q * f.mat R R' =
    Q.U.map 𝐞 * ((g.exists_isMatrix R'.1.1 Q.1.1).choose * (f.exists_isMatrix R.1.1 R'.1.1).choose) * R.V.map 𝐞 := by
  simp only [mat, Matrix.mul_assoc, cancel]; rw [← Matrix.mul_assoc (Exists.choose _), (g.spec R' Q).one]

theorem sum_mat {κ : Type} [Fintype κ] {u v b : κ → Deg H} {l : κ → ℕ} (f : ∀ j, Shifted M M' (u j)) (g : ∀ j, Shifted M' M (v j)) (Q : ∀ j, N.Row L' (b j) (l j)) (t : IsTaut M) (t' : IsTaut M')
    (x : ∀ j, a + u j = b j) (y : ∀ j, b j + v j = a) (sum : ∀ c z, ∑ j, (g j).app (b j + c) (a + c) ((f j).app (a + c) _ z) = z) : ∑ j, (g j).mat (Q j) R * (f j).mat R (Q j) = R.mat R 1 := by
  simp only [mat_mul]; rw [← Matrix.sum_mul, ← Matrix.mul_sum, Sites.Row.mat_one, Matrix.map_mul, Matrix.map_mul]
  refine congrArg (R.U.map 𝐞 * · * R.V.map 𝐞) (.trans (by simp only [Matrix.sum_mul, Matrix.mul_assoc, ((f _).spec R _).one]) ((R.1.1.ext
    (Z := ∑ j, ((g j).exists_isMatrix (Q j).1.1 R.1.1).choose * ((f j).exists_isMatrix R.1.1 (Q j).1.1).choose) fun e m => ?_).trans R.1.1.one_one))
  choose p plain first using fun j => (f j).exists_plain L L' (x j) t t' (R.mem m).1
  choose q second using fun j => (g j).exists_carries L' L (y j) t' t (plain j)
  simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, ((f _).spec R _).out (first _), ((g _).spec _ R).out (second _)]
  refine (NearSectionPair.sum_G _ fun v x m => ?_).trans (R.fix _).symm
  simp only [second _ v x m, first _ v x m]
  obtain ⟨t, e⟩ := L.lim_surjective (PermutationTwist.val _ (e.ψ L v x))
  have k : ∑ j, (g j).lim L' L (b j + T.deg v) (a + T.deg v) ((f j).lim L L' _ _ (L.lim _ t)) = L.lim _ t := by
    rw [Finset.sum_congr rfl fun j _ => (congrArg _ ((f j).lim_lim L L' t)).trans ((g j).lim_lim L' L _), ← map_sum]
    exact congrArg _ (funext fun q => (Finset.sum_apply ..).trans (sum ..))
  rwa [e] at k

theorem mat_zero {c v} (g : Shifted M' M'' v) (Q : N.Row L'' c k') (t : IsTaut M) (t' : IsTaut M') (t'' : IsTaut M'') (x : a + w = a') (y : a' + v = c)
    (zero : ∀ e z, g.app (a' + e) (c + e) (f.app (a + e) _ z) = 0) : g.mat R' Q * f.mat R R' = 0 := by
  rw [mat_mul, ← (f.spec R R').one, ← Matrix.mul_assoc (Exists.choose _), R.1.1.ext (Z' := 0) fun e m => ?_]; · simp
  obtain ⟨p, plain, first⟩ := f.exists_plain L L' x t t' (R.mem m).1
  obtain ⟨q, second⟩ := g.exists_carries L' L'' y t' t'' plain
  rw [← Matrix.mulVec_mulVec, (f.spec R R').out first, (g.spec R' Q).out second, ← NearSectionPair.sum_G Q.1.1 (e := Empty.elim) fun v x m => ?_]; · simp
  obtain ⟨t, k⟩ := L.lim_surjective (PermutationTwist.val _ (e.ψ L v x))
  have : 0 = g.lim L' L'' (a' + T.deg v) (c + T.deg v) (f.lim L L' _ _ (L.lim _ t)) := 
    .symm (((congrArg _ (f.lim_lim L L' t)).trans (g.lim_lim L' L'' _)).trans ((congrArg _ (funext fun _ => zero ..)).trans (L''.lim _).map_zero))
  rw [second v x m, first v x m, Finset.sum_of_isEmpty]; rwa [k] at this

end Yoneda.Shifted

structure Inner.Iso (R Q : Inner Y H A) where
  hom : R.Map Q
  inv : Q.Map R
  inv_hom {a : Deg H} : Cvx a.1 → inv.app a * hom.app a = R.act a a 1
  hom_inv {a : Deg H} : Cvx a.1 → hom.app a * inv.app a = Q.act a a 1

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {L : Flat fun _ => M} {n n' : Deg H → ℕ} {u : ι → Deg H}

theorem Joins.along {s} {D : Deg H → Deg H} (p : Joins (Y := Y) a b s) (eq : ∀ a, D a = a + w) (cw : Cvx w.1) : Joins (D a) (D b) s := by rw [eq, eq]; exact p.twist cw

abbrev Inner.along (R : Inner Y H A) (D : Deg H → Deg H) (eq : ∀ a, D a = a + w) (cw : Cvx w.1) : Inner Y H A := { R with
  n a := R.n (D a), act a b := R.act (D a) (D b), add p q := R.add (p.along eq cw) (q.along eq cw), mul p q := R.mul (p.along eq cw) (q.along eq cw), null p := R.null (p.along eq cw)
  isLocal p := R.isLocal (p.along eq cw), smul p := R.smul (p.along eq cw), const {a} c p := R.const (a := D a) c (eq a ▸ p.add cw), one {a} r c p := R.one (a := D a) r c (eq a ▸ p.add cw)
  fixed p := R.fixed (p.along eq cw) }

set_option maxHeartbeats 1600000 in
open Shifted Sites in
theorem Yoneda.Sites.exists_sum (t : IsTaut M) (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (n a)) (h : B.SplitsAt tripleUltrafilter) (cv : ∀ j, Cvx (u j).1) {D : Deg H → Deg H}
    (eq : ∀ a, D a = a + w) (cw : Cvx w.1) {L' : Flat fun _ => (twists M (u · + w) : Y.Mod H)}
    (R' : ∀ a : Deg H, Cvx a.1 → N.Row L' (a + o) (n' a)) : ∃ φ : (inner R').Iso (((inner R).along D eq cw).sum h cv), ∀ {A'}, N.Within A' → ∀ a : Deg H, Cvx a.1 →
      ∀ i j, A.ι (φ.hom.app a i j) ∈ Set.range A'.ι ∧ A.ι (φ.inv.app a j i) ∈ Set.range A'.ι := by
  have t' := isTaut_twists t (u · + w)
  have conv {a : Deg H} (c : Cvx a.1) (j) : Cvx (D (a + u j)).1 := eq _ ▸ (c.add (cv j)).add cw
  have up (a j) : a + o + (u j + w) = D (a + u j) + o := by rw [eq]; abel
  have low (a j) : D (a + u j) + o + -(u j + w) = a + o := by rw [eq]; abel
  have lift {k l} {a : Deg H} (x : Cvx a.1 → Matrix (Fin k) (Fin l) (Up F)) (m : ∀ c i j, N.Φ (x c i j) ∈ Set.range A.ι) : ∃ φ : Matrix _ _ (Op A.L), ∀ c, φ.map A.ι = (x c).map N.Φ :=
    (em (Cvx a.1)).elim (fun c => ⟨N.down (x c), fun _ => Matrix.ext fun i j => Function.invFun_eq (m c i j)⟩) fun n => ⟨0, (absurd · n)⟩
  choose p vp using fun a j => lift (fun c => (proj M (u · + w) j).mat (R' a c) (R (D (a + u j)) (conv c j))) fun _ _ _ => (mat_mem (up a j) t' t N.within ..).2
  choose q vq using fun a j => lift (fun c => (single M (u · + w) j).mat (R (D (a + u j)) (conv c j)) (R' a c)) fun _ _ _ => (mat_mem (low a j) t t' N.within ..).2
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
      (by rw [Shifted.mat_one, vq]))) ..)⟩, fun {a} c => ?_, fun {a} c => ?_⟩, fun w a c i j =>
    ⟨Set.mem_of_eq_of_mem (congrFun₂ (vp a _ c) ..) (mat_mem (up ..) t' t w ..).2, Set.mem_of_eq_of_mem (congrFun₂ (vq a _ c) ..) (mat_mem (low ..) t t' w ..).2⟩⟩
  · have m := (k.twist (cv (label _ r).1)).along eq cw
    exact (congrFun₂ (inj ((mul (vp b (label _ r).1 k.2) (ι_act R' k)).trans ((congrArg (Matrix.map · N.Φ) (mat_comm (up ..) t' t (up ..) (k.isFree T o) (m.isFree T o))).trans
      (mul (ι_act R m) (vp a _ k.1)).symm))) _ c).trans (left (fun j => (inner R).act (D (a + u j)) (D (b + u j)) s) r c).symm
  · have m := (k.twist (cv (label _ c).1)).along eq cw
    exact (right ..).trans (congrFun₂ (inj ((mul (vq b (label _ c).1 k.2) (ι_act R m)).trans ((congrArg (Matrix.map · N.Φ) (mat_comm (low ..) t t' (low ..) (m.isFree T o) (k.isFree T o))).trans
      (mul (ι_act R' k) (vq a _ k.1)).symm))) r _)
  · refine .trans (b := ∑ j, q a j * p a j) (Matrix.ext fun r s => (sum fun x => σ a r x * π a x s).trans (Matrix.sum_apply r s _ fun j => q a j ⬝ p a j).symm)
      (inj ((map_sum A.ι.toRingHom.mapMatrix ..).trans ((Finset.sum_congr rfl fun j _ => mul (vq a j c) (vp a j c)).trans ((map_sum N.Φ.mapMatrix ..).symm.trans
        (.trans (congrArg (Matrix.map · N.Φ) (sum_mat _ _ _ t' t (up a) (low a) fun e z => ?_)) (ι_act R' (.one c)).symm)))))
    exact (Finset.sum_congr rfl fun j _ => congrArg (Pi.single j) ((one (a := a + o + e + (u j + w)) (b := D (a + u j) + o + e) (by rw [eq]; abel) _).trans (mul_self _))).trans (Finset.univ_sum_single z)
  refine congrArg (Matrix.submatrix · (label _) (label _)) (show π a * σ a = .blockDiagonal' fun j => (inner R).act (D (a + u j)) (D (a + u j)) 1 from Matrix.ext fun ⟨i, r⟩ ⟨j, s⟩ => ?_)
  obtain rfl | ne := eq_or_ne i j
  · refine (congrFun₂ (inj ((mul (vp a i c) (vq a i c)).trans (.trans (congrArg (Matrix.map · N.Φ) ((Fintype.sum_unique _).symm.trans (sum_mat (κ := Unit) (fun _ => single M (u · + w) i)
      (fun _ => proj M (u · + w) i) (fun _ => R' a c) t t' (fun _ => low a i) (fun _ => up a i) fun e z => ?_))) (ι_act R (.one (conv c i))).symm))) r s).trans
      (Matrix.blockDiagonal'_apply_eq (fun j => (inner R).act (D (a + u j)) (D (a + u j)) 1) i r s).symm
    exact (Fintype.sum_unique _).trans ((congrArg (Over.mul M _ _ 1) (Pi.single_eq_same (M := fun j => M.obj (a + o + e + (u j + w))) i _)).trans ((one (a := D (a + u i) + o + e) (b := a + o + e + (u i + w)) (by rw [eq]; abel) _).trans (mul_self _)))
  refine (congrFun₂ (inj (y := 0) ((mul (vp a i c) (vq a j c)).trans ?_)) r s).trans (Matrix.blockDiagonal'_apply_ne (fun j => (inner R).act (D (a + u j)) (D (a + u j)) 1) r s ne).symm
  rw [mat_zero _ _ t t' t (low a j) (up a i) fun e z => (congrArg (Over.mul M _ _ 1) (Pi.single_eq_of_ne ne _)).trans (map_zero _)]; simp

end FormsAsCovers.Summit.Prime
