import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.QuotientAndInterior
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.DeepTermRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.WeakModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RayExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.LevelInequality

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Lift
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Model Model.Over Grand.Variety
open QuaternionForms hiding len img
open Grand.Limit (Divisors)
open Matrix (fromRows fromBlocks fromCols)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
local notation "Cvx" => Grand.Limit.IsConvex

theorem rk_rows_add {K α β γ δ : Type} [OpField K] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {p : Matrix β α K} {s : Matrix γ α K} {q : Matrix δ γ K} {t : Matrix δ β K}
    (e : q * s = t * p) : Mx.rk (fromRows p s) + Mx.rk (q * s) ≤ Mx.rk p + Mx.rk s := by
  classical
  refine (Mx.rk_triangular _ _ (fromRows 0 s)).trans ?_
  rw [← Mx.rk_fromBlocks, show fromBlocks (fromRows p s) (fromRows 0 s) 0 (q * s) =
    fromBlocks (fromRows (1 : Matrix β β K) (0 : Matrix γ β K)) (fromRows 0 (1 : Matrix γ γ K)) (-t) q ⬝ fromBlocks p 0 0 s ⬝ fromBlocks (1 : Matrix α α K) 0 1 (1 : Matrix α α K) by
      simp only [Matrix.fromBlocks_multiply]; congr 1 <;> simp [e]
      ext (i | i) j <;> simp]
  exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)

variable {B : Ground} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b c u o o' : Deg H}

section
variable {R S R' : Inner Y H A}

def MapsOnto (R S : Inner Y H A) : Prop := ∃ π : R.Map S, IsFull π

theorem IsFull.followed (split : B.SplitsAt tripleUltrafilter) {q : R'.Map R} {π : R.Map S} (x : IsFull q) (y : IsFull π) : IsFull (after split q π) := fun c m a p => by
  have loc (i j) := (π.isLocal i j p).1
  refine (y c m p).trans (le_of_eq (congrArg (fun U => (Rk U ⊥).toReal) (show Mx.img (c.mat m (π.app a)) = Mx.img (c.mat m (π.app a * q.app a)) from ?_)))
  rw [← mat_mul split c m loc fun i j => (q.isLocal i j p).1, Mx.img_mul, IsFull.img (split := split) (c := c) (m := m) x p, ← Mx.img_mul]
  exact congrArg _ ((mat_mul split c m loc (R.isLocal (.one p))).trans (congrArg _ (π.one p))).symm

theorem MapsOnto.trans (split : B.SplitsAt tripleUltrafilter) : MapsOnto R' R → MapsOnto R S → MapsOnto R' S | ⟨_, x⟩, ⟨_, y⟩ => ⟨_, x.followed split y⟩

omit [NeZero d] in
theorem equation_local (R : Inner Y H A) (j : Joins (Y := Y) a b 1) (k l) : B.IsLocal (A.ι (R.act a b 1 k l)) ∧ Lies B.rows (R.act a b 1 k l) :=
  ⟨R.isLocal j k l, _, le_rfl, B.countable.mono Set.subset_union_left, fun _ f => (R.exists_perm f).elim fun γ site =>
    congrFun₂ ((R.smul j f site).symm.trans (congrArg _ (smul_one γ))) k l⟩

theorem mapsOnto_raise {split} {p : R.Poles split} (pole : p.Mem u 1) : MapsOnto R (R.twist (p.isConvex pole)) := by
  have up {a : Deg H} (k : Cvx a.1) : Joins (Y := Y) a (a + u) 1 := Inner.Poles.joins pole k
  refine ⟨⟨fun a => R.act a (a + u) 1, fun i j k => equation_local R (up k) i j, fun j => (R.mul j (up j.2)).trans (.trans (by rw [one_mul, mul_one]) (R.mul (up j.1) (j.twist (p.isConvex pole))).symm),
    fun k => (R.mul (.one k) (up k)).trans (by rw [one_mul])⟩, fun c m a k => ?_⟩
  obtain ⟨W, mem, -, e⟩ := p.inv pole k
  exact (congrArg Mx.rk ((mat_mul split c m (R.isLocal (up k)) fun i j => (R.mem_ring.1 (mem i j)).1).trans (congrArg _ e))).ge.trans (Mx.rk_mul_le_left ..)

abbrev twisted (π : R.Map S) (cv : Cvx c.1) : (R.twist cv).Map (S.twist cv) :=
  ⟨(π.app <| · + c), fun {a} i j p => π.isLocal (a := a + c) i j (p.add cv), fun j => π.comm (j.twist cv), fun {a} p => π.one (a := a + c) (p.add cv)⟩

omit [NeZero d] in
theorem approx_kills_ker_of_rank_sub_le (π : R.Map S) {s : Y.Ring} {δ} (j : Joins a b fun _ => s) (onto : Mx.rk (S.act a a 1) ≤ Mx.rk (π.app a))
    (le : Mx.rk (R.act a b fun _ => s) - Mx.rk (S.act a b fun _ => s) ≤ δ) : NearlyAnnihilatesKer a b s π δ := by
  have same := Grand.Lift.eq_of_rank (Mx.fg_img _) (Mx.fg_img _) (Mx.img_le_img.2 ⟨_, (π.one j.1).symm.trans (π.comm (.one j.1))⟩) onto
  have e : Mx.img (π.app b * R.act a b fun _ => s) = Mx.img (S.act a b fun _ => s) := by rw [π.comm j, Mx.img_mul, same, ← Mx.img_mul, S.mul (.one j.1) j, mul_one]
  have k := rk_rows_add (π.comm j)
  rw [show Mx.rk (π.app b * R.act a b fun _ => s) = Mx.rk (S.act a b fun _ => s) from congrArg (fun U => (Rk U ⊥).toReal) e] at k
  unfold NearlyAnnihilatesKer; linarith only [k, le]

omit [NeZero d] in
theorem NearlyAnnihilatesKer.carry {π : R.Map S} {s : Y.Ring} {δ ε η} (h : NearlyAnnihilatesKer a b s π δ) (j : Joins a b fun _ => s) (pos : 0 ≤ u.1) (p : Cvx (a + u).1) (q : Cvx (b + u).1)
    (x : Loses R a (a + u) ε) (y : Loses S a (a + u) η) : NearlyAnnihilatesKer (a + u) (b + u) s π (δ + ε + η) := by
  have up {a : Deg H} (k : Cvx a.1) (l : Cvx (a + u).1) : Joins (Y := Y) a (a + u) 1 := ⟨k, l, fun _ => by rw [add_sub_cancel_left]; exact Y.all.one pos⟩
  have j' : Joins (a + u) (b + u) fun _ => s := ⟨p, q, by rw [add_sub_add_right_eq_sub]; exact j.mem⟩
  have left (R : Inner Y H A) := (R.mul (up j.1 p) (.one p)).trans (congrArg _ (one_mul 1))
  have right (R : Inner Y H A) := (R.mul (.one j.1) (up j.1 p)).trans (congrArg _ (one_mul 1))
  have first := Summit.Model.rk_frobenius (fromRows (π.app (a + u)) (R.act (a + u) (b + u) fun _ => s)) (R.act (a + u) (a + u) 1) (R.act a (a + u) 1)
  have second := Summit.Model.rk_frobenius (S.act a (a + u) 1) (S.act a a 1) (π.app a)
  rw [Matrix.mul_assoc, left, Matrix.fromRows_mul _ _ (R.act (a + u) (a + u) 1), π.one p, R.mul (.one p) j', mul_one,
    show fromRows (π.app (a + u)) (R.act (a + u) (b + u) fun _ => s) * R.act a (a + u) 1 =
      fromBlocks (S.act a (a + u) 1) 0 0 (R.act b (b + u) 1) ⬝ fromRows (π.app a) (R.act a b fun _ => s) by
        simp [Matrix.fromBlocks_mul_fromRows, π.comm (up j.1 p), R.mul (up j.1 p) j', R.mul j (up j.2 q)]] at first
  rw [right, ← π.comm (.one j.1), π.one j.1, ← π.comm (up j.1 p)] at second
  unfold NearlyAnnihilatesKer at h ⊢; unfold Loses Interior.rank at x y
  linarith only [h, x, y, first.trans (add_le_add le_rfl (Mx.rk_mul_le_right ..)), second.trans (add_le_add le_rfl (Mx.rk_mul_le_left ..)),
    (congrArg Mx.rk (right R)).ge.trans (Mx.rk_mul_le_right ..), (congrArg Mx.rk (left S)).ge.trans (Mx.rk_mul_le_left ..)]

end

open Yoneda (Sites NearSectionPair)

variable {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {N : Sites T A} {M M' : Y.Mod H} {L : Flat fun _ => M} {L' : Flat fun _ => M'}
  {n n' : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))

theorem exists_higher (cv : Cvx c.1) (eq : c + o = o') : ∃ Q : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o') (n (a + c)),
    MapsOnto ((Sites.inner R).twist cv) (Sites.inner Q) ∧ MapsOnto (Sites.inner Q) ((Sites.inner R).twist cv) := by
  obtain ⟨Q, e⟩ : ∃ Q : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o') (n (a + c)), ∀ {a b s}, Joins a b s → (Sites.inner Q).act a b s = ((Sites.inner R).twist cv).act a b s := by
    have row (a) : a + c + o = a + o' := by rw [add_assoc, eq]
    have mat {a a' b b' : Deg H} {k l} (x : N.Row L a k) (y : N.Row L b l) (p : a = a') (q : b = b') (s) : (p ▸ x : N.Row L a' k).mat (q ▸ y : N.Row L b' l) s = x.mat y s := by subst p q; rfl
    refine ⟨fun a p => row a ▸ R (a + c) (p.add cv), fun j => Matrix.map_injective A.ι.injective ((Sites.ι_act _ j).trans (.trans ?_ (Sites.ι_act R (j.twist cv)).symm))⟩
    exact congrArg (Matrix.map · N.Φ) (mat ..)
  have comm {a b s} (j : Joins a b s) : (Sites.inner Q).act b b 1 * (Sites.inner Q).act a b s = (Sites.inner Q).act a b s * (Sites.inner Q).act a a 1 := by
    rw [(Sites.inner Q).mul j (.one j.2), (Sites.inner Q).mul (.one j.1) j, one_mul, mul_one]
  have idem {a : Deg H} (p : Cvx a.1) := ((Sites.inner Q).mul (.one p) (.one p)).trans (congrArg _ (one_mul 1))
  exact ⟨Q, ⟨⟨fun a => (Sites.inner Q).act a a 1, fun i j p => equation_local (Sites.inner Q) (.one p) i j, fun j => by rw [← e j]; exact comm j, fun p => by rw [← e (.one p)]; exact idem p⟩,
      fun _ _ _ _ => le_rfl⟩,
    ⟨fun a => (Sites.inner Q).act a a 1, fun i j p => equation_local (Sites.inner Q) (.one p) i j, fun j => by rw [← e j]; exact comm j, idem⟩,
      fun c m _ p => (congrArg (Mx.rk <| c.mat m ·) (e (.one p))).ge⟩

variable (deep : Yoneda.IsDeep E.toTwin N.Φ)
include deep

open Yoneda Yoneda.Link in
variable {R} in
theorem isFull_of {Q : ∀ a : Deg H, Cvx a.1 → N.Row L' (a + o) (n' a)} {f π} (spec : Sites.Realises R Q f π) (taut : IsTaut M) (taut' : IsTaut M')
    (onto : ∀ a, Function.Surjective (f.app a)) : Lift.IsFull π := fun c m a k => by
  obtain ⟨Z, mat, e⟩ := spec a k
  have const {i j : ℕ} (x : Matrix (Fin i) (Fin j) (Up Y.C)) : N.Local (x.map (emb _ (Up F))) := fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _))
  have loc := ((const (Q a k).U).mul (mat.isLocal taut taut')).mul (const (R a k).V)
  have back : (Q a k).V.map (emb _ (Up F)) * ((Q a k).U.map (emb _ (Up F)) * Z * (R a k).V.map (emb _ (Up F))) * (R a k).U.map (emb _ (Up F)) = Z := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, (Q a k).inv, Matrix.mul_assoc, ← Matrix.map_mul, (R a k).inv]; erw [mat.one_mul taut taut', mat.one]
  refine (Sites.size_eq c m Q k).trans_le ((deep.onto mat taut taut' onto c m).trans ?_)
  rw [← back, Yoneda.Link.on_mul c m ((const _).mul loc) (const _), Yoneda.Link.on_mul c m (const _) loc]
  exact (Mx.rk_mul_le_left ..).trans ((Mx.rk_mul_le_right ..).trans (congrArg (fun x => Mx.rk (Matrix.map x (c.loc m))) e).ge)

theorem exists_onto (big : X.IsBig H) (taut : IsTaut M) (taut' : IsTaut M') (f : M ⟶ M') (onto : ∀ a, Function.Surjective (f.app a)) (Q : ∀ a : Deg H, Cvx a.1 → N.Row L' (a + o) (n' a)) :
    ∃ π : (Sites.inner R).Map (Sites.inner Q), Lift.IsFull π ∧ ∀ a : Deg H, Cvx a.1 → Mx.rk ((Sites.inner Q).act a a 1) ≤ Mx.rk (π.app a) :=
  (Sites.exists_matrices big taut taut' f R Q).imp fun _ spec => ⟨isFull_of deep (fun a k => (spec a k).2 k) taut taut' onto, fun a k =>
    (Sites.rk_one Q k).trans_le <| le_of_tendsto_of_tendsto' ((Q a k).generates.tendsto_dim (Q a k).1.1) (spec a k).1 fun _ => by rw [LinearMap.range_eq_top.2 (onto _)]; rfl⟩

variable {U V : Products.GradedSubmodules M} (J : Interior.Face o' U N) (J₁ : Interior.Face o' V N) (cv : Grand.Limit.IsConvex c.1)

structure Linked where
  q : (Sites.inner R).Map (J.inner.twist cv)
  π : (J.inner.twist cv).Map (J₁.inner.twist cv)
  site : J₁.inner.site = J.inner.site
  full : IsFull π ∧ IsFull q ∧ IsFull (after N.splits q π)
  dies {a b : Deg H} {s : Y.Ring} {δ} : Joins a b (fun _ => s) → Mx.rk (J.inner.act (a + c) (b + c) fun _ => s) - Mx.rk (J₁.inner.act (a + c) (b + c) fun _ => s) ≤ δ → NearlyAnnihilatesKer a b s π δ

theorem nonempty_linked (taut : IsTaut M) (le : U ≤ V) {p : (Sites.inner R).Poles N.splits} (pole : p.Mem u 1) (eq : c + o' = u + o) : Nonempty (Linked R J J₁ cv) := by
  obtain ⟨⟨R', x, -⟩, Q, -, y⟩ := And.intro (exists_higher R (p.isConvex pole) rfl) (exists_higher J.R cv eq)
  obtain ⟨q, full⟩ := (((mapsOnto_raise pole).trans N.splits x).trans N.splits ((exists_onto R' deep J.big taut J.taut J.π J.onto Q).imp fun _ => And.left)).trans N.splits y
  obtain ⟨f, e⟩ := J.exists_factor J₁.π fun a => (le a).trans (J₁.ker a).ge
  obtain ⟨π, cells, onto⟩ := exists_onto J.R deep J.big J.taut J₁.taut f (fun a => (J₁.onto a).forall.2 fun v => ⟨_, e a v⟩) J₁.R
  have k : IsFull (twisted π cv) := fun x m a p => cells x m (a := a + c) (p.add cv)
  exact ⟨q, twisted π cv, rfl, ⟨k, full, full.followed _ k⟩, fun j => approx_kills_ker_of_rank_sub_le (twisted π cv) j (onto _ (j.twist cv).1)⟩

end FormsAsCovers.Summit.Prime.Lift
