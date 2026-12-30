import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RankAxioms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GenericModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.SheafMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.LocalMatrices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Generic Matrix
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P : Type} [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {a b o : Deg H}

namespace Weak.Cone
variable {K : Type} [OpField K] {n k : Deg H → ℕ} (C : Cone K 𝕐 n) (Q : Cone K 𝕐 k)

structure Onto where
  app (a : Deg H) : Matrix (Fin (k a)) (Fin (n a)) K
  comm {a b : Deg H} {s} : Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → app b * C.act a b s = Q.act a b s * app a
  onto {a : Deg H} : Cvx a.1 → Mx.rk (Q.act a a 1) ≤ Mx.rk (app a * C.act a a 1)

namespace Onto
variable {C Q} (π : Onto C Q) {X Y : Generic.Part Q.module} {x : 𝕐.all.Alg H}

def pull (X : Generic.Part Q.module) : Generic.Part C.module where
  row a := ⨅ (b : Deg H) (q : Cvx b.1) (x ∈ 𝕐.all.deg H (b - a)), (rowOf X q).comap (Mx.lin (π.app b) ∘ₗ C.val q ∘ₗ (C.module.act a b x).hom)
  keeps a b x m v l := by
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at l ⊢
    exact fun c q y k => by have := l c q _ (Generic.mul_mem_sub m k); rwa [Generic.act_comp C.module m] at this

theorem val_act (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a)) (v) :
    π.app b *ᵥ C.val q ((C.module.act a b x).hom v) = Q.act a b (𝕐.all.value x) *ᵥ π.app a *ᵥ C.val p v := by
  rw [C.val_act p q m, mulVec_mulVec, π.comm p q (Tests.Filtration.value_mem m), mulVec_mulVec]

theorem row_pull (p : Cvx a.1) : (π.pull X).row a = (rowOf X p).comap (Mx.lin (π.app a) ∘ₗ C.val p) := Submodule.ext fun v => by
  simp only [pull, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.comp_apply]
  exact ⟨fun h => by have := h a p 1 (by rw [sub_self]; exact SetLike.one_mem_graded _); rwa [C.module.act_one] at this, fun ⟨w, i, e⟩ b q x m =>
    ⟨_, X.keeps m i, (Q.val_act p q m w).trans ((congrArg _ e).trans (π.val_act p q m v).symm)⟩⟩

theorem mono (l : X ≤ Y) : π.pull X ≤ π.pull Y := fun _ => iInf₂_mono fun b _ => iInf₂_mono fun _ _ => Submodule.comap_mono (Submodule.map_mono (l b))

theorem exists_maps : ∃ g : ∀ a : Deg H, Cvx a.1 → C.module.obj a →ₗ[Kᵐᵒᵖ] Q.module.obj a, (∀ a p, Function.Surjective (g a p)) ∧
    (∀ {a b x} p q, x ∈ 𝕐.all.deg H (b - a) → ∀ v, g b q ((C.module.act a b x).hom v) = (Q.module.act a b x).hom (g a p v)) ∧
      ∀ X {a} p, (π.pull X).row a = (X.row a).comap (g a p) := by
  have img {a : Deg H} (p : Cvx a.1) : (Mx.lin (π.app a) ∘ₗ C.val p).range = (Q.val p).range := by
    have l := π.onto p
    rw [LinearMap.range_comp, C.range_val, Q.range_val, ← Mx.img_mul]; rw [π.comm p p (𝕐.all.one_mem_sub a)] at l ⊢
    generalize Q.act a a 1 = M, π.app a = T at l
    obtain ⟨G, e, -⟩ := Mx.regular (M * T)
    have k := Model.rk_frobenius (1 - M * T * G) M T
    rw [Matrix.mul_assoc _ M T, Matrix.sub_mul _ _ (M * T), e, Matrix.one_mul, sub_self, Mx.rk_eq_zero.2 rfl] at k
    replace k := Mx.rk_eq_zero.1 ((Mx.rk_nonneg ((1 - M * T * G) * M)).antisymm' (by linarith))
    rw [one_sub_mul, sub_eq_zero] at k
    exact le_antisymm (by rintro _ ⟨v, rfl⟩; exact ⟨T *ᵥ v, by simp⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨G *ᵥ M *ᵥ v, by simpa [Matrix.mul_assoc] using congr($k *ᵥ v).symm⟩)
  have each (a : Deg H) (p : Cvx a.1) : ∃ g : C.module.obj a →ₗ[Kᵐᵒᵖ] Q.module.obj a, ∀ v, Q.val p (g v) = π.app a *ᵥ C.val p v :=
    ⟨(LinearEquiv.ofInjective _ (Q.val_injective p)).symm.toLinearMap ∘ₗ (Mx.lin (π.app a) ∘ₗ C.val p).codRestrict _ fun v => (img p).le ⟨v, rfl⟩,
      fun _ => LinearEquiv.ofInjective_symm_apply (h := Q.val_injective p) ..⟩
  choose g e using each
  refine ⟨g, fun a p w => ((img p).ge ⟨w, rfl⟩).imp fun v k => Q.val_injective p ((e a p v).trans k),
    fun p q m v => Q.val_injective q (by rw [e, π.val_act p q m, Q.val_act p q m, e]), fun X a p => ?_⟩
  rw [π.row_pull p, ← show Q.val p ∘ₗ g a p = Mx.lin (π.app a) ∘ₗ C.val p from LinearMap.ext (e a p), Submodule.comap_comp, rowOf, Submodule.comap_map_eq_of_injective (Q.val_injective p)]

theorem same : Same Y X (π.pull Y) (π.pull X) := by
  obtain ⟨g, onto, comm, row⟩ := π.exists_maps
  refine ⟨fun p => by rw [row _ p, row _ p, ← Rk.map_left, Submodule.map_comap_eq_of_surjective (onto _ p)], fun {α β} _ _ {a b s} p q m => ?_⟩
  rw [Prime.rank_mod _ _ a b m, Prime.rank_mod _ _ a b m, ← Submodule.map_comap_eq_of_surjective (f := .piMap fun i => g _ (p i)) (.piMap fun i => onto _ (p i)) (.pi .univ (Y.row <| a ·))]
  simp only [Rk.map_left, fun i => row Y (p i), fun j => row X (q j)]
  congr 1; ext; simp only [Submodule.mem_comap, Submodule.mem_pi, Generic.matrix, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    fun i j => comm (p i) (q j) (m i j)]; rfl

theorem steady (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a)) (onto : Function.Surjective (C.module.act a b x)) (inj : Function.Injective (Q.module.act a b x))
    (e : (X.row a).map (Q.module.act a b x).hom = X.row b) : ((π.pull X).row a).map (C.module.act a b x).hom = (π.pull X).row b := by
  obtain ⟨g, -, comm, row⟩ := π.exists_maps
  refine (Submodule.map_le_iff_le_comap.2 ((π.pull X).keeps m)).antisymm (onto.forall.2 fun v k => ⟨v, ?_, rfl⟩)
  obtain ⟨w, i, k⟩ := e.ge ((row X q).le k)
  exact (row X p).ge (Set.mem_of_eq_of_mem (inj (k.trans (comm p q m v))).symm i :)

theorem exists_shadow {W : Set (Deg H)} (cv : ∀ a : W, Cvx a.1.1) : ∃ g : Shadow ((π.pull Y).mod (π.pull X)) (Y.mod X) W, ∀ a, CategoryTheory.IsIso (g.app a) := by
  obtain ⟨g, onto, comm, row⟩ := π.exists_maps
  refine ⟨⟨fun a => Generic.Part.step (ModuleCat.ofHom (g _ (cv a))) (row Y _).le (row X _).le, fun a b s m => ?_⟩,
    fun a => (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩⟩
  · rw [Generic.Part.act_mod m, Generic.Part.act_mod m]; exact Generic.Part.hom_ext fun v _ => Subtype.ext (congrArg Submodule.Quotient.mk (comm (cv a) (cv b) m v))
  · rintro ⟨_, v, _, rfl⟩ e
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((row X (cv a)).ge ((Submodule.Quotient.mk_eq_zero (X.row a)).1 (congrArg Subtype.val e))))
  rintro ⟨_, w, m, rfl⟩; obtain ⟨v, rfl⟩ := onto _ (cv a) w; exact ⟨⟨_, v, (row Y (cv a)).ge m, rfl⟩, rfl⟩

end Weak.Cone.Onto

namespace Prime
open Yoneda.Sites
variable [NeZero d] {B : Ground} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {N : ℕ} {R : Inner 𝕐 H A}

variable (𝕐 H N) in
structure Strong.Ray where
  D : Scale ℕ (𝕐.all.rich H)
  𝔹 : RamanujanBound.Axes (𝕐.all.deg H) d
  (z W Φ : Deg H)
  β : ℕ
  on : D.IsOn z W 𝔹.h Φ β N
  le : 0 ≤ z.1 ∧ z.1 ≤ Φ.1
  cvx : Cvx Φ.1
  y : Subring.center 𝕐.Ring
  mem : IsUnit y ∧ y.1 ∈ 𝕐.all.sec ↑(Φ - z)
  ample : Weak.ample H 𝔹.h ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ 𝔹.h.1
  zero (k : ℕ) : (𝕐.all.axes H).NoZero (.range (𝔹.x · ^ k))
  central (i) : ∃ z : Subring.center 𝕐.Ring, 𝕐.all.value (𝔹.x i) = z

variable (Θ : Strong.Ray 𝕐 H N)

abbrev Strong.Ray.pole : Strong.Pole 𝕐.all H := ⟨Θ.Φ, Θ.cvx, Θ.y, Θ.mem.1, 𝕐.sec_le (sub_le_self _ Θ.le.1) Θ.mem.2⟩

abbrev Strong.Ray.form : RamanujanBound.Axes.Form (𝕐.all.deg H) := ⟨Θ.Φ, 𝕐.all.of Θ.Φ Θ.y, Tests.Filtration.of_mem .., fun x => (Subring.mem_center_iff.1 (𝕐.all.cen Θ.Φ Θ.y).2 x).symm⟩

variable (R h f) in
structure Inner.IsReady : Prop where
  top : R.IsSound f ∨ ∃ (Y : 𝕏.Over) (R' : Inner Y H A) (u : CompatibleModelChange 𝕐 Y) (f' y : _) (π : R'.Poles h), R = R'.under u ∧ f = OpHom.comp f' u.j ∧ R'.IsSound f' ∧ Suits Θ.z Θ.W Θ.Φ y π Θ.β
  suit : ∃ π : R.Poles h, Suits Θ.z Θ.W Θ.Φ Θ.y π Θ.β

variable (R) in
abbrev Inner.twist (cv : Cvx o.1) : Inner 𝕐 H A := { R with
  n a := R.n (a + o), act a b := R.act (a + o) (b + o), add p q := R.add (p.twist cv) (q.twist cv), mul p q := R.mul (p.twist cv) (q.twist cv), null p := R.null (p.twist cv)
  isLocal p := R.isLocal (p.twist cv), smul p := R.smul (p.twist cv), const {a} c p := R.const (a := a + o) c (p.add cv), one {a} r c p := R.one (a := a + o) r c (p.add cv)
  fixed p := R.fixed (p.twist cv) }

def Inner.Map.onto {Q : Inner 𝕐 H A} (π : R.Map Q) (cv : Cvx o.1) (c : B.Cell tripleUltrafilter) (m) {K : Type} [OpField K] (φ : Op (c.Λ m).L →+* K) (site : Q.site = R.site)
    (full : ∀ {a : Deg H}, Cvx a.1 → Mx.rk (Q.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·))) : (((R.twist cv).cone h c m).map φ).Onto (((Q.cone h c m).twist cv).map φ) :=
  have mul {i j k} {x : Matrix (Fin i) (Fin j) (Op A.L)} {y : Matrix (Fin j) (Fin k) _} (p : ∀ r c, B.IsLocal (A.ι (x r c))) (q : ∀ r c, B.IsLocal (A.ι (y r c))) :
      (x * y).map (c.loc m <| A.ι ·) = x.map (c.loc m <| A.ι ·) * y.map (c.loc m <| A.ι ·) := Matrix.ext fun r s => by
    have := map_sum (h.loc c m) (fun t => ⟨_, p r t⟩ * ⟨_, q t s⟩) .univ
    simp only [map_mul] at this; exact .trans (congrArg (c.loc m) (by simp [mul_apply])) this
  ⟨fun a => (((π.app (a + o)).map (c.loc m <| A.ι ·)).map R.hide).map φ, fun {a b s} p q k => by
    have j := Joins.twist (s := fun _ => s) ⟨p, q, fun _ => k⟩ cv
    have e := ((mul (π.isLocal · · j.2 |>.1) (R.isLocal j)).symm.trans (congrArg (Matrix.map · fun x => c.loc m (A.ι x)) (π.comm j))
     ).trans (mul (Q.isLocal j) (π.isLocal · · j.1 |>.1))
    have := congrArg (fun x => (Matrix.map x R.hide).map φ) e
    simp only [Matrix.map_mul] at this; exact this.trans (congrArg (fun g : _ →+* _ => ((Q.on c m _ _ _).map g).map φ * _) (show R.hide = Q.hide by simp only [Inner.hide, site])),
    fun {a} p => by
      have q : Cvx (a + o).1 := p.add cv
      change Mx.rk (((Q.on c m _ _ 1).map Q.hide).map φ) ≤ Mx.rk (_ * ((R.on c m _ _ 1).map R.hide).map φ)
      simp only [← Matrix.map_mul, Weak.Action.rk_map]
      exact (full q).trans_eq (congrArg _ ((congrArg (Matrix.map · _) (π.one q).symm).trans (mul (π.isLocal · · q |>.1) (R.isLocal (.one q)))))⟩

namespace Inner.IsReady
variable {Θ} (k : R.IsReady h f Θ)
include k

omit k in
theorem twist_both {z W Φ y β} {π : R.Poles h} (s : Suits z W Φ y π β) (cv : Cvx o.1) :
    (∀ {f}, R.IsSound f → (R.twist cv).IsSound f) ∧ ∃ π : (R.twist cv).Poles h, Suits z W Φ y π β := by
  have thick : (R.twist cv).IsThick := fun c e ε p => (s.thick c (e + o) ε p).mono fun _ k m a b t x y j => k m _ _ t (by simpa using x) (by rw [y, add_right_comm]) (j.twist cv)
  refine ⟨fun S => ⟨S.big, thick, ⟨S.based.1, S.based.2, S.based.3, fun u j => S.based.conj u (j · |>.twist cv)⟩, S.size.imp fun _ => .imp_right fun k a p => k (a + o) (p.add cv)⟩,
    { π with inv := fun {a v y} m c => by have := π.inv (a := a + o) m (c.add cv); rwa [add_right_comm] at this }, s.pos, thick, Strong.isRegular_iff.2 fun g c => ?_,
    s.pole, s.unit, s.rest, s.dom, s.nonneg, fun c m a p q => ?_, fun {_ g} p q N => (s.bounded (g := g + o) p (q.add cv) N).imp fun _ l k x m => ?_,
    fun c _ g p q N K _ e => (s.uniform (g := g + o) c p (q.add cv) N K e).mono fun θ k => k.mono fun m k x i u eq => ?_⟩
  · have := Strong.isRegular_iff.1 s.regular (g + o) (c.add cv)
    rwa [funext fun T : Finset _ => add_right_comm g o (T.card • Tests.Space.polar H)] at this
  · have := s.kills c m (a := a + o) (p.add cv); rw [add_right_comm] at this; exact this (q.add cv)
  · have := l k x m; rwa [← add_assoc] at this
  specialize k x i u eq; rw [← add_assoc _ g, add_right_comm _ o] at k; exact ⟨k.1, fun t j => k.2 t (j.twist cv)⟩

theorem twist (cv : Cvx o.1) : (R.twist cv).IsReady h f Θ := let ⟨_, s⟩ := k.suit
  ⟨k.top.imp (twist_both s cv).1 fun ⟨Y, R', u, f', y, _, e, g, S, s⟩ => let ⟨l, π, s⟩ := twist_both s cv; ⟨Y, _, u, f', y, π, by rw [e], g, l S, s⟩, (twist_both s cv).2⟩

omit k in
theorem sum_sound {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Deg H} (cv : ∀ j, Cvx (u j).1) (S : R.IsSound f) : (R.sum h cv).IsSound f := by
  obtain ⟨big, thick, based, C, pos, size⟩ := S
  refine ⟨big, thick.sum h cv, based.sum h cv, Fintype.card ι * C, by positivity, fun a p => ?_⟩
  rw [mul_assoc, ← nsmul_eq_mul]
  refine le_of_eq_of_le (by simp) (Finset.sum_le_card_nsmul .univ (fun j => (R.n (a + u j) : ℝ)) _ fun j _ => (size (a + u j) (p.add (cv j))).trans ?_)
  gcongr; exact (Finset.single_le_sum (f := fun j => R.length (a + u j)) (fun _ _ => Mx.rk_nonneg _) (Finset.mem_univ j)).trans (Inner.rk_sum ..).ge

theorem sum {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Deg H} (cv : ∀ j, Cvx (u j).1) : (R.sum h cv).IsReady h f Θ := let ⟨_, s⟩ := k.suit
  ⟨k.top.imp (sum_sound cv) fun ⟨Y, R', u, f', y, _, e, g, S, s⟩ => ⟨Y, R'.sum h cv, u, f', y, _, by rw [e], g, sum_sound cv S, s.sum cv⟩, _, s.sum cv⟩

theorem source : ∃ (Y : 𝕏.Over) (R' : Inner Y H A) (y : _) (π : R'.Poles h), Suits Θ.z Θ.W Θ.Φ y π Θ.β ∧ R.Source h f R'.Loses ∧ ∀ a, R.length a = R'.length a := by
  obtain ⟨S | ⟨Y, R, u, f, y, π, rfl, rfl, S, s⟩, π', s'⟩ := k
  exacts [⟨_, R, _, π', s', S.source h, fun _ => rfl⟩, ⟨Y, R, y, π, s, (S.source h).under u S.based.mem, fun _ => congrArg Mx.rk (R.under_one u)⟩]

theorem sound : R.IsFed f := let ⟨_, _, _, _, _, S, _⟩ := k.source; ⟨_, fun _ => S⟩

theorem uniform {c : B.Cell tripleUltrafilter} (O : CellChoice f c) (K) : Robustness.Values.IsUniform Θ.D.𝒰 Θ.D.h K (Inner.bed O h k.sound) := by
  obtain ⟨_, R', _, π, s, S, len⟩ := k.source
  obtain ⟨V, l⟩ := s.bounded (g := 0) (Weak.isConvex_of_ample Θ.ample.1) .zero K
  refine S.isUniform (V := V) O h (fun m => ⟨Θ.D.ample m, Θ.ample.2.imp fun _ => .imp_right fun l => Θ.on.degree m ▸ le_add_of_le_of_nonneg l (nsmul_nonneg s.pole.2 _)⟩)
    (.of_forall fun m x i => by have := l (N * (Θ.β * (m + 1))) x ⟨one_half_pos.le.trans i.1, i.2⟩; rw [len]; rwa [add_zero, ← Θ.on.degree] at this)
    fun ω p => (s.uniform (g := 0) O.V.cell Θ.ample.1 .zero K (N * Θ.β) p).mono fun θ k => ?_
  rw [Θ.on.filter]; filter_upwards [Nat.hyperfilter_le_atTop k] with m k x i
  have := k x i (Θ.D.h m) (by rw [Θ.on.degree, mul_assoc]); rw [len, len]; rwa [add_zero] at this

omit k in
theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.Sites.Suits.units {π : R.Poles h} (s : Suits Θ.z Θ.W Θ.Φ Θ.y π Θ.β) (m) :
    ∀ y ∈ insert Θ.form (Θ.D.κ m).unit, (∃ z, π.Mem y.g z ∧ 𝕐.all.value y.x = z) ∧ Θ.pole.Divides y := by
  have x : 𝕐.all.value Θ.form.x = Θ.y := Tests.Filtration.value_of Θ.pole.mem
  have y : 𝕐.all.value ((𝕐.all.cox H).form Θ.z).x = 1 := (congrArg _ (ite_eq_left Θ.le.1)).trans (Tests.Filtration.value_of (𝕐.all.one Θ.le.1))
  obtain ⟨t, mem, e⟩ := Θ.pole.exists_inv 1
  rw [pow_one] at e; rw [one_smul] at mem; rw [Θ.on.kind]; rintro _ (rfl | rfl)
  · exact ⟨⟨_, s.pole.1, x⟩, x ▸ Θ.y.2, t, mem, by rwa [x, ← Subring.mem_center_iff.1 Θ.y.2]⟩
  refine ⟨⟨1, s.unit.1, y⟩, y ▸ one_mem _, t * Θ.y, ?_, by rwa [y, _root_.one_mul]⟩
  exact (congrArg (t * Θ.y ∈ Θ.pole.away.sec ·.1) (show -Θ.Φ + (Θ.Φ - Θ.z) = -Θ.z by abel)).mp (Θ.pole.away.mul mem (Θ.pole.le Θ.mem.2))

variable [NeZero N] [Algebra ℚ (Op A.L)] (c : B.Cell tripleUltrafilter) [∀ m, Algebra ℚ (Op (c.Λ m).L)]

omit [NeZero N] in
theorem isWeak (m) : IsWeak (𝕐.all.rich H) { Θ.D.κ m with unit := insert Θ.form (Θ.D.κ m).unit } (Θ.D.h m) (R.module h c m) := by
  obtain ⟨π, s⟩ := k.suit
  have zero {a g : Deg H} (p : Cvx a.1) (q : Cvx (a + g).1) (pos : 0 ≤ g.1) (e : R.on c m a (a + g) 1 = 0) : (R.module h c m).act a (a + g) ((𝕐.all.cox H).form g).x = 0 := by
    have e := module_zero (s := 1) h c m (joins_one 𝕐 p q (le_add_of_nonneg_right pos)) e
    rw [add_sub_cancel_left] at e; exact (congrArg _ (ite_eq_left pos)).trans e
  refine Inner.isWeak h s.regular c m s.thick π (Θ.D.ample m).nef (by rw [Θ.on.kind]; rfl) (s.units m · · |>.1) fun {a} k => ?_
  rw [Θ.on.kind]; rintro _ rfl l; exact zero (g := (Θ.β * (m + 1)) • Θ.W) k l (nsmul_nonneg s.nonneg _) (s.kills c m k l)

set_option maxHeartbeats 800000 in
abbrev weak : Generic.Weak N Θ.D.𝒰 fun m => Θ.D.stage (Op (c.Λ m).L)ᵐᵒᵖ m where
  V := R.module h c
  𝔹 _ := Θ.𝔹
  y _ := Θ.form
  w m := N * (Θ.β * (m + 1))
  nef _ := Weak.isConvex_of_ample Θ.ample.1
  eq m := (Θ.on.degree m).symm
  pos m := Nat.mul_pos (NeZero.pos N) (Nat.mul_pos k.suit.choose_spec.pos m.succ_pos)
  tiny m := by
    obtain ⟨π, s⟩ := k.suit
    obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos (NeZero.pos N) (Nat.mul_pos s.pos m.succ_pos))
    change ∀ y ∈ (Θ.D.κ m).unit, Cvx (Θ.D.h m - y.g).1
    rw [Θ.on.kind, Θ.on.degree, e, succ_nsmul, ← add_assoc]; rintro _ rfl; rw [add_sub_assoc]
    exact ((Weak.isConvex_of_ample Θ.ample.1).add (π.isConvex (Poles.pow s.pole.1 j))).add (π.isConvex s.rest)
  small m := by
    obtain ⟨π, s⟩ := k.suit
    have k := small_kind (Y := 𝕐) (Weak.isConvex_of_ample Θ.ample.1) s.dom (π.isConvex s.unit.1) (NeZero.pos N) le_rfl (Θ.β * (m + 1))
    rw [← Θ.on.kind, ← Θ.on.degree] at k; exact ⟨k.1, Set.forall_mem_insert.2 ⟨π.isConvex s.pole.1, k.2⟩⟩
  weak m := k.isWeak c m
  bounded n := ⟨R.length (n • Θ.𝔹.h), fun m => by
    have := R.dim_module (a := n • Θ.𝔹.h) h c m ((convex P).Convex.nsmul_mem (Weak.isConvex_of_ample Θ.ample.1) n)
    exact this.le⟩
  socle {n} j _ := by
    have cv := (convex P).Convex.nsmul_mem (Weak.isConvex_of_ample Θ.ample.1)
    have := Inner.tendsto_socle h k.suit.choose_spec.regular c (a := n • Θ.𝔹.h) (b := n • Θ.𝔹.h + j • Θ.𝔹.h) (cv n) (Divisors.add_mem (cv n) (cv j))
      (fun i => by rw [add_sub_cancel_left]; exact SetLike.pow_mem_graded j (Θ.𝔹.mem i)) (Θ.zero j)
    rw [Θ.on.filter]; exact this
  deep {n ε} one p := by
    obtain ⟨δ, -, δ0, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
    filter_upwards [k.suit.choose_spec.deep (g := 0) c Θ.ample.1 .zero one (N * Θ.β) (ENNReal.ofReal_pos.1 δ0), self_mem_nhdsWithin] with θ k θ0
    rw [Θ.on.filter]; filter_upwards [Nat.hyperfilter_le_atTop k] with m k y (unit : y ∈ (Θ.D.κ m).U) mem
    rw [Θ.on.kind] at unit
    obtain ⟨s, sec, us, rfl⟩ := exists_unit_of unit mem
    have cn : Cvx (n • Θ.D.h m).1 := (convex P).Convex.nsmul_mem (Θ.D.ample m).nef n
    have e := module_ker (R := R) (b := n • Θ.D.h m + θ • Θ.D.h m) h c m ⟨cn, cn.add (Divisors.smul_mem (le_of_lt θ0) (Θ.D.ample m).nef), fun _ => Model.Over.mem_step sec _⟩
    specialize k (Θ.D.h m) (by rw [Θ.on.degree, mul_assoc])
    rw [add_sub_cancel_left] at e; rw [add_zero] at k
    exact ((gauge_eq ..).trans e).trans_le ((ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2 (k s sec us))).trans le.le)

end FormsAsCovers.Summit.Prime.Inner.IsReady
