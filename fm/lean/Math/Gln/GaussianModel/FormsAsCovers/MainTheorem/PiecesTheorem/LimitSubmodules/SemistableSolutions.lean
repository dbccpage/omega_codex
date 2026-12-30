import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TwistInequalities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SystemSequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.AmpleSemistability

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (Stage Mult Presented Leg Dir grid Margins)
open Products.Steps (tick)
open RamanujanBound.Koszul (coef)

variable {P ι ρ α R : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype α] [OpField R] {d k q t : ℕ} {X : Model P d} {H : (convex P).Convex}

local notation "Cv" => Grand.Limit.IsConvex

theorem exists_uniform (F : Products.Lat.Frame ι X H) {A : ι → Type} {p : ∀ n, A n → Prop} {q : ℕ → ∀ n, A n → Prop} (x : ∀ n, A n) (m : ∀ n, p n (x n))
    (h : ∀ x : ∀ n, A n, (∀ n, p n (x n)) → ∃ i, ∀ᶠ n in F.𝒰, ∀ j ≥ i, q j n (x n)) : ∃ j, ∀ᶠ n in F.𝒰, ∀ x, p n x → q j n x := by
  by_contra no
  obtain ⟨f, large, bad⟩ := F.exists_diagonal fun j => Ultrafilter.eventually_not.2 (not_exists.1 no j)
  choose x m k using fun n => show ∃ x, p n x ∧ (q (f n) n x → ∀ x, p n x → q (f n) n x) by have := m n; clear * - this; grind
  obtain ⟨i, h⟩ := h x m
  obtain ⟨n, a, b, c⟩ := (bad.and (h.and (large.eventually_ge_atTop i))).exists
  exact a (k n (b _ c))

section
variable {Y : X.Over} (V : Wide Y H) {g h : Deg H}

theorem act_coef {B : Type} [Ring B] (act : ∀ a b, B →+ (V.obj a ⟶ V.obj b)) {x : Fin k → Subring.center B} {z : Fin k → Subring.center Y.Ring} (m : ∀ j, (z j).1 ∈ Y.all.sec ↑(t • h))
    (e : ∀ j {a b}, b - a = t • h → (act a b (x j)).hom = nearSectionMul V a b (Y.steady (z j))) (a : ℕ) (U T : Finset (Fin k)) :
    (act (g + (a + T.card * t) • h) (g + (a + U.card * t) • h) (coef x U T).1).hom = nearSectionMul V _ _ (Y.steady (coef z U T).1) := by
  generalize p : g + (a + T.card * t) • h = b, q : g + (a + U.card * t) • h = c
  let G : AddSubgroup (Subring.center B × Subring.center Y.Ring) := .ofSub {x | Y.steady x.2 ∈ Y.wideSec ↑(c - b) ∧ (act b c x.1).hom = nearSectionMul V b c (Y.steady x.2)} ⟨0, by simp⟩ fun x p y q => by
    simp only [← sub_eq_add_neg, Set.mem_ofPred_eq, Prod.snd_sub, Prod.fst_sub, AddSubgroupClass.coe_sub, map_sub, ModuleCat.hom_sub, p.2, q.2]
    exact ⟨sub_mem p.1 q.1, LinearMap.ext fun v => sub_eq_of_eq_add (by rw [← wideMul_add_apply V (sub_mem p.1 q.1) q.1, sub_add_cancel])⟩
  refine (show (coef x U T, coef z U T) ∈ G from ?_).2
  rw [coef, coef, prod_mk_sum]
  refine sum_mem fun i mem => ?_
  split; swap; · exact G.zero_mem
  have deg : c - b = t • h := by rw [← p, ← q, ← Finset.card_erase_add_one mem, ‹U.erase i = T›]; module
  exact G.zsmul_mem (x := (x i, z i)) ⟨deg ▸ steady_mem (m i), e i deg⟩ _

variable {V} [∀ a, IsLat Y.flat.C (V.obj a)] (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) (Z : ∀ a : ℕ, Submodule Y.flat.Cᵐᵒᵖ (V.obj (g + a • h))) {z : Fin k → Subring.center Y.Ring}

theorem fault_eq {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : Deg H → S} [DecidableEq (Deg H)] [GradedRing 𝒜] {act i j l} {x : Fin k → Subring.center B}
    (m : ∀ j, (z j).1 ∈ Y.all.sec ↑(t • h)) (e : ∀ j {a b}, b - a = t • h → ((act : ∀ a b, B →+ (V.obj a ⟶ V.obj b)) a b (x j)).hom = nearSectionMul V a b (Y.steady (z j))) (a : ℕ) :
    letI b (U : Finset (Fin k)) := g + (a + U.card * t) • h; letI A := Submodule.pi .univ fun U : Finset (Fin k) => Z (a + U.card * t)
    excess K b A - 2 * excess K b (A.map (Model.block (⟨V.obj, act, i, j, l⟩ : RamanujanBound.GrMod 𝒜 _) b b fun U T => (coef x U T).1)) =
      rankOn K Z (fun U : Finset (Fin k) => a + U.card * t) 1 - 2 * rankOn K Z (a + ·.card * t) (.of (coef z)) := by
  rw [rankOn, nearSectionBlockMap_one, Submodule.map_id]; simp only [Model.block, act_coef V act m e]; rfl

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem piece_eq (x : α → α → Matrix ρ ρ Y.flat.Fn) (o r) {a b a' b' : ρ → Deg H} {U : Submodule Y.flat.Cᵐᵒᵖ (V.obj g)}
    (e : U = (solved K a b x o).map (nearSectionMul V _ g 1 ∘ₗ .proj (φ := fun r => V.obj (a r)) r)) (p : ∀ r, a r = a' r) (q : ∀ r, b r = b' r) : U ⊔ K g = piece K a' (solved K a' b' x o) r g := by
  obtain ⟨rfl, rfl⟩ := And.intro (funext p) (funext q); rw [e, sup_comm, piece]

variable [Consts Y.C R] {S : Yoneda.Exchange Y.C R} (T : Yoneda.NearSectionPair H S)

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
variable {T K} in
theorem Term.Obeys.congr {E : Term Y H} {s s' : ∀ i, Submodule Y.flat.Cᵐᵒᵖ (V.obj (E.g i + 0 • E.h))} {γ model} (h : E.Obeys T K s γ model) (e : ∀ i, s i = s' i) : E.Obeys T K s' γ model := funext e ▸ h

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem acting_scalar (J : Site ↪ Site) (z : Subring.center Y.Ring) : acting T (QuaternionForms.move J fun _ => z.1) = Y.steady z :=
  let ⟨γ, e⟩ := exists_acting (T := T) J z; e.trans ((Yoneda.seq_smul ..).symm.trans (congrArg Y.steady (smul_central γ z)))

theorem defect_of_mem_sec (J) (m : ∀ j, (z j).1 ∈ Y.all.sec ↑(t • h)) (a) : Along.fault (M := old T V J) Z (fun _ => K _) (Y.all.cen (t • h) <| z ·) a t =
    rankOn K Z (fun U : Finset (Fin k) => a + U.card * t) 1 - 2 * rankOn K Z (a + ·.card * t) (.of (coef z)) :=
  fault_eq K Z (act := (old T V J).act) (i := (old T V J).act_of_ne) (j := (old T V J).act_one) (l := (old T V J).act_mul) (x := (Y.all.cen (t • h) <| z ·)) m
    (fun j a b e => by rw [← e, ← acting_scalar T J]; exact act_eq_nearSectionMul T J (e ▸ m j)) a

end

variable [NeZero d] {F : Products.Lat.Frame ι X H} {E : Stage F}

variable (d) in
def Passes (k A i C : ℕ) : Prop := ∀ {P K : Type} [Divisors P] [OpField K] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  [∀ a, IsLat K (M.obj a)] {g h q δ} {Z N : Along M g h} {z : Fin k → _}, Transport.IsAmple (Y.all.rich H) h → Z.IsKept q → N.IsKept q → (∀ j, Subtype.val (z j) ∈ Y.all.deg H h) → 0 ≤ δ →
  (∀ a, a + k ≤ q → Z.fault N z a ≤ δ) → ∀ (𝔸 : RamanujanBound.Axes (Y.all.deg H) d) [Transport.Same (Y.all.axes H) 𝔸], 𝔸.h = 2 ^ i • h →
    ∀ a, A * 2 ^ i ≤ a → a + A * 2 ^ i ≤ q → Z.fault N 𝔸.cen a (2 ^ i) ≤ C * δ

theorem exists_passes (d) : ∃ A, ∀ k, ∀ᶠ i in atTop, ∃ C, Passes d k A i C := exists_pass d

structure StepScaleParameters (d k : ℕ) where
  (A i C : ℕ)
  out : Passes d k A i C

structure Scalars (Y : X.Over) (e : Deg H) where
  𝔸 : RamanujanBound.Axes (Y.all.deg H) d
  [same : Transport.Same (Y.all.axes H) 𝔸]
  x : Fin (d + 1) → Subring.center Y.Ring
  deg : 𝔸.h = e
  mem (j) : (x j).1 ∈ Y.all.sec e
  cen : 𝔸.cen = (Y.all.cen e <| x ·)

omit [Fintype ρ] [DecidableEq ρ] [NeZero d] in
theorem SystemShape.row_eq {Q} (A : SystemShape ρ Q F) (t0 : 0 < t) (eq : t * q = Q) {l : ρ → ℕ} (level : ∀ r, A.level r = t * l r) (n r) : A.row n r = l r • (F.deg (tick .one q 1) n + t • A.twist n) := by
  subst eq; simp only [SystemShape.row, level, grid, F.deg_add, F.deg_by]; push_cast
  rw [mul_div_mul_left _ _ (by positivity)]; module

def Labels (S : Products.Generic.Site E) (M : Margins) (𝒯 : Finset (ι → Transport.Test H)) (v : (ι → Transport.Test H) → ℝ) (m : ℝ) (t q : ℕ) (𝔥 : Deg H) (j : ℕ) (n : ι) (γ : ℝ) (Z : ℕ → ℕ → E.Sub) : Prop := -(M.C * M.ε) ≤ γ ∧
  (0 ≤ M.ζ * m → ∀ᶠ i in atTop, ∀ a ∈ Set.Icc 1 M.q, Products.xs ⊤ ((S.row M a).space (Z a) n i) ≤ M.C ^ 2 * (1 + M.ε) * m * S.unit n i) ∧
  (∀ᶠ i in atTop, ∀ a ≤ q, |Products.xs ⊤ ((Z (t * a) (2 ^ i) n).1 (F.deg (S.far i) n + a • 𝔥)) - Products.xs ⊤ ((S.row M (t * a)).space (Z (t * a)) n i)| ≤ M.δ * m / 2 * S.unit n i) ∧
  ∃ w : (ι → Transport.Test H) → ℝ, (∀ τ ∈ 𝒯, -(M.δ * m) ≤ γ * m + M.ε * (v τ - w τ)) ∧ ∃ Q, S.Rounds (fun a : Finset.Iic M.q => tick .one M.q a) (Z ·) (M.C * (γ * m + M.C * M.ε * m)) n Q ∧
    (∀ τ ∈ 𝒯, |S.label τ n Q - w τ| ≤ M.C * (γ * m + M.C * M.ε * m)) ∧ ∃ κ > (0 : ℝ), ∃ μ : ℝ, κ⁻¹ ⊔ μ ≤ j ∧ Products.Rough.IsTame (F.deg 1 n) κ (μ * E.unit n) Q

namespace Ready
variable (h : Ready E) (ν ν' : Mult ι) (Δ : StepScaleParameters d (F.r₁ + 1)) (p : Presented ((E.pow ν').pow ν)) (N : ((h.stage.pow ν').pow ν).Sub) (g : Products.Lat.Point)

abbrev site (L : Leg ι) : Products.Generic.Site ((h.stage.pow ν').pow ν) := ⟨p.copy ((h.copy.pow ν').pow ν), L, N, g⟩

abbrev term (S : Products.Generic.Site ((h.stage.pow ν').pow ν)) (M : Margins) (m : ℝ) (q : ℕ) (n : ι) (e : Deg H) (x : Fin (d + 1) → Subring.center (E.Y n).Ring) : Term (E.Y n) H :=
  ⟨M.C, M.ε, M.δ, M.ζ, M.η, M.l, Δ.C * 2 ^ (F.r₁ + 5), q, Δ.A * 2 ^ Δ.i, 2 ^ Δ.i, e, fun i => F.deg (S.far i) n, fun i => m * S.unit n i, x⟩

variable {h ν ν' p N g} {M : Margins} {m : ℝ}

set_option maxHeartbeats 1000000 in
theorem obeys {S : Products.Generic.Site ((h.stage.pow ν').pow ν)} {n} [Consts (E.Y n).C R] {Ξ : Yoneda.Exchange (E.Y n).C R} (T : Yoneda.NearSectionPair H Ξ) {𝔥 : Deg H}
    (x : Scalars (E.Y n) (2 ^ Δ.i • 𝔥)) (cv : Transport.IsAmple ((E.Y n).all.rich H) 𝔥)
    (le : F.deg (tick .one q 1) n ≤ 𝔥) (pos : 0 ≤ M.η * m) {N₀} (follows : h.Follows ν ν' N₀ S.N) {γ} {sol : ((h.stage.pow ν').pow ν).Sub}
    {model : ℕ → ℕ → ((h.stage.pow ν').pow ν).Sub}
    (all : ∀ᶠ i in atTop, ∀ R : S.Ray q 𝔥 n i, R.gap 0 sol ≤ M.ζ * m * S.unit n i → letI y := M.C * (R.growth M.l + (M.C * M.ε + 2 * M.δ) * m * S.unit n i)
      (γ * m - 2 * M.δ * m) * S.unit n i ≤ R.growth M.l ∧ (∀ a ≤ q, R.gap a (model a (2 ^ i)) ≤ y) ∧
        ∀ a, a + (F.r₁ + 1) ≤ q → R.fault (Products.Generic.Site.corners _ q 𝔥 n) a ≤ 2 ^ (F.r₁ + 5) * (y + M.η * m * S.unit n i)) :
    (h.term ν ν' Δ S M m q n 𝔥 x.x).Obeys (V := h.all ν ν' n) T (S.N n).1 (fun _ => (sol n).1 _) γ fun i a => (model a (2 ^ i) n).1 _ := all.mono fun i all Z J rel kept near => by
  have space : ∀ a, IsLat (E.Y n).flat.C ((h.all ν ν' n).obj a) := (((h.stage.pow ν').pow ν).isTame.plain n).space
  obtain ⟨growth, close, fault⟩ := all ⟨Z, fun _ => rel _, fun {a b} φ l k v m => by
    have e : (a + b) • 𝔥 - a • 𝔥 = b • 𝔥 := by module
    have f := (add_sub_add_left_eq_sub _ _ (F.deg (S.far i) n)).trans e
    replace m := kept (le_of_add_le_left l) l _ (Products.Lat.unit_mem (E.Y n) (e ▸ k)) m
    rw [Submodule.mem_comap, acting_scalar, ← h.act_unit ν ν' n (f ▸ k), mul, f] at m; exact m⟩ (near.trans_eq (mul_assoc ..).symm)
  rw [mul_assoc _ m] at close fault
  refine ⟨le_trans (le_of_eq (by dsimp only; ring)) growth, close, fun a x' y => ?_⟩
  have : ∀ a, IsLat (E.Y n).flat.C ((old T (h.all ν ν' n) J).obj a) := space
  have val (j p) : X.val F.n₀ p (((1 / q : ℚ≥0) : ℚ) • F.one.vertex n j) ≤ 𝔥.1 p := le_trans (by
    rw [F.deg_by, Nat.cast_one, map_rat_smul]; exact mul_le_mul_of_nonneg_left ((F.one.greatest n p).2 ⟨j, rfl⟩) (by positivity)) (le p)
  have unit (j) := Products.Lat.unit_mem (E.Y n) (val j)
  let W := ((h.stage.pow ν').pow ν).M n
  have := x.same
  have two (a) := (defect_of_mem_sec (t := 1) (S.N n).1 Z T J (by rw [one_smul]; exact unit) a).trans
    (fault_eq (t := 1) (V := h.all ν ν' n) (S.N n).1 Z (act := W.act) (i := W.act_of_ne) (j := W.act_one) (l := W.act_mul) (x := Products.Generic.Site.corners ((h.stage.pow ν').pow ν) q 𝔥 n)
      (by rw [one_smul]; exact unit) (fun j a b e => LinearMap.ext fun v => by
        rw [one_smul] at e; exact .trans (by rw [mul, e, Products.Generic.Site.corners, vertex_eq]; rfl) (h.act_unit ν ν' n (e ▸ val j) v)) a).symm
  replace two (a) := (two a).trans (congrArg (fun b : Finset (Fin (F.r₁ + 1)) → ℕ => letI A := Submodule.pi .univ fun U => Z (a + b U)
    excess (V := h.all ν ν' n) (S.N n).1 _ A - 2 * excess (V := h.all ν ν' n) (S.N n).1 (fun U => F.deg (S.far i) n + (a + b U) • 𝔥)
      (A.map (Model.block W _ _ fun U T => (coef (Products.Generic.Site.corners ((h.stage.pow ν').pow ν) q 𝔥 n) U T).1))) (funext fun U => mul_one U.card))
  rw [one_smul] at two
  refine (defect_of_mem_sec _ Z T J x.mem a).ge.trans (x.cen ▸ (Δ.out (M := old T (h.all ν ν' n) J) (Z := Z) (N := fun _ => (S.N n).1 _) cv
    (fun a b p q s m => ?_) (fun a b _ _ s m => ?_) (fun _ => Tests.Filtration.of_mem ..) ?_ (fun a l => (two a).trans_le (fault a l)) x.𝔸 x.deg a x' y).trans_eq
    (by dsimp only; rw [mul_assoc _ m, mul_assoc]; rfl))
  iterate 2 rw [← add_sub_add_left_eq_sub _ _ (F.deg (S.far i) n)] at m ⊢; rw [act_eq_nearSectionMul T J m]; rotate_left
  · exact mul_nonneg (by positivity) (add_nonneg ((add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans (close 0 q.zero_le)) (mul_nonneg pos (S.unit_pos n i).le))
  · exact kept p q s (by rwa [add_sub_add_left_eq_sub] at m)
  · exact (exists_acting (T := T) J s).elim fun γ e => e ▸ keeps_rel (follows n).2 m γ

set_option maxHeartbeats 1000000 in
theorem eventually_answers (A : SystemShape ρ M.q F) {𝒯 v N₀} (st : (h.site ν ν' p N g A.L).IsStable M 𝒯 (h.stage.natural ν ν') m v) (follows : h.Follows ν ν' N₀ N) (slow : g .slow = 1)
    (one : 1 ≤ M.C) (l0 : 0 ≤ M.l) (δ0 : 0 < M.δ) (η0 : 0 ≤ M.η) (m0 : 0 < m) (t0 : 0 < t) (eq : t * q = M.q) {l : ρ → ℕ} (level : ∀ r, A.level r = t * l r) (pos : ∀ n, 0 ≤ (A.twist n).1) (o : α)
    (card : Fintype.card (α × ρ) = M.c + 1) : letI S := h.site ν ν' p N g A.L
    ∃ b, ∀ᶠ n in F.𝒰, ∀ x : α → α → Matrix ρ ρ (E.Y n).flat.Fn, (∀ i j, A.Fits n (x i j)) → ∃ (γ : ℝ) (Z : ℕ → ℕ → _), Labels S M 𝒯 v m t q (F.deg (tick .one q 1) n + t • A.twist n) b n γ Z ∧
      ∀ {R : Type} [OpField R] [Consts (E.Y n).C R] {Ξ : Yoneda.Exchange (E.Y n).C R} (T : Yoneda.NearSectionPair H Ξ) {𝔥 : Deg H}
        (z : Scalars (E.Y n) (2 ^ Δ.i • 𝔥)), Transport.IsAmple ((E.Y n).all.rich H) 𝔥 → 𝔥 = F.deg (tick .one q 1) n + t • A.twist n →
          (h.term ν ν' Δ S M m q n 𝔥 z.x).Obeys (V := h.all ν ν' n) T (N n).1 (fun i => piece (V := h.all ν ν' n) (N n).1 _ (solved (V := h.all ν ν' n) (N n).1 (F.deg (S.far i) n + l · • 𝔥)
            (F.deg (S.far i) n + l · • 𝔥 + (A.extra n + (A.k + 1) • A.fast n)) x o) A.root _) γ fun i a => (Z (t * a) (2 ^ i) n).1 _ := by
  refine exists_uniform F (fun _ => 0) (fun _ _ _ _ _ => ⟨zero_mem _, fun _ => rfl⟩) fun x fits => ?_
  obtain ⟨s, val⟩ := h.exists_query ν ν' p A x fits o card
  have cv (n) : Cv (t • A.twist n).1 := nsmul_mem (S := (convex P).Convex) (A.isConvex n).1 t
  obtain ⟨γ, Z, w, low, label, model, rows, alike, all⟩ := st.exists_ample slow one l0 (mul_pos δ0 m0) t0 eq (A.tiny.1.nsmul t) cv (fun n => nsmul_nonneg (pos n) t) (fun _ => rfl) s
  obtain ⟨γ, rfl⟩ := mul_right_surjective₀ m0.ne' γ
  obtain ⟨κ, κ0, μ, rounds⟩ := model.rounds
  obtain ⟨j, big⟩ := exists_nat_ge (κ⁻¹ ⊔ μ)
  refine ⟨j, ?_⟩
  filter_upwards [all, rounds, eventually_imp_distrib_left.2 rows, alike] with n all rounds rows alike b le
  have labels : Labels (h.site ν ν' p N g A.L) M 𝒯 v m t q (F.deg (tick .one q 1) n + t • A.twist n) b n γ Z :=
    ⟨le_of_mul_le_mul_right ((neg_mul ..).trans_le low) m0, rows, alike, w, label, rounds.imp fun _ k => ⟨k.2.1, k.2.2, κ, κ0, μ, big.trans (Nat.cast_le.2 le), k.1⟩⟩
  refine ⟨γ, Z, labels, fun T 𝔥 z ample deg => ?_⟩
  have row (r) : A.row n r = l r • 𝔥 := deg ▸ A.row_eq t0 eq level n r
  rw [show F.deg (tick .one q 1) n + (t • A.twist) n = 𝔥 from deg.symm] at all
  specialize val N n
  dsimp only [site] at all
  generalize s.solve N = sol at val all
  have k := obeys (S := h.site ν ν' p N g A.L) (M := M) (m := m) (q := q) (γ := γ) (model := fun a => Z (t * a)) (sol := sol ⊔ N) Δ T z ample
    (by rw [deg]; exact le_add_of_nonneg_right (α := P → ℝ) (nsmul_nonneg (pos n) t)) (mul_nonneg η0 m0.le) follows all
  have same (c : Deg H) := piece_eq (V := h.all ν ν' n) (N n).1 (x n) o A.root (a := (c + 0 • 𝔥 + A.row n ·)) (a' := (c + l · • 𝔥)) (b' := (c + l · • 𝔥 + (A.extra n + (A.k + 1) • A.fast n)))
    (val (c + 0 • 𝔥)) (fun r => by rw [row, zero_nsmul, add_zero]) fun r => by rw [row, zero_nsmul, add_zero, succ_nsmul']; simp only [add_assoc]
  refine k.congr fun i => .trans ?_ (same (F.deg ((h.site ν ν' p N g A.L).far i) n))
  rfl

end FormsAsCovers.Summit.Prime.Ends.Ready
