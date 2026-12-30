import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RoundToStrong
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.SequenceAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Matrix Tests.Filtration
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {K L P α : Type} [OpField K] [OpField L] [Fintype α] {k : α → ℕ} [Divisors P] {d N : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {n : Deg H → ℕ}

theorem isExact_iff [DecidableEq α] {p : ∀ i, Matrix (Fin (k i)) (Fin (k i)) K} {D} :
    IsExact p D ↔ ∀ v, joined D *ᵥ blockDiagonal' p *ᵥ v = 0 → ∃ w, joined D *ᵥ blockDiagonal' p *ᵥ w = blockDiagonal' p *ᵥ v := by
  have x (v : ∀ i, Fin (k i) → K) : blockDiagonal' p *ᵥ Sigma.uncurry v = Sigma.uncurry fun i => p i *ᵥ v i := funext fun ⟨i, r⟩ => by
    rw [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single i fun j n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]; simp [Sigma.uncurry, mulVec, dotProduct]
  have y (v : ∀ i, Fin (k i) → K) : joined D *ᵥ Sigma.uncurry v = Sigma.uncurry (big D v) := by ext; simp [Sigma.uncurry, big_apply, mulVec, dotProduct, Fintype.sum_sigma]
  refine ⟨fun h v z => ?_, fun h c m z => ?_⟩
  · rw [← Sigma.uncurry_curry (γ := fun _ _ => K) v, x] at z ⊢
    obtain ⟨b, m, e⟩ := h _ (fun _ => ⟨_, rfl⟩) (congrArg (Sigma.curry (γ := fun _ _ => K)) ((y _).symm.trans z))
    choose w m using m
    obtain rfl := funext m
    exact ⟨Sigma.uncurry w, by rw [x, y]; exact congrArg _ e⟩
  choose v m using m
  obtain rfl := funext m
  obtain ⟨w, e⟩ := h (Sigma.uncurry v) (by rw [x, y]; exact congrArg Sigma.uncurry z)
  rw [← Sigma.uncurry_curry (γ := fun _ _ => K) w, x, x, y] at e
  exact ⟨_, fun _ => ⟨_, rfl⟩, congrArg (Sigma.curry (γ := fun _ _ => K)) e⟩

theorem IsExact.of_map {p : ∀ i, Matrix (Fin (k i)) (Fin (k i)) K} {D : ∀ j i, Matrix (Fin (k j)) (Fin (k i)) K} (φ : K →+* L) (inj : Function.Injective φ)
    (h : IsExact (p · |>.map φ) (D · · |>.map φ)) :
    IsExact p D := by
  classical
  have key {ι : Type} [Fintype ι] [DecidableEq ι] (M p : Matrix ι ι K) (h : ∀ v, M.map φ *ᵥ p.map φ *ᵥ v = 0 → ∃ w, M.map φ *ᵥ p.map φ *ᵥ w = p.map φ *ᵥ v) (v)
      (z : M *ᵥ p *ᵥ v = 0) : ∃ w, M *ᵥ p *ᵥ w = p *ᵥ v := by
    have up (M : Matrix ι ι K) (v) : φ ∘ (M *ᵥ v) = M.map φ *ᵥ (φ ∘ v) := funext (φ.map_mulVec M v)
    obtain ⟨⟨G, e, -⟩, w, k⟩ := And.intro (Mx.regular (M * p)) (h (φ ∘ v) (by rw [← up, ← up, z]; simp))
    refine ⟨G *ᵥ p *ᵥ v, inj.comp_left ?_⟩
    simp only [up, ← k]; simpa only [Matrix.map_mul, ← mulVec_mulVec] using congrArg (Matrix.map · φ *ᵥ w) e
  rw [isExact_iff] at h ⊢; rw [← blockDiagonal'_map _ _ φ.map_zero] at h; exact key _ _ h

abbrev coneBase {𝓡 : Subring L} {S : Acts 𝓡 𝕐 n} (C : Weak.Cone K 𝕐 n) (e : K →+* L)
    (eq : ∀ {a b : Deg H} {s}, Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → (C.act a b s).map e = (S a b s).map 𝓡.subtype) : Base S C.module e :=
  ⟨fun a b s => (C.act a b s).map (⟨·, trivial⟩), Acts.Gives.chart fun _ _ _ => rfl, eq⟩

variable {B : Ground} {A : B.Tame tripleUltrafilter} {R : Inner 𝕐 H A} {J : Site ↪ Site} {φ : K →+* Op A.L}

variable (R J φ) in
structure Descent where
  C : Weak.Cone K 𝕐 R.n
  eq {a b : Deg H} {s} : Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → (C.act a b s).map φ = (R.nearCone J).act a b s
  ρ : Runs (ℕ × ℕ × ℕ) C.module
  val {a b s} (j : Joins a b s) (v) : φ ∘ C.val j.2 (ρ.step a b s v) = R.act a b (moveHom J <| s ·) *ᵥ (φ ∘ C.val j.1 v)

namespace Descent
variable (δ : Descent R J φ) (Z : ∀ b, Submodule (Op A.L)ᵐᵒᵖ (Fin (R.n b) → Op A.L))

def base (h) : Base (R.acts h J) δ.C.module (A.ι.toRingHom.comp φ) := coneBase δ.C _ fun p q m => (congrArg (Matrix.map · A.ι) (δ.eq p q m)).trans (R.gives h J p q m).symm

def inside (b : Deg H) : Submodule Kᵐᵒᵖ (δ.C.module.obj b) where
  carrier := {v | ∀ q : Cvx b.1, φ ∘ δ.C.val q v ∈ Z b}
  zero_mem' q := by simp
  add_mem' {v w} x y q := by rw [LinearMap.map_add, map_comp_add]; exact add_mem (x q) (y q)
  smul_mem' r v x q := by
    rw [LinearMap.map_smul, show φ ∘ (r • δ.C.val q v) = MulOpposite.op (φ r.unop) • φ ∘ δ.C.val q v from funext fun _ => φ.map_mul ..]; exact (Z b).smul_mem _ (x q)

def part : Generic.Part δ.C.module := δ.ρ.core (δ.inside Z)

variable {Z}

theorem mem_part (keeps : ∀ {a b s}, Joins a b s → ∀ v ∈ Z a, R.act a b (moveHom J <| s ·) *ᵥ v ∈ Z b) {a : Deg H} (q : Cvx a.1) {v} :
    v ∈ (δ.part Z).row a ↔ φ ∘ δ.C.val q v ∈ Z a := by
  rw [part, δ.ρ.row_core _ q]; exacts [⟨(· q), fun m _ => m⟩, fun b s r m v i _ => Set.mem_of_eq_of_mem (s := Z b) (δ.val ⟨q, r, m⟩ v) (keeps ⟨q, r, m⟩ _ (i q))]

theorem keeps_part {Φ : Pole 𝕐.all H} (shut : ∀ (b : Deg H) (w : ℕ) v, Cvx b.1 → R.act b (b + w • Φ.g) (fun _ => (Φ.y ^ w).1) *ᵥ v ∈ Z _ → v ∈ Z b) : δ.ρ.Keeps Φ (δ.part Z) :=
  δ.ρ.keeps_core (Z := δ.inside Z) fun b w v q m _ => shut b w _ q <| by
    have := δ.val (b := b + w • Φ.g) (s := fun _ => (Φ.y ^ w).1) ⟨q, Φ.convex_add q w, fun _ => Φ.one_mem b w⟩ v
    rw [Inner.move_central J (Φ.y ^ w).2, δ.ρ.const (Φ.one_mem b w)] at this; exact this ▸ m _

end Descent

set_option maxHeartbeats 800000 in
theorem exists_descent [NeZero d] {h f} {Θ : Ray 𝕐 H N} (k : R.IsReady h f Θ) (J) (one : Function.Injective φ) (mem : ∀ {a b s}, Joins a b s → ∀ i j, R.act a b s i j ∈ Set.range φ) :
    ∃ δ : Descent R J φ, (δ.base h).IsGood Θ := by
  obtain ⟨π, suit⟩ := k.suit
  have inj {i j : ℕ} {x y : Matrix (Fin i) (Fin j) K} (e : x.map φ = y.map φ) : x = y := Matrix.map_injective one e
  obtain ⟨C, eq⟩ : ∃ C : Weak.Cone K 𝕐 R.n, ∀ {a b : Deg H} {s}, Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → (C.act a b s).map φ = (R.nearCone J).act a b s := by
    have e {a b : Deg H} {s} (p : Cvx a.1) (q : Cvx b.1) (m : s ∈ 𝕐.all.sec ↑(b - a)) : (((R.nearCone J).act a b s).map (Function.invFun φ)).map φ = (R.nearCone J).act a b s :=
      Matrix.ext fun i j => Function.invFun_eq (mem ⟨p, q, fun _ => Inner.move_mem J m⟩ i j)
    generalize R.nearCone J = C at e
    exact ⟨⟨fun a b s => (C.act a b s).map (Function.invFun φ), fun p q x y => inj (by rw [Matrix.map_add _ φ.map_add, e p q x, e p q y, e p q (add_mem x y), C.add p q x y]),
      fun p q r x y => inj (by rw [Matrix.map_mul, e p q x, e q r y, e p r (𝕐.all.mul_mem_sub x y), C.mul p q r x y])⟩, e⟩
  have reg : C.IsRegular := isRegular_iff.2 fun g c => .of_map φ one <| by
    have cv (T : Finset (Fin (d + 1))) := Summit.Near.ray_convex c T.card
    refine (congrArg₂ IsExact (funext fun T => eq (cv T) (cv T) (𝕐.all.one_mem_sub _)) (funext₂ fun U V => (map_sum φ.toAddMonoidHom.mapMatrix ..).trans
      (Finset.sum_congr rfl fun i m => ?_))).mpr (isRegular_iff.1 (Inner.isRegular_near J suit.regular) g c)
    obtain ⟨n, rfl⟩ := Finset.mem_filter.1 m
    exact (map_zsmul φ.toAddMonoidHom.mapMatrix ..).trans (congrArg _ (eq (cv _) (cv U) (value_mem (by
      convert (𝕐.all.axes H).mem i using 2; rw [← Finset.card_erase_add_one n]; change _ = Tests.Space.polar H; module))))
  have key {a g : Deg H} {z} (m : π.Mem g z) (one : z.1 ∈ 𝕐.all.sec ↑(a + g - a)) (p : Cvx a.1) : ∃ W : Matrix (Fin (R.n a)) (Fin (R.n (a + g))) K,
      W * C.act a (a + g) z = C.act a a 1 ∧ C.act a (a + g) z * W = C.act _ _ 1 := by
    have q : Cvx (a + g).1 := p.add (π.isConvex m)
    obtain ⟨⟨W, -, x, y⟩, G, e, -⟩ := And.intro (π.inv m p) (Mx.regular (C.act a (a + g) z))
    replace x : W * (C.act a (a + g) z).map φ = (C.act a a 1).map φ := by simpa only [eq p q one, eq p p (𝕐.all.one_mem_sub _), RingHom.map_one, Inner.move_central J z.2] using! x
    replace y : (C.act a (a + g) z).map φ * W = (C.act _ _ 1).map φ := by simpa only [eq p q one, eq q q (𝕐.all.one_mem_sub _), RingHom.map_one, Inner.move_central J z.2] using! y
    refine ⟨C.act a a 1 * G * C.act (a + g) (a + g) 1, ?_, ?_⟩
    · rw [Matrix.mul_assoc, C.mul p q q one (𝕐.all.one_mem_sub _), _root_.one_mul]
      exact inj (by simpa only [Matrix.map_mul, ← x, Matrix.mul_assoc] using congr(W * ($e).map φ))
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C.mul p p q (𝕐.all.one_mem_sub _) one, _root_.mul_one]
    exact inj (by simpa only [Matrix.map_mul, ← y, Matrix.mul_assoc] using congr(($e).map φ * W))
  have joins {a b : Deg H} {s : ℕ × ℕ × ℕ → 𝕐.Ring} (p : Cvx a.1) (q : Cvx b.1) (m : s ∈ (seqs _ 𝕐.all).sec ↑(b - a)) : Joins a b (moveHom J <| s ·) := ⟨p, q, (Inner.move_mem J <| m ·)⟩
  have e {a b : Deg H} {s : ℕ × ℕ × ℕ → 𝕐.Ring} (p q m) : ((R.act a b (moveHom J <| s ·)).map (Function.invFun φ)).map φ = R.act a b (moveHom J <| s ·) :=
    Matrix.ext fun i j => Function.invFun_eq (mem (@joins a b s p q m) i j)
  obtain ⟨ρ, val⟩ := Seqs.exists_runs (σ := ℕ × ℕ × ℕ) ⟨fun a b s => (R.act a b (moveHom J <| s ·)).map (Function.invFun φ),
    fun p q x y => inj (by rw [Matrix.map_add _ φ.map_add, e p q x, e p q y, e p q (add_mem x y), ← R.add (joins p q x) (joins p q y)]; exact congrArg _ (funext fun _ => RingHom.map_add ..)),
    fun p q r x y => inj (by
      rw [Matrix.map_mul, e p q x, e q r y, e p r ((seqs _ 𝕐.all).mul_mem_sub x y), R.mul (joins p q x) (joins q r y)]; exact congrArg _ (funext fun _ => (RingHom.map_mul ..).symm)),
    fun p q m => inj ((e p q fun _ => m).trans (eq p q m).symm)⟩ reg
  refine ⟨⟨C, eq, ρ, fun j v => by rw [val j.1 j.2 j.3, ← e j.1 j.2 j.3]; exact funext (φ.map_mulVec _ _)⟩,
    ⟨inverts_of (Φ := Θ.pole) fun w a => key (Inner.Poles.pow suit.pole.1 w) (Pole.one_mem Θ.pole a w),
      fun _ => reg.good, reg.finite, fun m y i => ?_⟩⟩
  obtain ⟨⟨z, m, e⟩, -⟩ := suit.units m y i
  refine ⟨π.isConvex m, fun a p => ?_⟩
  obtain ⟨W, x, -⟩ := key m (Model.Over.mem_step (e ▸ value_mem y.mem) a) p
  rw [e]; exact ⟨W.map (⟨·, trivial⟩), Matrix.map_injective (Subring.subtype_injective ⊤) (Matrix.map_mul.trans x)⟩

end FormsAsCovers.Summit.Prime.Strong
