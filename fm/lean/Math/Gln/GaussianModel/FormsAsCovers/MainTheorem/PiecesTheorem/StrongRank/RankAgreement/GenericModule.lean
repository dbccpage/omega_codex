import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TameField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.ChangeOfValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Ranks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Matrix FormsAsCovers.Summit.Prime.Strong Tests.Filtration
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {K L P : Type} [OpField K] [OpField L] [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b o : Deg H} {B : Ground}
  {A : B.Tame tripleUltrafilter}

namespace Strong
variable {α : Type} [Fintype α] {k : α → ℕ}

def IsExact (p : ∀ i, Matrix (Fin (k i)) (Fin (k i)) K) (D : ∀ j i, Matrix (Fin (k j)) (Fin (k i)) K) : Prop :=
  ∀ c : ∀ i, Fin (k i) → K, (∀ i, c i ∈ Mx.img (p i)) → big D c = 0 → ∃ b : ∀ i, Fin (k i) → K, (∀ i, b i ∈ Mx.img (p i)) ∧ big D b = c

def IsExactOn (C : Weak.Cone K 𝕐 n) (G : Finset (Fin (d + 1)) → Deg H) : Prop := IsExact (fun T => C.act (G T) (G T) 1)
  fun U V => ∑ i ∈ U with U.erase i = V, RamanujanBound.Koszul.sign i U • C.act (G V) (G U) (𝕐.all.value ((𝕐.all.axes H).x i))

theorem isRegular_iff {C : Weak.Cone K 𝕐 n} : C.IsRegular ↔ ∀ g : Deg H, Cvx g.1 → IsExactOn C (g + ·.card • Tests.Space.polar H) := forall₂_congr fun g _ => by
  have : Summit.Near.koszulOf (fun i a b => C.act a b (𝕐.all.value ((𝕐.all.axes H).x i))) g = big fun U V : Finset (Fin (d + 1)) => ∑ i ∈ U with U.erase i = V,
      RamanujanBound.Koszul.sign i U • C.act (g + V.card • Tests.Space.polar H) (g + U.card • Tests.Space.polar H) (𝕐.all.value ((𝕐.all.axes H).x i)) :=
    LinearMap.ext fun v => funext fun U => by
      simp only [big_apply, sum_mulVec]; simp only [Finset.sum_filter]; rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, smul_mulVec]; simp [Summit.Near.koszulOf]
  rw [this]; rfl

variable {𝓡 : Subring L} {S : Acts 𝓡 𝕐 n} {ψ : 𝓡 →+* K} (C : Weak.Cone K 𝕐 n)

variable (S ψ) in
def Acts.Gives : Prop := ∀ {a b : Deg H} {s}, Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → (S a b s).map ψ = C.act a b s

variable {C}

def Acts.Gives.chart (e : S.Gives ψ C) : Chart S ψ C.module := ⟨C.val, C.val_injective, fun p q _ m v => by rw [e p q (value_mem m)]; exact C.val_act p q m v⟩

theorem Acts.Gives.full (e : S.Gives ψ C) : (Acts.Gives.chart e).IsFull := fun p v => by rw [e p p (𝕐.all.one_mem_sub _)]; exact (C.range_val p).ge ⟨v, rfl⟩

theorem inverts_of {C : Weak.Cone K 𝕐 n} {Φ : Pole 𝕐.all H} (key : ∀ (w : ℕ) {a : Deg H}, Cvx a.1 → ∃ W : Matrix (Fin (n a)) (Fin (n (a + w • Φ.g))) K,
    W * C.act a (a + w • Φ.g) (Φ.y ^ w).1 = C.act a a 1 ∧ C.act a (a + w • Φ.g) (Φ.y ^ w).1 * W = C.act _ _ 1) : Φ.Inverts C.module := fun b w => by
  have one : (Φ.y ^ w).1 ∈ 𝕐.all.sec ↑(w • Φ.g) := Φ.pow_mem w
  rw [Pole.step, C.act_eq (of_mem ..)]; simp only [value_of (Φ.one_mem b w)]
  refine Weak.Cone.bijective (R := C) one ((convex P).Convex.nsmul_mem Φ.cvx w) (fun a p => ?_) b
  have q : Cvx (a + w • Φ.g).1 := p.add ((convex P).Convex.nsmul_mem Φ.cvx w)
  have fix {a : Deg H} (p : Cvx a.1) (v) : C.act a a 1 *ᵥ C.val p v = C.val p v := (C.val_step p p (𝕐.all.one_mem_sub a) v).symm.trans (Weak.Cone.val_eq ..)
  obtain ⟨W, x, y⟩ := key w p
  refine ⟨fun u v e => C.val_injective p ?_, fun v => ?_⟩
  · simpa only [C.val_step p q, mulVec_mulVec, x, fix] using congr(W *ᵥ C.val q $e)
  obtain ⟨u, e⟩ := (C.range_val p).ge ⟨W *ᵥ C.val q v, rfl⟩
  exact ⟨u, C.val_injective q (by
    erw [C.val_step p q, e, Mx.lin_apply, mulVec_mulVec, C.mul p p q (𝕐.all.one_mem_sub a) (Φ.one_mem a w), _root_.mul_one, mulVec_mulVec, y, fix])⟩

end Strong

theorem Ground.SplitsAt.matrices (h : B.SplitsAt tripleUltrafilter) : Strong.Splits h.ring := fun {n} W => by
  obtain ⟨E, idem, img⟩ := exists_projection W
  obtain _ | _ := isEmpty_or_nonempty (Fin n); exact ⟨0, by simp, Subsingleton.elim ..⟩
  obtain ⟨⟨K, _, j, mem⟩, V, -, v, l⟩ := And.intro B.matrix (Nominal.lies fun i j => E i j).exists_countable
  obtain ⟨e, U, units, -, apart, o⟩ := FormsAsCovers.Hall.exists_units (Fin n) K v
  let φ : K →+* h.ring := ((B.generic tripleUltrafilter).comp (((Pi.constRingHom (ℕ × ℕ × ℕ) _).comp j.toRingHom).codRestrict (B.seqs _)
    fun x => B.mem_seqs.2 fun _ => B.le (mem x))).codRestrict _ fun _ => h.isLocal _
  obtain ⟨u, units, comm⟩ : ∃ u : Fin n → Fin n → h.ring, FormsAsCovers.Hall.IsUnits u ∧ ∀ a b i k, Commute (E i k) (u a b) :=
    ⟨_, units.map φ, fun a b i k => (((l.apply i).apply k).apart (UltraPower.lies_mk tripleUltrafilter fun _ => j.lies_iff.2 (o a b)) apart).commute⟩
  have mul := (units.map h.ring.subtype).mul
  obtain ⟨V, y, one, fold⟩ : ∃ (V : Matrix (Fin n) (Fin n) h.ring) (y : _), V * V = 1 ∧ V.map h.ring.subtype * E = scalar _ y * V.map h.ring.subtype := by
    refine ⟨(Matrix.of u)ᵀ, ∑ k, ∑ l, E k l * u k l, Matrix.ext fun i k => by simp [mul_apply, units.mul, units.sum, one_apply], Matrix.ext fun i k => ?_⟩
    simp only [Subring.coe_subtype] at mul
    simp only [scalar_apply, diagonal_mul, Finset.sum_mul]; simp [mul_apply, _root_.mul_assoc, mul, ← fun a b i k => (comm a b i k).eq]
  obtain ⟨a, -, i, ⟨zero, le⟩, -⟩ := h.exists_space (x := 1 - y) (U := ∅) ((Nominal.lies (1 - y)).mono (by simp)) (by simp)
  rw [map_mul] at i
  obtain ⟨a, i, zero, le⟩ : ∃ a : h.ring, a * a = a ∧ (1 - y) * a = 0 ∧ ‖1 - a.1‖ ≤ ‖1 - y‖ := ⟨⟨_, h.isLocal a⟩, Subtype.ext i, zero, le⟩
  have inv : V.map h.ring.subtype * V.map h.ring.subtype = 1 := by rw [← Matrix.map_mul, one]; exact Matrix.map_one _ rfl rfl
  refine ⟨V * scalar _ a * V, by rw [_root_.mul_assoc _ V, ← _root_.mul_assoc V (V * _), ← _root_.mul_assoc V V, one, _root_.one_mul, ← _root_.mul_assoc, _root_.mul_assoc V, ← map_mul, i], ?_⟩
  rw [← img, Matrix.map_mul, Matrix.map_mul, show (scalar (Fin n) a).map h.ring.subtype = scalar _ a.1 from diagonal_map rfl]
  generalize V.map h.ring.subtype = V at inv fold
  have cancel (M) : V * (V * M) = (M : Matrix (Fin n) (Fin n) _) := by rw [← _root_.mul_assoc, inv, _root_.one_mul]
  obtain rfl : E = V * scalar _ y * V := by rw [_root_.mul_assoc, ← fold, cancel]
  have prod (x y) : V * scalar (Fin n) x * V * (V * scalar _ y * V) = V * scalar _ (x * y) * V := by simp only [_root_.mul_assoc, cancel, map_mul]
  have sub {x y} (e : x * y = y) : Mx.img (V * scalar (Fin n) y * V) ≤ Mx.img (V * scalar (Fin n) x * V) := by
    rintro _ ⟨v, rfl⟩; refine ⟨(V * scalar (Fin n) y * V) *ᵥ v, ?_⟩; rw [Mx.lin_apply, mulVec_mulVec, prod, e]; rfl
  replace idem : y * y = y := (scalar_inj (n := Fin n)).1 (by rw [prod] at idem; simpa only [_root_.mul_assoc, cancel, inv, _root_.mul_one] using congr(V * $idem * V))
  have := norm_frobenius (1 - y) (1 - a.1) y
  rw [mul_one_sub, zero, sub_zero, one_sub_mul y, idem, sub_self, norm_zero, one_sub_mul] at this
  exact (sub (by rwa [one_sub_mul, sub_eq_zero, eq_comm] at zero)).antisymm (sub (eq_of_norm_sub_le_zero (by linarith)).symm)

namespace Inner
variable (R : Inner 𝕐 H A) (h : B.SplitsAt tripleUltrafilter) (J : Site ↪ Site) {s : 𝕐.Ring}

theorem move_mem {D} (m : s ∈ 𝕐.all.sec D) : moveHom J s ∈ 𝕐.all.sec D := let ⟨g, e⟩ := exists_move_eq J s; Set.mem_of_eq_of_mem e (𝕐.hasSwaps.copy g m)

theorem move_central (c : s ∈ Subring.center _) : moveHom J s = s := let ⟨g, e⟩ := exists_move_eq J s; e.trans (Inner.central_fixed g ⟨s, c⟩)

abbrev nearCone : Weak.Cone (Op A.L) 𝕐 R.n := letI C := R.genericCone
  ⟨fun a b s => C.act a b (moveHom J s), fun p q x y => by rw [RingHom.map_add]; exact C.add p q (move_mem J x) (move_mem J y),
    fun p q r x y => by rw [RingHom.map_mul]; exact C.mul p q r (move_mem J x) (move_mem J y)⟩

abbrev farCone : Weak.Cone (UltraPower B.E tripleUltrafilter) 𝕐 R.n := (R.nearCone J).map A.ι.toRingHom

open Classical in
def acts : Strong.Acts h.ring 𝕐 R.n := fun a b s => ((R.farCone J).act a b s).map fun x => if m : x ∈ h.ring then ⟨x, m⟩ else 0

theorem gives : (R.acts h J).Gives h.ring.subtype (R.farCone J) := fun p q m =>
  Matrix.ext fun i j => congrArg Subtype.val (dite_eq_left (R.isLocal ⟨p, q, fun _ => move_mem J m⟩ i j))

abbrev farChart := Strong.Acts.Gives.chart (R.gives h J)

def base : Strong.Base (R.acts h J) (R.nearCone J).module A.ι.toRingHom :=
  ⟨fun a b s => ((R.nearCone J).act a b s).map (⟨·, trivial⟩), Strong.Acts.Gives.chart fun _ _ _ => rfl, fun p q m => (R.gives h J p q m).symm⟩

variable {R}

theorem isRegular_near (reg : R.genericCone.IsRegular) : (R.nearCone J).IsRegular := isRegular_iff.2 fun g c => by
  have e (i) : moveHom J (𝕐.all.value ((𝕐.all.axes H).x i)) = _ := let ⟨z, e⟩ := axes_central 𝕐 H i; move_central J (e ▸ z.2)
  simpa only [IsExactOn, e, RingHom.map_one] using isRegular_iff.1 reg g c

variable {h} {π : R.Poles h} {g : Deg H}

theorem Poles.pow {y} (m : π.Mem g y) (k : ℕ) : π.Mem (k • g) (y ^ k) := by induction k with | zero => simpa using π.one | succ _ x => simpa [succ_nsmul, pow_succ, mul_comm] using π.mul x m

theorem Poles.inverts {Φ : Pole 𝕐.all H} (m : π.Mem Φ.g Φ.y) (φ : Op A.L →+* K) : Φ.Inverts ((R.nearCone J).map φ).module := inverts_of fun w _ p => by
  obtain ⟨W, -, x, y⟩ := π.inv (Poles.pow m w) p
  refine ⟨W.map φ, ?_⟩
  simp only [Weak.Cone.map, RingHom.map_one, move_central J (Φ.y ^ w).2, ← Matrix.map_mul]; exact ⟨congrArg (Matrix.map · φ) x, congrArg (Matrix.map · φ) y⟩

theorem Poles.inverts_near {Φ : Pole 𝕐.all H} (m : π.Mem Φ.g Φ.y) : Φ.Inverts (R.nearCone J).module := inverts_of fun w _ p =>
  (π.inv (Poles.pow m w) p).imp fun _ e => by simpa only [RingHom.map_one, move_central J (Φ.y ^ w).2] using! e.2

theorem Poles.isPole {y : RamanujanBound.Axes.Form (𝕐.all.deg H)} {z} (m : π.Mem y.g z) (e : 𝕐.all.value y.x = z) : IsPole (R.acts h J) y ∧ IsPole (R.base h J).T y := by
  constructor <;> refine ⟨π.isConvex m, fun a p => ?_⟩ <;> obtain ⟨W, mem, x, -⟩ := π.inv m p <;>
    replace x : W * (R.nearCone J).act a (a + y.g) (𝕐.all.value y.x) = (R.nearCone J).act a a 1 := (by simpa only [e, RingHom.map_one, move_central J z.2] using! x)
  · refine ⟨.of fun i j => ⟨A.ι (W i j), (mem i j).1⟩, Matrix.map_injective h.ring.subtype_injective ?_⟩
    beta_reduce; rw [Matrix.map_mul, R.gives h J p p (𝕐.all.one_mem_sub a), R.gives (b := a + y.g) h J p (p.add (π.isConvex m)) (Model.Over.mem_step (value_mem y.mem) a)]
    exact (Matrix.map_mul (f := A.ι.toRingHom)).symm.trans (congrArg (Matrix.map · _) x)
  exact ⟨W.map (⟨·, trivial⟩), Matrix.map_injective (Subring.subtype_injective ⊤) (Matrix.map_mul.trans x)⟩

end FormsAsCovers.Summit.Prime.Inner
