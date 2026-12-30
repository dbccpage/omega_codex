import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.ProjectionsAndCentres
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearlySemistable

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Copies
open scoped BigOperators

structure Action (G α : Type) [Group G] [Lattice α] [BoundedOrder α] [RankLattice α] where
  toFun : G → Map α α
  emb (g) : (toFun g).IsEmb
  one (X) : toFun 1 X = X
  mul (g h X) : toFun (g * h) X = toFun g (toFun h X)

variable {G : Type} [Group G]

namespace Action
section
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α]

instance : CoeFun (Action G α) fun _ => G → Map α α := ⟨toFun⟩

variable (A : Action G α) (y z : GaussianFoundations.Flag α)

def Fixes (X : α) : Prop := ∀ g, A g X = X

theorem isLat : IsLat A.Fixes := ⟨by simp [Fixes], by simp [Fixes], fun u v g => by rw [(A.emb g).inf, u, v], fun u v g => by rw [(A.emb g).sup, u, v]⟩

variable {y} in
theorem in_fixes : y.In A.Fixes ↔ ∀ g, y.map (A g) = y := forall_comm.trans (by simp [GaussianFoundations.Flag.ext_iff])

theorem map_mul (g h) : y.map (A (g * h)) = (y.map (A h)).map (A g) := by ext1; exact A.mul ..

@[simp] theorem map_one : y.map (A 1) = y := by ext1; exact A.one _

variable {z} in
theorem d2_map (h : z.In A.Fixes) (g) : d2 (y.map (A g)) z = d2 y z := by rw [← (A.emb g).d2 y, A.in_fixes.1 h]

def comp {H : Type} [Group H] (f : H →* G) : Action H α := ⟨fun h => A (f h), fun _ => A.emb _, by simp [A.one], by simp [A.mul]⟩

def ofInvolution {f : Map α α} (e : f.IsEmb) (h : ∀ X, f (f X) = X) : Action ℤˣ α where
  toFun u := if u = 1 then .id else f
  emb u := by split_ifs; exacts [⟨⟨fun _ => rfl⟩, fun _ _ => rfl⟩, e]
  one := by simp
  mul u v := by obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;> simp [h]

@[simp] theorem fixes_ofInvolution {f : Map α α} {e : f.IsEmb} {h X} : (ofInvolution e h).Fixes X ↔ f X = X :=
  ⟨fun k => by simpa [ofInvolution] using k (-1), fun k u => by simp only [ofInvolution]; split_ifs; exacts [rfl, k]⟩

variable [Fintype G] [CompleteSpace α]

def centre : GaussianFoundations.Flag α := Flags.centre fun g => y.map (A g)

def delta : ℝ := d2 y (A.centre y)

theorem centre_fixed : (A.centre y).In A.Fixes := A.in_fixes.2 fun g => by
  rw [centre, ← centre_map _ (A.emb g), ← centre_comp (fun g => y.map (A g)) (.mulLeft g)]; simp [map_mul]

theorem centre_le : A.delta y ^ 2 + d2 (A.centre y) z ^ 2 ≤ 𝔼 g, d2 (y.map (A g)) z ^ 2 := by
  have := Flags.centre_le (fun g => y.map (A g)) z
  rw [← centre] at this; simpa [A.d2_map y (A.centre_fixed y), delta] using this

theorem nearest : Nearest A.Fixes y (A.centre y) := ⟨A.isLat, A.centre_fixed y, fun {z} h => by simpa [A.d2_map y h, delta] using A.centre_le y z⟩

variable {z} in
theorem delta_le (h : z.In A.Fixes) : A.delta y ≤ d2 y z := (A.nearest y).isProj.d2_le_d2 h

theorem d2_centre_le : d2 (A.centre y) (A.centre z) ≤ d2 y z := (A.nearest y).isProj.d2_le (A.nearest z).isProj

theorem delta_sq_le : 2 * A.delta y ^ 2 ≤ 𝔼 g, d2 y (y.map (A g)) ^ 2 := by
  have := A.centre_le y y; simp only [d2_comm _ y, delta] at this ⊢; linarith

theorem d2_le_delta (g) : d2 y (y.map (A g)) ≤ 2 * A.delta y := by
  have := d2_triangle y (A.centre y) (y.map (A g)); rwa [d2_comm (A.centre y), A.d2_map y (A.centre_fixed y), ← two_mul] at this

theorem le_delta_sq : 𝔼 g, d2 y (y.map (A g)) ^ 2 ≤ 4 * A.delta y ^ 2 :=
  Finset.expect_le Finset.univ_nonempty fun g _ => by nlinarith [A.d2_le_delta y g, d2_nonneg y (y.map (A g))]

variable {y} in
theorem centre_eq_zero (m : y.mean = 0) (h : ∀ X, A.Fixes X → y.meanOn X ≤ 0) : A.centre y = 0 := by
  have := (integrates_pair y (A.centre y)).le .zero fun t => by simpa [m] using h _ (A.centre_fixed y t)
  simpa [(A.nearest y).pair_eq] using this

end

variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

def ofPerm (φ : G →* Equiv.Perm ι) : Action G (L.Sub ι) :=
  ⟨fun g => relabel (φ g), fun _ => isEmb_relabel _, fun _ => by ext; simp, fun _ _ _ => by ext; simp⟩

def congr (A : Action G (L.Sub ι)) (e : ι ≃ κ) : Action G (L.Sub κ) :=
  have u (X : L.Sub ι) : (X.reindex e).reindex e.symm = X := by ext; simp
  ⟨fun g => (relabel e).comp ((A g).comp (relabel e.symm)), fun g => ⟨⟨by simp [(A.emb g).rk_eq]⟩, by simp only [Map.comp_apply, (isEmb_relabel _).inf, (A.emb g).inf, implies_true]⟩,
    fun _ => by ext; simp [A.one], by simp [A.mul, u]⟩

theorem fixes_congr {A : Action G (L.Sub ι)} {e : ι ≃ κ} {X} : (A.congr e).Fixes X ↔ A.Fixes (X.reindex e.symm) :=
  forall_congr' fun g => ⟨fun h => .trans (by ext; simp [congr]) (congrArg (reindex e.symm) h), fun h => by ext; simp [congr, h]⟩

end Action

variable {L : Lin} {B α : Type} [Fintype B] [Finite α]

def sign (b i : B → Bool) : ℤ := ∏ j, if b j && i j then -1 else 1

theorem sign_comm (b i : B → Bool) : sign b i = sign i b := by simp only [sign, Bool.and_comm]

theorem sign_add (b i k : B → Bool) : sign b (i + k) = sign b i * sign b k := by
  simp only [sign, ← Finset.prod_mul_distrib]; congr! 1 with j; rw [Pi.add_apply]; cases b j <;> cases i j <;> cases k j <;> rfl

theorem add_sign (b c i : B → Bool) : sign (b + c) i = sign b i * sign c i := by rw [sign_comm, sign_add, sign_comm i, sign_comm i]

@[simp] theorem sign_zero (b : B → Bool) : sign b 0 = 1 := by simp [sign, Bool.zero_eq_false]

omit [Fintype B] in
@[simp] theorem bits_add_self (i : B → Bool) : i + i = 0 := funext fun _ => BooleanRing.add_self _

@[simp] theorem sign_mul_self (b i : B → Bool) : sign b i * sign b i = 1 := by simp [← sign_add]

theorem sum_sign [DecidableEq B] (i k : B → Bool) : ∑ b, sign b i * sign b k = if k = i then 2 ^ Fintype.card B else 0 := by
  simp only [← sign_add]; simp only [sign]
  rw [← Fintype.prod_sum fun j (b : Bool) => if b && (i + k) j then (-1 : ℤ) else 1,
    Finset.prod_congr rfl (g := fun j => if k j = i j then 2 else 0) fun j _ => by rw [Pi.add_apply]; cases i j <;> cases k j <;> rfl]
  simp [Finset.prod_ite_zero, funext_iff]

def pauliMat (p : (B → Bool) × (B → Bool)) : Mat (B → Bool) (B → Bool) := .of (fun x i => sign p.2 i • x (i + p.1)) (by simp)

@[simp] theorem pauliMat_app {M : Type} [AddCommGroup M] (p) (x : (B → Bool) → M) : (pauliMat p).app x = fun i => sign p.2 i • x (i + p.1) := Mat.of_app ..

theorem comap_pauli (p q) (X : L.Sub ((B → Bool) × α)) :
    (X.comap (Subquot.mat α (pauliMat q))).comap (Subquot.mat α (pauliMat p)) = X.comap (Subquot.mat α (pauliMat (p + q))) := by
  have s x : sign p.2 q.1 • x ∈ X ↔ x ∈ X := ⟨fun h => by simpa [smul_smul] using zsmul_mem h (sign p.2 q.1), (zsmul_mem · _)⟩
  ext x; simp only [mem_comap]; rw [← s]; congr! 1; ext i
  simp only [Subquot.mat_app, pauliMat_app, Pi.smul_apply, smul_smul, Prod.fst_add, Prod.snd_add, add_sign, sign_add]
  congr 1
  exacts [by linear_combination sign p.2 i.1 * sign q.2 i.1 * sign_mul_self p.2 q.1, by rw [add_assoc, add_comm q.1]]

@[simp] theorem comap_pauli_zero (X : L.Sub ((B → Bool) × α)) : X.comap (Subquot.mat α (pauliMat 0)) = X := by ext; simp [sign_comm 0]

variable [Ranked L]

variable (B) in
abbrev Pauli := Multiplicative ((B → Bool) × (B → Bool))

variable (B α) in
def pauli : Action (Pauli B) (L.Sub ((B → Bool) × α)) :=
  have l (p) (X : L.Sub ((B → Bool) × α)) : rk X ≤ rk (X.comap (Subquot.mat α (pauliMat p))) := by
    have := excess_comap_le₄ (Subquot.mat α (pauliMat p)) ⊤ X; rw [comap_top, excess_of_ge₂ le_top, excess_of_ge₂ le_top] at this; linarith
  have r p X := le_antisymm (by simpa [comap_pauli, show p + p = 0 by ext1 <;> simp] using l p (comap (Subquot.mat α (pauliMat p)) X)) (l p X)
  ⟨fun p => .ofRk (comap (Subquot.mat α (pauliMat p.toAdd))) (fun _ _ => comap_mono _) rfl (r _), fun _ => ⟨⟨r _⟩, fun _ _ => rfl⟩,
    comap_pauli_zero, fun _ _ _ => (comap_pauli ..).symm⟩

theorem pauli_apply (p X) : pauli (L := L) B α p X = X.comap (Subquot.mat α (pauliMat p.toAdd)) := rfl

theorem fixes_right (Y : L.Sub α) : (pauli B α).Fixes (Y.right _) := fun p =>
  (eq_of_le_of_rk_le (fun x m => by simpa only [pauli_apply, mem_comap, Subquot.mat_app, mem_right] using app_mem _ (mem_right.1 m)) (((pauli B α).emb p).rk_eq _).le).symm

variable [DecidableEq B] (two : ∀ x : L.M, x + x = 0 → x = 0)
include two

theorem mem_of_double {X : L.Sub α} {x} (h : x + x ∈ X) : x ∈ X := by
  have i (x : α → L.M) (e : x + x = 0) : x = 0 := funext fun a => two _ (congrFun e a)
  rw [← eq_of_le_of_rk_le (a := X.map (1 + 1)) (b := X) (map_le_iff.2 fun x m => by simpa using add_mem m m) (rk_map_eq fun x _ e => i x (by simpa using e)).ge] at h
  obtain ⟨y, m, e⟩ := mem_map.1 h
  rwa [sub_eq_zero.1 (i (x - y) (by simp at e; rw [sub_add_sub_comm, e, sub_self]))]

theorem fixes_pauli : (pauli (L := L) B α).Fixes = Repeated := by
  ext X; refine ⟨fun h => ?_, by rintro ⟨Y, rfl⟩; exact fixes_right Y⟩
  have half (n : ℕ) x (m : (2 ^ n : ℤ) • x ∈ X) : x ∈ X := by
    induction n with
    | zero => simpa using m
    | succ n ih => exact ih (mem_of_double two (by rwa [← add_smul, ← mul_two]))
  have unit {x} (m : x ∈ X) i k : (fun p => if p.1 = i then x (k, p.2) else 0) ∈ X := half (Fintype.card B) _ <| by
    convert sum_mem (t := .univ) fun b _ => zsmul_mem (mem_comap.1 ((h (.ofAdd (i + k, b))).ge m)) (sign b i) using 1
    ext p; by_cases e : p.1 = i <;> simp [-sign_mul_self, smul_smul, ← Finset.sum_smul, sum_sign, e, ← add_assoc]
  refine ⟨diagonal X, le_antisymm (fun x m => ?_) fun x m => mem_right.2 fun k => mem_diagonal.2 ?_⟩
  · convert sum_mem (t := .univ) fun i _ => unit (mem_diagonal.1 (mem_right.1 m i)) i i; ext; simp
  · convert sum_mem (t := .univ) fun i _ => unit m i k; simp

theorem fixes_pauli_unit {X : L.Sub (B → Bool)} : ((pauli B Unit).congr (.prodPUnit _)).Fixes X ↔ ∃ Y : L.Sub Unit, Y.pow _ = X := by
  rw [Action.fixes_congr, fixes_pauli two]
  exact exists_congr fun Y => ⟨fun h => by ext x; simpa using SetLike.ext_iff.1 h fun p => x p.1, by rintro rfl; ext; simp [Unique.forall_iff]⟩

variable [Complete L] (y : GaussianFoundations.Flag (L.Sub ((B → Bool) × α)))

theorem centre_pauli : (pauli B α).centre y = (average y).map (repeats _) :=
  (fixes_pauli (B := B) (α := α) two ▸ (pauli B α).nearest y).isProj.unique (nearest_average y).isProj

theorem delta_pauli : (pauli B α).delta y ^ 2 = depth y := by rw [Action.delta, centre_pauli two, depth]

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
