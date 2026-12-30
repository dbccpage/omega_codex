import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.GradedModules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.WeightPullback
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Main

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves

variable [Datum] [TatePeriod] {K : Lin} [Tensor K] [ValuedField K] {I J I₁ I₂ : Type} [Fintype I] [Fintype J] [Fintype I₁] [Fintype I₂]
  {T : NefGradedModule (weights I) (UnitBallSubring₆ K)} {T' : NefGradedModule (weights J) (UnitBallSubring₆ K)} {a b : (weights I).nef} {δ : (weights I).Vert}

variable (I) in
def constant : ℤ →+ (weights I).Vert := .mk' (fun n => ⟨_, .intCast n⟩) fun _ _ => by ext; exact Int.cast_add ..

theorem constant_nonneg (n : ℕ) : 0 ≤ constant I n := fun _ _ => Int.cast_nonneg (Int.natCast_nonneg n)

variable (I) in
def uniformizerPowWeight : ℕ →+ (weights I).nef := (-((weights I).wt.comp (constant I)).comp (Nat.castAddMonoidHom ℤ)).codRestrict _ fun n => by
  change -(weights I).wt (constant I n) ∈ _
  rw [← map_neg, ← map_neg]; exact ⟨.of_finite (fun _ : Unit => .const _ _ _ (-n)) (fun _ => rfl) (by simp), le_rfl⟩

theorem coe_negConstWeight (n) : (uniformizerPowWeight I n).1 = -(weights I).wt (constant I n) := rfl
theorem zero_sub_negConstWeight (n) : (0 : (weights I).nef).1 - uniformizerPowWeight I n = (weights I).wt (constant I n) := (zero_sub _).trans (neg_neg _)

@[simp] theorem weightsHom_up_negConstWeight (e : J → I) (n) : (weightsHom e).up (uniformizerPowWeight J n) = uniformizerPowWeight I n :=
  Subtype.ext ((map_neg (weightsHom e).φ _).trans (congrArg (-·) ((weightsHom e).wt _).symm))

namespace RealForm

variable (f : RealForm) (ε : I → ℤˣ)

def exponent : List I → ℕ | [] => 1 | _ :: l => 2 * exponent l

variable (K) in
def state : ∀ l : List I, State (weights I) (UnitBallSubring₆ K) (exponent l)
  | [] => .start _ _
  | a :: l => (f.factor (ε a) a).next (state l)

def number (T : NefGradedModule (weights I) (UnitBallSubring₆ K)) : ℝ := (f.state K ε Finset.univ.toList).size (T.quot (uniformizerPowWeight I 1) 0)

theorem size_perm (t : T.Flat) {l l' : List I} (h : l.Perm l') (p : 0 ≤ δ) (w : b - a = (weights I).wt δ) :
    (f.state K ε l).size (T.quot a b) = (f.state K ε l').size (T.quot a b) := by
  have e {n n'} (ρ : State _ _ n) (ρ' : State _ _ n') : (Weights.Map.id _).Scales 0 1 ρ' T ρ T ↔
      ∀ {a b : (weights I).nef} {δ}, 0 ≤ δ → b - a = (weights I).wt δ → ρ.size (T.quot a b) = ρ'.size (T.quot a b) := by
    simp only [Weights.Map.Scales, zero_add, one_mul]; rfl
  induction h generalizing a b δ with
  | nil => rfl
  | cons _ _ h => exact (e ..).1 (Weights.Map.Scales.next ((e ..).2 h) t t (fun _ _ => rfl) (fun _ _ => rfl) rfl) p w
  | swap => exact Factor.next_comm _ _ _ t p w
  | trans _ _ h k => exact (h p w).trans (k p w)

theorem number_eq_mul (t' : T'.Flat) (t : T.Flat) (e : J → I) (l : List I) (u : Finset.univ.val.map e + (l : Multiset I) = Finset.univ.val) {c : ℝ}
    (h : ∀ {a b : (weights J).nef} {δ}, 0 ≤ δ → b - a = (weights J).wt δ →
      (f.state K ε l).size (T.quot ((weightsHom e).up a) ((weightsHom e).up b)) = c * (f.state K (ε ∘ e) []).size (T'.quot a b)) : f.number ε T = c * f.number (ε ∘ e) T' := by
  have s (k : List J) : (weightsHom e).Scales 0 c (f.state K (ε ∘ e) k) T' (f.state K ε (k.map e ++ l)) T := by
    induction k with
    | nil => intro _ _ _ p w; rw [zero_add, zero_add]; exact h p w
    | cons a _ h => exact Weights.Map.Scales.next h t' t (fun _ _ => f.bump_factor ..) (fun _ _ => f.curve_factor ..) (f.base_factor ..)
  have s : Rank.size _ (T.quot (0 + (weightsHom e).up _) (0 + (weightsHom e).up _)) = _ := s Finset.univ.toList (constant_nonneg 1) (zero_sub_negConstWeight 1)
  rw [zero_add, zero_add, weightsHom_up_negConstWeight, map_zero] at s
  exact (f.size_perm ε t (Multiset.coe_eq_coe.1 (by simp only [← Multiset.coe_add, ← Multiset.map_coe, Finset.coe_toList, u]))
    (constant_nonneg 1) (zero_sub_negConstWeight 1)).trans s

theorem number_congr (t' : T'.Flat) (t : T.Flat) (e : J ≃ I) (h : ∀ {a b : (weights J).nef} {δ}, 0 ≤ δ → b - a = (weights J).wt δ →
    (T.quot ((weightsHom e).up a) ((weightsHom e).up b)).length 0 = (T'.quot a b).length 0) : f.number ε T = f.number (ε ∘ e) T' :=
  (f.number_eq_mul ε t' t e [] (by simp) fun p w => (start_size _).trans (by rw [h p w, one_mul]; exact (start_size _).symm)).trans (one_mul _)

theorem size_comap (t : T.Flat) (e : J → I) (l : List J) (p : 0 ≤ δ) (w : b - a = (weights I).wt δ) :
    (f.state K ε (l.map e)).size (T.quot a b) = (f.state K (ε ∘ e) l).size ((T.quot a b).comap (weightsHom e)) := by
  induction l generalizing a b δ with
  | nil =>
    have := congrArg (fun c => ((T.quot a b).length c).toReal) (weightsHom e).up.map_zero
    exact (start_size _).trans ((start_size ((T.quot a b).comap (weightsHom e))).trans this).symm
  | cons c _ h => exact (weightsHom e).next t h (fun _ _ => f.bump_factor ..) (fun _ _ => f.curve_factor ..) (f.base_factor ..) p w

end RealForm

@[simps] def onFamilies {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (α : Type*) : Module.End R V →+* Module.End R (α → V) :=
  ⟨⟨⟨(·.compLeft α), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

namespace Pieces

variable {V α ι : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] {φ : (weights I).S →+* Module.End (UnitBallSubring₆ K) V} {A : Pieces φ} {S : Set Site} {e : ℕ}
  {N N₀ N₁ : Submodule (UnitBallSubring₆ K) (α → Bop K)}

variable (A) in
structure Lattices : Prop extends A.Flat where
  isLat (a : (weights I).nef) : IsLat (A.obj a)
  deep (n : ℕ) (a : (weights I).nef) : deep n (A.obj a) = A.obj (uniformizerPowWeight I n + a)

theorem Lattices.size_mod_quot_uniformizerPowWeight (h : A.Lattices) (ρ : State (weights I) (UnitBallSubring₆ K) e) (n : ℕ) :
    ρ.size (A.mod.quot (uniformizerPowWeight I n) 0) = n * ρ.size (A.mod.quot (uniformizerPowWeight I 1) 0) := by
  have w (m n) : (uniformizerPowWeight I m).1 - uniformizerPowWeight I (m + n) = (weights I).wt (constant I n) := by rw [← zero_sub_negConstWeight, map_add, AddSubmonoid.coe_add]; simp
  have l {a b : (weights I).nef} {n : ℕ} (w : b - a = (weights I).wt (constant I n)) : (A.shift a).obj ≤ (A.shift b).obj :=
    fun c => A.mono (constant_nonneg n) ((add_sub_add_right_eq_sub ..).trans w)
  have p {a b n} := A.presents_quot (a := a) (b := b) (constant_nonneg n)
  have g {a b n} := h.mod.good (a := a) (b := b) (constant_nonneg n)
  have z := zero_sub_negConstWeight (I := I)
  refine (AddMonoidHom.apply_nat (.mk' (fun n => ρ.size (A.mod.quot (uniformizerPowWeight I n) 0)) fun m n => ?_) n).trans (nsmul_eq_mul ..)
  rw [(p (w m n)).size_add (p (z _)) (p (z m)) (l (w m n)) (l (z m)) ρ (g (w m n)) (g (z _)) (g (z m)), add_comm (ρ.size _)]
  refine congrArg _ (((p (w m n)).of_map (f := mulPower K V m) (fun _ _ _ _ => (integral_linear_map_smul_operator ..).symm)
    (fun _ _ _ => (map_eq_zero_iff _ (mulPower_injective _)).1) (l (z n)) (fun c => (h.deep m _).trans ?_) fun c => (h.deep m _).trans ?_).size_eq (p (z n)) (g (z n)) ρ)
  · rw [zero_add]
  · rw [← add_assoc, ← map_add]

variable [LeftOps K V]

variable (A S) in
structure Uses : Prop extends A.Lattices where
  acts : ActsOff K V S
  stable (a : (weights I).nef) : StableOff S (A.obj a)
  commute (s) {u : Bop K} : u.On Sᶜ → ∀ x, φ s (LeftOps.left u x) = LeftOps.left u (φ s x)

namespace Uses

variable (h : A.Uses S)

@[reducible] def tensor (N : Submodule (UnitBallSubring₆ K) (α → Bop K)) : Pieces ((onFamilies α).comp φ) :=
  ⟨fun a => tensorOff S N (A.obj a), fun {_ _ s x} k m => tensorOff_mono le_rfl (Submodule.map_le_iff_le_comap.2 fun _ => A.act_mem k)
    ((tensorOff_map_right fun _ o _ _ => h.commute s o _).ge ⟨x, m, rfl⟩)⟩

theorem tensor_exact (N : Submodule (UnitBallSubring₆ K) (α → Bop K)) : (h.tensor N).Exact := fun a μ n s k x m z => by
  let Λ : Submodule (UnitBallSubring₆ K) (Finset (Fin n) → V) := .pi .univ fun F => A.obj (a + F.card • μ)
  let d : Module.End (UnitBallSubring₆ K) (Finset (Fin n) → V) := .pi fun F => ∑ c ∈ F, (-1 : ℤ) ^ (F.filter (· < c)).card • φ (s c) ∘ₗ .proj (F.erase c)
  have e (y) : d y = kos (fun c => φ (s c)) y := by ext; simp [d, kos]
  have r (y F i) : kos (fun c => (onFamilies α).comp φ (s c)) y F i = d (y · i) F := by simp [e, kos]
  have : Function.swap x ∈ tensorOff S N (Λ ⊓ LinearMap.ker d) := by
    rw [h.acts.pi.tensor_inf_ker_right (Λ := Λ) (g := d) h.acts.pi (fun u o l y m F _ => h.stable _ u o l _ (m F trivial)) fun u o y _ => by
      ext; simp [e, kos, LeftOps.left, h.commute _ o]]
    refine ⟨?_, funext₂ fun i F => (r x F i).symm.trans congr($z F i)⟩
    convert sum_mem (S := tensorOff S N Λ) fun F (_ : F ∈ Finset.univ) => tensorOff_mono le_rfl ?_ ((tensorOff_map_right
      (g := .single (UnitBallSubring₆ K) (fun _ => V) F) fun u _ y _ =>
        (funext (Pi.apply_single (M := fun _ => V) (fun _ => LeftOps.left u) (fun _ => map_zero _) F y)).symm).ge ⟨_, m F, rfl⟩)
    · exact (congrArg (· ∈ tensorOff S N Λ) (by ext; simp)).to_iff
    · exact Submodule.map_le_iff_le_comap.2 (Submodule.le_comap_single_pi fun F : Finset _ => A.obj (a + F.card • μ))
  obtain ⟨y, m, q⟩ := (tensorOff_map_right (Λ := Λ) (g := d) fun u o y _ => by ext; simp [e, kos, LeftOps.left, h.commute _ o]).le
    (tensorOff_mono (Λ := Λ ⊓ LinearMap.ker d) le_rfl (fun y m => (h.exact a μ s k y (m.1 · trivial) (e y ▸ m.2)).imp fun _ k => ⟨fun F _ => k.1 F, (e _).trans k.2⟩) this)
  exact ⟨Function.swap y, fun F => tensorOff_mono le_rfl (by rintro _ ⟨_, m, rfl⟩; exact m F trivial)
    ((tensorOff_map_right (Λ := Λ) (g := .proj F) fun _ _ _ _ => rfl).ge ⟨y, m, rfl⟩), funext₂ fun F i => (r ..).trans congr($q i F)⟩

theorem tensor_le (l : N₁ ≤ N₀) : (h.tensor N₁).obj ≤ (h.tensor N₀).obj := fun _ => tensorOff_mono l le_rfl

theorem good (p : OffPair S N₀ N₁) : ((h.tensor N₀).modulo (h.tensor N₁)).Good := by
  obtain ⟨f, g⟩ := h.near (constant_nonneg 1) (zero_sub_negConstWeight 1)
  simp only [← h.deep, zero_add, Nat.cast_one] at f g
  have e a := h.acts.relLength_tensor (h.stable a) p (f a)
  refine (presents_modulo ..).good (h.tensor_exact _) (h.tensor_exact _) (h.tensor_le p.le)
    ⟨fun a => (e a).trans_ne (ENNReal.mul_ne_top (p.top.isLat.relLength_ne_top p.shallow) (f a)), fun a μ m k => ?_⟩ ?_
  · obtain ⟨C, l⟩ := g a μ m k
    exact ⟨rlen N₀ N₁ * C, l.mono fun _ l => by rw [rlen, e, ENNReal.toReal_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left l (realLength_nonneg ..)⟩
  · obtain ⟨t, l⟩ := p.shallow
    refine ⟨⌈t⌉₊, fun a b w => ?_⟩
    obtain rfl : a = uniformizerPowWeight I (⌈t⌉₊ • 3) + b := Subtype.ext <| by
      rw [map_nsmul] at w ⊢; exact (sub_sub_cancel b.1 a).symm.trans (by rw [w, sub_eq_neg_add, ← smul_neg]; rfl)
    dsimp only; rw [← h.deep, tensorOff_deep_right, ← h.acts.tensor_deep]
    exact tensorOff_mono ((deep_mono ((Nat.le_ceil t).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ three_pos))) le_rfl).trans l) le_rfl

theorem size_iso [Fintype ι] (ρ : State (weights I) (UnitBallSubring₆ K) e) {P₀ P₁} {t : ι → α → Bop K} (p : OffPair S P₀ P₁) (q : OffPair S N₀ N₁)
    (o : ∀ k, IsOff S (t k)) (u : P₀.map (colMap t) ⊔ N₁ = N₀) (v : P₀ ⊓ N₁.comap (colMap t) = P₁) :
    ρ.size ((h.tensor N₀).modulo (h.tensor N₁)) = ρ.size ((h.tensor P₀).modulo (h.tensor P₁)) := by
  have x := h.acts.extends (N := P₀) o
  refine ((presents_modulo ..).pull (f := colMapOn V t) (fun _ y _ s => ?_) (fun a => ?_) fun a => (v ▸ h.acts.tensor_inf_comap x).symm).size_eq
    (presents_modulo ..) (h.good p) ρ
  · ext; simp [colMapOn, h.commute _ (o _ _)]
  · dsimp only
    rw [← h.acts.tensor_map (h.stable a) p.top.genOff x, ← h.acts.tensor_sup (h.stable a) (p.top.map fun v m o => (x v m o).1).genOff q.bot.genOff, u]

theorem size_tensor (ρ : State (weights I) (UnitBallSubring₆ K) e) (p : OffPair S N₀ N₁) :
    ρ.size ((h.tensor N₀).modulo (h.tensor N₁)) = rlen N₀ N₁ * ρ.size (A.mod.quot (uniformizerPowWeight I 1) 0) := by
  have add : IsAdditive S fun N₀ N₁ => ρ.size ((h.tensor N₀).modulo (h.tensor N₁)) :=
    ⟨h.acts.countable, fun p => have g := h.good p; (ρ.rk_zero g g).ge.trans (ρ.comp_le_right g g g 0 (CategoryTheory.CategoryStruct.id _)),
      fun p q => (add_comm ..).trans ((presents_modulo ..).size_add (presents_modulo ..)
      (presents_modulo ..) (h.tensor_le q.le) (h.tensor_le p.le) ρ (h.good q) (h.good ⟨p.top, q.bot, q.le.trans p.le, p.shallow.trans q.shallow⟩) (h.good p)).symm,
      fun p q o u v => (h.size_iso ρ p q o u v).symm⟩
  obtain ⟨n, t, P₀, P₁, o, q, u, v⟩ := p.exists_finite h.acts.countable
  rw [h.size_iso ρ q p o (by rw [u, sup_eq_left.2 p.le]) v]
  refine (add.eq_mul q).trans (congrArg₂ _ (by rw [← u, ← v, realLength_map, rlen, relLength_inf, rlen]) ?_)
  have one a : tensorOff S (unitLat K) (A.obj a) = (A.obj a).map (outer 1) :=
    (h.acts.tensor_openLat (h.stable a) (h.isLat a).latticeInterior_eq_self_of_isLat (by simp [IsOff])).trans iSup_const
  refine ((presents_modulo ..).of_map (A := A.shift 0) (B := A.shift (uniformizerPowWeight I 1)) (f := outer 1) (fun _ _ _ s => funext fun _ => (h.commute s (by simp) _).symm)
    (fun _ x _ e => (h.acts.left_one x).symm.trans (congrFun e ())) (fun c => A.mono (constant_nonneg 1) ((add_sub_add_right_eq_sub ..).trans (zero_sub_negConstWeight 1)))
    (fun a => ?_) fun a => ?_).size_eq (A.presents_quot (constant_nonneg 1) (zero_sub_negConstWeight 1)) (h.mod.good (constant_nonneg 1) (zero_sub_negConstWeight 1)) ρ
  · simp only [zero_add, one]
  · simp only [← h.deep, h.acts.tensor_deep, one, map_deep, Nat.cast_one]

end Uses
end Pieces
end SteinbergRankThree.Bundles
