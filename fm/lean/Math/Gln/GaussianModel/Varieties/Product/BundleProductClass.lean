import Gln.GaussianModel.Varieties.Product.Syzygy
import Gln.GaussianModel.Varieties.Product.NearlyExactFunctor
import Gln.GaussianModel.Varieties.CycleClasses.PairingInvariance
import Gln.GaussianModel.Varieties.CycleClasses.CoordinateInvariance

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function CategoryTheory Family
open Fintype (card)
open scoped GaussianVarieties.Class.Scalars

variable {F R : Type} {I : Type*} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [e' : Embedded Y T]
  {γ : Germs F R} {N : ℕ → ℝ} {μ : ℕ → Jets.Idx}

variable (X Y γ N μ) in
structure Complexes where
  {c : ℕ}
  {a b : ℤ}
  {ι κ : ℕ → Jets.Idx}
  {f : ∀ i, Matrix (ι i) (μ i) (X.prod Y).A}
  {g : ∀ i, Matrix (μ i) (κ i) (X.prod Y).A}
  pos (i) : 0 < N i
  splits (i) : (axesAt (X.prod Y) γ id i).scale.Splits c a 0 b (f i) (g i)
  card_le : ∃ C ≥ 0, ∀ i, (card (μ i) + card (ι i) : ℕ) ≤ C * N i

abbrev twister (g : X.G) : X.Rep R ⥤ X.Rep R := { obj M := M.twist g, map u := Rep.twistMap u g }

instance (g : X.G) : (twister (R := R) g).Additive := ⟨rfl⟩

theorem deg_snd (i) (j q : ℤ) : (X.snd Y).deg (j • (axesAt Y γ id i).deg) + q • (axesAt (X.prod Y) γ id i).deg = (q • (axesAt X γ id i).deg, (j + q) • (axesAt Y γ id i).deg) :=
  Prod.ext (zero_add _) (add_smul ..).symm

variable (X Y R) in
def Large (c : ℕ) (a m : ℤ) : Prop := ∀ p ≤ T.width + 4 + (X.prod Y).width, (exists_defect_box X Y R).choose + card (Fin ((S.prod T).width + 1)) * c - Link.tw c a 0 p ≤ m

variable (X Y R) in
theorem eventually_large (c a) : ∀ᶠ m in atTop, Large R X Y c a m := (Set.finite_Iic _).eventually_all.2 fun _ _ => eventually_ge_atTop _

namespace Complexes
variable (K : Complexes X Y γ N μ)

def link (i) : Link (axesAt (X.prod Y) γ id i) K.c K.a 0 := ⟨K.ι i, μ i, K.f i, fun j => ((K.splits i).out j).choose_spec.choose, (K.splits i).left,
  fun j => ((K.splits i).out j).choose_spec.choose_spec.2.1, fun j => by
    have := congrArg (K.f i * ·) ((K.splits i).out j).choose_spec.choose_spec.2.2
    generalize ((K.splits i).out j).choose_spec.choose = h at this ⊢
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, (K.splits i).zero, Jets.Scale.pow, ← Matrix.smul_eq_mul_diagonal] using this⟩

abbrev cx (i) := (K.link i).cx

abbrev tw := Link.tw K.c K.a 0

theorem le_of_large {m p} (h : Large R X Y K.c K.a m) (l : p ≤ 2 + (X.prod Y).width) : -K.tw p ≤ m := (h p (by omega)).trans' (le_add_of_nonneg_left (by positivity))

theorem exists_card_complex_le (p) : ∃ C ≥ 0, ∀ i, card ((K.cx i).V p) ≤ C * N i :=
  have ⟨C, C0, l⟩ := K.card_le
  ⟨((card (Fin ((S.prod T).width + 1)) + 1) ^ p : ℕ) * C, by positivity, fun i => by
    grw [mul_assoc, ← l, ← Nat.cast_mul]; exact Nat.cast_le.2 (le_self_add.trans ((K.link i).card_le p))⟩

variable {o : Order I} (f : I → ℕ)

theorem times (p) {h : I → ℝ} (a : o h) (h0 : ∀ i, 0 ≤ h i) : o.times (N ∘ f) fun i => card ((K.cx (f i)).V p) * h i :=
  have ⟨_, C0, l⟩ := K.exists_card_complex_le p
  ⟨_, o.mul C0 a, fun i => (mul_le_mul_of_nonneg_right (l _) (h0 i)).trans_eq (by dsimp; ring)⟩

variable (γ) in
abbrev boxAt (m : ℤ) (i : ℕ) (A : X.Rep R) (B : Y.Rep R) := (halved R).box (A.twist (m • (axesAt X γ id i).deg)) (B.twist (m • (axesAt Y γ id i).deg))

abbrev product (m : ℤ) (A : Family X R I) (B : Family Y R I) : Family Y R I := ⟨fun i => (syz (boxAt γ m (f i) (A i) (B i)) (K.cx (f i)) 1).push (X.snd Y)⟩

theorem small {m} (l : 0 ≤ K.tw 1 + m) {A : Family X R I} {B : Family Y R I}
    (h : ∀ a ≥ (0 : ℤ), ∀ b ≥ (0 : ℤ), o fun i => Class.dim (A i) (a • (axesAt X γ f i).deg) * Class.dim (B i) (b • (axesAt Y γ f i).deg)) :
    (K.product f m A B).SmallFrom (o.times (N ∘ f)) 0 (axesAt Y γ f) := fun j p =>
  Order.le _ (K.times f 1 (h _ l (j + K.tw 1 + m) (by omega)) fun _ => mul_nonneg (dim_nonneg ..) (dim_nonneg ..)) fun i =>
    (dim_push ..).trans_le <| (dim_le_of_surjective (Rep.toCoker _) (Submodule.mkQ_surjective _) _).trans_eq <| (dim_copies ..).trans <| congrArg _ <|
      (congrArg _ (deg_snd (f i) ..)).trans ((Boxes.dim (boxes ..) ..).trans (by rw [dim_twist, dim_twist, ← add_smul, ← add_smul]; rfl))

variable (I) in
theorem regular {m} (large : Large R X Y K.c K.a m) : ∀ (o : Order I) (f) (A : Family X R I) (B : Family Y R I), (∀ a ≥ (0 : ℤ), ∀ b ≥ (0 : ℤ),
      (o fun i => defect (A i) (axesAt X γ f i).form (a • (axesAt X γ f i).deg) * Class.dim (B i) (b • (axesAt Y γ f i).deg)) ∧
        o fun i => defect (B i) (axesAt Y γ f i).form (b • (axesAt Y γ f i).deg) * Class.dim (A i) (a • (axesAt X γ f i).deg)) →
    (K.product f m A B).RegularFrom (o.times (N ∘ f)) 0 (axesAt Y γ f) ∧ ∀ j ≥ (0 : ℤ), letI G (i) := boxAt γ m (f i) (A i) (B i); letI d (i) := (X.snd Y).deg (j • (axesAt Y γ f i).deg)
      (o.times (N ∘ f) fun i => Class.dim (Rep.ker (toTerm (G i) (K.cx (f i)) 0)) (d i)) ∧
        o.times (N ∘ f) fun i => Class.dim (Rep.ker (onMat (G i) (K.splits (f i)).right)) (d i) - linearMapRealRank ((step (G i) (K.cx (f i)) 0).part (d i)) := by
  obtain ⟨C, C0, hC⟩ := (exists_defect_box X Y R).choose_spec
  rw [Large] at large
  generalize (exists_defect_box X Y R).choose = n at hC large
  let r : ℤ := card (Fin ((S.prod T).width + 1)) * K.c
  have big (p) (l : p ≤ T.width + 4) : n + r - K.tw p ≤ m := large p (by omega)
  clear large
  intro o f A B h
  have r0 : 0 ≤ r := by positivity
  let G : Family (X.prod Y) R I := ⟨fun i => boxAt γ m (f i) (A i) (B i)⟩
  have box (j : ℤ) (p : 0 ≤ j) (q) (l : n ≤ q + m) : o fun i => defect (G i) (axesAt (X.prod Y) γ id (f i)).form
      ((X.snd Y).deg (j • (axesAt Y γ id (f i)).deg) + q • (axesAt (X.prod Y) γ id (f i)).deg) := by
    obtain ⟨ε, a, b⟩ := o.window (.Icc (-n : ℤ) n ×ˢ .Icc (-n : ℤ) n) (by intros; apply add_nonneg <;> exact mul_nonneg (defect_nonneg ..) (dim_nonneg ..))
      fun x k => o.add (h (q + x.1 + m) (by grind) (j + q + x.2 + m) (by grind)).1 (h (q + x.1 + m) (by grind) (j + q + x.2 + m) (by grind)).2
    refine o.le (o.mul C0 a) fun i => (congrArg _ (deg_snd (f i) j q)).trans_le <| hC (boxes ..) _ _ _ _ fun x y s t => ?_
    have := b i (x, y) (by simpa [abs_le] using And.intro s t)
    simp only [add_smul (q + x), add_smul (j + q + y), add_smul q, add_smul (j + q), defect_twist, dim_twist] at this ⊢
    exact ⟨le_of_add_le_of_nonneg_left this (mul_nonneg (defect_nonneg ..) (dim_nonneg ..)), le_of_add_le_of_nonneg_right this (mul_nonneg (defect_nonneg ..) (dim_nonneg ..))⟩
  choose! ε small le using fun j p => (o.times (N ∘ f)).window (.Iic (T.width + 4) ×ˢ .Icc (-r) r) (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (defect_nonneg ..))
    fun x k => K.times f x.1 (box j p (x.2 + K.tw x.1) (by grind)) fun _ => defect_nonneg ..
  replace le (j p i q) (k : |q| ≤ r) (t) (l : t ≤ T.width + 4) := le j p i (t, q) (by simpa [l, abs_le] using k)
  have ker (j) (l : 0 ≤ j) (p) (k : p ≤ T.width + 2) := Order.le _ (Order.mul _ (by unfold Jets.loss; positivity : (0 : ℝ) ≤ Jets.loss (Fin ((S.prod T).width + 1)) K.c) (Order.mul _ zero_le_two (small j l))) fun i =>
    dim_ker_toTerm (G i) (p := p) (K.link (f i)).split fun t m q h => le j l i q h t (by grind)
  refine ⟨fun j l => ?_, fun j l => ⟨ker j l 0 (by simp), Order.le _ (Order.mul _ (by unfold Jets.loss; positivity : (0 : ℝ) ≤ Jets.loss (Fin ((S.prod T).width + 1)) K.c) (Order.add _ (small j l) (small j l))) fun i =>
    sub_le_iff_le_add'.2 (splits_le (G i) (K.splits (f i)) fun q h => add_le_add (le j l i q h 1 (by simp)) (le j l i q h 0 (by simp)))⟩⟩
  refine Order.le _ (defect_syzygy₂ (fun i => K.cx (f i)) G _ _ (fun p k => ?_) fun p k U => ?_) fun i => (defect_push ..).le
  · have := big p (by simp at k; omega)
    refine Order.le _ (K.times f p (h (K.tw p + m) (by omega) (j + K.tw p + m) (by omega)).2 fun _ => mul_nonneg (defect_nonneg ..) (dim_nonneg ..)) fun i =>
      (defect_pow ..).trans_eq (congrArg _ ((defect_twist ..).trans ((congrArg _ (deg_snd (f i) ..)).trans ((Boxes.defect_right (boxes ..) ..).trans ?_))))
    rw [defect_twist, dim_twist, ← add_smul, ← add_smul]; rfl
  · refine Order.le _ (ker (j + U.card) (by omega) p (by simpa using k)) fun i => (congrArg _ ?_).le
    rw [add_smul, map_add, natCast_zsmul, map_nsmul, ← Finset.sum_const]; rfl

variable [IsHard (lin R)] [AlgClosed R] {w v : ℕ → ℝ} {x : Λ X γ} {y : Λ Y γ} {A : Family X R ℕ} {B : Family Y R ℕ}

omit [IsHard (lin R)] [AlgClosed R] in
theorem mul_dim (s : Steady γ A w) {h : I → ℝ} (k : o h) (p : ∀ i, 0 ≤ h i) {a : ℤ} (l : 0 ≤ a) :
    o.times (fun i => w (f i) * S.volAt (γ.n (f i))) fun i => h i * Class.dim (A (f i)) (a • (axesAt X γ f i).deg) :=
  have ⟨_, C0, s⟩ := s a l
  ⟨_, o.mul C0 k, fun i => (mul_le_mul_of_nonneg_left (s _) (p i)).trans_eq (by ring)⟩

theorem defect_mul (s : Has A w x) {b} (ab : Absorbs γ o b f) {h : I → ℝ} (k : b h) {a : ℤ} (l : 0 ≤ a) :
    o.times (fun i => w (f i) * S.volAt (γ.n (f i))) fun i => defect (A (f i)) (axesAt X γ f i).form (a • (axesAt X γ f i).deg) * h i :=
  ⟨_, ab ((nul_times_abs_iff_tendsto s.pos).1 (Order.le _ (s.regular a l) fun _ => (abs_of_nonneg (defect_nonneg ..)).le))
    (fun i => div_nonneg (div_nonneg (defect_nonneg ..) (s.pos i).le) (γ.volAt_pos S i).le) k, fun i => by
      have := s.pos (f i); have := γ.volAt_pos S (f i); field_simp; exact (mul_comm ..).le⟩

set_option maxHeartbeats 800000 in
variable (I) in
theorem soft {m} (large : Large R X Y K.c K.a m) : (∀ (A : Family X R ℕ) w x, Has (γ := γ) A w x → Steady γ A w →
      Soft γ (fun i => twister (m • (axesAt Y γ id i).deg) ⋙ boxRight (halved R) ((A i).twist (m • (axesAt X γ id i).deg)) ⋙ convolve (K.cx i) (X.snd Y))
        (fun i M _ => (K.product id m A ⟨fun _ => M⟩).spaced i) (fun i => N i * (w i * S.volAt (γ.n i))) I) ∧ ∀ (B : Family Y R ℕ) w x, Has (γ := γ) B w x → Steady γ B w →
      Soft γ (fun i => twister (m • (axesAt X γ id i).deg) ⋙ boxLeft (halved R) ((B i).twist (m • (axesAt Y γ id i).deg)) ⋙ convolve (K.cx i) (X.snd Y))
        (fun i M _ => (K.product id m ⟨fun _ => M⟩ B).spaced i) (fun i => N i * (w i * T.volAt (γ.n i))) I := by
  have reg := K.regular I large
  have l := K.le_of_large large (p := 1) (by omega)
  have k (o : Order I) (f : I → ℕ) (w : ℕ → ℝ) : o.times ((fun i => N i * w i) ∘ f) = (o.times (w <| f ·)).times (N ∘ f) := (o.times_times fun _ => (K.pos _).le).symm
  constructor <;> intro A w x a s f b M sm <;> simp only [k]
  · refine ⟨K.small f (by omega) (A := ⟨(A <| f ·)⟩) fun p hp q hq => Order.le _ (mul_dim f s (sm q hq) (fun _ => dim_nonneg ..) hp) fun _ => (mul_comm ..).le, fun o ab r => ?_⟩
    obtain ⟨r, h⟩ := reg _ f ⟨(A <| f ·)⟩ M fun p hp q hq => ⟨defect_mul f a ab (sm q hq) hp, mul_dim f s (r q hq) (fun _ => defect_nonneg ..) hp⟩
    refine ⟨r, fun B C t => ?_⟩
    choose u v ex le using fun i => seq_convolve (K.cx (f i)) (X.snd Y) (A := boxAt γ m (f i) (A (f i)) (M i)) ((t i).twist.boxRight _)
    exact ⟨u, fun i => ⟨Rep.fromImage _, v i, Subtype.val_injective, fun z => ((ex i).1 z).trans ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩, (ex i).2⟩, fun j p => Order.le _ (h j p).1 (le · _)⟩
  · refine ⟨K.small f (by omega) (B := ⟨(A <| f ·)⟩) fun q hq p hp => mul_dim f s (sm q hq) (fun _ => dim_nonneg ..) hp, fun o ab r => ?_⟩
    obtain ⟨r, h⟩ := reg _ f M ⟨(A <| f ·)⟩ fun q hq p hp => ⟨mul_dim f s (r q hq) (fun _ => defect_nonneg ..) hp, defect_mul f a ab (sm q hq) hp⟩
    refine ⟨r, fun B C t => ?_⟩
    choose u v ex le using fun i => seq_convolve (K.cx (f i)) (X.snd Y) (A := boxAt γ m (f i) (M i) (A (f i))) ((t i).twist.boxLeft _)
    exact ⟨u, fun i => ⟨Rep.fromImage _, v i, Subtype.val_injective, fun z => ((ex i).1 z).trans ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩, (ex i).2⟩, fun j p => Order.le _ (h j p).1 (le · _)⟩

omit [IsHard (lin R)] [AlgClosed R] in
theorem dimH_plain [X.Projective] {g} (h : X.O.Good g) : (X.O.times R R).dimH 0 g = Class.dim (Class.plain X) g := by
  rw [← Rep.Fine.chi (Rep.fine_times (R := R) (M := X.O) R .of_finite h.higher), ← ClassSpace.chi_twist_cl (Rep.isSheaf_times R .of_finite), ← ClassSpace.ord, ClassSpace.ord_O, ClassSpace.chi_twist_one, h.euler]
  simp [Class.dim, realModuleDim_congr (plainPart g ≪≫ₗ (have := Module.Finite.iff_fg.2 (X.fg_deg g); Module.finBasis Qbar _).equivFun)]

theorem exists_class : ∃ (V : ℕ → (X.prod Y).Mod) (k : _), γ.LimCl (fun i => (N i)⁻¹ • ClassSpace.ord R (V i)) k ∧ ∀ i, (X.prod Y).Bundle (V i) ∧ ∃ v, (K.cx i).tail.Presents (V i) v := by
  choose V b v p using fun i => Class.exists_sheaf (K.link i).split
  refine ⟨V, _, Germs.BoundedCl.lim ?_, fun i => ⟨b i, _, p i⟩⟩
  obtain ⟨m, h⟩ := (eventually_forall_ge_atTop.2 ((eventually_all_finset (.Iic (X.prod Y).width)).2 fun p _ =>
    (tendsto_atTop_add_const_right _ (K.tw (p + 1)) tendsto_id).eventually (eventually_good_structureSheaf (X.prod Y) (γ.stages _)))).exists
  obtain ⟨C, C0, hC⟩ := exists_norm_cl_le R (X.prod Y) m
  obtain ⟨D, D0, hD⟩ := exists_dim_plain (X.prod Y) (γ.stages _) ((S.prod T).width + 1 + m + K.tw 1)
  obtain ⟨E, E0, hE⟩ := K.exists_card_complex_le 1
  refine ⟨C * (E * D), .of_forall fun i => ?_⟩
  have c : (X.prod Y).Coherent (X.prod Y).O := .of_finite
  have s := Rep.isSheaf_times (R := R) R c
  have fine (j) (l : m ≤ j) (v) (q) (k : q ≤ (X.prod Y).width) := Rep.fine_times (R := R) R c (h j l q (Finset.mem_Iic.2 k) i v).higher
  have split (n) := ((K.link i).split (n + 1)).tail
  have := K.pos i
  have := γ.volAt_pos (S.prod T) i
  beta_reduce
  grw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), ← mul_one (ClassSpace.ord R _), ← ClassSpace.times_eq_mul (b i), ← ClassSpace.ord_O, ClassSpace.ord, ClassSpace.times_cl (b i) s, ← (syzygy_zero_like_tensor _ (p i)).cl,
    hC _ _ fun v => Rep.fine_twist.2 (fine_syzygy split s fun q l => (fine m le_rfl v q l.le).cast (by rw [zero_add, id, add_smul]; abel!)),
    dimH_syzygy_le split s fun q l => (fine ((S.prod T).width + 1 + m) (by omega) 0 q l).cast (by rw [unit_zero, add_zero, add_smul]; rfl)]
  have k := h ((S.prod T).width + 1 + m) (by omega) 0 (by simp) i 0
  rw [unit_zero, add_zero] at k
  have := ((X.prod Y).O.times R R).dimH_nonneg 0 (((S.prod T).width + 1 + m) • Embedded.prod.unit ((S.prod T).units (γ.n i)) + Link.tw K.c K.a 0 (0 + 1) • (axesAt (X.prod Y) γ id i).deg)
  grw [show (card ((K.cx i).tail.V 0) : ℝ) ≤ _ from hE i, 
    show ((X.prod Y).O.times R R).dimH 0 (((S.prod T).width + 1 + m) • Embedded.prod.unit ((S.prod T).units (γ.n i)) + K.tw 1 • (axesAt (X.prod Y) γ id i).deg) ≤ D * (S.prod T).volAt (γ.n i) from ((congrArg _ (add_smul ..).symm).trans (dimH_plain (R := R) k)).trans_le ((hD i).trans_eq (by simp [Stages.vol, Germs.stages, Blocks.volAt]))]
  apply le_of_eq; field_simp

theorem exists_has {m} (large : Large R X Y K.c K.a m) : ∃ k : Λ (X.prod Y) γ, ∀ (A : Family X R ℕ) (B : Family Y R ℕ) w v x y, Has A w x → Steady γ A w → Has B v y →
    Has (K.product id m A B) ((fun i => N i * (w i * S.volAt (γ.n i))) * v) (Λ.push (X.snd Y) (k * Λ.box (ray X γ m * x) (ray Y γ m * y))) := by
  obtain ⟨V, k, lim, hV⟩ := K.exists_class
  refine ⟨k, fun A B w v x y a sa b => ?_⟩
  have s₀ := K.soft ℕ large
  have s₁ := K.soft (Case R X) large
  have s₂ := K.soft (Case R Y) large
  refine has_image b (s₂.1 A w x a sa) (s₀.1 A w x a sa) inferInstance (fun i => mul_pos (K.pos i) (mul_pos (a.pos i) (γ.volAt_pos S i))) (fun _ => rfl)
    ((Λ.push (X.snd Y)).toLinearMap ∘ₗ .mulLeft ℝ k ∘ₗ (Λ.box (ray X γ m * x)).toLinearMap ∘ₗ .mulLeft ℝ _) fun B v y gb b sb lb _ => ?_
  rw [show _ * v = (fun i => N i * (v i * S.volAt (γ.n i))) * w from funext fun i => by dsimp; ring]
  refine has_image a (s₁.2 B v y b sb) (s₀.2 B v y b sb) inferInstance (fun i => mul_pos (K.pos i) (mul_pos (b.pos i) (γ.volAt_pos S i))) (fun _ => by ring)
    ((Λ.push (X.snd Y)).toLinearMap ∘ₗ .mulLeft ℝ k ∘ₗ (Λ.box.flip (ray Y γ m * y)).toLinearMap ∘ₗ .mulLeft ℝ _) fun A w x ga a _ la small => ?_
  have sA := EventuallyRegularSections.isSheaf (Stages.ample _) (eventually_atTop.2 ⟨0, fun j l i => ga i j l⟩)
  have sB := EventuallyRegularSections.isSheaf (Stages.ample _) (eventually_atTop.2 ⟨0, fun j l i => gb i j l⟩)
  have H (i) (j : ℤ) (l : 0 ≤ j) := good_convolve (A := boxAt γ m i (A i) (B i)) (g := j • (axesAt Y γ id i).deg) (X.snd Y) (ClassSpace.isSheaf_box _ ((sA i).twist _) ((sB i).twist _)) (K.link i).split
    (hV i).2.choose_spec (hV i).1 (T.units_pos (γ.pos i)) fun n p k => by
      have := K.le_of_large large k
      rw [← natCast_zsmul, show e'.unit (T.units (γ.n i)) = (axesAt Y γ id i).deg from rfl, ← add_smul, deg_snd]
      refine good_box _ (S.units_pos (γ.pos i)) (T.units_pos (γ.pos i)) (fun t => Mod.good_twist.2 ?_) fun t => Mod.good_twist.2 ?_
      exacts [by simpa only [add_smul, natCast_zsmul] using! ga i (K.tw p + t + m) (by omega), by simpa only [add_smul, natCast_zsmul] using! gb i (j + n + K.tw p + t + m) (by omega)]
  refine has_of_good (fun i => mul_pos (mul_pos (K.pos i) (mul_pos (b.pos i) (γ.volAt_pos S i))) (a.pos i)) (H · · · |>.1) small
    (((lim.mul ((limCl_ray la m).box (limCl_ray lb m))).push (X.snd Y)).congr fun i => .trans ?_ (congrArg _ (H i 0 le_rfl).2.symm))
  rw [boxAt, ← ClassSpace.box_cl _ ((sA i).twist _) ((sB i).twist _), box_halved, ← ClassSpace.twist_cl, ← ClassSpace.twist_cl]
  simp only [map_smul, smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul, Pi.mul_apply, Blocks.volAt_prod]
  have := γ.volAt_pos T i
  congr 1; field_simp

end Complexes
end GaussianVarieties.Product
