import Gln.GaussianModel.Varieties.Contraction.ApproximateExactness
import Gln.GaussianModel.Varieties.Fibre.Value.FrameIntersection
import Gln.GaussianModel.Varieties.Fibre.FormalJets.Main

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset TensorProduct Local Local.Value
open Jets (rlen)
open scoped Kronecker

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ J J' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] {S : Blocks} [Fintype J] [Fintype J']

instance (𝔣 𝔤 𝔥 : G.Frame) [G.Has 𝔣] [G.Has 𝔤] [G.Has 𝔥] : G.Has (𝔣.mul (𝔤.mul 𝔥)) := ⟨G.mul_mem Has.mem (G.mul_mem Has.mem Has.mem)⟩

theorem Frame.ker_congr {B : G.I → Type} [∀ i, Zero (B i)] {𝔣 𝔤 : G.Frame} {m : 𝔣.Mat B} {n : 𝔤.Mat B} (t : ∀ i (x : G.Ω i), 𝔣.tail x = 𝔤.tail x)
    (h : ∀ i x y, m i (𝔣.head x) (𝔣.head y) = n i (𝔤.head x) (𝔤.head y)) : 𝔣.ker m = 𝔤.ker n := by ext i x y; rw [Frame.ker, Frame.ker, t i x, t i y, h]

theorem sum_pure_eval {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)]
    [∀ i, IsScalarTower A (T i) (P i)] {𝔣 : G.Frame} [G.Has 𝔣] {𝒯 : Bounds A T} {E : ∀ i, Submodule A (P i)} (h : IsPiece 𝔣 𝒯 fun i => (E i : Set (P i))) (c : Fibre.Coords J 𝔣.w E) :
    ∃ v : J → Vec P 𝔣 𝒯, (∀ j, (v j).1 = c.vec j) ∧ ∀ (Q : G.Value Λ), ∀ s ∈ Q.part 𝔣 𝒯 (E ·), ∑ j, Q.pure (v j) (Q.eval (c.cov j) s) = s := by
  obtain ⟨_, b, -⟩ := h
  choose v e using fun j => show ∃ v : Vec P 𝔣 𝒯, v.1 = c.vec j from ⟨b.vector fun i k u => b.cov i k (c.vec j i u), funext₂ fun i u => b.sum i _ (c.mem j i u)⟩
  refine ⟨v, e, fun Q s m => Tens.ext fun l => ?_⟩
  simp only [map_sum, eval_pure, e]
  exact eval_rel m _ _ l (.of_forall fun i u p m => by simpa [pair, mul_comm] using congrArg (l i u) (c.sum i p m))

theorem Local.Mod.eval_smul_shift {B T P : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    [∀ i, Module (T i) (P i)] [∀ i, IsScalarTower A (T i) (P i)] {𝓑 : Bounds A B} {𝒯 : Bounds A T} (M : G.Mod Λ 𝓑) {x} (h : (𝓑.tens 𝒯).Has x) {𝔣 : G.Frame} [G.Has 𝔣]
    (𝔤 : G.Frame) [G.Has 𝔤] (l : Cov P 𝔣) (v n q) : M.eval l ((M.tens P 𝔣 𝒯).smul x (M.pure v (M.op (𝔣.shift (G.mat 𝔤 n)) q))) =
      M.act ((𝔣.mul 𝔤).ker fun i p q => coef (l i p.1) (v.1 i q.1) (x i) * algebraMap A _ (n i p.2 q.2)) q := by
  obtain ⟨_, ⟨H, H', a, a', le⟩, mem⟩ := h
  let f : 𝔣.Mat B := fun i => .of fun p q => coef (l i p) (v.1 i q) (x i)
  have ef : Entries (𝔣 := 𝔣.mul 𝔤) H fun i => f i ⊗ₖ 1 := fun i p q => by
    by_cases k : p.2 = q.2 <;> simp [k, f, Matrix.one_apply, coef_mem _ _ (le i (mem i))]
  refine (M.eval_act (Bounds.adm_tens a a') (.diagonal fun i => le i (mem i)) ..).trans ((congrArg (M.act · _) (Frame.ker_kronecker 𝔣 𝔤 f).symm).trans ?_)
  rw [← mul_one (𝔣.shift _), ← (G.mat 𝔣).map_one, ← G.mat_kronecker, ← M.act_scalar, ← End.mul_apply, ← M.act_mul a 𝓑.one ef (.scalar _)]
  exact congrArg (fun m => M.act ((𝔣.mul 𝔤).ker m) q) (funext₃ fun _ _ _ => by simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite (algebraMap A _), f])

theorem Based.finrank_eq {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)]
    {𝔣 : G.Frame} {𝒯 : Bounds A T} {E : ∀ i, Submodule A (P i)} {β} (b : Based 𝔣 𝒯 (fun i => (E i : Set (P i))) β) (i) : finrank A (E i) = Fintype.card (β i) :=
  (LinearEquiv.finrank_eq (⟨.pi fun k => b.cov i k ∘ₗ (E i).subtype, fun c => ∑ k, c k • ⟨_, b.mem i k⟩, fun x => Subtype.ext (by simpa using b.sum i x x.2),
    fun c => by ext; simp [b.dual]⟩ : E i ≃ₗ[A] β i → A)).trans (finrank_pi A)

theorem IsPiece.coords {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)]
    {𝔣 : G.Frame} {𝒯 : Bounds A T} {E : ∀ i, Submodule A (P i)} : (IsPiece 𝔣 𝒯 fun i => (E i : Set (P i))) → ∃ n, Nonempty (Fibre.Coords (Fin n) 𝔣.w E)
  | ⟨_, b, _, l⟩ => ⟨_, Fibre.exists_coords b.vec b.cov b.mem b.sum l⟩

variable {X : Variety A} [e : Embedded X S] [base : Jets.Base X]

namespace Ord
variable {E : Ord X} {s u : S.ι → ℕ} {a n : ℕ} {b : ℤ}

variable (E u b) in
def Splits : Prop := ∃ (F : Submodule A (Word X u E.word → X.A)) (π : End A _), E.deg u b = F ∧ LinearMap.IsProj F π

theorem splits_of (sat : ∀ f, ∀ r ≠ (0 : A), r • f ∈ Submodule.span A (E.deg u b) → f ∈ E.deg u b) : E.Splits u b := by
  have := base.flat
  let V := Word X u E.word → X.deg (b • e.unit u)
  let i : V →ₗ[A] _ := (Submodule.subtype _).compLeft _
  let p : _ →ₗ[A] V := ((X.O.proj _).codRestrict _ (X.O.proj_mem _)).compLeft _
  let F := (Submodule.span A (E.deg u b)).comap i
  have : IsTorsionFree A (V ⧸ F) := .of_smul_eq_zero fun r => F.mkQ_surjective.forall.2 fun f z => or_iff_not_imp_left.2 fun n =>
    (Submodule.Quotient.mk_eq_zero F).2 (Submodule.subset_span (sat _ r n ((Submodule.Quotient.mk_eq_zero F).1 z)))
  obtain ⟨t, q⟩ := F.mkQ.exists_rightInverse_of_surjective F.range_mkQ
  have eq : E.deg u b = Submodule.span A (E.deg u b) := Submodule.subset_span.antisymm fun f m => sat f 1 one_ne_zero (by rwa [one_smul])
  refine ⟨_, i ∘ₗ (.id - t ∘ₗ F.mkQ) ∘ₗ p, eq, fun f => (Submodule.Quotient.eq F).1 (LinearMap.congr_fun q _).symm, fun f m => ?_⟩
  have k : i (p f) = f := funext fun j => X.O.proj_of_mem ((eq.ge m).2 j)
  change i (p f - t (F.mkQ (p f))) = f
  rw [show F.mkQ (p f) = 0 from (Submodule.Quotient.mk_eq_zero F).2 (Submodule.mem_comap.2 (k.symm ▸ m)), map_zero, sub_zero, k]

end Ord

namespace Layout
variable (L : Layout S G) (X) (w : List ℕ)

abbrev ambient (b : ℤ) (i : G.I) : Submodule A (Word X (L.u i) w → X.A) := .pi .univ fun _ => L.whole X b i

variable {L X w} in
abbrev both (k : Cov (fun i => Word X (L.u i) w → A) (L.power w)) (l : Cov (fun _ => X.A) L.frame) : Cov (fun i => Word X (L.u i) w → X.A) (L.frame.mul (L.power w)) :=
  fun i u => k i u.2 ∘ₗ (l i u.1).compLeft _

theorem card_power (i) : Fintype.card ((L.power w).w i) = S.vol (L.u i ·) ^ w.length := by
  induction w with
  | nil => exact Nat.cast_one
  | cons _ w h => rw [List.length_cons, pow_succ', ← h, ← L.card]; exact mod_cast Fintype.card_prod ..

theorem exists_word : ∃ n, Nonempty (Fibre.Coords (Fin n) (L.power w).w fun i => (⊤ : Submodule A (Word X (L.u i) w → A))) :=
  have ⟨C, _, l⟩ := Fibre.exists_card_word X w
  ⟨_, Fibre.exists_coords (C := C) (fun _ j => Pi.single j 1) (fun _ => .proj) (by simp) (fun _ _ _ => by ext; simp [Pi.single_apply]) fun i => L.card_power w i ▸ l _ (L.pos i)⟩

variable {L X w} in
def times {H : G.I → Submodule A X.A} (c : Fibre.Coords J L.frame.w H) (d : Fibre.Coords J' (L.power w).w fun i => (⊤ : Submodule A (Word X (L.u i) w → A))) :
    Fibre.Coords (J × J') (L.frame.mul (L.power w)).w fun i => Submodule.pi .univ fun _ : Word X (L.u i) w => H i where
  vec j i u x := d.vec j.2 i u.2 x • c.vec j.1 i u.1
  cov j i u := d.cov j.2 i u.2 ∘ₗ (c.cov j.1 i u.1).compLeft _
  mem _ _ _ _ _ := Submodule.smul_mem _ _ (c.mem ..)
  sum i f m := funext fun x => by
    rw [← c.sum i _ (m x trivial)]; simp only [Finset.sum_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_comm.trans (sum_congr rfl fun u _ => .trans ?_ (congrArg (· x • c.vec j i u) (d.sum i (c.cov j i u ∘ f) trivial)))
    simp only [Finset.sum_apply, sum_smul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_smul ..

variable {X} in
theorem isPiece_ord {E : Ord X} {b : ℕ} (h : ∀ i, E.Splits (L.u i) b) : IsPiece (L.frame.mul (L.power E.word)) (e.bounds L.u) fun i => E.deg (L.u i) b := by
  choose F π eq pr using h
  have := base.flat
  have le i f (m : f ∈ F i) := ((eq i).ge m).2
  have fin i : Module.Finite A (F i) := .of_fg ((Submodule.fg_pi fun _ => X.fg_deg _).of_le fun f m j _ => le i f m j)
  obtain ⟨C, l⟩ := Fibre.exists_finrank_le E b
  obtain ⟨n, ⟨d⟩⟩ := L.exists_word X E.word
  simp only [eq]
  refine ⟨fun i => .of (Fin (finrank A (F i))), .of (fun _ => finBasis ..) (pr · |>.codRestrict) (by simp) fun K a => ?_, C, fun i => ?_⟩
  · obtain ⟨J, _, v, h⟩ := L.small X (Bounds.mul _ a (L.adm_whole X b)) fun _ => subset_rfl
    refine ⟨J × Fin n, inferInstance, fun i j x => d.vec j.1.2 i j.2.2 x • v i (j.1.1, j.2.1), fun i _ ⟨t, m, k, q⟩ => ?_⟩
    choose c hc using fun x => (Submodule.mem_span_range_iff_exists_fun A).1 (h i (Submodule.mul_mem_mul m (le i _ (finBasis A (F i) k).2 x)))
    refine Set.mem_of_eq_of_mem (y := ∑ j, ∑ r, ∑ u, d.cov r i u (c · j) • fun x => d.vec r i u x • v i j) (q ▸ funext fun x => (hc x).symm.trans ?_)
      (sum_mem fun j _ => sum_mem fun r _ => sum_mem fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨((j.1, r), j.2, u), rfl⟩))
    rw [Finset.sum_apply]; exact sum_congr rfl fun j _ => by simpa [sum_smul, mul_smul] using congrArg (· x • v i j) (d.sum i (c · j) trivial).symm
  · have := l _ (L.pos i)
    rw [eq, Submodule.span_eq] at this; exact (Fintype.card_fin _).symm ▸ this.trans_eq (congrArg _ (L.card_power (0 :: E.word) i).symm)

abbrev _root_.GaussianVarieties.Contract.Ord.free : Ord X := ⟨w, fun _ => .univ⟩

theorem deg_free (u b) : (Ord.free X w).deg u b = Submodule.pi .univ fun _ : Word X u w => X.deg (b • e.unit u) := by ext; simp [Ord.deg]

theorem isPiece_free (b : ℕ) : IsPiece (L.frame.mul (L.power w)) (e.bounds L.u) fun i => SetLike.coe (L.ambient X w b i) := by
  simpa only [deg_free] using L.isPiece_ord (E := .free X w) (b := b) fun i => ⟨_, (X.O.proj _).compLeft _, deg_free .., fun _ _ _ => X.O.proj_mem ..,
    fun _ m => funext fun j => X.O.proj_of_mem (m j trivial)⟩

theorem isPiece_whole (b : ℤ) : IsPiece L.frame (e.bounds L.u) fun i => (L.whole X b i : Set X.A) := by simpa only [degree_int] using L.isPiece X b

variable {X w} in
theorem mem_sub_of_slices {Q : G.Value Λ} {N} (st : Q.Stable N) {b : ℕ} {t}
    (m : t ∈ Q.part (L.frame.mul (L.power w)) (e.bounds L.u) fun i => SetLike.coe (L.ambient X w b i))
    (h : ∀ (k : Cov (fun i => Word X (L.u i) w → A) (L.power w)) (l : Cov (fun _ => X.A) L.frame), Q.eval (both k l) t ∈ N) : t ∈ Q.sub _ _ _ N := by
  obtain ⟨_, ⟨d⟩⟩ := L.exists_word X w
  obtain ⟨_, ⟨c⟩⟩ := (L.isPiece_whole X b).coords
  obtain ⟨V, -, sum⟩ := sum_pure_eval (Λ := Λ) (L.isPiece_free X w b) (times c d)
  exact sum Q t m ▸ sum_mem fun j _ => (pure_mem (E := fun _ => .univ) st (h _ _) (by simp)).1

variable {X} in
theorem meet_map [BigLength Λ] {α : Type} [Fintype α] {Q : G.Value Λ} {N : Submodule Λ (α → L.sec X Q)} {b : ℕ} (le : ∀ s ∈ N, ∀ a, s a ∈ Q.part _ _ (Fibre.forms L X b ·)) {E : Ord X}
    {F : ∀ i, Submodule A (Word X (L.u i) E.word → X.A)} (eq : ∀ i, E.deg (L.u i) b = F i) (split : ∀ i, ∃ π : End A _, LinearMap.IsProj (F i) π) : L.meet X Q N b E =
      rlen Λ ↥(Submodule.pi .univ (fun _ => (Fibre.action Q (L.frame.mul (L.power E.word))).span F) ⊓ Fibre.sliced L X Q (L.power E.word) (N.map ((Fibre.evals L X Q).compLeft α))) := by
  rw [← Fibre.meet_eq L X Q _ eq split, Submodule.comap_map_eq_of_injective (Fibre.evals_injective L X Q).comp_left]
  rintro _ ⟨s, m, rfl⟩ a; exact (Fibre.map_top ..).le ⟨s a, ⟨mem_sub.2 fun _ => trivial, le s m a⟩, rfl⟩

omit base in
theorem whole_neg [Nonempty S.ι] {n i f} (m : f ∈ L.whole X n i) (l : n < 0) : f = 0 := by
  have k := Classical.arbitrary S.ι
  rw [whole, Embedded.unit, ← map_zsmul, e.deg_eq] at m
  obtain ⟨f, m, rfl⟩ := m
  rw [show f = 0 from MvPolynomial.ext _ _ fun p => by_contra fun n => (congrFun (m n) k).not_gt (.trans_le (b := 0) ?_ ?_), map_zero]
  · exact mul_neg_of_neg_of_pos l (Int.natCast_pos.2 (L.pos i k))
  · simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]; positivity

variable {X} [Nonempty S.ι] {E : Ord X} {s : S.ι → ℕ} {a : ℕ} (r : E.Regular s a) (un : ∀ i, ∃ n > 0, L.u i = n • s)

omit [Nonempty S.ι] in
include r un in
theorem splits {b : ℤ} (l : a ≤ b) (i) : E.Splits (L.u i) b := have ⟨n, p, q⟩ := un i; q ▸ Ord.splits_of (r n p b l).1

abbrev plain : L.Plain X where
  P i := Word X (L.u i) E.word → X.A
  frame := L.frame.mul (L.power E.word)
  deg b i := if a ≤ b then E.deg (L.u i) b else {0}
  mem b n i x m f k := by
    have z (b : ℤ) : 0 ∈ if a ≤ b then E.deg (L.u i) b else {0} := by split; (obtain ⟨F, -, q, -⟩ := L.splits r un ‹_› i; exact q.ge F.zero_mem); rfl
    obtain p | p := lt_or_ge n 0; · rw [L.whole_neg X m p, zero_smul]; apply z
    split at k; swap; · rw [k, smul_zero]; apply z
    lift n to ℕ using p
    rw [if_pos (by omega)]
    refine ⟨?_, fun j => X.mul_mem m (k.2 j) (by module)⟩
    obtain ⟨t, p, q⟩ := un i
    rw [whole, natCast_zsmul] at m; revert f; rw [q] at m ⊢; exact (r t p b ‹_›).2.1 n x m

theorem plain_deg {b : ℤ} (l : a ≤ b) : (L.plain r un).deg b = fun i => E.deg (L.u i) b := funext fun _ => if_pos l

theorem isPiece_plain {b : ℤ} (l : a ≤ b) : IsPiece (L.plain r un).frame (e.bounds L.u) ((L.plain r un).deg b) ∧
    ∀ i, ↑(Submodule.span A ((L.plain r un).deg b i)) ⊆ (L.plain r un).deg b i := by
  lift b to ℕ using by omega
  rw [L.plain_deg r un l]
  exact ⟨L.isPiece_ord (L.splits r un l), fun i => have ⟨F, _, q, _⟩ := L.splits r un l i; by simp [q]⟩

set_option maxHeartbeats 400000 in
theorem regular_plain {b : ℤ} (l : a ≤ b) : ∀ᶠ H in .atTop, (L.plain r un).Regular H b := by
  have := base.flat
  have pc {b : ℤ} (l : a ≤ b) : IsPiece (L.frame.mul (L.power E.word)) (e.bounds L.u) fun i => E.deg (L.u i) b := by
    lift b to ℕ using (by omega); exact L.isPiece_ord (L.splits r un l)
  obtain ⟨β, B, C, le⟩ := L.plain_deg r un l ▸ pc l
  filter_upwards [Filter.eventually_ge_atTop C] with H big
  refine ⟨⟨β, B, fun i => by grw [le, big]⟩, fun i => Nat.cast_pos.1 ((pow_pos (Fibre.vol_pos (L.pos i)) _).trans_eq (L.card_power (0 :: E.word) i).symm), fun Q N st => ?_⟩
  have up (n : ℕ) : a ≤ b + n := by omega
  choose F _ eq _ using fun U : Finset (Fin (S.width + 1)) => L.splits r un (up #U)
  have mem U := (L.plain r un).mem (b + #(U : Finset (Fin (S.width + 1)))) 1
  simp only [up, if_true, eq]
  refine exists_kos_eq (P := fun i => Word X (L.u i) E.word → X.A) (T := X.A) (𝔣 := L.frame.mul (L.power E.word)) (𝒯 := e.bounds L.u) (Q := Q) (N := N)
    (E := F) (x := fun i => (e.axes (L.u i)).val) (fun U => by simpa only [eq] using pc (up #U)) (L.has_axis' X) (fun i U j m f k => ?_) (fun i => ?_) st
  · have := mem (U.erase j) i _ (L.axis_mem X j i) f
    rw [add_assoc, ← Nat.cast_succ, Nat.succ_eq_add_one, card_erase_add_one m, L.plain_deg r un (up _), L.plain_deg r un (up _)] at this
    exact (eq ..).le (this ((eq ..).ge k))
  · obtain ⟨t, p, q⟩ := un i
    simp only [← SetLike.mem_coe, ← eq]; rw [q]; exact (r t p b l).2.2

omit [Nonempty S.ι] in
theorem exists_slice {B : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] {𝓑 : Bounds A B} (M : G.Mod Λ 𝓑) {x} (h : (𝓑.tens (e.bounds L.u)).Has x) {b : ℕ} {t}
    (m : t ∈ M.part (L.frame.mul (L.power w)) (e.bounds L.u) fun i => SetLike.coe (L.ambient X w b i))
    (k : Cov (fun i => Word X (L.u i) w → A) (L.power w)) : ∃ y, ∀ l, M.eval l y = M.eval (both k l) t ∧
      M.eval l ((M.tens (fun _ => X.A) L.frame (e.bounds L.u)).smul x y) = M.eval (both k l) ((M.tens _ _ _).smul x t) := by
  obtain ⟨_, ⟨d⟩⟩ := L.exists_word X w
  obtain ⟨_, ⟨c⟩⟩ := (L.isPiece_whole X b).coords
  obtain ⟨v, hv, -⟩ := sum_pure_eval (Λ := Λ) (L.isPiece_whole X b) c
  obtain ⟨V, hV, sum⟩ := sum_pure_eval (Λ := Λ) (L.isPiece_free X w b) (times c d)
  let y := ∑ j, M.pure (v j.1) (M.op (L.frame.shift (G.mat _ (pair k (d.vec j.2)))) (M.eval ((times c d).cov j) t))
  suffices ∀ x, (𝓑.tens (e.bounds L.u)).Has x → ∀ l, M.eval l ((M.tens (fun _ => X.A) L.frame _).smul x y) =
    M.eval (both k l) ((M.tens _ _ _).smul x t) from
    ⟨y, fun l => ⟨by simpa only [Mod.smul_one] using! this 1 Bounds.has_one l, this x h l⟩⟩
  intro x has l
  have ⟨_, a, mem⟩ := has
  conv_rhs => rw [← sum M.toValue t m]
  refine ((congrArg _ (map_sum ..)).trans (map_sum ..)).trans ((sum_congr rfl fun j _ => ?_).trans ((congrArg _ (map_sum ..)).trans (map_sum ..)).symm)
  refine (M.eval_smul_shift has (L.power w) ..).trans (.trans ?_ (M.eval_act a (.diagonal mem) ..).symm)
  refine congrArg (M.act · _) (Frame.ker_congr (fun _ _ => rfl) fun i p q => ?_)
  change coef _ _ (x i) * _ = coef _ ((V j).1 i _) (x i)
  induction x i with
  | add _ _ a b => rw [map_add, map_add, add_mul, a, b]
  | tmul y z =>
    rw [← Algebra.commutes, ← Algebra.smul_def, coef_tmul, coef_tmul, smul_smul, mul_comm, hV, hv]
    exact congrArg (· • y) (((k i _).map_smul ..).symm.trans (congrArg (k i _) (funext fun _ => by simp [times, mul_comm])))

variable [BigLength Λ] {tw : ℕ → ℤ} {c : ℕ} {C : ℕ → ℝ} {L} (K : L.Kernel X tw c C) {M : G.Mod Λ (L.integral X)} {N : ℤ → Submodule Λ M} {z : G.O}

variable (M N) in
def Kernel.pairing (a : ℤ) (d : ℕ) : Ord X → ℝ := L.meet X (K.value M) (.pi .univ fun _ : Unit => K.smooth M N a (d - tw 1)) d

theorem Kernel.pairing_eq (h : L.Sheaf X z M N) {g b : ℤ} {d : ℕ} (q : b + tw 1 = d) (l : a ≤ d) (l' : a ≤ b + tw 0) :
    K.pairing M N g d E = rlen Λ ↥(K.terms M (L.plain r un) N 1 g b ⊓ (K.step M _ 0).ker) := by
  choose F π eq pr using L.splits r un (Nat.cast_le.2 l)
  have pc : IsPiece (L.frame.mul (L.power E.word)) (e.bounds L.u) fun i => SetLike.coe (F i) := by simpa only [eq] using L.isPiece_ord (L.splits r un (Nat.cast_le.2 l))
  obtain ⟨_, ⟨c⟩⟩ := pc.coords
  obtain ⟨v, hv, sum⟩ := sum_pure_eval (Λ := Λ) pc c
  have free {b : ℕ} {t} (m : t ∈ (K.half M).part (L.frame.mul (L.power E.word)) (e.bounds L.u) fun i => E.deg (L.u i) b) :
      t ∈ (K.half M).part _ _ fun i => SetLike.coe (L.ambient X E.word b i) :=
    mem_part.2 fun l z => mem_part.1 m l fun i u f k => z i u f fun j _ => k.2 j
  have T : K.terms M (L.plain r un) N 1 g b = (K.half M).sub _ _ _ (K.piece M (N (g + tw 1)) 1) ⊓ (K.half M).part _ _ fun i => E.deg (L.u i) d := by
    rw [← L.plain_deg r un (Nat.cast_le.2 l), ← q]; rfl
  have top : K.smooth M N g (d - tw 1) = L.top X (K.value M) (K.part M (N (g + tw 1)) 1) d ⊓ (K.δ M 0).ker := by rw [Kernel.smooth, sub_add_cancel]; rfl
  rw [pairing, top, L.meet_map (fun _ m a => (m a trivial).1.2) eq fun i => ⟨_, pr i⟩]
  refine .trans (relLength_eq (le_antisymm ?_ ?_)) (realLength_map (M := K.prod M (L.plain r un)) (.pi fun _ : Unit => .pi (K.half M).eval)
    fun _ _ k => Tens.ext (congrFun₂ k ()))
  · rintro x ⟨m, sl⟩
    choose y my ey using fun k => (Submodule.mem_iInf _).1 sl k
    obtain ⟨t, mt, et⟩ : ∃ t ∈ (K.half M).part _ (e.bounds L.u) fun i => E.deg (L.u i) d, ((K.half M).eval · t) = x () :=
      ⟨∑ j, (K.half M).pure (v j) (x () (c.cov j)), sum_mem fun j _ => (pure_mem (N := ⊤) (fun _ _ => id) trivial fun i u => Submodule.subset_span ((eq i).ge (hv j ▸ c.mem j i u))).2,
        .trans (funext fun l => by rw [map_sum, Finset.sum_apply]; exact sum_congr rfl fun j _ => (eval_pure (K.half M).toValue l (v j) _).trans (by rw [hv]; rfl))
          (Fibre.Action.expand (Fibre.action (K.value M) _) c (m () trivial) :)⟩
    replace ey k l : (K.half M).eval l (y k ()) = (K.half M).eval (both k l) t := (congrFun₂ (ey k) () l).trans (congrFun et _).symm
    have mem := T.ge ⟨L.mem_sub_of_slices ((h.fine _).whole.sub.inf whole_part).stable (free mt) fun k l => ey k l ▸ mem_sub.1 (my k () trivial).1.1 l, mt⟩
    obtain ⟨n, k⟩ := Int.eq_ofNat_of_zero_le (a.cast_nonneg.trans l')
    have := (K.step_mem M (L.plain r un) h.maps 0 g b t mem).2
    rw [L.plain_deg r un l', k] at this
    refine ⟨t, ⟨mem, Tens.ext fun l => (mem_sub.1 (L.mem_sub_of_slices whole_bot.stable (free this) fun k l => ?_) l).trans (map_zero _).symm⟩, funext fun _ => et⟩
    obtain ⟨u, hu⟩ := L.exists_slice _ (K.half M) (K.has_diff 0) (free mt) k
    obtain rfl : u = y k () := Tens.ext fun l => (hu l).1.trans (ey k l).symm
    exact (hu l).2.symm.trans ((congrArg _ (my k () trivial).2).trans (map_zero _))
  rintro _ ⟨t, ⟨m, z⟩, rfl⟩
  replace m := T.le m
  refine ⟨fun _ _ => ?_, (Submodule.mem_iInf _).2 fun k => ?_⟩
  · refine Set.mem_of_eq_of_mem (funext fun l => ?_) (sum_mem fun j (_ : j ∈ univ) => (Fibre.action (K.value M) _).pure_mem (c.mem j) ((K.half M).eval (c.cov j) t))
    refine (congrArg ((K.half M).eval l) (sum _ t (by simp only [← eq]; exact m.2)).symm).trans ?_
    rw [map_sum, Finset.sum_apply]; exact sum_congr rfl fun j _ => by rw [eval_pure, hv]; rfl
  obtain ⟨y, hy⟩ := L.exists_slice _ (K.half M) (K.has_diff 0) (free m.2) k
  refine ⟨fun _ => y, fun _ _ => ⟨⟨mem_sub.2 fun l => Set.mem_of_eq_of_mem (hy l).1 (mem_sub.1 m.1 _), mem_part.2 fun l z => (hy l).1.trans (mem_part.1 m.2 _ fun i u f n => ?_)⟩,
    Tens.ext fun l => (hy l).2.trans ((congrArg _ z).trans ((map_zero _).trans (map_zero _).symm))⟩, funext₂ fun _ l => (hy l).1⟩
  exact (congrArg (k i u.2) (funext fun j => z i u.1 _ ((congrArg X.deg (L.degree_int X d i)).ge (n.2 j)))).trans (map_zero _)

end Layout
end GaussianVarieties.Contract
