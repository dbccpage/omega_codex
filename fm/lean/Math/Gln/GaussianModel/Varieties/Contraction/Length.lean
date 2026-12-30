import Gln.GaussianModel.Varieties.Contraction.ModuleTensorAction
import Gln.GaussianModel.Varieties.Contraction.Defect

noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset
open Jets (rlen Idx kos kos_apply)
open Fintype (card)
set_option linter.unusedSectionVars false

variable {A Λ J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {G : Local A} [Ring Λ] [Fintype J]
  {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)]
  [∀ i, IsScalarTower A (T i) (P i)] (𝔣 : G.Frame) (𝒯 : Bounds A T) (E : ∀ i, Set (P i))

structure Based (β : G.I → Idx) where
  vec (i) : β i → P i
  cov (i) : β i → Dual A (P i)
  mem (i k) : vec i k ∈ E i
  dual (i k l) : cov i k (vec i l) = if k = l then 1 else 0
  sum (i) : ∀ p ∈ E i, ∑ k, cov i k p • vec i k = p
  small (K) : 𝒯.Adm K → Small 𝔣 fun i => {p | ∃ t ∈ K i, ∃ k, t • vec i k = p}

variable {𝔣 𝒯 E} [G.Has 𝔣]

namespace Local.Value
variable (Q Q' : G.Value Λ)

def Linear (f : Q →ₗ[Λ] Q') : Prop := ∀ x q, f (Q.op x q) = Q'.op x (f q)

structure Fine [BigLength Λ] (z : G.O) (N : Submodule Λ Q) : Prop where
  whole : Q.Whole N
  kill : ∀ q ∈ N, Q.op z q = 0
  fin : FinLen Λ N

variable {Q Q'} {f : Q →ₗ[Λ] Q'} {N : Submodule Λ Q} {N' : Submodule Λ Q'} {s : Q.Tens P 𝔣 𝒯}

theorem Linear.hom (h : Q.Linear Q' f) : Q.Hom Q' f := fun _ => h _
theorem Linear.tens (h : Q.Linear Q' f) : (Q.tens P 𝔣 𝒯).Linear (Q'.tens P 𝔣 𝒯) (Q.map P 𝔣 𝒯 Q' f) := fun x s => Tens.ext fun l => by simp [h.hom.eval, h _]
theorem Whole.sub (h : Q.Whole N) : (Q.tens P 𝔣 𝒯).Whole (Q.sub P 𝔣 𝒯 N) := fun x s m => mem_sub.2 fun l => by simpa using h _ _ (mem_sub.1 m l)
theorem whole_part : (Q.tens P 𝔣 𝒯).Whole (Q.part 𝔣 𝒯 E) := fun x s m => mem_part.2 fun l z => by simp [mem_part.1 m l z]
theorem Whole.inf {N'} (h : Q.Whole N) (k : Q.Whole N') : Q.Whole (N ⊓ N') := fun x q m => ⟨h x q m.1, k x q m.2⟩
theorem whole_bot : Q.Whole ⊥ := by simp [Whole]

variable (s) in
def evalHom : Cov P 𝔣 →+ Q := .mk' (Q.eval · s) fun l l' => by
  induction s using Tens.induction with
  | pure v q => simp only [eval_pure, ← LinearMap.add_apply, ← map_add]; rfl
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]; abel

theorem eval_mat (m : 𝔣.Mat fun _ => A) (l : Cov P 𝔣) : Q.op (G.mat 𝔣 m) (Q.eval l s) = Q.eval (fun i u => ∑ x, m i u x • l i x) s := by
  induction s using Tens.induction with
  | pure v q => simp only [eval_pure, ← End.mul_apply, ← map_mul]; congr 3; ext; simp [pair, Matrix.mul_apply]
  | _ => simp only [map_add, map_zero, *]

theorem eval_rel (h : s ∈ Q.part 𝔣 𝒯 E) (m : J → 𝔣.Mat fun _ => A) (l : J → Cov P 𝔣) (l' : Cov P 𝔣)
    (e : ∀ᶠ i in G.filter, ∀ u, ∀ p ∈ E i, ∑ j, ∑ x, m j i u x * l j i x p = l' i u p) : ∑ j, Q.op (G.mat 𝔣 (m j)) (Q.eval (l j) s) = Q.eval l' s := by
  classical
  simp only [eval_mat]
  refine (map_sum (evalHom s) ..).symm.trans (sub_eq_zero.1 ((map_sub (evalHom s) ..).symm.trans ?_))
  generalize q : (_ - _ : Cov P 𝔣) = k
  refine (eval_congr (l' := fun i => if ∀ u, ∀ p ∈ E i, k i u p = 0 then k i else 0) (e.mono fun i e => (if_pos ?_).symm) s).trans (mem_part.1 h _ fun i => ?_)
  · simpa [← q, sub_eq_zero] using e
  · split; assumption; simp

theorem pure_mem {v : Vec P 𝔣 𝒯} {q} (h : Q.Stable N) (m : q ∈ N) (k : ∀ i u, v.1 i u ∈ Submodule.span A (E i)) : Q.pure v q ∈ Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E :=
  ⟨mem_sub.2 fun l => by simpa using h.mat 𝔣 _ m, mem_part.2 fun l z => by
    simp [show pair l v.1 = 0 from funext₃ fun i u x => Submodule.span_le (p := (l i u).ker) |>.2 (z i u) (k i x)]⟩

end Local.Value

namespace Based
open Local.Value
variable {β : G.I → Idx} (b : Based 𝔣 𝒯 E β) {Q : G.Value Λ} {N : Submodule Λ Q} {K : Type} [Fintype K]

def vector (m : ∀ i, β i → 𝔣.w i → A) : Vec P 𝔣 𝒯 := ⟨fun i u => ∑ k, m i k u • b.vec i k, fun K a => by
  obtain ⟨J, _, v, h⟩ := b.small K a
  refine ⟨J, ‹_›, v, ?_⟩
  rintro i _ ⟨t, n, u, rfl⟩
  simpa only [SetLike.mem_coe, smul_sum, smul_comm t] using sum_mem fun k _ => Submodule.smul_mem _ _ (h i ⟨t, n, k, rfl⟩)⟩

theorem exists_retract (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    ∃ m : Matrix α β A, (card α ≤ card β → m * m.transpose = 1) ∧ (card β ≤ card α → m.transpose * m = 1) := by
  have k {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (l : card α ≤ card β) (x y : α) :
      ∑ z : β, (if (Fintype.equivFin α x).1 = Fintype.equivFin β z then 1 else 0 : A) * (if (Fintype.equivFin α y).1 = Fintype.equivFin β z then 1 else 0) = if x = y then 1 else 0 := by
    rw [← (Fintype.equivFin β).symm.sum_comp, sum_eq_single ((Fintype.equivFin α y).castLE l)] <;> simp [Fin.val_inj, Fin.ext_iff (n := card β)]; omega
  exact ⟨.of fun x z => if (Fintype.equivFin α x).1 = Fintype.equivFin β z then 1 else 0, fun l => Matrix.ext (k l), fun l => Matrix.ext fun x y => by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, eq_comm (a := (Fintype.equivFin α _).1)] using k l x y⟩

include b in
variable (J K) in
theorem exists_retracts : ∃ (v : K → J → Vec P 𝔣 𝒯) (l : K → J → Cov P 𝔣), (∀ a j i u, (v a j).1 i u ∈ Submodule.span A (E i)) ∧ ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ),
    ((∀ᶠ i in G.filter, card K * card (β i) ≤ card J * card (𝔣.w i)) →
      ∀ s : K → Q.Tens P 𝔣 𝒯, (∀ a, s a ∈ Q.part 𝔣 𝒯 E) → ∀ a, ∑ j, Q.pure (v a j) (∑ c, Q.eval (l c j) (s c)) = s a) ∧
    ((∀ᶠ i in G.filter, card J * card (𝔣.w i) ≤ card K * card (β i)) → ∀ (q : J → Q) j, ∑ a, Q.eval (l a j) (∑ k, Q.pure (v a k) (q k)) = q j) := by
  classical
  choose m left right using fun i => exists_retract (A := A) (K × β i) (J × 𝔣.w i)
  simp only [Fintype.card_prod, ← Matrix.ext_iff, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, Matrix.one_apply] at left right
  refine ⟨fun a j => b.vector fun i k u => m i (a, k) (j, u), fun a j i u => ∑ k, m i (a, k) (j, u) • b.cov i k,
    fun _ _ i _ => sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (b.mem i k)), fun Q => ⟨fun le s h a => Tens.ext fun l => ?_, fun le q j => ?_⟩⟩
  · simp only [map_sum, eval_pure]
    rw [sum_comm, ← Fintype.sum_ite_eq a fun c => Q.eval l (s c)]
    refine sum_congr rfl fun c _ => (eval_rel (h c) _ _ (if a = c then l else 0) (le.mono fun i le u p n => ?_)).trans (by split; rfl; exact (evalHom _).map_zero)
    trans ∑ k, ∑ k', (∑ j, ∑ x, m i (a, k') (j, x) * m i (c, k) (j, x)) * (l i u (b.vec i k') * b.cov i k p)
    · simp only [pair, vector, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum, sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun (a, b, c, d) => (c, d, a, b), fun (a, b, c, d) => (c, d, a, b), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => by dsimp; ring
    · by_cases e : a = c <;> simp [left i le, e]
      simpa [mul_comm] using congrArg (l i u) (b.sum i p n)
  · simp only [map_sum, eval_pure]
    rw [sum_comm, ← Fintype.sum_ite_eq j q]
    refine sum_congr rfl fun k _ => ?_
    rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, G.mat_congr 𝔣 (n := if j = k then 1 else 0) (le.mono fun i le => ?_)]
    · split <;> simp
    · ext u x; by_cases e : j = k <;> simp [Matrix.sum_apply, pair, vector, b.dual, right i le, e, Matrix.one_apply, eq_comm]

include b in
theorem exists_coords {n : ℕ} (h : ∀ i, card (β i) ≤ n * card (𝔣.w i)) : ∃ (v : Fin n → Vec P 𝔣 𝒯) (l : Fin n → Cov P 𝔣), (∀ j i u, (v j).1 i u ∈ Submodule.span A (E i)) ∧
    ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), ∀ s ∈ Q.part 𝔣 𝒯 E, ∑ j, Q.pure (v j) (Q.eval (l j) s) = s :=
  have ⟨v, l, m, e⟩ := b.exists_retracts (Fin n) Unit
  ⟨v (), l (), m (), fun Q s m => by simpa using (e Q).1 (.of_forall (by simpa)) (fun _ => s) (fun _ => m) ()⟩

variable [BigLength Λ]

include b in
theorem moduleLength_le (h : Q.Stable N) (k n : ℕ) :
    ((∀ᶠ i in G.filter, k * card (β i) ≤ n * card (𝔣.w i)) → k * moduleLength Λ ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) ≤ n * moduleLength Λ N) ∧
    ((∀ᶠ i in G.filter, n * card (𝔣.w i) ≤ k * card (β i)) → n * moduleLength Λ N ≤ k * moduleLength Λ ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E)) := by
  obtain ⟨v, l, m, e⟩ := b.exists_retracts (Fin n) (Fin k)
  let f : (Fin k → ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E)) →ₗ[Λ] Fin n → N := .pi fun j => ∑ a, (Q.eval (l a j)).restrict (fun _ m => mem_sub.1 (Submodule.mem_inf.1 m).1 _) ∘ₗ .proj a
  let g : (Fin n → N) →ₗ[Λ] Fin k → ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) := .pi fun a => ∑ j, (Q.pure (v a j)).restrict (fun _ n => pure_mem h n (m a j)) ∘ₗ .proj j
  refine ⟨fun le => ?_, fun le => ?_⟩
  · simpa [Fibre.moduleLength_pi₂] using moduleLength_le_of_injective f <| LeftInverse.injective (g := g) fun s => funext fun a => Subtype.ext <| by
      simpa [f, g] using (e Q).1 (by simpa using le) (s ·) (fun a => (s a).2.2) a
  · simpa [Fibre.moduleLength_pi₂] using moduleLength_le_of_injective g <| LeftInverse.injective (g := f) fun s => funext fun a => Subtype.ext <| by
      simpa [f, g] using (e Q).2 (by simpa using le) (s ·) a

variable [fin : FinLen Λ N] {r : ℝ}
include b

theorem finLen (h : Q.Stable N) (t : Tendsto (fun i => (card (β i) / card (𝔣.w i) : ℝ)) G.filter (𝓝 r)) (p : ∀ i, 0 < card (𝔣.w i)) :
    FinLen Λ ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) ∧ rlen Λ ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) = r * rlen Λ N := by
  have p i : (0 : ℝ) < card (𝔣.w i) := mod_cast p i
  have r0 : 0 ≤ r := ge_of_tendsto' t fun _ => by positivity
  have up (k : ℕ) := (b.moduleLength_le h k (⌊k * r⌋₊ + 1)).1 (((t.const_mul (k : ℝ)).eventually_lt_const (Nat.lt_floor_add_one _)).mono fun i l => by
    rw [← mul_div_assoc, div_lt_iff₀ (p i)] at l; exact mod_cast l.le)
  have f : FinLen Λ ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) := ⟨by simpa using ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) fin.1) (up 1)⟩
  have k (k : ℕ) : k * |rlen Λ ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) - r * rlen Λ N| ≤ rlen Λ N := by
    have a := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin.1) (up k)
    have n : 0 ≤ rlen Λ N := realLength_nonneg
    have c := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) f.1) <| (b.moduleLength_le h k (⌈k * r⌉₊ - 1)).2 <| by
      by_cases z : ⌈k * r⌉₊ = 0
      · simp [z]
      exact ((t.const_mul (k : ℝ)).eventually_const_lt (Nat.lt_ceil.1 (Nat.sub_one_lt z))).mono fun i l => by
        rw [← mul_div_assoc, lt_div_iff₀ (p i)] at l; exact mod_cast l.le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← rlen.eq_1] at a c
    have : k * r ≤ (⌈k * r⌉₊ - 1 : ℕ) + 1 := (Nat.le_ceil _).trans (mod_cast le_tsub_add)
    have := Nat.floor_le (mul_nonneg k.cast_nonneg r0)
    rw [← Nat.abs_cast k, ← abs_mul, abs_le]; push_cast at a; constructor <;> nlinarith
  refine ⟨f, by_contra fun n => ?_⟩
  obtain ⟨m, l⟩ := exists_lt_nsmul (abs_sub_pos.2 n) (rlen Λ N)
  exact (k m).not_gt (by simpa using l)

omit fin in
theorem exists_ratio {C : ℝ} (p : ∀ i, 0 < card (𝔣.w i)) (h : ∀ i, card (β i) ≤ C * card (𝔣.w i)) : ∃ r ∈ Set.Icc 0 C,
    Tendsto (fun i => (card (β i) / card (𝔣.w i) : ℝ)) G.filter (𝓝 r) ∧ ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {Q : G.Value Λ} {N z}, Q.Fine z N →
      FinLen Λ ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) ∧ rlen Λ ↥(Q.sub P 𝔣 𝒯 N ⊓ Q.part 𝔣 𝒯 E) = r * rlen Λ N :=
  have ⟨r, m, t⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (G.filter.map fun i => (card (β i) / card (𝔣.w i) : ℝ))
    (Eventually.of_forall (f := G.filter.1) fun i => ⟨by positivity, (div_le_iff₀ (mod_cast p i)).2 (h i)⟩)
  ⟨r, m, t, fun f => b.finLen (fin := f.fin) f.whole.stable t p⟩

end Based

namespace Local.Value
variable [BigLength Λ] {Γ σ ι : Type} [SeminormedAddCommGroup Γ] [Fintype σ] [LinearOrder σ] {z : G.O} {Q : G.Value Λ}

theorem defect_le_of_near {M : G.Value Λ → Type} [∀ Q, AddCommGroup (M Q)] [∀ Q, Module Λ (M Q)] (F : ∀ Q : G.Value Λ, Submodule Λ Q → Submodule Λ (M Q))
    (ev : ∀ Q, ι → M Q →ₗ[Λ] Q) (ext : ∀ s t, (∀ k, ev Q k s = ev Q k t) → s = t) (mem : ∀ N, ∀ s ∈ F Q N, ∀ k, ev Q k s ∈ N)
    (lift : ∀ Q Q' f N N', Linear Q Q' f → ∀ s ∈ F Q N, (∀ k, f (ev Q k s) ∈ N') → ∃ t ∈ F Q' N', ∀ k, ev Q' k t = f (ev Q k s)) {r ε : ℝ} (ε0 : 0 ≤ ε)
    (near : ∀ Q N, Fine Q z N → FinLen Λ (F Q N) ∧ |rlen Λ (F Q N) - r * rlen Λ N| ≤ ε * rlen Λ N) {N : Γ → Submodule Λ Q} (fine : ∀ g, Q.Fine z (N g))
    {x : σ → End Λ Q} {y : σ → End Λ (M Q)} (lin : ∀ j, Q.Linear Q (x j)) (xy : ∀ j k s, ev Q k (y j s) = x j (ev Q k s)) (d g) :
    koszulHomologyLength₄ (F Q <| N ·) y d g ≤ r * koszulHomologyLength₄ N x d g + 3 * ε * rlen Λ (chains N d g) := by
  have := fun g => (fine g).fin
  have := fun g => (near _ _ (fine g)).1
  let Q' := Q.pi (Finset σ)
  obtain ⟨_, b⟩ := near Q' (chains N d g ⊓ (kos x).ker) ⟨fun o c m => ⟨fun T _ => (fine _).whole _ _ (m.1 T trivial),
    (Jets.kos_comp (fun j q => (lin j o q).symm) c).symm.trans (by rw [m.2, map_zero])⟩, fun c m => funext fun T => (fine _).kill _ (m.1 T trivial), inferInstance⟩
  have inj : Injective (LinearMap.pi fun k => (ev Q k).compLeft (Finset σ)) := fun s t e => funext fun T => ext _ _ (congrFun₂ e · T)
  have le : rlen Λ ↥(chains (F Q <| N ·) d g ⊓ (kos y).ker) ≤ rlen Λ (F Q' (chains N d g ⊓ (kos x).ker)) := by
    refine (realLength_map _ inj).ge.trans ((realLength_mono ?_).trans (Fibre.realLength_le (moduleLength_map_le (.pi (ev Q')) _)))
    rintro _ ⟨c, ⟨m, e : _ = _⟩, rfl⟩
    choose t n q using fun T => lift Q Q' (.single Λ (fun _ => Q) T) _ ⊤ (fun o q => funext fun U => by by_cases h : U = T <;> simp [Q', h]) _ (m T trivial) (by simp)
    have q k : ev Q' k (∑ T, t T) = fun T => ev Q k (c T) := by simp only [map_sum, q]; exact univ_sum_single fun T => ev Q k (c T)
    obtain ⟨u, n, p⟩ := lift Q' Q' .id _ (chains N d g ⊓ (kos x).ker) (fun _ _ => rfl) _ (sum_mem fun T (_ : T ∈ univ) => n T) fun k => by
      rw [q]; exact ⟨fun T _ => mem _ _ (m T trivial) k, (Jets.kos_comp (xy · k) c).symm.trans (by rw [e, map_zero])⟩
    exact ⟨u, n, funext fun k => (p k).trans (q k)⟩
  have c := sum_le_sum fun T (_ : T ∈ univ) => (abs_sub_le_iff.1 (near _ _ (fine (g + ∑ j ∈ T, d j))).2).2
  have := mul_le_mul_of_nonneg_left (realLength_mono (inf_le_left : chains N d g ⊓ (kos x).ker ≤ _)) ε0
  simp only [defect_eq₂, realLength_pi, sum_sub_distrib, ← mul_sum] at this c ⊢
  linarith [(abs_le.1 b).2]

end Local.Value
end GaussianVarieties.Contract
