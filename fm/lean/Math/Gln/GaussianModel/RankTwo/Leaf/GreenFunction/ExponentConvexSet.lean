import Gln.GaussianModel.RankTwo.Leaf.Jensen.GenericPointsOfDiscs
import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.TorusFunctions

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory
open GaussianFoundations.Motives (Qbar)

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K} {m : ℕ} {n n' : ℝ}

@[ext] structure Orbit where
  𝒰 : Ultrafilter Qbar
  le : (𝒰 : Filter Qbar) ≤ cofinite

abbrev Fun := Orbit → C(𝕋, ℝ)

namespace Orbit
variable (x : Orbit)

def add (w : Qbar) : Orbit := ⟨x.𝒰.map (· + w), (add_left_injective w).tendsto_cofinite.mono_left x.le⟩
def mul {k : FldInt} (h : k ≠ 0) : Orbit := ⟨x.𝒰.map (intEmb k * ·), (mul_right_injective₀ (by simpa [intEmb])).tendsto_cofinite.mono_left x.le⟩
def Over (V : Place 𝓕 K) (w : Qbar) (t : ℚ) : Prop := (x.𝒰 : Filter Qbar) ≤ V.gauss w t

@[simp] theorem add_zero : x.add 0 = x := by simp [add]
@[simp] theorem add_add (w w') : (x.add w).add w' = x.add (w + w') := by simp [add]

variable {x} {w : Qbar} {t : ℚ}

theorem Over.add (h : x.Over V 0 t) (w) : (x.add w).Over V w t := by simpa using! (V.tendsto_gauss_add w 0 t).mono_left h

theorem Over.mul (h : x.Over V 0 t) {k} (n : k ≠ 0) : (x.mul n).Over V 0 (t + V.ord k) := by
  simpa [add_comm] using! (V.tendsto_gauss_affine (c := intEmb k) (s := V.ord k) (by simpa using V.abs_eq_radius n) 0 0 t).mono_left h

theorem exists_over (V : Place 𝓕 K) (w t) : ∃ x : Orbit, x.Over V w t :=
  ⟨⟨.of (V.gauss w t), (Ultrafilter.of_le _).trans (V.gauss_le_cofinite w t)⟩, Ultrafilter.of_le _⟩

end Orbit

structure Chain (m : ℕ) where
  (a b : Fin m → ℚ)
  lt (i) : a i < b i
  mono : Monotone a ∧ Monotone b

def Chain.zeros (C : Chain m) (f : Fin m → ℚ → ℝ) : ℝ :=
  ∑ i, ((Matrix.vecCons 0 f i.castSucc - f i) (C.b i) - (Matrix.vecCons 0 f i.castSucc - f i) (C.a i)) / (C.b i - C.a i)

theorem Chain.tendsto_zeros (C : Chain m) {I : Type} {l : Filter I} {f : I → Fin m → ℚ → ℝ} {g : Fin m → ℚ → ℝ}
    (h : ∀ i j t, C.a j ≤ t → Tendsto (f · i t) l (𝓝 (g i t))) : Tendsto (fun x => C.zeros (f x)) l (𝓝 (C.zeros g)) := by
  refine tendsto_finsetSum _ fun j _ => ?_
  have (t) (p : C.a j ≤ t) (i) : Tendsto (fun x => Matrix.vecCons 0 (f x) i t) l (𝓝 (Matrix.vecCons 0 g i t)) :=
    i.cases tendsto_const_nhds fun i => h i j t p
  exact (((this _ (C.lt j).le _).sub (h _ _ _ (C.lt j).le)).sub ((this _ le_rfl _).sub (h _ _ _ le_rfl))).div_const _

@[fun_prop] theorem Chain.continuous_zeros (C : Chain m) : Continuous C.zeros :=
  continuous_iff_continuousAt.2 fun f => C.tendsto_zeros fun i _ t _ => (continuous_apply_apply i t).tendsto f

variable (V) in
structure Degrees where
  Has {α : Type} : ℝ → (α → Fun) → Prop
  const {α} (c : α → ℝ) : Has 0 fun i _ => .const _ (c i)
  add {α n n'} {W W' : α → Fun} : Has n W → Has n' W' → Has (n + n') (W + W')
  smul {α n c} {W : α → Fun} : 0 ≤ c → Has n W → Has (c * n) fun i => c • W i
  inf {α n} {W : α ⊕ α → Fun} : Has n W → Has n fun i => W (.inl i) ⊓ W (.inr i)
  sub {α n} {W : Option α → Fun} : Has n W → Has n fun i => W (some i) - W none
  affine {α n k} {W : α → Fun} (h : k ≠ 0) (w φ) : Has n W → Has n fun i x => (W i ((x.mul h).add w)).comp ⟨(k • · + φ), by fun_prop⟩
  jensen {J : Type} [Fintype J] {n m} (C : Chain m) {w : J → Qbar} {Q : J → ℚ → Orbit} {W : Option (J × Fin m) → Fun} : Has n W →
    (∀ j t, (Q j t).Over V (w j) t) → (Pairwise fun j l => ∀ i, V.radius (C.a i) ≤ V.abs (w j - w l)) →
    ∑ j, C.zeros (fun i t => avg ((W (some (j, i)) - W none) (Q j t))) ≤ n

variable {D : Degrees V} {S : Set Fun} {f g : Fun}

def Deg (D : Degrees V) (n : ℝ) (S : Set Fun) : Prop := ∀ (α : Type) [Finite α] (W : α → Fun), (∀ i, W i ∈ S) → W ∈ closure {W | D.Has n W}

structure System (D : Degrees V) (n : ℝ) where
  carrier : Set Fun
  maximal : Maximal (Deg D n) carrier

instance : SetLike (System D n) Fun := ⟨(·.carrier), by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl⟩

theorem Deg.exists_system (h : Deg D n S) : ∃ M : System D n, ∀ f ∈ S, f ∈ M := by
  refine (zorn_subset_nonempty {S | Deg D n S} (fun c s ch ne => ⟨⋃₀ c, fun α _ W m => ?_, fun _ => Set.subset_sUnion_of_mem⟩) S h).elim
    fun M h => ⟨⟨M, h.2⟩, h.1⟩
  obtain ⟨T, t, l⟩ := ch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion ne (Set.finite_range W) (Set.range_subset_iff.2 m)
  exact s t α W (Set.range_subset_iff.1 l)

theorem exists_const (D : Degrees V) : ∃ M : System D 0, ∀ c, (fun _ => .const _ c) ∈ M := by
  have : Deg D 0 (.range fun c _ => .const _ c) := fun α _ W m => by choose c e using m; exact subset_closure (funext e ▸ D.const c)
  simpa using this.exists_system

namespace System
variable (M : System D n) (N : System D n')

theorem exists_image {Φ : Fun → Fun} (c : Continuous Φ) (h : ∀ α (W : α → Fun), D.Has n W → D.Has n' fun i => Φ (W i)) :
    ∃ N : System D n', ∀ f ∈ M, Φ f ∈ N := by
  have : Deg D n' (Φ '' M) := fun α _ W m => by
    choose U m e using m; exact funext e ▸ map_mem_closure (f := fun (W : α → Fun) i => Φ (W i)) (by fun_prop) (M.maximal.1 α U m) (h α)
  simpa using this.exists_system

theorem exists_add : ∃ P : System D (n + n'), ∀ f ∈ M, ∀ g ∈ N, f + g ∈ P := by
  have : Deg D (n + n') (.image2 (· + ·) M (N : Set Fun)) := fun α _ W m => by
    choose U m U' m' e using m
    exact funext e ▸ map_mem_closure₂ (f := (· + ·)) continuous_add (M.maximal.1 α U m) (N.maximal.1 α U' m') fun _ h _ => D.add h
  simpa only [Set.forall_mem_image2] using! this.exists_system

theorem exists_sub (h : g ∈ M) : ∃ N : System D n, ∀ f ∈ M, f - g ∈ N := by
  have : Deg D n ((· - g) '' M) := fun α _ W m => by
    choose U m e using m
    exact funext e ▸ map_mem_closure (f := fun (W : Option α → Fun) i => W (some i) - W none) (by fun_prop)
      (M.maximal.1 (Option α) (·.elim g U) (Option.rec h m)) fun _ => D.sub
  simpa using this.exists_system

theorem exists_smul {c : ℝ} (h : 0 ≤ c) : ∃ N : System D (c * n), ∀ f ∈ M, c • f ∈ N := M.exists_image (by fun_prop) fun _ _ => D.smul h

theorem exists_affine {k} (h : k ≠ 0) (w φ) : ∃ N : System D n, ∀ f ∈ M, (fun x => (f ((x.mul h).add w)).comp ⟨(k • · + φ), by fun_prop⟩) ∈ N :=
  M.exists_image (by fun_prop) fun _ _ => D.affine h w φ

theorem exists_translate (w φ) : ∃ N : System D n, ∀ f ∈ M, (fun x => rot φ (f (x.add w))) ∈ N := by
  simpa [Orbit.mul] using! M.exists_affine one_ne_zero w φ

theorem exists_sum {J : Type} {n : J → ℝ} (M : ∀ j, System D (n j)) (s : Finset J) (e : ∑ j ∈ s, n j = n') :
    ∃ N : System D n', ∀ f : J → Fun, (∀ j, f j ∈ M j) → ∑ j ∈ s, f j ∈ N := by
  subst e
  induction s using Finset.cons_induction with
  | empty => exact (exists_const D).imp fun _ h _ _ => h 0
  | cons a s _ i =>
    obtain ⟨N, h⟩ := i
    rw [sum_cons]; exact ((M a).exists_add N).imp fun P p f m => sum_cons (f := f) _ ▸ p _ (m a) _ (h f m)

theorem mem_of_le (e : n' = n) (l : ∀ f ∈ M, f ∈ N) (h : f ∈ N) : f ∈ M := M.maximal.2 (e ▸ N.maximal.1) l h

theorem convex : Convex ℝ (M : Set Fun) := fun f m g m' a b p q e => by
  obtain ⟨A, i⟩ := M.exists_smul p
  obtain ⟨B, j⟩ := M.exists_smul q
  obtain ⟨N, h⟩ := A.exists_add B
  exact M.mem_of_le N (by grind) (fun f m => by simpa [← add_smul, e] using h _ (i f m) _ (j f m)) (h _ (i f m) _ (j g m'))

theorem isClosed : IsClosed (M : Set Fun) := isClosed_of_closure_subset <| M.maximal.2 (fun α _ W m =>
  closure_minimal (s := Set.univ.pi fun _ => M) (fun U u => M.maximal.1 α U (by simpa using! u)) isClosed_closure (mem_closure_pi.2 fun i _ => m i)) subset_closure

variable {M}

theorem add_const_mem (m : f ∈ M) (c) : (f + fun _ => .const _ c) ∈ M := by
  obtain ⟨A, i⟩ := exists_const D
  obtain ⟨N, h⟩ := M.exists_add A
  exact M.mem_of_le N (add_zero n) (fun f m => add_zero f ▸ h f m _ (i 0)) (h f m _ (i c))

theorem inf_mem (m : f ∈ M) (m' : g ∈ M) : f ⊓ g ∈ M := by
  refine M.maximal.2 (y := .image2 (· ⊓ ·) M M) (fun α _ W m => ?_) (fun f m => ⟨f, m, f, m, inf_idem f⟩) ⟨f, m, g, m', rfl⟩
  choose U m U' m' e using m
  exact funext e ▸ map_mem_closure (f := fun (W : α ⊕ α → Fun) i => W (.inl i) ⊓ W (.inr i))
    (continuous_pi fun i => continuous_pi fun x => ContinuousMap.continuous_of_continuous_uncurry _ (by simp [Function.uncurry_def]; fun_prop))
    (M.maximal.1 _ (Sum.elim U U') (Sum.rec m m')) fun _ => D.inf

theorem exists_inf {P : Type} [TopologicalSpace P] [CompactSpace P] [Nonempty P] {u : P → Fun} (m : ∀ a, u a ∈ M) (c : Continuous u) :
    ∃ f ∈ M, ∀ x θ, f x θ = ⨅ a, u a x θ := by
  classical
  obtain ⟨a⟩ := ‹Nonempty P›
  refine ⟨fun x => ⟨fun θ => ⨅ a, u a x θ, by fun_prop⟩, M.isClosed.mem_of_tendsto (b := atTop) (f := fun s : Finset P => (insert a s).inf' (by simp) u)
    (tendsto_pi_nhds.2 fun x => ContinuousMap.tendsto_of_antitone_of_pointwise (fun s t l => inf'_mono u (insert_subset_insert a l) _ x) fun θ => ?_)
    (.of_forall fun s => inf'_mem (M : Set Fun) (fun _ h _ => inf_mem h) _ _ _ fun i _ => m i), fun _ _ => rfl⟩
  obtain ⟨b, e, l⟩ := exists_least (u · x θ)
  refine tendsto_atTop_of_eventually_const (i₀ := {b}) fun s h => ?_
  simp only [Finset.inf'_apply, ContinuousMap.inf'_apply, ContinuousMap.coe_mk, e]
  exact le_antisymm (inf'_le (u · x θ) (by simp_all)) (by simp [l])

variable (M)

theorem exists_integral : ∃ N : System D n, ∀ u : 𝕋 → Fun, (∀ φ, u φ ∈ M) → Continuous u → ∀ f : Fun, (∀ x θ, ∫ φ, u φ x (θ + φ) = f x θ) → f ∈ N := by
  have : Deg D n {f | ∃ u : 𝕋 → Fun, (∀ φ, u φ ∈ M) ∧ Continuous u ∧ ∀ x θ, ∫ φ, u φ x (θ + φ) = f x θ} := fun α _ W m => by
    choose u m c e using m
    refine isClosed_closure.mem_of_tendsto (b := atTop) (f := fun (d : ℕ) i => ∑ b ∈ range d, (d : ℝ)⁻¹ • fun x => rot (Angle.spot d b) (u i (Angle.spot d b) x))
      (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun x => ?_) ((eventually_ne_atTop 0).mono fun d z => ?_)
    · specialize c i
      convert Angle.tendsto_riemann (f := fun φ => rot φ (u i φ x)) (by fun_prop) using 2
      · simp [smul_sum]
      · ext θ; rw [ContinuousMap.integral_apply integrable, ← e]; rfl
    · choose A a using M.exists_translate 0
      choose B b using fun φ => (A φ).exists_smul (c := (d : ℝ)⁻¹) (by simp)
      obtain ⟨N, h⟩ := exists_sum (n' := n) (fun b : ℕ => B (Angle.spot d b)) (range d) (by simp [z])
      exact N.maximal.1 α _ fun i => h _ fun j => by simpa using b _ _ (a _ _ (m i _))
  exact this.exists_system.imp fun N h u m c f e => h f ⟨u, m, c, e⟩

theorem exists_multiples (m : f ∈ M) (m' : g ∈ M) : ∃ N : System D (n + n), ∀ c : ℝ, |c| ≤ 1 → c • (f - g) ∈ N := by
  obtain ⟨A, a⟩ := M.exists_sub m
  obtain ⟨B, b⟩ := M.exists_sub m'
  refine (A.exists_add B).imp fun N h c l => ?_
  convert! N.convex (h _ (a f m) _ (b f m)) (h _ (a g m') _ (b g m')) (a := (1 + c) / 2) (b := (1 - c) / 2) (by grind) (by grind) (by ring) using 1
  module

theorem jensen {J : Type} [Fintype J] (C : Chain m) {w : J → Qbar} {Q : J → ℚ → Orbit} {f : J → Fin m → Fun} (z : 0 ∈ M) (h : ∀ j i, f j i ∈ M)
    (o : ∀ j t, (Q j t).Over V (w j) t) (p : Pairwise fun j l => ∀ i, V.radius (C.a i) ≤ V.abs (w j - w l)) :
    ∑ j, C.zeros (fun i t => avg (f j i (Q j t))) ≤ n := by
  have : IsClosed {W : Option (J × Fin m) → Fun | ∑ j, C.zeros (fun i t => avg (W (some (j, i)) (Q j t) - W none (Q j t))) ≤ n} :=
    isClosed_le (by fun_prop) continuous_const
  simpa using this.closure_subset_iff.2 (fun W h => D.jensen C h o p) (M.maximal.1 (Option (J × Fin m)) (·.elim 0 f.uncurry) (Option.rec z fun _ => h _ _))

end System
end RankTwoForms.Leaf.Green
