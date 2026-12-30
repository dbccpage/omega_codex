import Gln.GaussianModel.TensorProducts.FibreProduct.Places
import Gln.GaussianModel.TensorProducts.FibreProduct.Flow
import Gln.GaussianModel.TensorProducts.HodgeSign.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection

noncomputable section
namespace GaussianTensorProducts.Product
open Grand Grand.Limit Finset Filter Topology
open FormsAsCovers.Graph.Measure (Model)
open Chow (of)

attribute [local instance] ratField

section
variable {E P : Type} [AddCommGroup E] [Divisors P] {m d N : ℕ} {Y : Numbers E m} {Q : Val E → ℝ} {δ : Cls P →ₗ[ℂ] ℂ} {u : P → ℝ} {T : ℕ → Val E → ℝ}

def Computes (M : Model P Y d Q) (δ : Cls P →ₗ[ℂ] ℂ) : Prop := ∀ ⦃j⦄ ⦃u : Fin j → P → ℝ⦄ ⦃T : Fin j → ℕ → Val E → ℝ⦄, (∀ i, M.Near (u i) (T i)) →
  Tendsto (fun k => (Y.num (∏ i, of (T i k)) : ℂ)) (hyperfilter ℕ) (𝓝 (δ (∏ i, cl (u i))))

theorem Computes.pow {M : Model P Y d Q} (h : Computes M δ) (n : M.Near u T) (j : ℕ) :
    Tendsto (fun k => Y.num (of (T k) ^ j)) (hyperfilter ℕ) (𝓝 (δ (cl u ^ j)).re) := by
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp (h fun _ : Fin j => n)

theorem near_of_close (M : Model P Y d Q) (a : IsDivisor u) (q : ∀ k, IsPolytope (T k))
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ∀ p, |u p - T k (M.val p)| ≤ ε * M.weak p) : M.Near u T := by
  have one {u : P → ℝ} (a : IsDivisor u) : ∀ᶠ C : ℝ in atTop, ∀ p, u p + M.weak p ≤ C * M.weak p :=
    let ⟨C, _, l⟩ := M.abs_le a; (eventually_ge_atTop (C + 1)).mono fun _ _ p => by nlinarith [le_of_abs_le (l p), M.pos p]
  obtain ⟨j, l⟩ := eventually_atTop.1 (h 1 one_pos)
  obtain ⟨C, z, x, y⟩ := ((eventually_gt_atTop 0).and ((one a).and ((eventually_all_finset (range j)).2 fun k _ => one (M.convex (q k)).isDivisor))).exists
  refine ⟨a, ⟨0, M.bounded_const .zero, (add_zero T).symm ▸ ⟨q, C, z, fun k p => ?_⟩⟩, h⟩
  obtain c | c := lt_or_ge k j
  · linarith [y k (mem_range.2 c) p, M.pos p]
  · linarith [neg_le_of_abs_le (l k c p), x p]

theorem exists_computes [Module ℚ E] [Module ℝ E] {Y : Numbers E (2 * N)} (M : Model P Y d Q) (powers : Grand.Sign.HasPowers Y) (steady : Grand.Sign.IsSteady Y) :
    ∃ δ, Computes M δ ∧ IsNumbers N δ := by
  obtain ⟨Λ⟩ : Nonempty M.Limits := inferInstance
  obtain ⟨δ, real, e⟩ : ∃ δ : Cls P →ₗ[ℂ] ℂ, (∀ x, δ (star x) = star (δ x)) ∧
      ∀ {j} {u : Fin j → P → ℝ}, (∀ i, IsDivisor (u i)) → δ (∏ i, cl (u i)) = Λ.deg (∏ i, Λ.cl (u i)) := by
    obtain ⟨f, e⟩ := Cls.exists_deg Λ.cl (fun _ _ _ _ => map_add ..) (fun _ _ _ => map_smul ..) (fun _ => Λ.meets.cl_unit) Λ.apart Λ.deg
    exact ⟨⟨⟨fun x => (f x + star (f (star x))) / 2, fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩, fun _ => by simp [add_comm], fun a => by simp [e a]⟩
  have c : Computes M δ := fun j u T n => e (n · |>.1) ▸ (Λ.tendsto n).ofReal
  have graded {k x} (m : x ∈ grade P k) (ne : k ≠ 2 * N) : δ x = 0 := grade_ext δ 0 m fun H c =>
    (e (c · |>.isDivisor)).trans (Complex.ofReal_eq_zero.2 (Λ.meets.graded H (ne.trans_eq M.dim)))
  have pos : 0 < N := by have := M.dim; omega
  refine ⟨δ, c, real, graded, fun {k D H} a z b => ?_, fun {k H} b => ?_, exists_signed_of_tendsto (M := M) pos powers steady (c ·)⟩
  · obtain ne | rfl := ne_or_eq k d
    · rw [graded (mul_mem_grade (cl_mem_grade a) (convex_mem b)) (by have := M.dim; omega)]; rfl
    have := e (u := Fin.cons D H) (Fin.cases a (b · |>.isDivisor))
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
    exact this ▸ Λ.nonneg a z b
  obtain _ | k := k
  · rw [graded (convex_mem b) (by omega)]; rfl
  choose T q n using fun i => M.exists_polytopes (b i)
  exact ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (c n)) fun _ => Y.prod_nonneg univ_nonempty fun i _ => (q i).1 _

end

variable {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ} [∀ j, NeZero (r j)] {S : Set (Tuple r)} {k : ℕ}

theorem Single.exists_big {n} [NeZero n] (Y : Single n) : ∃ A, IsPolytope A ∧ 0 ≤ A ∧ 0 < Y.numbers.num (of A ^ (2 * n)) := by
  obtain ⟨Z, Z', H, a, b, c, -, ne⟩ := Y.fibre
  by_contra! no
  have := FormsAsCovers.Powers.map_prod_eq_of_pow (L := Y.numbers.num) (L' := 0) (P := Fin.cons Z (Fin.cons Z' H))
    (fun P p z => le_antisymm ((by have := NeZero.pos n; omega : 2 * (n - 1) + 1 + 1 = 2 * n).symm ▸ no P p z) (pow_succ' (of P) _ ▸ Y.numbers.mul_pow_nonneg z p _))
    (Fin.cases a (Fin.cases b c))
  exact ne (by simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc] using! this)

theorem Geometry.exists_ratio (𝓖 : Geometry S) (j) {T : Fin k → Val (Exps r) → ℝ} (t : ∀ a, IsPolytope (T a)) (e : 2 * r j + k = 2 * half r) :
    ∃ c, ∀ x, 𝓖.Y.num (Chow.map (inj r j) x * ∏ a, of (T a)) = c * (𝓖.own j).numbers.num x := by
  obtain ⟨A, a, z, big⟩ := (𝓖.own j).exists_big
  have h := 𝓖.ruzsa j
  generalize 𝓖.Y = Y at h ⊢
  revert Y
  rw [← e]
  exact fun Y h => FormsAsCovers.Powers.exists_projection Y (𝓖.own j).numbers _ (Nat.mul_pos two_pos (NeZero.pos (r j))) a z big h t

theorem SummableMajorantData.pow {n} [NeZero n] {Y : Single n} (O : SummableMajorantData Y k) {u Δ} (h : O.Near u Δ) (j : ℕ) :
    Tendsto (fun k => Y.numbers.num (of (Δ k) ^ j)) (hyperfilter ℕ) (𝓝 (factorDegree (cl u ^ j)).re) := by
  simpa [Function.comp_def, factorDegree_apply, toClass_cl (O.convex h).isDivisor] using
    ((Complex.continuous_re.tendsto _).comp (O.tendsto fun _ : Fin j => h)).mono_left Nat.hyperfilter_le_atTop

variable {𝓖 : Geometry S} (O : ∀ j, SummableMajorantData (𝓖.own j) k) [Nonempty (Point S O)] (o : J) (matched : ∀ c ∈ S, Matched c)

abbrev parts : Parts r (Point S O) where
  c j p := p.c j
  Q j := (O j).Q
  chains := Point.isChains
  factor := Point.isFactor
  o := o
  z_eq j p := by simp only [Chain.z, (matched _ p.mem).anomaly j o]
  z'_eq j p := by simp only [Chain.z, (matched _ p.mem).anomaly' j o]
  fibre j := (O j).fibre

abbrev flows (inv : ∀ t, ∀ c ∈ S, (fun j => dilation (r j) t • c j) ∈ S) : Flows (parts O o matched) :=
  ⟨Point.flow inv, fun _ _ _ => Point.ext (by simp only [Point.flow, dilation_add, mul_smul]), fun t => Point.isMap_flow inv t, fun _ _ _ => rfl, (O · |>.act), Point.exists_cover⟩

variable {O} {d : ℕ} {M : Model (Point S O) 𝓖.Y d 𝓖.Q} {δ : Cls (Point S O) →ₗ[ℂ] ℂ} (e : M.val = (val ·.c) ∧ M.weak = Point.weak)
include e

theorem near_lift {j u Δ} (h : (O j).Near u Δ) : M.Near (lift (fun p : Point S O => p.c j) u) fun k G => Δ k (G.comp (inj r j)) :=
  near_of_close M ((Point.isFactor j).divisor ((O j).convex h).isDivisor) (fun k => ((O j).polytope h k).comp _) fun _ z => by rw [e.1, e.2]; exact Point.close h z

theorem Computes.top (h : Computes M δ) (g : IsNumbers (half r) δ) : (parts O o matched).Top δ := by
  rintro j x y t a b ⟨l, c⟩
  let π := ((parts O o matched).pull j).toLinearMap
  refine grade_ext ((δ ∘ₗ .mulLeft ℂ (π x)).smulRight (factorDegree y)) ((δ ∘ₗ .mulLeft ℂ (π y)).smulRight (factorDegree x)) c fun T c => ?_
  change δ (π x * _) * _ = δ (π y * _) * _
  obtain ne | dim := ne_or_eq (2 * r j + l) (2 * half r)
  · exact (mul_eq_zero_of_left (g.graded (mul_mem_grade ((Point.isFactor j).pull_mem (Point.isChains j) a) (convex_mem c)) ne) _).trans
      (mul_eq_zero_of_left (g.graded (mul_mem_grade ((Point.isFactor j).pull_mem (Point.isChains j) b) (convex_mem c)) ne) _).symm
  let f := δ ∘ₗ .mulRight ℂ (∏ i, cl (T i)) ∘ₗ π
  refine grade_ext (f.smulRight (factorDegree y)) (f y • factorDegree) a fun u a => grade_ext (f _ • factorDegree) (f.smulRight (factorDegree (∏ i, cl (u i)))) b fun v b => ?_
  choose R q n using fun i => M.exists_polytopes (c i)
  choose C ratio using fun k => 𝓖.exists_ratio j (q · |>.1 k) dim
  have key {u : Fin (2 * r j) → (O j).Q → ℝ} (a : ∀ i, IsConvex (u i)) : ∃ s : ℕ → ℂ, Tendsto s (hyperfilter ℕ) (𝓝 (factorDegree (∏ i, cl (u i)))) ∧
      Tendsto (fun k => C k * s k) (hyperfilter ℕ) (𝓝 (f (∏ i, cl (u i)))) := by
    choose Δ near using fun i => (O j).exists_near (a i)
    refine ⟨fun k => (𝓖.own j).numbers.num (∏ i, of (Δ i k)), ?_, ?_⟩
    · simpa only [factorDegree_apply, map_prod, toClass_cl (a _).isDivisor] using ((O j).tendsto near).mono_left Nat.hyperfilter_le_atTop
    have := h (u := Fin.append (fun i => lift (fun p : Point S O => p.c j) (u i)) T) (T := Fin.append (fun i k G => Δ i k (G.comp (inj r j))) R)
      (Fin.addCases (fun i => by simpa using near_lift e (near i)) (by simpa))
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, ← Chow.map_of _ ((O j).polytope (near _) _).toric, ← map_prod (Chow.map _), ratio] at this
    simpa [f, π, (parts O o matched).pull_cl j] using this
  obtain ⟨⟨s, a, a'⟩, t, b, b'⟩ := key a, key b
  exact tendsto_nhds_unique (a'.mul b) ((b'.mul a).congr fun _ => mul_right_comm ..)

theorem Computes.ruzsa (h : Computes M δ) : (parts O o matched).Ruzsa δ := fun j A B R a b c pos => by
  obtain ⟨⟨Δ, a⟩, Δ', b⟩ := (O j).exists_near a, (O j).exists_near b
  obtain ⟨T, q, n⟩ := M.exists_polytopes c
  have total {u Δ} (a : (O j).Near u Δ) : Tendsto (fun k => 𝓖.Y.num ((Chow.map (inj r j) (of (Δ k)) + of (T k)) ^ (2 * half r))) (hyperfilter ℕ)
      (𝓝 (δ (((parts O o matched).pull j (cl u) + cl R) ^ (2 * half r))).re) := by
    simpa only [Pi.add_apply, Chow.of_add ((near_lift e a).toric _) (n.toric _), map_add, Chow.map_of _ ((O j).polytope a _).toric, (parts O o matched).pull_cl j] using
      h.pow ((near_lift e a).add n) (2 * half r)
  have sum := (O j).pow ((O j).add a b) (2 * r j)
  simp only [Pi.add_apply, Chow.of_add ((O j).polytope a _).toric ((O j).polytope b _).toric, map_add] at sum
  refine le_of_tendsto_of_tendsto (total b) (((total a).div ((O j).pow a _) pos.ne').mul sum) ((((O j).pow a _).eventually_const_lt pos).mono fun k => ?_)
  obtain ⟨A, a, a₀, x⟩ := Place.exists_nonneg ((O j).polytope a k)
  obtain ⟨B, b, b₀, y⟩ := Place.exists_nonneg ((O j).polytope b k)
  obtain ⟨R, c, c₀, z⟩ := Place.exists_nonneg (q.1 k)
  simpa only [x, y, z] using! 𝓖.ruzsa j A B R a b c a₀ b₀ c₀

end GaussianTensorProducts.Product
