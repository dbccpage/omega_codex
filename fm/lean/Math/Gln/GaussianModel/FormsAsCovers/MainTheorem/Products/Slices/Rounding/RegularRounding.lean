import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.HilbertFunctionLinearity

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First Tests.Filtration
open Order.Ideal (principal)
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g w : Point} {A Z : E.Sub}
  {K : Rounding F.first} {K' : Rounding F.second} {c : Bounds d} {π : ∀ n, Shifted (E.M n) 0} {χ : ι → Deg H → ℝ}

theorem term_pow (m : Mult ι) (a n) : term a (A.pow m) (Z.pow m) n = m.q n / m.ν n * term a A Z n := by
  rw [term_eq, term_eq, div_mul_div_comm]
  exact congrArg (· / _) ((relLength_pi₂ (fun _ : Fin (m.q n) => (A n).1 (a n)) fun _ => (Z n).1 (a n)).trans (by simp))

theorem sits_pow (h : Sits g (principal A) (principal Z)) (m : Mult ι) : Sits g (principal (A.pow m)) (principal (Z.pow m)) := by
  obtain ⟨C, l⟩ := m.le
  refine (le_of_tendsto_of_tendsto' (tendsto_excess₂ ..) ((tendsto_excess₂ g A Z).const_mul C) fun n => ?_).trans_eq (by rw [h.eq, mul_zero])
  rw [term_pow]; exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (m.pos n)).2 (l n)) (term_nonneg ..)

theorem smooth_add (s : Z.IsSmooth g) (e) : Z.IsSmooth (g + e) := fun n a c => s n (by convert convex_add (F := F) e n c using 2; rw [F.deg_add]; abel)

theorem inf_comap_le {κ : Type} [Fintype κ] {e} (x : κ → E.Scalar e) (Z : E.Sub) :
    (univ.inf fun j => (x j).endo.comap (principal Z)) ≤ principal (⨅ j, (x j).endo.pull Z) := fun N m => le_iInf (a := N) fun j =>
  ((inf_le (f := fun j => (x j).endo.comap (principal Z)) (mem_univ j)).trans_eq (Endo.comap_principal ..)) m

theorem excess_inf_comap_le_card_mul {κ : Type} [Fintype κ] {e} (x : κ → E.Scalar e) (g) (N J : E.Part) :
    exc g N (univ.inf fun j => (x j).endo.comap J) ≤ Fintype.card κ * exc (g + e) (span e N) J := by
  refine (excess_finsetInf_le_sum₂ ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (nsmul_eq_mul ..))
  rw [← Scalar.scalar_excess_map_eq_comap]; exact excess_mono₂ (map_le_span ..) le_rfl _

theorem excess_principal_le_of_smooth (s : Z.IsSmooth g) (e) (N : E.Part) : exc g N (principal Z) ≤ (d + 1) * exc (g + e) (span e N) (principal Z) := by
  choose z h using fun n => exists_divides (E.Y n) (F.convex_deg e n)
  let x j : E.Scalar e := ⟨(z · j), fun n => (h n).mem j⟩
  have k : Sits g (principal (⨅ j, (x j).endo.pull Z)) (principal Z) := sits_of_rows fun n v m => (Submodule.Quotient.mk_eq_zero _).1 <|
    (injective_iff_map_eq_zero _).1 (Model.injective_of_noZero (M := GradedSubmodules.quot (Z n)) (a := F.deg g n) (b := F.deg g n + F.deg e n)
      (fun k => s n (by rw [add_sub_cancel_left]; exact nsmul_mem H.2 k)) (fun j => by rw [add_sub_cancel_left]; exact of_mem ..) ((h n).noZero (δ := d • F.deg e n))) _
        (funext fun j => (Submodule.Quotient.mk_eq_zero _).2 (iInf_le (fun j => (x j).endo.pull Z) j n _ m))
  have a := excess_inf_comap_le_card_mul x g N (principal Z)
  rw [Fintype.card_fin, Nat.cast_succ] at a
  linarith [(k.mono (inf_comap_le x Z) le_rfl).eq, excess_triangle₃ g N (univ.inf fun j => (x j).endo.comap (principal Z)) (principal Z)]

variable (good : K.IsGood c) (good' : K'.IsGood c)
include good good'

theorem exists_twice : ∃ f f', Tendsto f F.𝒰 (𝓝 c.f) ∧ Tendsto f' F.𝒰 (𝓝 c.f) ∧ ∀ {A : E.Sub} {χ g}, HasPoly A χ → (K.both K' E).Has g → ∃ Z : (K.on (K'.on E)).Sub,
    Z.IsSmooth g ∧ (∀ e, Agree (g + e) (principal Z) (principal ((A.pow K'.toMult).pow K.toMult) ⊔ (K.both K' E).bot)) ∧ ∀ {w τ C}, F.Bounds w τ C →
      Tendsto (fun n => ∑ i, ∑ j, f n i * f' n j * τ n (Rough.shift (F.deg (g + Dir.one.by i.1 + Dir.two.by j.1) n) (χ n))) F.𝒰
        (𝓝 (test τ w g (⊤ : (K.on (K'.on E)).Sub) - test τ w g Z)) := by
  obtain ⟨f, t, h⟩ := good.exact
  obtain ⟨f', t', h'⟩ := good'.exact
  refine ⟨f, f', t, t', fun {A χ g} p has => ?_⟩
  obtain ⟨B, b⟩ := h' p.smooth
  obtain ⟨Z, z⟩ := h b.smooth
  obtain ⟨o, eq⟩ : ∃ o, 0 + Dir.two.by K'.ℓ + Dir.one.by K.ℓ + o = g := (has.exists_add le_rfl).imp fun o h => by rw [← h.2]; simp only [Rounding.both]; abel
  have s : Z.IsSmooth g := eq ▸ smooth_add z.smooth o
  refine ⟨Z, s, fun e => ?_, fun {w τ C} bounds => ?_⟩
  · have x := agree_exact z (o + e); have y := agree_exact b (Dir.one.by K.ℓ + o + e)
    simp only [← add_assoc] at x y
    replace x : Agree (g + e) _ _ := eq ▸ x
    replace y : Agree (g + e) _ _ := eq ▸ y
    rw [principal_sup] at x
    refine (x.trans ((Agree.refl _).sup ⟨sits_pow y.le _, sits_pow y.ge _⟩)).trans (.of_eq ?_)
    rw [Sub.pow_sup, principal_sup, ← sup_assoc, sup_comm, ← principal_sup]; rfl
  let W := K.on (K'.on E)
  let q n : Deg H → ℝ := ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (f n i * f' n j) • Rough.shift (F.deg (g + Dir.one.by i.1 + Dir.two.by j.1) n) (χ n)
  refine ((bounds.test_top (S := W.sheaf) (fun _ => rfl) g).sub (tendsto_smooth bounds s (χ := fun n => Rough.shift (F.deg g n) (W.sheaf n).cx.obj.chi - W.unit n • q n)
    (fun n => sub_mem (shift_mem (chi_mem _) _) (Submodule.smul_mem _ _ (sum_mem fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (shift_mem (p.mem n) _))))
    fun n a k => ?_)).congr fun n => ?_
  · have up {r s : Point} (e) (h : r + e = s) : IsConvex (a + F.deg s n - F.deg r n).1 := by convert convex_add (F := F) e n k using 2; rw [← h, F.deg_add]; abel
    refine .trans ?_ (sub_sub_cancel (dim ((K.on (K'.on E)).M n) (a + F.deg g n)) _)
    have := ((K.on (K'.on E)).isTame.plain n).space
    rw [← dim_quot (Z n), z.dim n (up o eq)]
    refine congrArg₂ (· - ·) ((W.sheaf n).hilbert_eq (show IsConvex (a + F.deg g n).1 from Divisors.add_mem k (F.convex_deg g n))) ?_
    simp only [q, Pi.smul_apply, Finset.sum_apply, Rough.shift_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [add_assoc a, ← F.deg_add, b.dim n (up (Dir.one.by K.ℓ + o + Dir.one.by i.1) (by rw [← eq]; simp only [add_assoc])), mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [add_assoc a, ← F.deg_add, ← p.eq n (a := a + F.deg (g + Dir.one.by i.1 + Dir.two.by j.1) n) (Divisors.add_mem k (F.convex_deg _ n))]; simp only [W]; ring
  · rw [← sub_div, ← map_sub, sub_sub_cancel, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ (W.pos n).ne']
    simp only [q, map_sum, map_smul, smul_eq_mul]

omit good good' in
theorem agree_crown (h : ∀ n (a : Deg H), IsConvex a.1 → (A n).1 a = (summand π n).1 a) (g) :
    Agree g (principal ((A.pow K'.toMult).pow K.toMult) ⊔ (K.both K' E).bot) (crown (E := K'.on E) K (fun n => (π n).pow _) ⊔ (K.both K' E).bot) := by
  have e : part (E := K'.on E) K (fun n => (π n).pow _) = (((proj π).push ⊤).pow K'.toMult).pow K.toMult := by
    rw [Endo.pow_push, Endo.pow_push, Sub.pow_top, Sub.pow_top]; rfl
  rw [crown, sup_assoc, sup_of_le_right (b := (K.both K' E).bot) (a := (K.family (K'.on E)).bot) (Order.Ideal.principal_le_iff.2 (le_sup_left (a := K.rel (K'.on E)))), e]
  exact .sup ⟨sits_pow (sits_pow (sits_of_rows fun n => (h n _ (F.convex_deg ..)).le) _) _, sits_pow (sits_pow (sits_of_rows fun n => (h n _ (F.convex_deg ..)).ge) _) _⟩ (.refl _)

theorem excess_le_modulo_summand (p : IsProj π) (has : (K.both K' E).Has g) (e N) : letI T := crown (E := K'.on E) K (fun n => (π n).pow _) ⊔ (K.both K' E).bot
    exc g N T ≤ (d + 1) * exc (g + e) (span e N) T := by
  obtain ⟨A, χ, poly, eq⟩ := p.exists_hasPoly
  obtain ⟨_, _, -, -, h⟩ := exists_twice (E := E) good good'
  obtain ⟨Z, s, a, -⟩ := h poly has
  have b e := (a e).trans (agree_crown eq _)
  rw [← (Agree.refl _).exc (b e), ← (Agree.refl (g := g) N).exc (add_zero g ▸ b 0)]; exact excess_principal_le_of_smooth s e N

omit good good' in
theorem lifted_mem {Y : X.Over} (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) (O : Y.Cx H) : lifted ν O ∈ polys X H := fun a h amp => by
  obtain ⟨L, -, eq⟩ := exists_interpolation d
  refine ⟨∑ i ∈ range (d + 1), .C (lifted ν O ((i + 1 : ℝ) • h + a)) * L i, fun t => ?_⟩
  refine .trans (b := ν (∑ i ∈ range (d + 1), (L i).eval ↑t • PolyFun.shift ((i + 1 : ℝ) • h + a) (GradedComplexes.hilbert O))) (congrArg ν ?_) (by
    rw [map_sum, Polynomial.eval_finsetSum]; exact sum_congr rfl fun i _ => by rw [map_smul, Polynomial.eval_C_mul]; exact mul_comm ..)
  ext x
  obtain ⟨p, l, k⟩ := exists_chi_poly O (x + a) amp
  have j (t : ℚ) : (PolyFun.shift ((t : ℝ) • h + a) (GradedComplexes.hilbert O)) x = p.eval ↑t := (congrArg O.obj.chi (add_left_comm x _ a)).trans (k t)
  have u (i : ℕ) := j (i + 1)
  push_cast at u
  rw [j, ← eq p l]
  simp [Polynomial.eval_finsetSum, ← u, mul_comm]

end FormsAsCovers.Summit.Products.Second
