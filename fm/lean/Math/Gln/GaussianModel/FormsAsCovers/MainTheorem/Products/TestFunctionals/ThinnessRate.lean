import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RowBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H}

open Summit.Model.Over (Kernels)

theorem exists_kernels (d : ℕ) (K : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {X : Summit.Model P d} {Y : X.Over} {M : Y.Mod H} [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] {h a : Deg H} {x r : ℝ},
    Model.Over.IsRegular M → IsConvex h.1 → IsConvex a.1 → IsConvex (K • h - a).1 → 0 < x → Kernels M h (x • h) r → Kernels M a (x • h) (C * (r + x * dim M h)) := by
  obtain ⟨C, z, upper⟩ := exists_upper (H := H) d one_half_pos (|K| + 2)
  refine ⟨(d + 1) * (6 * (d + 1) ^ 2 * C), by positivity, fun {X Y M _ h a x r} reg c ca le p k => ?_⟩
  have fin a : elen (M.obj a) ≠ ⊤ := Rk_finite ⊤ ⊥
  have cv {s t : ℝ} (l : s ≤ t) : IsConvex (t • h - s • h).1 := conv (Divisors.smul_mem (sub_nonneg.2 l) c)
  rw [mul_assoc]
  refine Kernels.lower (b := (|K| + 1) • h) (fun s m u => ?_) reg (fin _) (fin _) ca (conv (Divisors.add_mem le (cv (s := K) (t := |K| + 1) (by linarith [le_abs_self K]))))
  let f a b := (M.act a b (Y.all.of (x • h) s)).hom
  have comm {a b a' b' y} (e : a + x • h = a') (k : b + x • h = b') (z : ∀ w, Commute y w) v : M.act a' b' y (f a a' v) = f b b' (M.act a b y v) :=
    (Shifted.central M (b - a) ⟨y, Subring.mem_center_iff.2 fun w => (z w).symm⟩).comm (add_sub_cancel a b) (by rw [← e, ← k]; abel) _ v
  let κ (t : ℝ) := xs (f (t • h) (t • h + x • h)).ker ⊥
  let γ (t : ℝ) := xs ⊤ (f (t • h - x • h) (t • h)).range
  let δ (t : ℝ) := dim M (t • h)
  have ker t : κ t = δ t - Model.reach M (t • h) (t • h + x • h) s := by rw [← Model.ker_eq (fin _), add_sub_cancel_left]; rfl
  have index t : κ t + δ (t + x) = γ (t + x) + δ t := by
    simp only [γ, δ]; rw [add_smul, add_sub_cancel_right, dim_eq, dim_eq]; exact relLength_index _
  have sum t (m : ℕ) : ∑ j ∈ .range m, κ (t + j * x) + δ (t + m * x) = ∑ j ∈ .range m, γ (t + j * x + x) + δ t := by
    induction m with
    | zero => simp
    | succ m e => simp only [Finset.sum_range_succ, Nat.cast_succ, add_one_mul, ← add_assoc]; linarith [index (t + m * x)]
  have low {s t} (a : 0 ≤ s) (l : s ≤ t) : κ s ≤ (d + 1) * κ t ∧ δ s ≤ (d + 1) * δ t :=
    ⟨relLength_bot_le_succ_mul reg (N := fun a => (f a (a + x • h)).ker) (fun _ _ _ z v m => (comm rfl rfl z v).symm.trans (by rw [m, map_zero])) (Divisors.smul_mem a c) (cv l),
      by simp only [δ, dim_eq]; exact relLength_bot_le_succ_mul reg (N := ⊤) (fun _ _ _ _ => le_top) (Divisors.smul_mem a c) (cv l)⟩
  have up {s t} (a : 1 / 2 ≤ s) (l : s ≤ t) (b : t ≤ |K| + 2) : γ t ≤ C * γ s ∧ δ t ≤ C * δ s :=
    ⟨upper reg c (cv a) (cv b) (cv l) (N := fun a => (f (a - x • h) a).range) fun _ _ _ z _ ⟨v, e⟩ => ⟨_, e ▸ (comm (sub_add_cancel ..) (sub_add_cancel ..) z v).symm⟩,
      by simp only [δ, dim_eq]; exact upper reg c (cv a) (cv b) (cv l) (N := ⊥) fun _ _ _ _ => bot_le⟩
  have first : κ 1 ≤ r := by simp only [ker, δ, one_smul]; linarith [k s m u]
  have r0 : 0 ≤ r := (relLength_nonneg ..).trans first
  have D0 t : 0 ≤ δ t := Model.dim_nonneg
  obtain ⟨m, l₁, l₂⟩ : ∃ m : ℕ, m * x ≤ 1 / 2 ∧ 1 / 2 < (m + 1) * x := ⟨_, (le_div_iff₀ p).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ p).1 (Nat.lt_floor_add_one _)⟩
  have mem {j} (l : j ∈ Finset.range m) : 0 ≤ j * x ∧ j * x + x ≤ 1 / 2 :=
    ⟨by positivity, by nlinarith [show (j + 1 : ℝ) ≤ m from mod_cast Finset.mem_range.1 l]⟩
  have d0 : (0 : ℝ) ≤ d + 1 := by positivity
  have coker {t} (a : 1 ≤ t) (b : t ≤ |K| + 2) : m * γ t ≤ C * ((d + 1) * (m * r + δ 1)) := by
    have u := (Finset.range m).card_nsmul_le_sum _ _ fun j l => (up (s := 1 / 2 + j * x + x) (by linarith [mem l]) (by linarith [mem l]) b).1
    have v := (Finset.range m).sum_le_card_nsmul _ _ fun j l =>
      (low (s := 1 / 2 + j * x) (t := 1) (by positivity) (by linarith [mem l])).1.trans (mul_le_mul_of_nonneg_left first d0)
    simp only [Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at u v
    exact u.trans (mul_le_mul_of_nonneg_left (by linarith [sum (1 / 2) m, D0 (1 / 2), (low (s := 1 / 2 + m * x) (t := 1) (by positivity) (by linarith)).2]) z)
  have K0 := abs_nonneg K
  have top := (up (s := 1) (t := |K| + 1) (by norm_num) (by linarith) (by linarith)).2
  have total : ∑ j ∈ .range m, γ (|K| + 1 + j * x + x) ≤ C * ((d + 1) * (m * r + δ 1)) := by
    obtain rfl | q := m.eq_zero_or_pos
    · have := D0 1; rw [Finset.sum_range_zero]; positivity
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 q)
    rw [Finset.mul_sum]; exact (Finset.sum_le_card_nsmul _ _ _ fun j l => coker (by linarith [mem l]) (by linarith [mem l])).trans_eq (by simp)
  have main := (Finset.range m).card_nsmul_le_sum _ _ fun j l => (low (s := |K| + 1) (t := |K| + 1 + j * x) (by positivity) (by linarith [mem l])).1
  simp only [Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at main
  replace main := main.trans (mul_le_mul_of_nonneg_left (c := C * ((d + 1) * (m * r + δ 1)) + C * δ 1) (by linarith [sum (|K| + 1) m, D0 (|K| + 1 + m * x)]) d0)
  have : κ (|K| + 1) ≤ 6 * (d + 1) ^ 2 * C * (r + x * δ 1) := le_of_mul_le_mul_left (by
    have := D0 1
    linarith [ker (|K| + 1), Model.reach_nonneg (M := M) (a := (|K| + 1) • h) (b := (|K| + 1) • h + x • h) (s := s),
      mul_le_mul_of_nonneg_left l₂.le (a := 6 * (d + 1) ^ 2 * C * δ 1) (by positivity),
      show 0 ≤ (d + 1) ^ 2 * C * r * (5 * m + 6) + C * δ 1 * (2 * d ^ 2 + 3 * d) by positivity]) m.cast_add_one_pos
  simp only [ker, δ, one_smul] at this; linarith

namespace Stage

variable (E : Stage F)

def sheaf (n : ι) : (E.Y n).Sheaf H := ⟨E.M n, E.isTame.plain n, E.isTame.regular n, (E.isTame.regular n).thick (fun _ => Rk_finite ⊤ ⊥) (E.isTame.thick n)⟩

theorem _root_.FormsAsCovers.Summit.Products.Lat.isSheaf_of {Y : X.Over} (S : Y.Sheaf H) : Rough.IsSheaf S.M :=
  ⟨S.plain, S.regular, fun _ p => (eventually_mem_nhdsWithin.and (S.eventually_kernels (a := (convex P).polar H) (v := (convex P).polar H) H.2 H.2 p)).exists⟩

theorem eventually_kernels (K : ℝ) : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℝ in atTop, ∀ᶠ n in F.𝒰, ∀ a : Deg H, IsConvex a.1 → IsConvex (K • F.deg 1 n - a).1 →
    dim (E.M n) a ≤ m * E.unit n ∧ ∀ x > 0, ∀ v, IsConvex (x • F.deg 1 n - v).1 → Kernels (E.M n) a v (m * x ^ κ * E.unit n) := by
  obtain ⟨C, z, h⟩ := exists_kernels (H := H) d K
  obtain ⟨D, z', size⟩ := E.exists_term_le 1 K
  obtain ⟨B, b⟩ := E.isTame.bounded
  obtain ⟨A, κ₀, p, t⟩ := E.isTame.tame
  filter_upwards [Ioc_mem_nhdsGT (lt_min p one_pos)] with κ i
  filter_upwards [eventually_ge_atTop (D * |B|), eventually_ge_atTop (C * (|A| + |B|))] with m l₁ l₂
  filter_upwards [b, t] with n b t a c k
  have u := E.pos n
  replace b : _ ≤ |B| * E.unit n := b.trans (by gcongr; exact le_abs_self B)
  have le : dim (E.M n) a ≤ m * E.unit n := by
    have := size (fun _ => a) c k
    rw [term_top, term_top, ← mul_div_assoc, div_le_div_iff_of_pos_right u] at this; nlinarith
  refine ⟨le, fun x p v cv => .anti ?_ (Rk_finite ⊤ ⊥) cv⟩
  obtain l | l := le_total x 1
  · have a := Real.rpow_le_rpow_of_exponent_ge p l (i.2.trans (min_le_left ..))
    have e := Real.rpow_one x ▸ Real.rpow_le_rpow_of_exponent_ge p l (i.2.trans (min_le_right ..))
    exact (h (E.isTame.regular n) (F.convex_deg 1 n) c k p (t x ⟨p, l⟩)).mono <| calc
      _ ≤ C * (|A| * x ^ κ * E.unit n + x ^ κ * (|B| * E.unit n)) := by gcongr; exacts [le_abs_self A, Model.dim_nonneg]
      _ = C * (|A| + |B|) * x ^ κ * E.unit n := by ring
      _ ≤ _ := by gcongr
  · exact fun _ _ _ => le_add_of_nonneg_of_le Model.reach_nonneg
      (le.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (l₁.trans' (by positivity)) (Real.one_le_rpow l i.1.le)) u.le))

theorem eventually_isSlim (g v : Point) : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ ω : ℝ in atTop, ∀ᶠ n in F.𝒰, ∀ w ≤ v,
    Rough.IsSlim ((E.M n).twist (F.deg g n)) (F.deg w n) κ (ω * E.unit n) := by
  obtain ⟨K, p, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i => eventually_ge_atTop (v i + g i : ℝ))).exists
  filter_upwards [E.eventually_kernels K, Ioc_mem_nhdsGT one_pos] with κ k i
  obtain ⟨m, k⟩ := k.exists
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (m * K ^ κ)] with ω l₁ l₂
  refine k.mono fun n k w l => ?_
  have u := E.pos n
  replace l i : (w i : ℝ) ≤ v i := mod_cast l i
  obtain ⟨size, k⟩ := k _ (F.convex_deg (w + g) n) (conv (F.convex_sub (g := w + g) (e := 1) (s := 1) (t := K) (fun i => by simp; linarith [h i, l i]) n))
  rw [F.deg_add] at size k
  refine ⟨isSheaf_of ((E.sheaf n).twist _ (F.convex_deg g n)), i, fun x q s a b => ?_, size.trans (by gcongr)⟩
  have := k (K * x) (mul_pos p q.1) _ (F.convex_sub (g := w) (e := 1) (s := x) (fun i => by
    simp; nlinarith [h i, l i, q.1, (g i).cast_nonneg (α := ℝ)]) n) s a b
  rw [add_right_comm (F.deg w n), Real.mul_rpow p.le q.1.le, ← mul_assoc] at this
  refine this.trans (add_le_add (by simp only [Model.reach, add_sub_add_right_eq_sub]; rfl) ?_)
  have := q.1; rw [mul_right_comm ω]; gcongr

end Stage

end FormsAsCovers.Summit.Products.Lat
